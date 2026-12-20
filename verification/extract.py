"""Translate selected scalar estimator expressions into Lean over ℝ."""

import argparse
import ast
import difflib
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ENGINES = HERE.parent / "engines"
OUTPUT = HERE / "Capybara" / "Extracted.lean"
OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
OBS = {"y": "y", "t": "d", "m1": "m₁", "m0": "m₀", "e": "g", "p": "p"}
ML = {"y": "y", "d": "d", "nu.mu1": "m₁", "nu.mu0": "m₀", "g": "g", "p": "p"}


def render(node, names):
    """Translate a closed arithmetic subset. Treat float casts as identities."""
    if (isinstance(node, ast.Call) and ast.unparse(node.func) == "float"
            and len(node.args) == 1 and not node.keywords):
        return render(node.args[0], names)
    if (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow)
            and ast.unparse(node.right) == "2"):
        return f"({render(node.left, names)} ^ 2)"
    if isinstance(node, ast.BinOp) and type(node.op) in OPS:
        return f"({render(node.left, names)} {OPS[type(node.op)]} {render(node.right, names)})"
    if isinstance(node, ast.Constant) and type(node.value) in (float, int) and node.value in (1, 2):
        return str(int(node.value))
    if isinstance(node, (ast.Name, ast.Attribute, ast.Subscript)) and ast.unparse(node) in names:
        return names[ast.unparse(node)]
    raise ValueError(f"unrecognised input or operation: {ast.unparse(node)}")


def unique(nodes):
    item, = nodes
    return item


def function(body, name):
    return unique(n for n in body if isinstance(n, ast.FunctionDef) and n.name == name).body


def branch(body):
    return unique(n for n in body if isinstance(n, ast.If)
                  and ast.unparse(n.test) == "estimand == 'ATE'")


def assignment(stmt, name):
    if not isinstance(stmt, ast.Assign) or [ast.unparse(t) for t in stmt.targets] != [name]:
        raise ValueError(f"expected assignment to {name}, got {ast.unparse(stmt)}")
    return stmt.value


def require(stmt, expected):
    if ast.dump(stmt) != ast.dump(ast.parse(expected).body[0]):
        raise ValueError(f"expected {expected}, got {ast.unparse(stmt)}")


def read(name):
    return ast.parse((ENGINES / "python" / "capy_py" / name).read_text(encoding="utf-8")).body


def python_expressions():
    obs = branch(function(read("observational.py"), "aipw"))
    ml = read("causalml.py")
    irm = branch(function(function(ml, "dml_irm"), "fit"))
    ate = function(ml, "aipw_scores")
    att = function(ml, "att_scores")
    require(ate[1], "g = np.clip(nu.g_hat, 1e-8, 1 - 1e-8)")
    require(att[1], "g = np.clip(nu.g_hat, 1e-8, 1 - 1e-8)")
    require(att[2], "p = float(np.mean(d))")
    require(att[-1], "return psi_b, p")
    if len(ate) != 3 or len(att) != 7 or not isinstance(ate[-1], ast.Return):
        raise ValueError("review changes to the ML score helpers")
    residual = render(assignment(att[-3], "resid0"), ML)
    for tag, obs_body, ml_body in [("ATE", obs.body, irm.body), ("ATT", obs.orelse, irm.orelse)]:
        if tag == "ATT":
            require(obs_body[0], "p = float(np.mean(t))")
            obs_body = obs_body[1:]
            require(ml_body[0], "scores, p = att_scores(st.y, st.d, nu)")
            score = render(assignment(att[-2], "psi_b"), {**ML, "resid0": residual})
        else:
            require(ml_body[0], "scores = aipw_scores(st.y, st.d, nu)")
            score = render(ate[-1].value, ML)
        raw, avg, influence = obs_body
        require(avg, "est = float(np.mean(psi_i))")
        _, avg_ml, influence_ml = ml_body
        require(avg_ml, "est = float(np.mean(scores))")
        yield "obs", tag, render(assignment(raw, "psi_i"), OBS), render(
            assignment(influence, "psi"), {"psi_i": "z", "est": "θ", "p": "p", "t": "d"})
        yield "ml", tag, score, render(assignment(influence_ml, "infl"), {
            "scores": "z", "est": "θ", "p": "p", "st.d": "d"})


def r_expressions():
    # Only the single-line arithmetic subset shared by R and Python is accepted.
    source = (ENGINES / "r/capy.r/R/adapters_obs.R").read_text(encoding="utf-8")
    _, body = source.split("capy_run_obs_aipw <- function(ctx) {")
    body = body.split("\n}", 1)[0]
    block = re.compile(
        r'^  if \(estimand == "ATE"\) \{\n'
        r'    psi_i <- (.+)\n    est <- mean\(psi_i\); psi <- (.+)\n'
        r'  \} else \{\n    p <- mean\(t\)\n'
        r'    psi_i <- (.+)\n    est <- mean\(psi_i\); psi <- (.+)\n  \}$', re.M)
    a, az, b, bz = unique(block.findall(body))

    def arithmetic(expr, names):
        if not re.fullmatch(r"[a-z01_ ()+*/-]+", expr):
            raise ValueError(f"unsupported R expression: {expr}")
        return render(ast.parse(expr, mode="eval").body, names)

    for tag, raw, influence in [("ATE", a, az), ("ATT", b, bz)]:
        yield "r", tag, arithmetic(raw, OBS), arithmetic(
            influence, {"psi_i": "z", "est": "θ", "p": "p", "t": "d"})


def weights():
    body = function(read("observational.py"), "_weights_for")
    node = unique(n for n in body if isinstance(n, ast.If)
                  and ast.unparse(n.test) == "estimand == 'ATE'")
    values = {"ps": "e", "p": "p"}
    for mode in ("ATE", "ATT", "ATC", "ATO", "matching"):
        if ast.dump(node.test) != ast.dump(ast.parse(f"estimand == '{mode}'", mode="eval").body):
            raise ValueError(f"review weighting branch {mode}")
        if mode == "matching":
            require(node.body[0], "m = np.minimum(ps, 1 - ps)")
            values["m"] = "(min e (1 - e))"
        calls = [(mode, "e", binding(node.body, "w"))]
        if mode == "ATE":
            conditional = node.body[1]
            if ast.unparse(conditional.test) != "stabilised":
                raise ValueError("review stabilization switch")
            require(conditional.body[0], "p = float(np.mean(treated))")
            calls.append(("Stable", "e p", binding(conditional.body, "w")))
        for tag, args, call in calls:
            if ast.unparse(call.func) != "np.where" or call.keywords:
                raise ValueError("expected np.where")
            test, a, b = call.args
            if ast.unparse(test) != "treated":
                raise ValueError("review treatment mask")
            suffix = "Matching" if tag == "matching" else tag
            pair = f"⟨{render(a, values)}, {render(b, values)}⟩"
            yield f"def weight{suffix} ({args} : ℝ) : LeanEconometrics.Weighting.Weights := {pair}"
        node, = node.orelse


def scalar_kernels():
    """Additional scalar expressions used by the RCT, RD, DiD and mediation adapters."""
    for module, name, prefix, estimate, variance, inputs in [
        ("rct.py", "cace", "cace", "cace_est", "var_cace",
         {"itt_y": "y", "itt_d": "d", "var_y": "vy", "var_d": "vd", "cov_yd": "cov"}),
        ("rd.py", "_local_wald", "fuzzy", "ratio", "var",
         {"num": "y", "den": "d", "v_y": "vy", "v_d": "vd", "c_yd": "cov"}),
    ]:
        body = function(read(module), name)
        value = render(binding(body, estimate), inputs)
        var = render(binding(body, variance), {**inputs, estimate: "effect"})
        yield f"def {prefix} (y d : ℝ) : ℝ := {value}"
        yield f"def {prefix}Var (vy vd cov effect d : ℝ) : ℝ :=\n  {var}"

    product = binding(function(read("survival.py"), "km_curve"), "survival")
    if ast.unparse(product.func) != "np.cumprod" or product.keywords:
        raise ValueError("review Kaplan-Meier accumulation")
    term, = product.args
    expr = render(term, {"deaths": "d", "at_risk": "r"})
    yield f"def kmFactor (d r : ℝ) : ℝ := {expr}"

    body = function(read("longitudinal.py"), "_decompose")
    result = body[-1].value
    entries = dict(zip([ast.literal_eval(k) for k in result.keys], result.values, strict=True))
    arms = {"y11": "a", "y10": "b", "y01": "c", "y00": "d"}
    parts = [render(entries[k], arms) for k in
             ("total", "direct_pure", "indirect_total", "direct_total", "indirect_pure")]
    yield "def mediation (a b c d : ℝ) : LeanEconometrics.Mediation.Effects :=\n  ⟨" + ", ".join(parts) + "⟩"

    body = function(read("did.py"), "twoway_2x2")
    cells = {f"m['{group}', '{period}']": g + t
             for group, g in [("Treated", "t"), ("Comparison", "c")]
             for period, t in [("After", "₁"), ("Befor", "₀")]}
    changes = {key: render(binding(body, key), cells) for key in ("d_treated", "d_control")}
    caption = unique(kw.value for kw in binding(body, "cells_art").keywords if kw.arg == "caption")
    *_, difference = [v.value for v in caption.values if isinstance(v, ast.FormattedValue)]
    yield "def didCaption (t₁ t₀ c₁ c₀ : ℝ) : ℝ := " + render(difference, changes)


def binding(body, name):
    return unique(n.value for n in body if isinstance(n, ast.Assign)
                  and [ast.unparse(t) for t in n.targets] == [name])


def causal_kernels():
    """Guard vector operations before translating their scalar contrasts."""
    trial = function(read("rct.py"), "_welch")
    require(trial[2], "m = np.asarray(t, dtype=float) > 0.5")
    require(trial[3], "y1, y0 = y[m], y[~m]")
    require(ast.Expr(unique(v for k, v in zip(trial[-1].value.keys, trial[-1].value.values)
                            if ast.literal_eval(k) == "estimate")),
            "float(np.mean(y1) - np.mean(y0))")
    diff = function(read("rct.py"), "diff_means")
    require(ast.Expr(binding(diff, "X0")), "np.column_stack([np.ones(n), t])")
    require(ast.Expr(binding(diff, "fit0")),
            'stats.ols(y, X0, ["(Intercept)", treat_col], weights=w, cluster=cl, vcov=vcov)')
    yield "def trialDiff (treated control : ℝ) : ℝ := treated - control"

    stages = function(read("iv.py"), "_just_identified")
    for stmt, expected in zip(stages[2:6], ["zt = setup.Zt[:, j]", "yt = setup.yt",
                                         "dt = setup.Dt[:, 0]", "denom = float(zt @ dt)"], strict=True):
        require(stmt, expected)
    require(stages[8], "beta = float(zt @ yt / denom)")
    yield """def ivRatio {ι : Type*} [Fintype ι] (z d y : ι → ℝ) : ℝ :=
  (z ⬝ᵥ y) / (z ⬝ᵥ d)"""

    shares = function(read("iv.py"), "_complier_shares")
    require(shares[7], "p1 = float(d[z > 0.5].mean())")
    require(shares[8], "p0 = float(d[z <= 0.5].mean())")
    result = shares[-1].value
    share = unique(v for k, v in zip(result.keys, result.values)
                   if ast.literal_eval(k) == "complier_share")
    yield "def complierShare (p₁ p₀ : ℝ) : ℝ := " + render(share, {"p1": "p₁", "p0": "p₀"})

    panel = function(read("did.py"), "twoway_2x2")
    for key, expr in [("DxP", "G * P"), ("X", "[G, P, DxP]"),
                      ("Xm", "np.column_stack([np.ones(len(panel.y))] + X)"),
                      ("est", 'fit.coef("group x post")')]:
        require(ast.Expr(binding(panel, key)), expr)
    absorb = function(read("did.py"), "_absorb")
    step = unique(s for node in absorb for s in ast.walk(node) if isinstance(s, ast.Assign)
                  and ast.unparse(s.targets[0]) == "cur" and isinstance(s.value, ast.BinOp))
    require(step, "cur = cur - _group_means(cur, codes, n)")
    yield "def withinStep (y groupMean : ℝ) : ℝ := y - groupMean"

    rd = read("rd.py")
    window = unique(c for c in rd if isinstance(c, ast.ClassDef) and c.name == "_Window")
    vector = function(window.body, "contrast_vector")
    require(vector[-3], "c[self.order + 1 + deriv] = 1.0")
    require(vector[-2], "c[deriv] = -1.0")
    require(vector[-1], "return c")
    fit = function(rd, "_rd_fit")
    require(fit[6], "cvec = win.contrast_vector(deriv)")
    require(fit[7], "scale = h ** deriv")
    require(fit[8], "tau = float(cvec @ fit.params) / scale")
    yield "def rdContrast (r l scale : ℝ) : ℝ := (r - l) / scale"

    summary = function(read("synth.py"), "_summarise")
    require(summary[5], "att = float(np.mean(gap[post]))")
    gap = render(binding(summary, "gap"), {"view.y1": "y", "fit.synthetic": "s"})
    yield f"def synthGap (y s : ℝ) : ℝ := {gap}"

    hajek = function(read("observational.py"), "_hajek")
    require(hajek[1], "st, sc = float(np.sum(w * t)), float(np.sum(w * (1 - t)))")
    require(hajek[3], "mu1 = float(np.sum(w * t * y) / st)")
    require(hajek[4], "mu0 = float(np.sum(w * (1 - t) * y) / sc)")
    require(hajek[5], "return mu1 - mu0, mu1, mu0")
    yield "def hajekDiff (treated control : ℝ) : ℝ := treated - control"


def modern_kernels():
    """Review array shapes and reductions separately from scalar arithmetic."""
    ml = read("causalml.py")
    plr = function(ml, "_plr_theta")
    require(plr[1], "y_res = y - nu.m_hat")
    require(plr[2], "d_res = d - nu.g_raw")
    require(plr[3], "den = float(np.mean(d_res ** 2))")
    require(ast.Expr(binding(plr, "theta")), "float(np.mean(d_res * y_res) / den)")
    fit = function(function(ml, "dml_plr"), "fit")
    require(fit[1], "theta, y_res, d_res, den = _plr_theta(st.y, st.d, nu)")
    values = {"d_res": "d", "y_res": "y", "theta": "θ"}
    score = render(binding(fit, "psi"), values)
    infl = render(binding(fit, "infl"), {"psi": score, "den": "den"})
    yield f"def plrScore (d y θ : ℝ) : ℝ := {score}"
    yield f"def plrInfluence (d y θ den : ℝ) : ℝ := {infl}"

    modern = read("did_modern.py")
    parts = function(modern, "_share_parts")
    require(ast.Expr(binding(parts, "S")), "float(pk.sum())")
    share = render(binding(parts, "w"), {"pk": "mass", "S": "total"})
    require(ast.Expr(binding(parts, "M")), "dev / S - np.outer(dev.sum(axis=1), pk / (S * S))")
    agg = function(modern, "_agg_shares")
    require(agg[-1], "return float(a @ w), psis @ w + M @ a")
    yield f"def cohortShare (mass total : ℝ) : ℝ := {share}"
    yield """def shareCorrection (dev totalDev mass total : ℝ) : ℝ :=
  dev / total - totalDev * (mass / (total * total))"""

    survival = read("survival.py")
    km = function(survival, "km_curve")
    require(km[1], "times, counts = np.unique(t, return_counts=True)")
    require(km[2], "at_risk = len(t) - np.r_[0, np.cumsum(counts)[:-1]]")
    require(km[3], "deaths = np.array([np.sum(event[t == u]) for u in times], dtype=float)")
    targets = function(survival, "km_targets")
    require(targets[1], "keep = times <= tau")
    require(targets[-3], "boundaries = np.r_[0.0, u, tau]")
    require(targets[-2], "levels = np.r_[1.0, s]")
    require(targets[-1], "return probability, float(np.dot(np.diff(boundaries), levels))")
    yield "def rmstTerm (width level : ℝ) : ℝ := width * level"

    fisher = function(read("rct.py"), "randomization_inference")
    require(ast.Expr(binding(fisher, "good")), "np.isfinite(draws)")
    require(ast.Expr(binding(fisher, "n_used")), "int(good.sum())")
    require(ast.Expr(binding(fisher, "kept")), "draws[good]")
    tail = unique(n for n in fisher if isinstance(n, ast.If)
                  and ast.unparse(n.test) == "alternative == 'two_sided'")
    require(tail, """if alternative == 'two_sided':
    count = int(np.sum(np.abs(kept) >= abs(observed) - tol))
elif alternative == 'greater':
    count = int(np.sum(kept >= observed - tol))
else:
    count = int(np.sum(kept <= observed + tol))""")
    value = render(binding(fisher, "p_value"), {"count": "k", "n_used": "B"})
    yield f"def fisherP (k B : ℝ) : ℝ := {value}"


def review_kernels():
    """Scalar translations and checked templates of array reductions."""
    sensitivity = read("sensitivity.py")
    bias = function(sensitivity, "ch_bias")
    require(bias[-1], """return math.sqrt(r2yz_dx * r2dz_x / (1.0 - r2dz_x)) * float(se) * math.sqrt(float(dof))""")
    yield """def chBias (x y se df : ℝ) : ℝ :=
  Real.sqrt (y * x / (1 - x)) * se * Real.sqrt df"""
    partial = function(sensitivity, "ch_partial_r2")
    require(partial[1], "t2 = float(t_stat) ** 2")
    value = render(partial[-1].value, {"t2": "(t ^ 2)", "dof": "df"})
    yield f"def chPartial (t df : ℝ) : ℝ := {value}"

    robustness = function(sensitivity, "robustness_value")
    require(ast.Expr(binding(robustness, "rv")),
            "fqa / (0.5 * math.hypot(fqa, 2.0) + 0.5 * fqa)")
    critical = unique(n for n in robustness if isinstance(n, ast.If)
                      and ast.unparse(n.test) == "f_crit > 0 and fq > 1.0 / f_crit")
    require(critical.body[0], "ratio = f_crit / fq")
    require(critical.body[1], "rv = (1.0 - ratio) * (1.0 + ratio) / (1.0 + (1.0 / fq) ** 2)")
    yield "def stableRV (f : ℝ) : ℝ := f / (Real.sqrt (f^2 + 4) / 2 + f / 2)"

    risk = function(sensitivity, "e_value")
    require(risk[-2], "if rr < 1.0: rr = 1.0 / rr")
    require(risk[-1], "return float(rr + math.sqrt(rr * (rr - 1.0)))")
    yield "def riskThreshold (r : ℝ) : ℝ := r + Real.sqrt (r * (r - 1))"
    ranks = function(sensitivity, "rosenbaum_bound")
    loop = unique(n for n in ranks if isinstance(n, ast.For))
    hi, lo = (render(n, {"gamma": "g"}) for n in loop.iter.elts)
    yield f"def rankUpper (g : ℝ) : ℝ := {hi}"
    yield f"def rankLower (g : ℝ) : ℝ := {lo}"

    med = function(read("longitudinal.py"), "_decompose")
    for stmt, (a, b) in zip(med[:-1], [(1, 1), (1, 0), (0, 1), (0, 0)], strict=True):
        require(stmt, f"y{a}{b} = _arm_mean(setup, models, {a}, {b}, rng=rng, draws=draws)")

    ml = read("causalml.py")
    fit = function(function(ml, "tmle"), "fit")
    covariate, estimate = [n for n in fit if isinstance(n, ast.If)
                           and ast.unparse(n.test) == "estimand == 'ATE'"]
    for tag, block in [("ATE", covariate.body), ("ATT", covariate.orelse)]:
        names = {"st.d": "d", "g": "g", "p_treated": "p"}
        h = render(binding(block, "H"), names)
        args = "d g" if tag == "ATE" else "d g p"
        yield f"def tmle{tag}H ({args} : ℝ) : ℝ := {h}"
    require(ast.Expr(binding(fit, "resid")), "H * (ystar - qas)")
    require(estimate.body[0], "psi_star = float(np.mean(contrast))")
    require(estimate.orelse[0], "psi_star = float(np.mean(st.d * contrast) / p_treated)")
    require(estimate.body[1], "score = (contrast + resid) * scale")
    require(estimate.orelse[1], "score = (resid + (st.d / p_treated) * contrast) * scale")
    for block in (estimate.body, estimate.orelse):
        require(block[2], "est = psi_star * scale")
    require(estimate.body[-1], "infl = score - est")
    require(estimate.orelse[-1], "infl = score - (st.d / p_treated) * est")
    newton = unique(n for n in function(ml, "fluctuate") if isinstance(n, ast.For))
    require(newton.body[0], "p = _expit_np(offset + eps * H)")
    require(newton.body[4], "step = score / info")
    for name in ("score", "info"):
        reduction = binding(newton.body, name)
        match reduction:
            case ast.Call(func=ast.Name(id="float"), keywords=[], args=[
                    ast.Call(func=ast.Attribute(value=ast.Name(id="np"), attr="sum"),
                             args=[term], keywords=[])]):
                formula = render(term, {"H": "h", "ystar": "y", "p": "p"})
            case _:
                raise ValueError(f"review targeting reduction for {name}")
        args = "h y p" if name == "score" else "h p"
        yield f"def tmle{name.title()} ({args} : ℝ) : ℝ := {formula}"

    forest = function(ml, "honest_causal_forest")
    tree = unique(n for n in forest if isinstance(n, ast.For))
    for key, expression in [
        ("split_den", "float(np.mean(d_res[j1] ** 2))"),
        ("split_tau", "float(np.mean(d_res[j1] * y_res[j1]) / split_den)"),
        ("est_den", "float(np.sum(d_res[j2] ** 2))"),
        ("fallback", "float(np.sum(y_res[j2] * d_res[j2]) / est_den)"),
        ("value", "np.full(nn, fallback)"),
    ]:
        require(ast.Expr(binding(tree.body, key)), expression)
    train = unique(n for n in tree.body if isinstance(n, ast.Expr)
                   and isinstance(n.value, ast.Call) and ast.unparse(n.value.func) == "tree.fit")
    require(train, "tree.fit(X[j1], rho)")
    label = render(binding(tree.body, "rho"), {"d_res[j1]": "d", "y_res[j1]": "y",
                                               "split_tau": "b", "split_den": "den"})
    yield f"def splitLabel (d y b den : ℝ) : ℝ := {label}"
    require(ast.Expr(binding(tree.body, "num")),
            "np.bincount(nodes[j2], weights=(y_res[j2] * d_res[j2]), minlength=nn)")
    require(ast.Expr(binding(tree.body, "den")),
            "np.bincount(nodes[j2], weights=(d_res[j2] ** 2), minlength=nn)")
    leaf = render(binding(tree.body, "value[ok]"), {"num[ok]": "num", "den[ok]": "den"})
    yield f"def forestLeaf (num den : ℝ) : ℝ := {leaf}"


def ols_kernels():
    """Check the matrix layout and translate each HC residual weight."""
    body = function(read("stats.py"), "ols")
    start = unique(i for i, stmt in enumerate(body) if isinstance(stmt, ast.Assign)
                   and ast.unparse(stmt.targets[0]) == "sw")
    layout = [
        "sw = np.sqrt(w)", "Xw = X * sw[:, None]", "yw = y * sw",
        "rank, rank_deficient, condition = _conditioning(Xw)",
        """if rank_deficient or n == 0:
    coef_map = np.linalg.pinv(Xw)
else:
    scale = np.linalg.norm(Xw, axis=0)
    coef_map = np.linalg.pinv(Xw / scale, rcond=max(n, k) * np.finfo(float).eps)
    coef_map /= scale[:, None]""",
        "beta = coef_map @ yw", "xtx_inv = coef_map @ coef_map.T",
        "fitted = X @ beta", "resid = y - fitted",
    ]
    for offset, assignment_text in enumerate(layout):
        require(body[start + offset], assignment_text)
    # P represents the returned coefficient map. Its required property is explicit.
    yield """def weightedFit {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix κ ι ℝ) (w y : ι → ℝ) : κ → ℝ :=
  P *ᵥ (LeanEconometrics.OLS.scale w *ᵥ y)"""

    cluster = unique(n for n in body if isinstance(n, ast.If)
                     and ast.unparse(n.test) == "cluster is not None")
    require(cluster.body[-4], "V = xtx_inv @ meat @ xtx_inv * dof_c")
    classical = unique(n for n in cluster.orelse if isinstance(n, ast.If))
    require(classical.body[1], "V = xtx_inv * sigma2")
    leverage, clip, squared, choose, meat, cov = classical.orelse
    require(leverage, 'h = np.einsum("ij,jk,ik->i", Xw, xtx_inv, Xw)')
    require(clip, "h = np.clip(h, 0.0, 1 - 1e-10)")
    require(meat, "meat = (X * omega[:, None]).T @ X")
    require(cov, "V = xtx_inv @ meat @ xtx_inv")
    require(body[-2], "se = np.sqrt(np.clip(np.diag(V), 0.0, None))")
    names = {"u2": render(assignment(squared, "u2"), {"resid": "r", "w": "w"}),
             "h": "h", "n": "n", "df_resid": "df"}
    modes = {}
    for mode in ("HC0", "HC2", "HC3"):
        expected = ast.parse(f"vcov == '{mode}'", mode="eval").body
        if ast.dump(choose.test) != ast.dump(expected):
            raise ValueError(f"review {mode} selection")
        stmt, = choose.body
        modes[mode] = render(assignment(stmt, "omega"), names)
        if mode != "HC3":
            choose, = choose.orelse
    default, label = choose.orelse
    require(label, 'vcov_type = "HC1"')
    modes["HC1"] = render(assignment(default, "omega"), names)
    cases = [f"  | .{key.lower()} => {expr}" for key, expr in sorted(modes.items())]
    yield "\n".join(["def hcWeight (mode : LeanEconometrics.Robust.HC) (r w h n df : ℝ) : ℝ :=",
                     "  match mode with", *cases])


def generate():
    lines = ["module", "", "public import LeanEconometrics.Contrasts",
             "public import LeanEconometrics.Weighting", "public import LeanEconometrics.Robust", "",
             "-- Generated by extract.py from Python and R. Review changes before rebuilding.",
             "@[expose] public section", "noncomputable section", "namespace Capybara", "open Matrix", ""]
    for engine, tag, score, influence in [*python_expressions(), *r_expressions()]:
        args = "y d g m₁ m₀" if tag == "ATE" else "y d g m₀ p"
        inputs = "z θ" if tag == "ATE" else "z d p θ"
        name = engine + tag
        lines += [f"def {name} ({args} : ℝ) : ℝ :=", f"  {score}",
                  f"def {name}Influence ({inputs} : ℝ) : ℝ := {influence}", ""]
    for definition in [*scalar_kernels(), *causal_kernels(), *modern_kernels(),
                       *review_kernels(), *weights(), *ols_kernels()]:
        lines.extend([definition, ""])
    return "\n".join([*lines, "end Capybara", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the checked-in definitions")
    args = parser.parse_args()
    generated = generate()
    if args.write:
        OUTPUT.write_text(generated, encoding="utf-8")
    else:
        saved = OUTPUT.read_text(encoding="utf-8")
        if saved != generated:
            print("".join(difflib.unified_diff(saved.splitlines(True), generated.splitlines(True),
                                               "checked in", "from source")))
            raise SystemExit("Source expressions changed. Review the diff before using --write.")
