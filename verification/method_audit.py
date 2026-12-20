"""Generate the adapter coverage index and check that all named theorems exist."""

import argparse
import ast
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / "engines" / "python" / "capy_py"
OUTPUT = HERE / "COVERAGE.md"

# Each entry names one representative theorem. The correspondence to an
# estimator is a reviewed mathematical interpretation of that theorem.
CLAIMS = {
    "did.twoway_2x2": ("Panel", "DiD.Panel.discrepancy", "ATT error with anticipation and nonparallel trends"),
    "did.twfe": ("Staggered", "TWFE.decomposition", "Signed treatment weights under orthogonality"),
    "did.callaway_santanna": ("Staggered", "GroupTime.identifies", "Average of identified group-time comparisons"),
    "iv.2sls": ("Instruments", "IV.error", "Exact linear sample error with full-rank projections"),
    "med.controlled_direct": ("Mediation", "Mediation.controlled", "Single-mediator affine outcome with interaction"),
    "med.interventional": ("Mediation", "Mediation.affine_mean", "Exact averaging for an affine outcome"),
    "med.natural_effects": ("Mediation", "Mediation.discrepancy", "Binary mediator and the cross-world covariance term"),
    "ml.causal_forest": ("Forest", "Forest.isolated_tree", "Held-out response isolation for a split-dependent support"),
    "ml.dml_irm": ("Identification", "AIPW.Population.causal_ate", "Finite-stratum AIPW score and causal interpretation"),
    "ml.dml_plr": ("PartialLinear", "PLR.orthogonal", "Directional derivative of the conditional score"),
    "obs.aipw": ("Identification", "AIPW.Population.causal_att", "ATT recovery with one correct nuisance component"),
    "obs.matching.nn": ("Matching", "Matching.Plan.error", "Unadjusted prediction error on matched focal units"),
    "obs.tmle": ("Targeting", "TMLE.centering", "Influence sum and targeting residual at fixed predictions"),
    "obs.weighting.ipw": ("Matching", "Weighting.causal_target", "Population contrast at the true effective propensity"),
    "probe.cinelli_hazlett": ("Sensitivity", "Sensitivity.equal_strength", "Equal-strength threshold and rationalized root"),
    "probe.evalue": ("Sensitivity", "Sensitivity.eValue_threshold", "Threshold for equal confounder strengths"),
    "probe.rosenbaum": ("Sensitivity", "Sensitivity.odds_bounds", "Extremal assignment probabilities only"),
    "rct.cace": ("Instruments", "IV.identifies_late", "Ratio of expected contrasts under binary encouragement"),
    "rct.diff_means": ("Randomization", "RCT.slope_unbiased", "Unweighted unadjusted slope with balanced assignment"),
    "rct.randomization_inference": ("Fisher", "Fisher.superuniform", "Rank bound under uniform index selection"),
    "rd.local_linear": ("Discontinuity", "RD.sharp", "Sharp boundary effect under continuity"),
    "rd.fuzzy": ("Contrasts", "Wald.jump_bias", "Local ratio with a nonzero direct jump"),
    "rd.kink": ("Discontinuity", "RD.local_fit", "Exact polynomial coefficient contrast in a fixed window"),
    "sc.abadie": ("Controls", "Synthetic.linear_match", "Affine prediction from exact donor balance"),
    "survival.kaplan_meier": ("ProductLimit", "Survival.product_limit", "Discrete product under common retention"),
    "survival.rmst": ("ProductLimit", "Survival.rmst", "Integer time restricted mean under common retention"),
}

# Shared kernels are deliberately kept separate from claims about the estimator.
SHARED = {
    "rd.covariate_balance": ("Discontinuity", "RD.local_fit", "Shared polynomial fit only"),
    **{f"sc.{name}": ("Controls", "Synthetic.post_error", "Shared gap summary only")
       for name in ("augmented", "matrix_completion", "synthdid")},
}


def adapters():
    files = {}
    for path in sorted(ENGINE.glob("*.py")):
        for node in ast.parse(path.read_text(encoding="utf-8")).body:
            if not isinstance(node, ast.FunctionDef):
                continue
            for dec in node.decorator_list:
                if isinstance(dec, ast.Call) and ast.unparse(dec.func) == "adapter":
                    name = ast.literal_eval(dec.args[0])
                    if name in files:
                        raise ValueError(f"duplicate method {name}")
                    files[name] = path.name
    return files


def generate():
    files = adapters()
    if CLAIMS.keys() & SHARED.keys() or (CLAIMS.keys() | SHARED.keys()) - files.keys():
        raise ValueError("review renamed, missing or overlapping method IDs")
    lines = ["# Python adapter coverage", "",
             "Every row has a registry check and at least one concrete result check.",
             "The table lists one representative mathematical claim where available.",
             "Links point to the source file and the exact theorem declaration.",
             "A claim applies under the assumptions in its Lean statement.",
             "Method assignments are reviewed manually. The check verifies IDs, links and theorem names.", "",
             f"* **{len(CLAIMS)} method claims** cover selected mathematical properties.",
             f"* **{len(SHARED)} shared formulas** cover a common calculation only.",
             f"* **{len(files)-len(CLAIMS)-len(SHARED)} fixtures** have no further claim in this index.", "",
             "No row certifies the complete implementation or the validity of a particular dataset.",
             "See [verification scope](README.md) for what the extractor reads.", "",
             "| Python adapter | Scope | Representative property | Lean theorem |",
             "| --- | --- | --- | --- |"]
    names = []
    for key, file in sorted(files.items()):
        scope, claim, link = "Fixture", "Registration and result checks", "—"
        entry = CLAIMS.get(key) or SHARED.get(key)
        if entry:
            scope = "Method" if key in CLAIMS else "Shared"
            module, theorem, claim = entry
            path = f"LeanEconometrics/{module}.lean"
            source = (HERE / path).read_text(encoding="utf-8").splitlines()
            local = theorem.split(".")[-1]
            pattern = rf"^theorem (?:\w+\.)*{re.escape(local)}\b"
            line, = [i for i, text in enumerate(source, 1) if re.match(pattern, text)]
            link = f"[`{theorem}`]({path}#L{line})"
            names.append(f"LeanEconometrics.{theorem}")
        lines.append(f"| [`{key}`](../engines/python/capy_py/{file}) | {scope} | {claim} | {link} |")
    return "\n".join(lines)+"\n", sorted(set(names))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    table, names = generate()
    if args.write:
        OUTPUT.write_text(table, encoding="utf-8")
    elif table != OUTPUT.read_text(encoding="utf-8"):
        raise SystemExit("Review coverage and regenerate with python method_audit.py --write")
    lean = ["import LeanEconometrics", "open Lean in", "run_cmd do", "  let env ← getEnv"]
    for name in names:
        lean += [f"  unless (env.find? `{name}).any (·.isTheorem) do",
                 f'    throwError "Missing theorem {name}"']
    (HERE / ".lake").mkdir(exist_ok=True)
    (HERE / ".lake/MethodClaims.lean").write_text("\n".join(lean)+"\n", encoding="utf-8")
