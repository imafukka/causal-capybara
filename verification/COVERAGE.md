# Python adapter coverage

Every row has a registry check and at least one concrete result check.
The table lists one representative mathematical claim where available.
Links point to the source file and the exact theorem declaration.
A claim applies under the assumptions in its Lean statement.
Method assignments are reviewed manually. The check verifies IDs, links and theorem names.

* **26 method claims** cover selected mathematical properties.
* **4 shared formulas** cover a common calculation only.
* **40 fixtures** have no further claim in this index.

No row certifies the complete implementation or the validity of a particular dataset.
See [verification scope](README.md) for what the extractor reads.

| Python adapter | Scope | Representative property | Lean theorem |
| --- | --- | --- | --- |
| [`did.bjs_imputation`](../engines/python/capy_py/did_modern.py) | Fixture | Registration and result checks | — |
| [`did.callaway_santanna`](../engines/python/capy_py/did_modern.py) | Method | Average of identified group-time comparisons | [`GroupTime.identifies`](LeanEconometrics/Staggered.lean#L92) |
| [`did.dr_did`](../engines/python/capy_py/did_modern.py) | Fixture | Registration and result checks | — |
| [`did.event_study`](../engines/python/capy_py/did.py) | Fixture | Registration and result checks | — |
| [`did.gardner_2s`](../engines/python/capy_py/did_modern.py) | Fixture | Registration and result checks | — |
| [`did.goodman_bacon`](../engines/python/capy_py/did.py) | Fixture | Registration and result checks | — |
| [`did.sun_abraham`](../engines/python/capy_py/did_modern.py) | Fixture | Registration and result checks | — |
| [`did.triple_diff`](../engines/python/capy_py/did.py) | Fixture | Registration and result checks | — |
| [`did.twfe`](../engines/python/capy_py/did.py) | Method | Signed treatment weights under orthogonality | [`TWFE.decomposition`](LeanEconometrics/Staggered.lean#L30) |
| [`did.twoway_2x2`](../engines/python/capy_py/did.py) | Method | ATT error with anticipation and nonparallel trends | [`DiD.Panel.discrepancy`](LeanEconometrics/Panel.lean#L37) |
| [`heterogeneity.binary`](../engines/python/capy_py/heterogeneity.py) | Fixture | Registration and result checks | — |
| [`heterogeneity.categorical`](../engines/python/capy_py/heterogeneity.py) | Fixture | Registration and result checks | — |
| [`heterogeneity.continuous`](../engines/python/capy_py/heterogeneity.py) | Fixture | Registration and result checks | — |
| [`heterogeneity.count`](../engines/python/capy_py/heterogeneity.py) | Fixture | Registration and result checks | — |
| [`its.arima`](../engines/python/capy_py/its.py) | Fixture | Registration and result checks | — |
| [`its.controlled`](../engines/python/capy_py/its.py) | Fixture | Registration and result checks | — |
| [`its.segmented`](../engines/python/capy_py/its.py) | Fixture | Registration and result checks | — |
| [`iv.2sls`](../engines/python/capy_py/iv.py) | Method | Exact linear sample error with full-rank projections | [`IV.error`](LeanEconometrics/Instruments.lean#L74) |
| [`iv.gmm`](../engines/python/capy_py/iv.py) | Fixture | Registration and result checks | — |
| [`iv.liml`](../engines/python/capy_py/iv.py) | Fixture | Registration and result checks | — |
| [`iv.weak_robust`](../engines/python/capy_py/iv.py) | Fixture | Registration and result checks | — |
| [`long.gformula`](../engines/python/capy_py/longitudinal.py) | Fixture | Registration and result checks | — |
| [`long.ltmle`](../engines/python/capy_py/longitudinal.py) | Fixture | Registration and result checks | — |
| [`long.msm_iptw`](../engines/python/capy_py/longitudinal.py) | Fixture | Registration and result checks | — |
| [`med.controlled_direct`](../engines/python/capy_py/longitudinal.py) | Method | Single-mediator affine outcome with interaction | [`Mediation.controlled`](LeanEconometrics/Mediation.lean#L46) |
| [`med.interventional`](../engines/python/capy_py/longitudinal.py) | Method | Exact averaging for an affine outcome | [`Mediation.affine_mean`](LeanEconometrics/Mediation.lean#L41) |
| [`med.natural_effects`](../engines/python/capy_py/longitudinal.py) | Method | Binary mediator and the cross-world covariance term | [`Mediation.discrepancy`](LeanEconometrics/Mediation.lean#L21) |
| [`ml.causal_forest`](../engines/python/capy_py/causalml.py) | Method | Held-out response isolation for a split-dependent support | [`Forest.isolated_tree`](LeanEconometrics/Forest.lean#L70) |
| [`ml.dml_irm`](../engines/python/capy_py/causalml.py) | Method | Finite-stratum AIPW score and causal interpretation | [`AIPW.Population.causal_ate`](LeanEconometrics/Identification.lean#L42) |
| [`ml.dml_plr`](../engines/python/capy_py/causalml.py) | Method | Directional derivative of the conditional score | [`PLR.orthogonal`](LeanEconometrics/PartialLinear.lean#L39) |
| [`ml.metalearner`](../engines/python/capy_py/causalml.py) | Fixture | Registration and result checks | — |
| [`ml.policy_tree`](../engines/python/capy_py/causalml.py) | Fixture | Registration and result checks | — |
| [`obs.aipw`](../engines/python/capy_py/observational.py) | Method | ATT recovery with one correct nuisance component | [`AIPW.Population.causal_att`](LeanEconometrics/Identification.lean#L54) |
| [`obs.matching.cem`](../engines/python/capy_py/observational.py) | Fixture | Registration and result checks | — |
| [`obs.matching.nn`](../engines/python/capy_py/observational.py) | Method | Unadjusted prediction error on matched focal units | [`Matching.Plan.error`](LeanEconometrics/Matching.lean#L105) |
| [`obs.outcome_regression`](../engines/python/capy_py/observational.py) | Fixture | Registration and result checks | — |
| [`obs.tmle`](../engines/python/capy_py/causalml.py) | Method | Influence sum and targeting residual at fixed predictions | [`TMLE.centering`](LeanEconometrics/Targeting.lean#L61) |
| [`obs.weighting.entropy`](../engines/python/capy_py/observational.py) | Fixture | Registration and result checks | — |
| [`obs.weighting.ipw`](../engines/python/capy_py/observational.py) | Method | Population contrast at the true effective propensity | [`Weighting.causal_target`](LeanEconometrics/Matching.lean#L23) |
| [`probe.add_unobserved_confounder`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.alternate_spec`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.cinelli_hazlett`](../engines/python/capy_py/sensitivity.py) | Method | Equal-strength threshold and rationalized root | [`Sensitivity.equal_strength`](LeanEconometrics/Sensitivity.lean#L77) |
| [`probe.evalue`](../engines/python/capy_py/sensitivity.py) | Method | Threshold for equal confounder strengths | [`Sensitivity.eValue_threshold`](LeanEconometrics/Sensitivity.lean#L58) |
| [`probe.honest_did`](../engines/python/capy_py/sensitivity.py) | Fixture | Registration and result checks | — |
| [`probe.leave_one_out`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.negative_control`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.oster`](../engines/python/capy_py/sensitivity.py) | Fixture | Registration and result checks | — |
| [`probe.placebo_outcome`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.placebo_treatment`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.random_common_cause`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.rosenbaum`](../engines/python/capy_py/sensitivity.py) | Method | Extremal assignment probabilities only | [`Sensitivity.odds_bounds`](LeanEconometrics/Sensitivity.lean#L68) |
| [`probe.subset`](../engines/python/capy_py/probes.py) | Fixture | Registration and result checks | — |
| [`probe.trim_curve`](../engines/python/capy_py/sensitivity.py) | Fixture | Registration and result checks | — |
| [`rct.cace`](../engines/python/capy_py/rct.py) | Method | Ratio of expected contrasts under binary encouragement | [`IV.identifies_late`](LeanEconometrics/Instruments.lean#L49) |
| [`rct.cluster`](../engines/python/capy_py/rct.py) | Fixture | Registration and result checks | — |
| [`rct.diff_means`](../engines/python/capy_py/rct.py) | Method | Unweighted unadjusted slope with balanced assignment | [`RCT.slope_unbiased`](LeanEconometrics/Randomization.lean#L110) |
| [`rct.randomization_inference`](../engines/python/capy_py/rct.py) | Method | Rank bound under uniform index selection | [`Fisher.superuniform`](LeanEconometrics/Fisher.lean#L22) |
| [`rct.stratified`](../engines/python/capy_py/rct.py) | Fixture | Registration and result checks | — |
| [`rd.covariate_balance`](../engines/python/capy_py/rd.py) | Shared | Shared polynomial fit only | [`RD.local_fit`](LeanEconometrics/Discontinuity.lean#L31) |
| [`rd.density_test`](../engines/python/capy_py/rd.py) | Fixture | Registration and result checks | — |
| [`rd.fuzzy`](../engines/python/capy_py/rd.py) | Method | Local ratio with a nonzero direct jump | [`Wald.jump_bias`](LeanEconometrics/Contrasts.lean#L37) |
| [`rd.kink`](../engines/python/capy_py/rd.py) | Method | Exact polynomial coefficient contrast in a fixed window | [`RD.local_fit`](LeanEconometrics/Discontinuity.lean#L31) |
| [`rd.local_linear`](../engines/python/capy_py/rd.py) | Method | Sharp boundary effect under continuity | [`RD.sharp`](LeanEconometrics/Discontinuity.lean#L16) |
| [`sc.abadie`](../engines/python/capy_py/synth.py) | Method | Affine prediction from exact donor balance | [`Synthetic.linear_match`](LeanEconometrics/Controls.lean#L32) |
| [`sc.augmented`](../engines/python/capy_py/synth.py) | Shared | Shared gap summary only | [`Synthetic.post_error`](LeanEconometrics/Controls.lean#L40) |
| [`sc.matrix_completion`](../engines/python/capy_py/synth.py) | Shared | Shared gap summary only | [`Synthetic.post_error`](LeanEconometrics/Controls.lean#L40) |
| [`sc.synthdid`](../engines/python/capy_py/synth.py) | Shared | Shared gap summary only | [`Synthetic.post_error`](LeanEconometrics/Controls.lean#L40) |
| [`survival.aft`](../engines/python/capy_py/survival.py) | Fixture | Registration and result checks | — |
| [`survival.kaplan_meier`](../engines/python/capy_py/survival.py) | Method | Discrete product under common retention | [`Survival.product_limit`](LeanEconometrics/ProductLimit.lean#L24) |
| [`survival.rmst`](../engines/python/capy_py/survival.py) | Method | Integer time restricted mean under common retention | [`Survival.rmst`](LeanEconometrics/ProductLimit.lean#L56) |
