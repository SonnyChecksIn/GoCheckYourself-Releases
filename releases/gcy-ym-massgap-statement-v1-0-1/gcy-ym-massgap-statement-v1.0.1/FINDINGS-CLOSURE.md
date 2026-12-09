# Findings Closure Ledger

**Version:** v1.0.1

| Finding | Target | Resolution | Verification Evidence |
|---|---|---|---|
| `YM-STMT-01` | `YangMillsStatement.lean:346` (`YangMillsMassGapStatement`), `YangMillsStatement.lean:57` (`GaugeGroup.IsSimple`) | Lean formalization of the Yang–Mills existence and mass-gap statement (Jaffe–Witten), with the non-triviality clause labelled INTERPRETATION (`u1_not_isSimple` excludes abelian `U(1)`). | `lake env leanchecker --fresh`, `#print axioms` (`propext`, `Classical.choice`, `Quot.sound`), Fault (a) breaks `u1_not_isSimple`, `verify.py` |
| `YM-STMT-02` | `YangMillsStatement.lean:321` (`TraceTest`), `YangMillsStatement.lean:329` (`excludes`), `README.md:12` | Explicitly labelled `TraceTest` as an **`INTERPRETATION`** clause both in Lean comments/definitions and in `README.md`, separating short-distance interacting exclusions from the core Wightman/Osterwalder-Schrader and Jaffe–Witten axioms. | `README.md` disclosure, Fault (b) breaks `free_field_not_witness`, `verify.py` |
| `YM-STMT-03` | `YangMillsStatement.lean:490` (`free_field_not_witness`) | Replaced prior heuristic placeholder with proved Lean theorems `wickProfile_fails_traceTest`, `pure_power8_fails_shortDistance`, and `free_field_not_witness` rejecting free-field Wick profiles. | `lake env leanchecker --fresh`, `#print axioms` (`propext`, `Classical.choice`, `Quot.sound`), `verify.py` |
