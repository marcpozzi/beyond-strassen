# Reader’s guide to the verification

Names below are module or declaration names in lean/, unless a relative file path is shown. Source filenames ending in a target such as Upper20 or Upper45 include search obstructions and verified constructions. Use the statements for the gate counts.

| Paper result | Source or replay evidence |
| --- | --- |
| Unrestricted affine XOR and ordered AND gates | Restriction.Program in Restriction.lean. Matrix input and output families are in GeneralSharingUpper.lean and GeneralNMatrixLower.lean. |
| Four outputs cost seven, independent copies cost seven per copy | MatrixExact.lean and DirectSum.lean, with the gate-elimination proofs in PrivateVariables.lean and the Copy modules. |
| Every affine hyperplane in the eight input variables costs six | Supplementary manuscript.tex in paper/, experiments/independent_all.py and experiments/independent_witness_verify.py. The lower exclusion uses a standalone C++ finite checker. |
| Partially shared inputs, vector and matrix pairs | Complete67Classification.lean and AllSBatchClassification.complete_all_s_67_classification. See also paper/partial-sharing.tex, OracleA67Dichotomy.lean and FullOracleBatchLower.lean for variants of the model. |
| Single-column preprocessing and shared measurements in higher dimensions | OracleA67Dichotomy.complete_67_oracleA_dichotomy and GeneralNRank2DirectSum.three_by_three_343_of_511_hyperplanes_exact. |
| Nonsingular scalar saturation and pair bound of r+2 | OptimalQuadraticPairLower.optimal_scalar_saturation and nonsingular_pair_lower_r_plus_2. |
| Stronger nonsingular pair bound, larger spaces, finite fields | SurplusOneRigidity.lean, NonsingularSpaceLower.lean and FieldMulLower.lean. The strengthened higher-dimensional consequence in the article follows by the displayed induction. |
| Unrestricted three-by-three lower bound of 18 | ThreeByThreeUnconditional18.three_by_three_unconditional_lower18, with ThreeByThreeUnconditional18Cert.lean and ThreeByThreeUnconditional18Elimination.lean. Compare certificates/three-by-three-unconditional18-cert.json. |
| Verified upper constructions | GeneralSharingUpper.lean, ThreeByThreeUpper20.lean and FourByFourUpper45.lean. |
| Dimension-dependent rectangular and square lower bounds | GeneralNMatrixLower.lean, TwoByTwoBatchLower.lean and BeyondAlderStrassen.rect_breaks_alder_strassen_np_3m. |
| Square equality dichotomy and rank-one-free complement | BeyondAlderStrassen.beyond_alder_strassen_division_dichotomy and division_algebra_duality. |
| Singular-mask, independent-sink and depth-one bounds | BeyondAlderStrassen.singular_hyperplane_breaks_alder_strassen, singular_last_gate_lower_2n2, sink_layer_breaks_alder_strassen and quadratic_circuit_lower_2n2. |
| Scope of a possible 19-gate lower bound | experiments/three_by_three_lower19_sensitivity.py and experiments/three_by_three_projected_ceiling.py. These check a finite recurrence and explicit circuits. The two surviving targets are open. |

The printed declarations in each Lean module expose their axiom dependencies. The checker audits these reports and kernel-replays the compiled modules. Computer-exhaustive claims and rejected search targets are described separately in the manuscript.
