# Methods: AI-Assisted Research Loop, Dead Ends & Adversarial Auditing

This note documents how the proofs and certificates in this repository were produced, where the automated search failed or misled us, and how the verification pipeline was hardened so correctness never relies on trusting an LLM.

---

## 1. Workflow Architecture

Each theorem followed a four-stage loop directed by a human researcher (setting problem targets, choosing abstractions, and rejecting overclaims or fragile shortcuts) with AI agents executing exploration, code generation, and formalization:

1. **Concrete Probing & Falsification (Python / SAT):** Before attempting a Lean proof, candidate lemmas were tested exhaustively on small dimensions ($n = 2, 3, 4$) using linear-algebra scripts and CaDiCaL SAT encodings. Most initial proof ideas died at this stage within minutes rather than wasting hours in Lean.
2. **Structural Extraction:** Once a surviving invariant or finite certificate was found, we isolated the minimal set of algebraic primitives needed to lift it (e.g., $\mathrm{GL}_n \times \mathrm{GL}_p$ circuit invariance, exact last-gate dual peeling `lastCut_perp`, generalized `(1, 1)` mixed $(A, B)$ border elimination, and rank-2 quadratic-pair counting).
3. **Adversarial Review:** Independent review passes inspected the circuit definitions (`Restriction.Program`, `rectInputs`, `rectOutputs`), certificate formats, and Python verifiers specifically looking for vacuous definitions, unchecked edge cases, or hidden assumptions.
4. **Pure-Kernel Lean 4 Closure:** Final proofs were written in standalone Lean 4.36.0 with **zero Mathlib**, zero `sorry`/`admit`/`native_decide`, explicit `#print axioms` checks on every exported theorem, and independent kernel replay via `leanchecker -v`.

---

## 2. Concrete Dead Ends & Pivots Caught by the Loop

The most valuable outcomes of the automated loop were **negative results** that forced cleaner theorems:

- **3 × 3 Pivot (14 → 11 on the Quadratic Pair):** Our initial strategy for proving $\mathrm{MC}_\wedge(\mathrm{M}_3) \ge 18$ aimed to prove a 14-gate lower bound on a specific pair of $3 \times 3$ output linear combinations. Computational probing and local circuit search showed the 14-gate claim was far too strong to close cleanly—while propagating lower bounds upward through the Grassmannian cut graph revealed that an **11-gate lower bound** on a rank-9 nonsingular quadratic pair (`OptimalQuadraticPairLower.nonsingular_pair_lower_r_plus_2`: $r + 2 = 11$) was already sufficient to rule out every 17-gate circuit via a 177-node, 1,872-branch certificate.
- **4 × 4 Rank-2 Saturation Barrier at 31:** Trying to extend the $3 \times 3$ method directly to arbitrary-depth $\mathrm{MC}_\wedge(\mathrm{M}_4) \ge 32$ ran into an exact structural wall. Our division-algebra dichotomy (`beyond_alder_strassen_division_dichotomy`) closed every non-division-algebra branch for all $n \ge 3$ (including an $n = 4, d = 2$ bottleneck solved via two finite pigeonhole bounds $9 > 7$ and $12 > 4$ plus double mixed border elimination: $8 + 8 + 13 = 29 \ge 28$). On the remaining division-algebra complement $(\mathbb{F}_{16})^\perp$, exhaustive search showed every hyperplane reduces to a rank-8 pair where $r + 2 = 10$ gives $5 + 16 + 10 = 31$—one gate short of 32. Rather than hiding this wall, we isolated it formally as the exact dichotomy theorem.
- **3 × 3 Frontier at 19:** Sensitivity and circuit-ceiling scripts (`experiments/three_by_three_lower19_sensitivity.py`, `experiments/three_by_three_projected_ceiling.py`) mapped which subspaces survive a 19-gate push, identifying exactly two open targets where current elimination + pair-counting methods saturate.

---

## 3. What Adversarial Auditing Caught

- **Python Verifier Symmetry-Label Bug:** An adversarial review pass found that an early Python verifier for the $3 \times 3$ certificate silently accepted an out-of-range symmetry label (`-5`) due to Python's negative list indexing. The bug did not invalidate the certificate (every actual label was in range), but fixing it and encoding the full check inside Lean's type-checked `Fin` indices (`ThreeByThreeUnconditional18Cert.lean`) eliminated that entire class of verifier bug permanently.
- **Framing & Literature Precision:** Pre-release review flagged that framing results simply as "breaking Alder–Strassen" without foregrounding the **Boolean-function ($x^2 = x$) vs. algebraic** distinction invites confusion with classical algebraic bounds (Bläser 1999/2003), and that comparing rectangular $np + 3m - 3$ against square-style $(2n-1)m + n - 1$ overstates the rectangular margin when $m \ll n$ (where $np$ is already the output-dimension bound). Both were corrected in the repository documentation and executive summary.

---

## 4. Packaging & Verification Scope

This public repository is a squashed snapshot of an iterative multi-session research checkout (640 files, ~155k lines of Lean across 126 modules, including auto-generated finite proof tables such as `ThreeByThreeUnconditional18Cert.lean` and `O05ColCert.lean`). Everything needed to verify every theorem from source is bundled and pinned to Lean `4.36.0` with no external Lean or Python dependencies:

- **What Lean checks:** The definitions in `Restriction.lean` and `GeneralNMatrixLower.lean`, all 126 proof modules, zero forbidden constructs (`sorry`, `admit`, `native_decide`, `ofReduceBool`, custom `axiom`, `unsafe`, `extern`, `implemented_by`), all 569 `#print axioms` reports, and `leanchecker -v` kernel replay.
- **What `verify_artifact.py` checks additionally:** File byte integrity (`SHA256SUMS`), all 83 Python unit tests, deterministic regeneration of the $3 \times 3$ Lean certificate tables from Python, and independent C++/SAT reproduction of the $2 \times 2$ affine-hyperplane censuses (510 upper witnesses, 255 lower exclusions).
