# AND-Gate Lower Bounds for Binary Matrix Multiplication (Lean 4)

**Formally verified multiplicative-complexity lower bounds for binary matrix multiplication in the unrestricted Boolean XOR–AND circuit model—developed via a human-directed AI conjecture → SAT/Python falsification → pure-kernel Lean 4 pipeline.**

> **[2-Page Executive Summary (PDF)](paper/executive-summary.pdf)** · **[Full 12-Page Paper (PDF)](paper/boolean-matrix-multiplication.pdf)** · **[AI Research Pipeline & Audit Notes](METHODS.md)** · **[Theorem-to-Lean Map](THEOREMS.md)** · **[Replay Transcript](REPLAY.txt)**

---

## Model & Precise Contribution

We study the multiplicative complexity $\mathrm{MC}_\wedge(F)$ of multiplying binary matrices $A \in \mathbb{F}_2^{n \times m}$ and $B \in \mathbb{F}_2^{m \times p}$ in the **unrestricted Boolean-function XOR–AND model** (`Restriction.Program` in [`lean/Restriction.lean`](lean/Restriction.lean)):

- Each paid gate computes the `AND` of two arbitrary affine ($\mathbb{F}_2$-linear + constant) combinations of all input bits and **all earlier gate outputs**.
- `XOR`, `NOT`, constants, unbounded fan-out, and **arbitrary nonlinear depth/feedback** are free.
- Signals are evaluated as **Boolean functions** over $\mathbb{F}_2$ (where $x^2 = x$ and higher-degree intermediate products can cancel arbitrarily), not formal polynomials.

### Relation to Prior Work (Algebraic vs. Boolean Models)

In the **algebraic / bilinear** model (formal polynomials over a field, without $x^2 = x$), classical lower bounds already go well past Alder–Strassen's $2n^2 - 1$ (1981):
- **Bläser (1999, 2003)** proved multiplicative complexity $\ge 2n^2 + n - 3$ over arbitrary fields (already $18$ for $3 \times 3$), bilinear complexity $\ge \frac{5}{2}n^2 - 3n$, and $R_{\mathbb{F}_2}(\langle 3, 3, 3 \rangle) \ge 19$; **Bshouty (1989)** and **Brockett–Dobkin (1978)** established strong algebraic bounds for square and rectangular products.

**None of the bounds here beat Bläser in the algebraic model.** The contribution of this repository is proving and machine-checking lower bounds in the **unrestricted Boolean-function XOR–AND model over $\mathbb{F}_2$** (the cryptographic/hardware multiplicative-complexity setting of **Mirwald–Schnorr (1992)** and **Boyar–Peralta**), where $x^2 = x$ and arbitrary-depth nonlinear feedback invalidate classical algebraic-rank and substitution arguments:
- Mirwald & Schnorr (1992) characterized the multiplicative complexity of a *single* quadratic Boolean form, not systems of bilinear forms.
- For binary matrix multiplication in this Boolean model, **Tulsyan** and **Obuchi** established the $2 \times 2$ exact optimum $\mathrm{MC}_\wedge(\mathrm{M}_2) = 7$, and **Rosowski** gave a 21-multiplication construction for $3 \times 3$.
- Here we formalize $2 \times 2$ (exact, direct sums, and all 67 partial-sharing patterns), lift the $2n^2 - 1$ baseline to unrestricted Boolean circuits for all $n$, prove the first unconditional arbitrary-depth Boolean lower bound $\mathrm{MC}_\wedge(\mathrm{M}_3) \ge 18$, establish rectangular lower bounds $np + 3m - 3$, and prove a structural division-algebra dichotomy for the $2n^2 - 1$ equality boundary (yielding $\ge 2n^2$ for all $n \ge 3$ at AND-depth 1 even with arbitrary non-bilinear $A \cdot A$ and $B \cdot B$ products).

---

## Headline Verified Results (Unrestricted Boolean Model)

| Problem | Proved Boolean Bound | Scope & Notes | Lean Module |
| :--- | :--- | :--- | :--- |
| **$2 \times 2$ Exact & Direct Sum** | $\mathrm{MC}_\wedge(\mathrm{M}_2) = 7$, $\mathrm{MC}_\wedge(\mathrm{M}_2^{\oplus s}) = 7s$ | Strassen's 7 ANDs are optimal across arbitrary nonlinear depth; batching $s$ independent copies saves zero gates. | [`MatrixExact.lean`](lean/MatrixExact.lean), [`DirectSum.lean`](lean/DirectSum.lean) |
| **Partial Input Sharing ($2 \times 2$)** | Exact $67 / 67$ classification | Complete exact characterization of all shared-input patterns for pairs and $s$-copy batches. | [`Complete67Classification.lean`](lean/Complete67Classification.lean), [`AllSBatchClassification.lean`](lean/AllSBatchClassification.lean) |
| **$3 \times 3$ Matrix Multiplication** | $18 \le \mathrm{MC}_\wedge(\mathrm{M}_3) \le 21$ | Unconditional arbitrary-depth Boolean lower bound via a 177-node Grassmannian cut certificate + rank-9 quadratic-pair bound (upper bound: Rosowski). | [`ThreeByThreeUnconditional18.lean`](lean/ThreeByThreeUnconditional18.lean) |
| **General Square Baseline ($\forall n$)** | $\mathrm{MC}_\wedge(\mathrm{M}_n) \ge 2n^2 - 1$ | Lifts the Alder–Strassen bound to arbitrary-depth Boolean XOR–AND circuits. | [`GeneralNMatrixLower.lean`](lean/GeneralNMatrixLower.lean) |
| **Rectangular $\langle n, m, p \rangle$** ($np \ge 3, m \ge 1$) | $\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge np + 3m - 3$ | Improves the output-dimension bound $np$ by $+3m - 3$ in arbitrary depth, complementing the $(n+p-1)m + \max(n, p) - 1$ bound in `GeneralNMatrixLower` when $m$ is small relative to $n, p$. | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |
| **Singular Hyperplanes ($\forall n \ge 3$)** | $\mathrm{MC}_\wedge(C^\perp) \ge 2n^2 - 1$ | For every nonzero singular mask $C$ ($\operatorname{rank} C < n$), beats the baseline hyperplane bound $2n^2 - 2$ in arbitrary depth. | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |
| **Square Equality Dichotomy ($\forall n \ge 3$)** | $\mathrm{MC}_\wedge(\mathrm{M}_n) \ge 2n^2$ or division algebra $V_n$ | Any arbitrary-depth circuit achieving $2n^2 - 1$ must peel $n$ gates to an $n$-dim all-invertible division algebra $V_n$ whose rank-1-free complement $V_n^\perp$ costs $2n^2 - n - 1$. | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |
| **Unconditional $2n^2$ Subclasses ($\forall n \ge 3$)** | $\mathrm{MC}_\wedge(\mathrm{M}_n) \ge 2n^2$ | Holds for: (i) any arbitrary-depth circuit with a singular last-gate mask, (ii) any parallel sink layer with $> n$ independent masks, and (iii) **every non-bilinear depth-1 quadratic Boolean circuit**. | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |

See [`THEOREMS.md`](THEOREMS.md) for the exact theorem-to-declaration map.

---

## AI-Assisted Research Pipeline & Authorship Transparency

This repository is an experiment in **human-directed, AI-assisted formal mathematical research**. The Lean modules, Python/SAT search scripts, and finite certificates were developed iteratively with AI coding/reasoning agents under human research direction, and packaged here into a single clean release commit with reproducible verification scripts and a SHA-256 manifest.

Because LLM-generated proofs cannot be trusted on faith, the workflow enforces an asymmetric acceptance gate:
1. **Conjecture & Falsification:** Python and SAT (CaDiCaL) scripts test candidate invariants on small subspaces before attempting proofs—catching dead ends early (e.g., showing an 11-gate quadratic-pair bound sufficed for $3 \times 3 \ge 18$ where an attempted 14-gate target failed, and exposing a rank-2 saturation ceiling at 31 on $(\mathbb{F}_{16})^\perp$ for $4 \times 4$).
2. **Adversarial Auditing:** Separate review passes stress-tested certificate verifiers before Lean encoding (catching bugs such as an early Python checker accepting an out-of-range symmetry label `-5`).
3. **Pure-Kernel Verification:** Every claimed theorem is checked from scratch in standalone Lean 4.36.0 (no Mathlib, no `sorry`, no `native_decide`, standard axioms only) and replayed by Lean's independent kernel checker `leanchecker -v`.

See [`METHODS.md`](METHODS.md) for a detailed write-up of the workflow, failure modes, and what the audit caught.

---

## Independent Verification

Don't trust [`REPLAY.txt`](REPLAY.txt) — re-run the checks locally from source.

**Requirements:**
- Official Lean `4.36.0` toolchain (`elan toolchain install leanprover/lean4:v4.36.0`) with `lean` and `leanchecker`. **No Mathlib or external Lean packages required.**
- Python 3.10+ (standard library only).
- Optional (for the full computational suite in `verify_artifact.py` without `--proofs-only`): a C++17 compiler (`c++` / `g++`) and [CaDiCaL](https://github.com/arminbiere/cadical) (`cadical`).

### Option 1 — Fast Core Build (~3 min, Lean 4.36.0 only)

Compiles the 25-module core (`BeyondAlderStrassen`, `ThreeByThreeUnconditional18`, `GeneralNMatrixLower`) from scratch in a temporary directory, audits hygiene & `#print axioms`, and runs `leanchecker -v`:

```bash
bash experiments/beyond_alder_strassen_build.sh
```

### Option 2 — Full Artifact Replay (All 126 Lean Modules + 83 Tests + Certificates)

Verifies [`SHA256SUMS`](SHA256SUMS), compiles all **126 Lean modules** in topological order, audits all **569 `#print axioms` reports** against `[propext, Classical.choice, Quot.sound]`, runs `leanchecker -v` on every module, runs all **83 unit tests**, and regenerates the $3 \times 3$ and $2 \times 2$ finite certificates:

```bash
python3 verify_artifact.py
```

Useful flags:
- `python3 verify_artifact.py --proofs-only` — SHA-256 + all 126 Lean modules + `leanchecker -v` (no CaDiCaL needed).
- `python3 verify_artifact.py --computations-only` — 83 unit tests + finite SAT/C++ checks only.
- `python3 verify_artifact.py --jobs 2` — limit parallel workers.

---

## Repository Layout

```text
.
├── paper/
│   ├── executive-summary.pdf             # 2-page overview & literature positioning
│   ├── boolean-matrix-multiplication.pdf # Full 12-page consolidated technical paper
│   ├── boolean-matrix-multiplication.tex # Editable LaTeX source
│   └── beyond-alder-strassen.md          # Detailed proof notes for BeyondAlderStrassen.lean
├── lean/                                 # 126 standalone Lean 4.36.0 modules (no Mathlib)
│   ├── lean-toolchain                    # Pinned to leanprover/lean4:v4.36.0
│   ├── Restriction.lean                  # Unrestricted Boolean XOR-AND circuit model
│   ├── MatrixExact.lean                  # Exact 2x2 = 7 optimum
│   ├── ThreeByThreeUnconditional18.lean  # Unconditional 3x3 >= 18
│   ├── GeneralNMatrixLower.lean          # General-n Boolean 2n^2 - 1 baseline
│   └── BeyondAlderStrassen.lean          # Rectangular, singular-hyperplane, dichotomy & depth-1 2n^2
├── experiments/                          # Build scripts, certificate generators & SAT/C++ checkers
├── certificates/                         # Machine-checkable JSON/text certificates
├── src/                                  # Supporting Python/C++ libraries
├── tests/                                # 83 independent verification tests
├── METHODS.md                            # AI-assisted research loop, dead ends & audit findings
├── THEOREMS.md                           # Paper-to-Lean theorem map
├── REPLAY.txt                            # Recorded output from a fresh local replay
├── verify_artifact.py                    # Full one-command verifier
└── SHA256SUMS                            # SHA-256 release manifest
```
