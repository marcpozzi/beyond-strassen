# Beyond Strassen: AND-Gate Lower Bounds for Binary Matrix Multiplication

**Machine-checked multiplicative complexity lower bounds for binary matrix multiplication in the unrestricted Boolean XOR–AND circuit model—verified from scratch in pure-kernel Lean 4.36.0 (`leanchecker`, zero Mathlib, zero `sorry`).**

> **[2-Page Executive Summary (PDF)](paper/executive-summary.pdf)** · **[Full 12-Page Paper (PDF)](paper/boolean-matrix-multiplication.pdf)** · **[Theorem-to-Lean Map](THEOREMS.md)** · **[Full Verification Receipt](REPLAY.txt)**

---

## Why This Matters

We study straight-line Boolean circuits over $\mathbb{F}_2$ (`Restriction.Program` in [`lean/Restriction.lean`](lean/Restriction.lean)) where **each 2-input AND gate costs 1**, while **XOR, NOT, constants, unbounded fan-out, and arbitrary nonlinear feedback (depth $\ge 2$) are free**.

- **Practical cost model:** In half-gates garbled circuits (MPC), each AND gate adds two ciphertexts while XOR is free; the same multiplicative-complexity metric governs FHE multiplicative depth/noise and binary hardware circuit synthesis.
- **Unrestricted lower bounds:** Unlike bilinear arithmetic rank, a Boolean lower bound must rule out every possible non-bilinear $x^2 = x$ identity and nonlinear gate cancellation across arbitrary depth.
- **Zero-trust AI-assisted formal research:** Developed using an AI-assisted discovery loop (Python/SAT conjecture testing → adversarial certificate auditing → standalone Lean 4 formalization) where **every claim is machine-checked by Lean's independent kernel checker (`leanchecker -v`)**.

---

## Headline Verified Results

| Problem | Proved Bound | Scope & Significance | Lean Module |
| :--- | :--- | :--- | :--- |
| **$2 \times 2$ Exact & Direct Sum** | $\mathrm{MC}_\wedge(\mathrm{M}_2) = 7$, $\mathrm{MC}_\wedge(\mathrm{M}_2^{\oplus s}) = 7s$ | Strassen's 7 gates are strictly optimal in arbitrary depth; batching $s$ independent products saves zero gates. | [`MatrixExact.lean`](lean/MatrixExact.lean), [`DirectSum.lean`](lean/DirectSum.lean) |
| **Partial Input Sharing ($2 \times 2$)** | Exact $67/67$ classification | Complete classification of all shared-input patterns for pairs of $2 \times 2$ products and all-$s$ batches. | [`Complete67Classification.lean`](lean/Complete67Classification.lean), [`AllSBatchClassification.lean`](lean/AllSBatchClassification.lean) |
| **$3 \times 3$ Matrix Multiplication** | $18 \le \mathrm{MC}_\wedge(\mathrm{M}_3) \le 21$ | **Unconditionally breaks Alder–Strassen ($17$)** in arbitrary depth via a 177-node Grassmannian rigidity certificate + rank-9 quadratic-pair bound. | [`ThreeByThreeUnconditional18.lean`](lean/ThreeByThreeUnconditional18.lean) |
| **Rectangular $\langle n, m, p \rangle$** ($np \ge 3, m \ge 1$) | $\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge np + 3m - 3$ | **Breaks Alder–Strassen by $\Omega(n^2)$** on $\langle n, m, n \rangle$ whenever $n \ge 2m$ (e.g., $\langle 4,2,4 \rangle \ge 19 > 17$, $\langle 5,2,5 \rangle \ge 28 > 22$, $\langle 6,3,6 \rangle \ge 42 > 38$). | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |
| **Singular Hyperplanes** ($\forall n \ge 3$) | $\mathrm{MC}_\wedge(C^\perp) \ge 2n^2 - 1$ | **Strictly beats Alder–Strassen ($2n^2 - 2$)** for every nonzero singular mask $C$ in arbitrary depth ($4\times 4: 31 > 30$; $5\times 5: 49 > 48$). | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |
| **Square Equality Dichotomy** ($\forall n \ge 3$) | $\mathrm{MC}_\wedge(\mathrm{M}_n) \ge 2n^2$ or division algebra $V_n$ | Every arbitrary-depth circuit for $\mathrm{M}_n$ either breaks $2n^2 - 1$, or peels $n$ gates to an $n$-dim all-invertible division algebra $V_n$ whose rank-1-free complement $V_n^\perp$ is computed in $2n^2 - n - 1$ gates. | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |
| **Unconditional $2n^2$ Breaking** ($\forall n \ge 3$) | $\mathrm{MC}_\wedge(\mathrm{M}_n) \ge 2n^2$ | Holds unconditionally for: (i) any arbitrary-depth circuit with a singular last-gate mask, (ii) any parallel sink layer with $> n$ independent masks, and (iii) **every non-bilinear depth-1 quadratic Boolean circuit**. | [`BeyondAlderStrassen.lean`](lean/BeyondAlderStrassen.lean) |

See [`THEOREMS.md`](THEOREMS.md) for the complete mapping from every theorem in the paper to its exact Lean declaration and certificate.

---

## Independent Verification (One Command)

**Requirements:**
- Official Lean `4.36.0` toolchain (`elan toolchain install leanprover/lean4:v4.36.0`) with `lean` and `leanchecker`. **No Mathlib or external Lean packages required.**
- Python 3.10+ (stdlib only — no pip packages required).
- For the optional full computational suite (`verify_artifact.py` without `--proofs-only`): a C++17 compiler (`c++` / `g++`) and [CaDiCaL](https://github.com/arminbiere/cadical) (`cadical`).

### Option 1 — Fast Core Audit (~3 min, Lean 4.36.0 only)

Builds from scratch in a temporary directory, audits hygiene & axioms, and runs `leanchecker -v` on the 25-module core (`BeyondAlderStrassen`, `ThreeByThreeUnconditional18`, `GeneralNMatrixLower`):

```bash
bash experiments/beyond_alder_strassen_build.sh
```

### Option 2 — Full Artifact Replay (All 126 Lean Modules + 83 Tests + Certificates)

Verifies [`SHA256SUMS`](SHA256SUMS), compiles all **126 Lean modules** from scratch in topological order, audits all **569 `#print axioms` reports** against `[propext, Classical.choice, Quot.sound]`, replays every module through `leanchecker -v`, runs all **83 repository unit tests**, and regenerates the $3 \times 3$ and $2 \times 2$ finite certificates:

```bash
python3 verify_artifact.py
```

Useful flags:
- `python3 verify_artifact.py --proofs-only` — verify SHA-256 checksums + all 126 Lean modules + `leanchecker -v` without needing CaDiCaL.
- `python3 verify_artifact.py --computations-only` — run the 83 tests and finite SAT/C++ certificate checks only.
- `python3 verify_artifact.py --jobs 2` — limit parallel workers.

The full verified output log from a fresh extraction is recorded in [`REPLAY.txt`](REPLAY.txt).

---

## Verification Guarantees

- **126 pure-kernel Lean 4.36.0 modules** (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `ofReduceBool`, 0 custom `axiom`, 0 `unsafe`/`extern`/`implemented_by`, 0 Mathlib).
- **569 audited axiom reports** — strictly within Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]`.
- **Independent kernel replay** — every compiled `.olean` module is independently re-checked by `leanchecker -v`.
- **83 / 83 Python & SAT/C++ checks passing** — including full regeneration of the $3 \times 3$ certificate tables and exhaustive $2 \times 2$ affine-hyperplane censuses (510 upper witnesses, 255 lower exclusions).

---

## Repository Layout

```text
.
├── paper/
│   ├── executive-summary.pdf            # 2-page research brief & visual architecture overview
│   ├── boolean-matrix-multiplication.pdf # Full 12-page consolidated technical paper
│   ├── boolean-matrix-multiplication.tex # Editable LaTeX source
│   ├── beyond-alder-strassen.md         # Detailed breakdown of BeyondAlderStrassen.lean
│   └── ...                              # Supplementary technical manuscripts (.tex / .md)
├── lean/                                # 126 standalone Lean 4.36.0 modules (zero Mathlib)
│   ├── lean-toolchain                   # Pinned to leanprover/lean4:v4.36.0
│   ├── Restriction.lean                 # Unrestricted XOR-AND circuit model
│   ├── MatrixExact.lean                 # Exact 2x2 = 7 optimum
│   ├── ThreeByThreeUnconditional18.lean # Unconditional 3x3 >= 18
│   ├── GeneralNMatrixLower.lean         # Unrestricted Alder-Strassen for all n
│   └── BeyondAlderStrassen.lean         # Rectangular, singular-hyperplane, dichotomy & 2n^2
├── experiments/                         # Build scripts, certificate generators & SAT/C++ checkers
├── certificates/                        # Machine-checkable JSON/text certificates
├── src/                                 # Supporting Python/C++ libraries
├── tests/                               # 83 independent verification tests
├── verify_artifact.py                   # Full one-command artifact verifier
├── THEOREMS.md                          # Paper-to-Lean theorem map
├── REPLAY.txt                           # Full 126-module verification transcript
└── SHA256SUMS                           # SHA-256 release manifest
```
