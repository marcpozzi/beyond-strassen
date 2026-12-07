# General-n Boolean AND-Gate Lower Bounds Beyond the 2n² − 1 Baseline

## Abstract

In the **algebraic / bilinear** model (formal polynomials over a field), classical lower bounds for matrix multiplication went well beyond Alder–Strassen's $2n^2 - 1$ (1981) decades ago—most notably Bläser (1999, 2003), who proved $\ge 2n^2 + n - 3$ over arbitrary fields, $\ge \frac{5}{2}n^2 - 3n$ for bilinear complexity, and $R_{\mathbb{F}_2}(\langle 3, 3, 3 \rangle) \ge 19$. Those algebraic arguments do **not** automatically carry over to the **unrestricted Boolean-function XOR–AND circuit model** (`Restriction.Program`: arbitrary nonlinear depth/feedback over $\mathbb{F}_2$, where $x^2 = x$ and higher-degree intermediate products may cancel arbitrarily).

`GeneralNMatrixLower.lean` first lifted the Alder–Strassen baseline ($2n^2 - 1$ for square $\langle n, n, n \rangle$ and $(n + p - 1)m + \max(n, p) - 1$ for rectangular $\langle n, m, p \rangle$) to this unrestricted Boolean model. Here we push past that $2n^2 - 1$ Boolean baseline across all $n \ge 3$ and formalize the entire proof suite in pure-kernel Lean 4.36.0 ([BeyondAlderStrassen.lean](../lean/BeyondAlderStrassen.lean), zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only, independently replayed by `leanchecker -v`).

Specifically, in the unrestricted Boolean XOR–AND model over $\mathbb{F}_2$, we prove:

1. **Unconditional Rectangular Bound (all $n, m, p$ with $3 \le np, 1 \le m$):**
   $$\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge np + 3m - 3,$$
   improving the output-dimension bound $np$ by $+3m - 3$ in arbitrary depth and strengthening the $(n + p - 1)m + \max(n, p) - 1$ bound in `GeneralNMatrixLower.lean` whenever $m$ is small relative to $n, p$ (e.g., $\langle 4, 2, 4 \rangle \ge 19$ vs. $17$; $\langle 5, 2, 5 \rangle \ge 28$ vs. $22$; $\langle 6, 3, 6 \rangle \ge 42$ vs. $38$).
2. **Unconditional Singular-Hyperplane Bound (all $n \ge 3$):**
   For **every** $n \ge 3$ and **every** nonzero singular matrix $C \in \mathbb{F}_2^{n \times n}$ ($\operatorname{rank}(C) \le n - 1$), every unrestricted arbitrary-depth Boolean circuit computing the bilinear hyperplane $C^\perp = \{\langle M, A B \rangle : \langle C, M \rangle = 0\}$ requires
   $$\mathrm{MC}_\wedge(C^\perp) \ge 2n^2 - 1,$$
   strictly beating the $2n^2 - 2$ hyperplane baseline (e.g., $31 > 30$ for $4 \times 4$, $49 > 48$ for $5 \times 5$).
3. **Unconditional Division-Algebra Dichotomy (all $n \ge 3$):**
   For **every** $n \ge 3$ and **every** unrestricted arbitrary-depth Boolean circuit of $k$ AND gates computing $\langle n, n, n \rangle$, **either**:
   - $k \ge 2n^2$, **or**
   - $k = 2n^2 - 1$ and peeling the last $n$ gates yields an $n$-dimensional **all-invertible division algebra** (semifield) $V_n \subseteq \mathbb{F}_2^{n \times n}$ whose **rank-1-free** orthogonal complement $V_n^\perp$ is computed by a $(2n^2 - n - 1)$-gate circuit.
4. **Unconditional $2n^2$ Lower Bounds Across All $n \ge 3$:**
   - **Singular Last Gate (`singular_last_gate_lower_2n2`):** Any unrestricted arbitrary-depth circuit for $\langle n, n, n \rangle$ whose last AND gate has a singular output incidence mask ($\operatorname{rank}(D) \le n - 1$, including zero) requires $\ge 2n^2$ AND gates.
   - **Parallel Sink Layers (`sink_layer_breaks_alder_strassen`):** Any unrestricted arbitrary-depth circuit for $\langle n, n, n \rangle$ ending in a parallel sink layer with $> n$ linearly independent output masks requires $\ge 2n^2$ AND gates.
   - **Arbitrary Non-Bilinear Depth-1 Quadratic Circuits (`quadratic_circuit_lower_2n2`):** Every depth-1 quadratic Boolean circuit (allowing arbitrary $A \cdot A$, $B \cdot B$, $A \cdot B$, and constant terms in every AND gate) computing $\langle n, n, n \rangle$ requires $\ge 2n^2$ AND gates for every $n \ge 3$ ($4 \times 4 \ge 32$, $5 \times 5 \ge 50$, $\dots$).
   - **Complete Arbitrary-Depth $3 \times 3$ (`three_by_three_unconditional_2n2`):** Closing the unique $n = 3$ division algebra $\mathbb{F}_8$ via `ThreeByThreeUnconditional18` gives $\mathrm{MC}_\wedge(\langle 3, 3, 3 \rangle) \ge 18 = 2 \cdot 3^2$ for arbitrary-depth Boolean circuits.

---

## 1. Circuit Model and Dual Subspace Framework

An unrestricted Boolean XOR–AND circuit `Program k (rectInputs n m p) T` computes a sequence of $k$ paid 2-input AND gates over $\mathbb{F}_2$, where the two inputs to gate $t$ may be arbitrary affine ($\mathbb{F}_2$-linear + constant) combinations of all $nm + mp$ matrix input bits and all $t - 1$ previously computed AND gates (arbitrary depth, fan-out, and nonlinear feedback). For any mask subspace $W \subseteq \mathbb{F}_2^{n \times p}$, `subspaceFamily W` is the family of bilinear forms
$$q_M(A, B) = \sum_{i=0}^{n-1} \sum_{c=0}^{p-1} M_{i, c} (AB)_{i, c}, \qquad M \in W.$$
We establish four foundational linear-algebraic primitives in Section 1–3 of [BeyondAlderStrassen.lean](../lean/BeyondAlderStrassen.lean):

- **Orthogonal Complement Duality (`perpSubspace`):** $\dim V + \dim V^\perp = np$, $(V^\perp)^\perp = V$, $(A + B)^\perp = A^\perp \cap B^\perp$, and $(A \cap B)^\perp = A^\perp + B^\perp$.
- **$\mathrm{GL}_n(\mathbb{F}_2) \times \mathrm{GL}_p(\mathbb{F}_2)$ Circuit Invariance (`program_leftSubspace`, `program_rightSubspace`):** Invertible row and column basis changes act on `subspaceFamily W` without changing AND-gate count $k$, preserving $\dim$, `lrank`, `rrank`, and matrix rank `matRank`.
- **Exact Dual Peeling (`lastCut_perp`):** Peeling the last gate from a $(k+1)$-gate circuit for $V^\perp$ either drops the gate for free (`Program k` already computes $V^\perp$) or yields a dual matrix $D \notin V$ such that $V' = V + \operatorname{span}(D)$ satisfies $\dim V' = \dim V + 1$ and `Program k` computes $(V')^\perp$.
- **Generalized $(1, 1)$ Mixed $(A, B)$ Border Elimination (`mixed_border_elim`):** If $M_* \in W \subseteq \mathbb{F}_2^{(n'+1) \times (p'+1)}$ has corner entry $(M_*)_{n', p'} = 0$, nonzero last row, and nonzero last column, then simultaneously shifting row $n'$ of $A$ ($m$ private variables) and column $p'$ of $B$ ($m$ private variables) eliminates $2m$ AND gates while preserving `borderZeroSubspace W` $= \{M \in W : \text{row } n' = 0 \text{ and col } p' = 0\}$.

---

## 2. Unconditional Rectangular Breaking (`dim_three_subspace_lower_3m`, `rect_breaks_alder_strassen_np_3m`)

**Theorem 1 (`dim_three_subspace_lower_3m`).** Every $3$-dimensional subspace $W \subseteq \mathbb{F}_2^{n \times p}$ requires $\mathrm{MC}_\wedge(W) \ge 3m$.

*Proof.* By `dim_le_lrank_mul_rrank`, $3 = \dim W \le \operatorname{lrank}(W) \cdot \operatorname{rrank}(W)$. If $\operatorname{lrank}(W) \ge 3$ or $\operatorname{rrank}(W) \ge 3$, `lrank_lower` or `rrank_lower` immediately gives $3m \le k$. Otherwise $\operatorname{lrank}(W) = \operatorname{rrank}(W) = 2$. Changing row basis (`leftSubspace_vanish_rows`) places $\ker_L(W)$ in the bottom $n - 2$ zero rows, restricting via `program_restrict_top2` to a $3$-dimensional subspace $W_2 \subseteq \mathbb{F}_2^{2 \times p}$ with $\operatorname{rrank}(W_2) = 2$. Since $\operatorname{rrank}(W_2) + 1 = 3 = \dim W_2$, `two_by_p_subspace_elim_lower` yields $(2 + 1)m = 3m \le k$. $\square$

**Theorem 2 (`rect_breaks_alder_strassen_np_3m`, `rect_breaks_alder_strassen_strict`).** Applying `lastCut_subspace` $(np - 3)$ times from $\mathbb{F}_2^{n \times p}$ down to dimension $3$ gives
$$\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge np + 3m - 3 \qquad (\forall\, n, m, p \text{ with } 3 \le np,\; 1 \le m).$$
On $\langle n, m, n \rangle$, the margin over Alder–Strassen $(2n - 1)m + n - 1$ is
$$(n^2 + 3m - 3) - ((2n - 1)m + n - 1) = (n - 2m)(n - 1) + 2(m - 1) > 0$$
for every $(m = 1, n \ge 3)$ and every $(m \ge 2, n \ge 2m)$, giving an $\Omega(n^2)$ unconditional separation.

---

## 3. Dual-Rank Collapse and Border-Kernel Rank-1 Collapse

The engine behind our square $n \times n$ theorems is a two-stage structural collapse whenever a dual peeling chain $V_0 \subsetneq V_1 \subsetneq \cdots \subsetneq V_n$ departs from all-invertible division algebras.

### 3.1 Dual-Rank Collapse (`dual_rank_collapse_lower`, all $n \ge 3$, $1 \le t \le n$)

Suppose $V_{t-1} \subsetneq V_t \subseteq \mathbb{F}_2^{n \times n}$ has $\dim V_t = t \le n$, every nonzero matrix in $V_{t-1}$ has rank $\ge n - 1$, and $C \in V_t \setminus V_{t-1}$ has $\operatorname{rank}(C) \le n - 2$.

1. Choose $P \in \mathrm{GL}_n(\mathbb{F}_2)$ so rows $0, 1$ of $C' = PC$ are zero. Then every matrix in `top2Space n` (rows $2 \dots n-1$ zero) is automatically orthogonal to $C'$, so $G = (V_t')^\perp \cap \text{top2Space } n = (V_{t-1}')^\perp \cap \text{top2Space } n$ satisfies $\dim G \ge 2n - (t - 1) = 2n - t + 1$.
2. Let $K = \ker_R(G)$ and $d = \dim K$ ($\operatorname{rrank} G = n - d$). Since $G \subseteq \text{top2Space } n$, $\dim G \le 2 \operatorname{rrank} G = 2(n - d)$, forcing $2d \le t - 1 \le n - 1$.
3. Let $H_K = \{M \in (V_t')^\perp : M k = 0 \;\forall k \in K\} = (V_t')^\perp \cap L_K^\perp$, where $L_K = \{M : \text{all rows in } K\}$.
   - **Universal Full-`lrank` Lemma (`lrank_zeroCols_eq_n`):** Whenever $d + 3 \le n$ (automatic for all $n \ge 4$, and for $n = 3, t \le 2$), we have $\operatorname{lrank}(H_K) = n$. Indeed, if $u \in \ker_L(H_K) \setminus \{0\}$, then the $n$-dimensional rank-1 space $U_u = \{u v^\top : v \in \mathbb{F}_2^n\}$ lies in $H_K^\perp = V_t' + L_K$, so $U_u \cap (V_{t-1}' + L_K)$ has dimension $\ge n - 1$. Any $M = v_0 + l$ in this intersection has $\operatorname{rank}(v_0) \le \operatorname{rank}(M) + \operatorname{rank}(l) \le 1 + d \le n - 2$, forcing $v_0 = 0$ and hence $M \in U_u \cap L_K$ ($\dim \le d$), contradicting $d < n - 1$.
   - **Three-Step Elimination (`three_step_top2_lower`):** `quotient_rrank_elim` ($W' \to H_K$: $+dn$), `quotient_lrank_elim` ($H_K \to G$: $+(n-2)n$), and `two_by_p_subspace_lower` on $G$ ($+(n - d + 1)n + (n - t + d)$) sum to
     $$2n^2 - t + d \ge 2n^2 - t.$$
   - **Residual Case $n = 3, t = 3, d = 1$ (`n3_d1_top2_closure`):** Change columns so $K = \operatorname{span}(e_2)$. Either $\operatorname{lrank}(H_K) = 3$ (giving $3 + 3 + 10 = 16 \ge 15$), or $\operatorname{lrank}(H_K) = 2$ forces $H_K = G = \text{borderZeroSubspace } W''$ ($\dim \le 4$), while $Z = \{M \in W'' : M_{2,2} = 0\}$ has $\dim Z \ge 5 > \dim G$. Any $M_* \in Z \setminus G$ has corner $0$, nonzero row $2$, and nonzero col $2$, so `mixed_border_elim` ($+6$) + `two_by_p_subspace_lower` ($+10$) gives $16 \ge 15$.

### 3.2 Exact Division-Algebra Duality & Border-Kernel Rank-1 Collapse (`division_algebra_duality`, `singular_n_subspace_lower`, all $n \ge 3$)

**Theorem 3 (`division_algebra_duality`).** For any $n$-dimensional subspace $V \subseteq \mathbb{F}_2^{n \times n}$, every nonzero $M \in V$ is invertible ($\operatorname{rank} M = n$) if and only if $V^\perp$ contains no rank-1 matrix $u v^\top$ ($u, v \neq 0$).

**Theorem 4 (`singular_n_subspace_lower`).** If $n \ge 3$, $\dim V = n$, $\min\operatorname{rank}(V \setminus \{0\}) \ge n - 1$, and $V$ contains a nonzero singular matrix, then $\mathrm{MC}_\wedge(V^\perp) \ge 2n^2 - n$.

*Proof.* By Theorem 3, $V^\perp$ contains a rank-1 matrix; moving it to $E_{0, 0}$ puts $E_{0, 0} \in W_1 = V_1^\perp$. The border subspace of matrices supported on $\{(i, 0) : i \ge 1\} \cup \{(0, j) : j \ge 1\}$ has dimension $2n - 2 > n = \dim V_1$ **precisely for $n \ge 3$** (failing at Strassen's $n = 2$), so its intersection with $W_1$ contains a nonzero border matrix $M_b = u_1 e_0^\top + e_0 v_1^\top$. After basis normalization (and transposition when $u_1 = 0$), $G = W_* \cap \text{top2Space } n$ ($\dim G \ge n$, $d = \dim \ker_R G$, $2d \le n$) contains either the full column $\{E_{0,0}, E_{1,0}\}$ or the nilpotent pair $\{E_{0,0}, E_{0,1} + E_{1,0}\}$:

- **$d = 0$:** `quotient_lrank_elim` ($+(n-2)n$) + `quotient_rrank_elim` down to $\{E_{0,0}, E_{1,0}\}$ (`full_col_lower_2m`, $+2n$) or $\{E_{0,0}, E_{0,1} + E_{1,0}\}$ (`nilpotent_pair_lower_3m`, $+3n$) gives $(2n - 1)n = 2n^2 - n$.
- **$1 \le d \le n - 3$** (all $n \ge 5$, and $n = 4, d = 1$): `lrank_zeroCols_eq_n` + `three_step_top2_lower` gives $2n^2 - n + (d - 1) \ge 2n^2 - n$.
- **$n = 3, d = 1$:** Closed identically by `n3_d1_top2_closure` ($\ge 15 = 2 \cdot 3^2 - 3$).
- **$n = 4, d = 2$ (`n4_d2_top2_closure`):** Here $G$ fills the entire $2 \times 2$ top-left block `TL`, forcing every $M \in V'$ to have block form $\begin{pmatrix} 0 & B \\ C & D \end{pmatrix}$ where both $M \mapsto B$ and $M \mapsto C$ are bijections $V' \to \mathbb{F}_2^{2 \times 2}$ (else $\operatorname{rank} M \le 2 < 3$). Thus the off-diagonal slice of $W'$ is parameterized by a bijection $\phi^* : \mathbb{F}_2^{2 \times 2} \to \mathbb{F}_2^{2 \times 2}$.
  1. *Pigeonhole #1 ($9 > 7$):* Among the $9$ rank-1 $2 \times 2$ matrices, $\phi^*$ cannot map all $9$ into the $7$ non-rank-1 matrices (`0` plus the $6$ invertible matrices), so $\exists$ rank-1 $B_2 = u_B v_B^\top$ with rank-1 $\phi^*(B_2) = u_C v_C^\top$. Block-diagonal involutions $\operatorname{diag}(I_2, P_2)$ and $\operatorname{diag}(I_2, Q_2^\top)$ normalize $M_2'$ to have row $3 = 0$, col $3 = 0$, $(M_2')_{2,2} = 0$, nonzero row $2$, and nonzero col $2$.
  2. *Pigeonhole #2 ($12 > 4$):* Among the $12$ matrices $X_3 \in \mathbb{F}_2^{2 \times 2}$ with nonzero col $1$, at most $4$ map under $\psi$ into the $4$ matrices with zero row $1$, yielding $M_3 \in W''$ with $(M_3)_{3,3} = 0$, nonzero row $3$, and nonzero col $3$.
  3. Two successive calls to `mixed_border_elim` ($+8$ via $M_3$, then $+8$ via $M_2'$) reduce $W''$ to the full $2 \times 2$ top-left corner (`two_by_p_subspace_lower`, $+13$), giving $8 + 8 + 13 = 29 > 28 = 2 \cdot 4^2 - 4$. $\square$

---

## 4. Singular Hyperplanes, Division-Algebra Dichotomy, and Unconditional $2n^2$ Bounds

Combining `lastCut_perp`, `dual_rank_collapse_lower`, and `singular_n_subspace_lower` via a single induction `peel_to_division_algebra` immediately yields:

- **Singular-Hyperplane Breaking (`singular_hyperplane_breaks_alder_strassen`):** Starting from $V_1 = \operatorname{span}(C)$ with $C \neq 0$ singular, the division-algebra branch $V_n \supseteq V_1$ is impossible because $C \in V_n$ is singular. Hence $\mathrm{MC}_\wedge(C^\perp) \ge 2n^2 - 1$ for all $n \ge 3$.
- **Division-Algebra Dichotomy (`beyond_alder_strassen_division_dichotomy`):** Starting from $V_0 = \{0\}$ (and noting $k \ge 2n^2 - 1$ from `general_n_matrix_lower`), either $k \ge 2n^2$, or $k = 2n^2 - 1$ and peeling $n$ gates reaches an $n$-dimensional all-invertible division algebra $V_n$ with a $(2n^2 - n - 1)$-gate circuit for rank-1-free $V_n^\perp$.
- **Five-Line Division-Algebra Pigeonhole (`exists_singular_n_subset`):** Any $n + 1$ linearly independent matrices $M_0, \dots, M_n \in \mathbb{F}_2^{n \times n}$ admit an $n$-element subset spanning a singular matrix. *Proof:* If $V_{\text{last}} = \operatorname{span}(M_0, \dots, M_{n-1})$ is all-invertible, let $S = \bigoplus_{t=0}^n M_t \neq 0$ and pick a nonzero row $i_0$ of $S$. Since $X \mapsto \text{row}_{i_0}(X)$ is bijective on $V_{\text{last}}$, some $X = \bigoplus_{i=0}^{n-1} c_i M_i \in V_{\text{last}}$ matches row $i_0$ of $M_n$. Not all $c_i$ can be $1$ (else $S = X \oplus M_n$ would have zero row $i_0$), so dropping an index $j$ with $c_j = 0$ leaves the singular nonzero matrix $X \oplus M_n$ inside the $n$-subset $\{M_i : i \neq j\}$. $\square$
- **Unconditional $2n^2$ Lower Bounds (`singular_last_gate_lower_2n2`, `sink_layer_breaks_alder_strassen`, `quadratic_circuit_lower_2n2`):** In any circuit with a parallel sink layer of $> n$ linearly independent masks — and in particular in **every** arbitrary non-bilinear depth-1 quadratic Boolean circuit (where `dim (span mask) = n^2 >= n + 1` for all $n \ge 3$) — `exists_singular_n_subset` selects $n$ sink gates whose span $V_n$ contains a singular matrix; compiling the remaining $r + s - n$ gates and walking $V_0 \subset \cdots \subset V_n$ triggers either `dual_rank_collapse_lower` or `singular_n_subspace_lower`, forcing $r + s \ge 2n^2$.

---

## 5. Why Arbitrary-Depth Square $\langle n, n, n \rangle \ge 2n^2$ for $n \ge 4$ Reduces Exactly to Division Algebras

Our dichotomy isolates the **exact** remaining obstruction to proving $\mathrm{MC}_\wedge(\langle n, n, n \rangle) \ge 2n^2$ in arbitrary depth for $n \ge 4$: showing that for every $n$-dimensional semifield/division algebra $V_n \subseteq \mathbb{F}_2^{n \times n}$ (e.g., $\mathbb{F}_{2^n}$), the rank-1-free $(n^2 - n)$-dimensional subspace $V_n^\perp$ requires $\ge 2n^2 - n$ AND gates rather than $2n^2 - n - 1$.

Two quantitative barriers explain why neither pure variable elimination nor naive last-gate cutting closes $V_n^\perp$ for $n \ge 4$:

1. **Pure-Elimination Ceiling:** Because $\min\operatorname{rank}(V_n^\perp \setminus \{0\}) = 2$, any chain of `PrivateVariables.eliminate_section` reductions preserves at least $2$ un-eliminated rows/columns and caps at $(2n - 2)n = 2n^2 - 2n$ ($n$ gates short of $2n^2 - n$).
2. **Last-Gate Cut Saturation:** For $n = 3$, `ThreeByThreeUnconditional18` bridges the final gate on $(\mathbb{F}_8)^\perp$ via a finite $177$-node Grassmannian rigidity certificate reducing to a nonsingular quadratic pair of rank $r = 9$ (`OptimalQuadraticPairLower.nonsingular_pair_lower_r_plus_2`: $r + 2 = 11$, giving $7 + 11 = 18$). For $n = 4$, exhaustive verification shows every hyperplane of $(\mathbb{F}_{16})^\perp$ reduces via a $(2, 2)$ block shift ($+16$) to $\mathbb{F}_4^{\oplus 4}$ of rank $r = 8$, where $r + 2 = 10$ yields $5 + 16 + 10 = 31$ (one gate short of $32$). Closing general $n \ge 4$ in arbitrary depth therefore requires a genuinely nonlinear lower-bound principle beyond rank-$2$ quadratic-pair counting — specifically, ruling out $(2n^2 - n - 1)$-gate circuits on rank-1-free subspaces $V_n^\perp$.

---

## 6. Verification and Reproducibility

| Check | Command | Result |
| :--- | :--- | :--- |
| Full pure-kernel build + hygiene + axiom audit + `leanchecker -v` | `bash experiments/beyond_alder_strassen_build.sh` | 25 modules, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 warnings on `BeyondAlderStrassen.lean`, `[propext, Classical.choice, Quot.sound]` only, `leanchecker -v` PASS |
| Independent Python mathematical & hygiene tests | `python3 -m unittest tests.test_beyond_alder_strassen -v` | 7/7 tests PASS |
| Full repository test suite | `python3 -m unittest discover -s tests -p 'test_*.py' -v` | All tests PASS |
