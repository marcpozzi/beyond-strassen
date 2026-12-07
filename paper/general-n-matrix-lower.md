# An Unrestricted Boolean Alder–Strassen Lower Bound for General $n \times n$ and Rectangular Matrix Multiplication over $\mathbb{F}_2$

## Abstract

We prove unconditionally in the **unrestricted Boolean XOR–AND circuit model** over $\mathbb{F}_2$ (arbitrary depth, arbitrary fan-out, arbitrary nonlinear feedback, and arbitrary reuse of intermediate high-degree wires) that multiplying an $n \times m$ binary matrix by an $m \times p$ binary matrix requires at least

$$
\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge (n + p - 1)m + \max(n, p) - 1 \qquad (n \ge 2,\; m \ge 1,\; p \ge 2),
$$

with degenerate cases $\mathrm{MC}_\wedge(\langle 1, m, p \rangle) \ge mp$ and $\mathrm{MC}_\wedge(\langle n, m, 1 \rangle) \ge nm$. Specializing to square binary matrix multiplication yields an **unrestricted Boolean Alder–Strassen theorem** valid for **every $n \ge 1$**:

$$
2n^2 - 1 \le \mathrm{MC}_\wedge(\langle n, n, n \rangle) \le \frac{n(n-1)}{2} + \frac{n^2(n+1)}{2}.
$$

In particular, we establish $31 \le \mathrm{MC}_\wedge(\langle 4, 4, 4 \rangle) \le 46$ and $49 \le \mathrm{MC}_\wedge(\langle 5, 5, 5 \rangle) \le 85$ unconditionally. Furthermore, pairing our rectangular lower bound with the symmetric-pair precomputation upper bound (`GeneralSharingUpper.general_rect_upper`) pins down the **exact unrestricted multiplicative complexity** of an entire infinite rectangular family to the single AND gate:

$$
\mathrm{MC}_\wedge(\langle 2, 2, c \rangle) = 3c + 1 \qquad (\text{for every } c \ge 1).
$$

Unlike classical algebraic proofs of the Alder–Strassen bound ($2n^2 - 1$) over formal polynomial rings, our proof works over the Boolean ring $\mathbb{F}_2[x]/(x^2 - x)$, where nonlinear feedback, $A \wedge A$ / $B \wedge B$ self-products, and higher-degree intermediate wires defeat standard quadraticization and substitution arguments. The entire proof is purely algebraic — requiring **zero brute-force orbit search** — and is formalized from first principles in **pure Lean 4.36.0 kernel logic** (`lean/GeneralNMatrixLower.lean`, zero `sorry`, zero `native_decide`, zero Mathlib, zero external axioms beyond `[propext, Classical.choice, Quot.sound]`), independently replayed by `leanchecker -v` across all 12 modules in its dependency DAG.

---

## 1. Model and Main Theorems

### 1.1 Unrestricted Boolean XOR–AND Circuit Model

Following `lean/Restriction.lean` and `lean/GeneralSharingUpper.lean`, a $k$-AND circuit `Program k B T` over a finite domain $X$ starts from an initial wire family $B$ of Boolean signals $X \to \mathbb{F}_2$, introduces $k$ multiplicative gates $g_i = L_i \wedge R_i$ ($1 \le i \le k$) whose inputs $L_i, R_i$ lie in the $\mathbb{F}_2$-affine span `Aff` of $\{1\} \cup B \cup \{g_1, \dots, g_{i-1}\}$, and finishes when every target signal in $T$ lies in `Aff (B ∪ {g_1, …, g_k})`.

For rectangular binary matrix multiplication $\langle n, m, p \rangle$, the domain is `RectDom n m p := Mat n m × Mat m p`, the input family `rectInputs n m p` supplies all $nm + mp$ individual entry wires $A_{ij}$ and $B_{jk}$, and the output family `rectOutputs n m p` asks for all $np$ product bits
$$
(AB)_{ik} = \bigoplus_{j=0}^{m-1} (A_{ij} \wedge B_{jk}) \qquad (0 \le i < n,\; 0 \le k < p).
$$
In `GeneralSharingUpper`, the canonical interface for $\langle n, n, c \rangle$ uses `rectInputsN n c` and `rectOutputsN n c`; `rectOutputsN_eq_rectOutputs` proves `rectOutputsN n c = rectOutputs n n c` definitionally/extensionally so that lower and upper bounds share the exact same target predicate.

### 1.2 Summary of Formalized Theorems (`BeyondStrassen.GeneralNMatrixLower`)

All 17 exported theorems in `lean/GeneralNMatrixLower.lean` depend only on `[propext, Classical.choice, Quot.sound]`:

| Lean Theorem | Statement |
|---|---|
| `quotient_rrank_elim` | $G \subseteq W \subseteq \mathbb{F}_2^{n \times p}$, `Program k (rectInputs n m p) (subspaceFamily W)` $\implies \exists r,\; k = m(\operatorname{rrank} W - \operatorname{rrank} G) + r \land \text{Program } r \text{ for } G$ |
| `rrank_lower` | `Program k (rectInputs n m p) (subspaceFamily W)` $\implies m \cdot \operatorname{rrank}(W) \le k$ |
| `nilpotent_pair_lower_3m` | $v, w \in \mathbb{F}_2^p$ linearly independent $\implies 3m \le \mathrm{MC}_\wedge(\operatorname{span}(\begin{smallmatrix} v \\ 0 \end{smallmatrix}, \begin{smallmatrix} w \\ v \end{smallmatrix}))$ |
| `two_by_p_subspace_elim_lower` | $W \subseteq \mathbb{F}_2^{2 \times p}$ with $\operatorname{rrank}(W) + 1 \le \dim(W)$ $\implies (\operatorname{rrank}(W) + 1)m \le k$ |
| `two_by_p_subspace_lower` | $m \ge 1$, $W \subseteq \mathbb{F}_2^{2 \times p}$, $\operatorname{rrank}(W) + 1 \le \dim(W)$ $\implies (\operatorname{rrank}(W) + 1)m + (\dim(W) - \operatorname{rrank}(W) - 1) \le k$ |
| `two_by_p_matrix_lower` | $m \ge 1,\; p \ge 1$ $\implies (p + 1)m + (p - 1) \le \mathrm{MC}_\wedge(\langle 2, m, p \rangle)$ |
| `rect_one_row_lower` | $mp \le \mathrm{MC}_\wedge(\langle 1, m, p \rangle)$ |
| `rect_one_col_lower` | $nm \le \mathrm{MC}_\wedge(\langle n, m, 1 \rangle)$ |
| `general_rect_matrix_lower` | $n \ge 2,\; m \ge 1,\; p \ge 2$ $\implies (n + p - 1)m + \max(n, p) - 1 \le \mathrm{MC}_\wedge(\langle n, m, p \rangle)$ |
| `general_rect_n_c_lower` | $n \ge 2,\; c \ge 1$ $\implies (n + c - 1)n + (c - 1) \le \mathrm{MC}_\wedge(\langle n, n, c \rangle)$ (canonical `rectInputsN` / `rectOutputsN`) |
| `general_rect_n_c_lower_max` | $n \ge 2,\; c \ge 2$ $\implies (n + c - 1)n + \max(n, c) - 1 \le \mathrm{MC}_\wedge(\langle n, n, c \rangle)$ |
| `general_n_matrix_lower` | $\forall n \ge 1,\; 2n^2 - 1 \le \mathrm{MC}_\wedge(\langle n, n, n \rangle)$ |
| `general_n_matrix_bounds` | $\forall n \ge 1,\; 2n^2 - 1 \le \mathrm{MC}_\wedge(\langle n, n, n \rangle) \le n(n-1)/2 + n \cdot n(n+1)/2$ |
| `two_by_two_by_c_exact` | $\forall c \ge 1,\; \mathrm{MC}_\wedge(\langle 2, 2, c \rangle) = 3c + 1$ (matching upper + lower) |
| `four_by_four_lower_31` | $31 \le \mathrm{MC}_\wedge(\langle 4, 4, 4 \rangle)$ |
| `four_by_four_bounds` | $31 \le \mathrm{MC}_\wedge(\langle 4, 4, 4 \rangle) \le 46$ |
| `five_by_five_lower_49` | $49 \le \mathrm{MC}_\wedge(\langle 5, 5, 5 \rangle)$ |

---

## 2. Proof Architecture

Rather than working directly with individual output entries $(AB)_{ik}$, we work on **output subspaces** $W \subseteq \mathbb{F}_2^{n \times p}$, where each matrix $M \in W$ represents the bilinear form
$$
q_M(A, B) = \sum_{i=0}^{n-1} \sum_{k=0}^{p-1} M_{ik} (AB)_{ik} = \operatorname{tr}(M^\top A B)
$$
over $\mathbb{F}_2$, and `subspaceFamily W` asks the circuit to compute $\{q_M : M \in W\}$. Since `rectOutputs n m p` spans all of $\mathbb{F}_2^{n \times p}$, computing `rectOutputs n m p` is equivalent (with zero extra AND gates, via `decode`) to computing `subspaceFamily (fullSpace (n * p))`.

The right kernel and right rank of a subspace $W \subseteq \mathbb{F}_2^{n \times p}$ are
$$
\ker_R(W) = \{v \in \mathbb{F}_2^p : M v = 0 \text{ for all } M \in W\}, \qquad \operatorname{rrank}(W) = p - \dim(\ker_R(W)).
$$
Note that $\operatorname{rrank}(W)$ equals the dimension of the combined row span of all matrices in $W$ (`dim_rowSpan2_eq_rrank` verifies this explicitly for $n = 2$).

### Step 1: Master Quotient-Rank Elimination (`quotient_rrank_elim`)

**Lemma 1 (One-Step Elimination, `step_rrank_elim`).** *Let $H \subsetneq W \subseteq \mathbb{F}_2^{n \times p}$ be a hyperplane ($W = H \oplus \langle M^* \rangle$), and set $t = \operatorname{rrank}(W) - \operatorname{rrank}(H) = \dim(\ker_R H) - \dim(\ker_R W)$. Then any $k$-AND circuit for $W$ reduces to an $r$-AND circuit for $H$ with $k = mt + r$.*

*Proof.* Choose vectors $V_0, \dots, V_{t-1} \in \ker_R(H)$ linearly independent modulo $\ker_R(W)$. Then the $t$ column vectors $M^* V_0, \dots, M^* V_{t-1} \in \mathbb{F}_2^n$ are linearly independent (if $\sum c_s M^* V_s = 0$, then $\sum c_s V_s \in \ker_R(W)$ because every $M \in H$ already annihilates every $V_s$). Define the affine column shift on $B$ parameterized by $u \in \mathbb{F}_2^{tm}$ (`unidx u s j`):
$$
\mathrm{sh}((A, B), u) = \Big(A,\; (j, k) \mapsto B_{jk} \oplus \bigoplus_{s=0}^{t-1} u_{s,j} (V_s)_k\Big).
$$
- For every $M \in H$, $M V_s = 0$, so $q_M(\mathrm{sh}((A, B), u)) = q_M(A, B)$ is **strictly invariant** under $u$.
- For $M^*$,
  $$
  q_{M^*}(\mathrm{sh}((A, B), u)) = q_{M^*}(A, B) \oplus \bigoplus_{s=0}^{t-1} \bigoplus_{j=0}^{m-1} u_{s,j} \langle M^* V_s, A_{\cdot, j} \rangle.
  $$
- Because $\{M^* V_s\}_{s=0}^{t-1}$ is linearly independent in $\mathbb{F}_2^n$, the $tm$ coefficient forms $\langle M^* V_s, A_{\cdot, j} \rangle$ are jointly surjective as $A$ varies over $\mathbb{F}_2^{n \times m}$ (each column $A_{\cdot, j}$ independently matches any target bit vector in $\mathbb{F}_2^t$ via `vdot_surj_of_linIndep`).

Applying `eliminate_vec` (via `ThreeByThreeLowerCore.eliminate` $\to$ `PrivateVariables.eliminate_section`) immediately eliminates $tm$ AND gates while keeping every $q_M$ ($M \in H$) computed by the remaining $r = k - tm$ gates. $\square$

**Theorem A (`quotient_rrank_elim`).** *For any nested subspaces $G \subseteq W \subseteq \mathbb{F}_2^{n \times p}$, a $k$-AND circuit for $W$ reduces to an $r$-AND circuit for $G$ with $k = m(\operatorname{rrank} W - \operatorname{rrank} G) + r$.*

*Proof.* Induct on $\dim(W) - \dim(G)$. When $\dim(G) < \dim(W)$, extend a basis of $G$ to a basis of $W$ (`extend_to_basis`, `extend_to_hyperplane`) to insert an intermediate hyperplane $G \subseteq H \subsetneq W$, apply `step_rrank_elim` on $H \subsetneq W$, and recurse on $G \subseteq H$. The telescoping right-rank drops sum cleanly to $m(\operatorname{rrank} W - \operatorname{rrank} G)$. $\square$

Taking $G = \{0\}$ immediately yields `rrank_lower`: $m \cdot \operatorname{rrank}(W) \le \mathrm{MC}_\wedge(W)$ for every $W \subseteq \mathbb{F}_2^{n \times p}$.

### Step 2: Two Base Cases for $2 \times p$ Subspaces ($2m$ and $3m$)

Write $\mathrm{mat2}(r_0, r_1) \in \mathbb{F}_2^{2 \times p}$ for the $2 \times p$ matrix with rows $r_0, r_1 \in \mathbb{F}_2^p$.

1. **Type-1 Full Column (`full_col_lower_2m`):** For any $v \ne 0$, the 2-dimensional subspace $G = \operatorname{span}(\mathrm{mat2}(v, 0),\; \mathrm{mat2}(0, v))$ has $\operatorname{rrank}(G) = 1$, yet its transpose subspace $G^\top \subseteq \mathbb{F}_2^{p \times 2}$ has $\operatorname{rrank}(G^\top) = 2$ (evaluating row $k_0$ where $v_{k_0} = 1$ yields both basis vectors $e_0, e_1 \in \mathbb{F}_2^2$). Applying `program_transpose` and `rrank_lower` gives $\mathrm{MC}_\wedge(G) \ge 2m$.

2. **Type-2 Nilpotent $2 \times 2$ Pair (`nilpotent_pair_lower_3m`):** For any linearly independent $v, w \in \mathbb{F}_2^p$, the 2-dimensional subspace $G = \operatorname{span}(\mathrm{mat2}(v, 0),\; \mathrm{mat2}(w, v))$ has $\operatorname{rrank}(G) = 2$, yet requires **at least $3m$ AND gates**.

   *Proof.* Since $v, w$ are linearly independent, dual-basis surjectivity (`vdot_surj_of_linIndep`, backed by `dual_basis_and_le`) yields $z^* \in \mathbb{F}_2^p$ with $\langle v, z^* \rangle = 0$ and $\langle w, z^* \rangle = 1$. Define the **mixed $2m$-private-variable shift** parameterized by $u = (u_A, u_B) \in \mathbb{F}_2^{m} \times \mathbb{F}_2^{m}$:
   $$
   \mathrm{sh}((A, B), (u_A, u_B)) = \Big(A + e_1 u_A^\top,\; B + u_B (z^*)^\top\Big),
   $$
   shifting row $1$ of $A$ by $u_A$ and shifting $B$ in the dual column direction $z^*$ by $u_B$:
   - On $q_{\mathrm{mat2}(v, 0)}(A, B) = \sum_j A_{0,j} \langle v, B_{j,\cdot} \rangle$: row $0$ of $A$ is unchanged and $\langle v, z^* \rangle = 0$, so $q_{\mathrm{mat2}(v, 0)}$ is **strictly invariant**!
   - On $q_{\mathrm{mat2}(w, v)}(A, B) = \sum_j A_{0,j} \langle w, B_{j,\cdot} \rangle \oplus \sum_j A_{1,j} \langle v, B_{j,\cdot} \rangle$: because $\langle v, z^* \rangle = 0$ and $\langle w, z^* \rangle = 1$, the quadratic cross term $u_A u_B \langle v, z^* \rangle$ **vanishes identically**, giving the exact bilinear perturbation
     $$
     q_{\mathrm{mat2}(w, v)}(\mathrm{sh}((A, B), u)) = q_{\mathrm{mat2}(w, v)}(A, B) \oplus \bigoplus_{j=0}^{m-1} u_{A,j} \langle v, B_{j,\cdot} \rangle \oplus \bigoplus_{j=0}^{m-1} u_{B,j} A_{0,j}.
     $$
   - The $2m$ coefficient wires $\{\langle v, B_{j,\cdot} \rangle\}_{j < m} \cup \{A_{0,j}\}_{j < m}$ are jointly surjective over $(A, B)$ (since $v \ne 0$, fix $k_0$ with $v_{k_0} = 1$ and set $B_{j, k_0}$ and $A_{0, j}$ independently).

   Applying `eliminate_vec` (via `ThreeByThreeLowerCore.eliminate` $\to$ `PrivateVariables.eliminate_section`) removes **$2m$ AND gates** while preserving $q_{\mathrm{mat2}(v, 0)}$, which still has $\operatorname{rrank} = 1$ and hence costs at least **$m$ more AND gates** by `rrank_lower`, totaling $2m + m = 3m$. $\square$

### Step 3: The Grassmann $2 \times p$ Subspace Lemma (`two_by_p_subspace_elim_lower`)

**Lemma 2 (Grassmann Elimination).** *Every subspace $W \subseteq \mathbb{F}_2^{2 \times p}$ satisfying $\operatorname{rrank}(W) + 1 \le \dim(W)$ requires at least $(\operatorname{rrank}(W) + 1)m$ AND gates.*

*Proof.* Let $\pi_0, \pi_1 : \mathbb{F}_2^{2 \times p} \to \mathbb{F}_2^p$ project onto row $0$ and row $1$, and set $K_0 = \ker(\pi_1|_W)$, $A = \pi_0(K_0)$, $B = \pi_1(W)$, and $S = \operatorname{rowSpan2}(W) = \{r_0 \oplus r_1 : \exists w_0, w_1 \in W,\; r_0 = \pi_0(w_0),\; r_1 = \pi_1(w_1)\}$. By rank–nullity:
$$
\dim(A) + \dim(B) = \dim(K_0) + \dim(\pi_1(W)) = \dim(W) > \operatorname{rrank}(W) = \dim(S),
$$
with $A, B \subseteq S$. By Grassmann's intersection inequality (`grassmann_inter`), there exists a nonzero vector $v \in A \cap B$. Unpacking membership in $A$ and $B$ gives matrices $\mathrm{mat2}(v, 0) \in W$ and $\mathrm{mat2}(u, v) \in W$ for some $u \in \mathbb{F}_2^p$.
- If $u = 0$ or $u = v$ (in which case $\mathrm{mat2}(0, v) = \mathrm{mat2}(v, 0) \oplus \mathrm{mat2}(v, v) \in W$), then $G = \operatorname{span}(\mathrm{mat2}(v, 0), \mathrm{mat2}(0, v)) \subseteq W$ has $\operatorname{rrank}(G) \le 1$ and $\mathrm{MC}_\wedge(G) \ge 2m$ (`full_col_lower_2m`). By `quotient_rrank_elim`,
  $$
  k \ge m(\operatorname{rrank}(W) - 1) + 2m = (\operatorname{rrank}(W) + 1)m.
  $$
- If $u \notin \{0, v\}$, then $v, u$ are linearly independent and $G = \operatorname{span}(\mathrm{mat2}(v, 0), \mathrm{mat2}(u, v)) \subseteq W$ has $\operatorname{rrank}(G) \le 2$ and $\mathrm{MC}_\wedge(G) \ge 3m$ (`nilpotent_pair_lower_3m`). By `quotient_rrank_elim`,
  $$
  k \ge m(\operatorname{rrank}(W) - 2) + 3m = (\operatorname{rrank}(W) + 1)m. \qquad \square
  $$

### Step 4: Grassmann + Last-Gate-Cut Induction (`two_by_p_subspace_lower`)

**Theorem B (`two_by_p_subspace_lower`).** *For every $m \ge 1$ and every $W \subseteq \mathbb{F}_2^{2 \times p}$ with $\operatorname{rrank}(W) + 1 \le \dim(W)$,*
$$
(\operatorname{rrank}(W) + 1)m + (\dim(W) - \operatorname{rrank}(W) - 1) \le \mathrm{MC}_\wedge(W).
$$

*Proof.* Induct on $d = \dim(W)$.
- **Boundary case ($\dim(W) = \operatorname{rrank}(W) + 1$):** Immediately Lemma 2 (`two_by_p_subspace_elim_lower`).
- **Inductive case ($\dim(W) \ge \operatorname{rrank}(W) + 2$):** Inspect all hyperplanes $H \subsetneq W$ ($\dim H = \dim W - 1$):
  - **Case A (some hyperplane drops right rank):** There exists a hyperplane $H \subsetneq W$ with $\operatorname{rrank}(H) < \operatorname{rrank}(W)$. Set $t = \operatorname{rrank}(W) - \operatorname{rrank}(H) \ge 1$. Then $\dim(H) = \dim(W) - 1 < \dim(W)$ and $\operatorname{rrank}(H) + 1 \le \dim(H)$. Applying `quotient_rrank_elim` (via `step_rrank_elim`, $k = tm + r$) and the induction hypothesis on $H$ gives
    $$
    k = tm + r \ge tm + (\operatorname{rrank}(H) + 1)m + (\dim(H) - \operatorname{rrank}(H) - 1) = (\operatorname{rrank}(W) + 1)m + (\dim(W) - \operatorname{rrank}(W) - 1) + (t - 1),
    $$
    which is at least $(\operatorname{rrank}(W) + 1)m + (\dim(W) - \operatorname{rrank}(W) - 1)$ since $t \ge 1$.
  - **Case B (every hyperplane preserves right rank):** By `lastCut_subspace` (peeling the final AND gate $g_k$ via `Restriction.lastCut` / `Restriction.lastCoefficient`), either $k = 0$ (impossible since $\operatorname{rrank}(W) \ge 1$ and $m \ge 1$) or there is a $(k - 1)$-AND circuit for a codimension-1 subspace $H \subsetneq W$. Since every hyperplane preserves right rank, $\operatorname{rrank}(H) = \operatorname{rrank}(W)$, so $\dim(H) = \dim(W) - 1 \ge \operatorname{rrank}(H) + 1$. By the induction hypothesis on $H$ ($\dim H < \dim W$),
    $$
    k - 1 \ge (\operatorname{rrank}(W) + 1)m + (\dim(W) - 1 - \operatorname{rrank}(W) - 1),
    $$
    and adding $1$ yields $k \ge (\operatorname{rrank}(W) + 1)m + (\dim(W) - \operatorname{rrank}(W) - 1)$. $\square$

Specializing Theorem B to $W = \mathbb{F}_2^{2 \times p}$ ($\dim W = 2p$, $\operatorname{rrank} W = p$) gives **Theorem C (`two_by_p_matrix_lower`)**:
$$
(p + 1)m + (p - 1) \le \mathrm{MC}_\wedge(\langle 2, m, p \rangle) \qquad (m \ge 1,\; p \ge 1).
$$

### Step 5: Quotient-Rank Lift to General $\langle n, m, p \rangle$ and $\langle n, n, n \rangle$

For general $n \ge 2$, $m \ge 1$, $p \ge 1$, consider the subspace `top2` $\subseteq \mathbb{F}_2^{n \times p}$ of matrices supported on the first two rows. Transposing to $\langle p, m, n \rangle$ (`program_transpose`), `transposeSubspace (fullSpace (n * p))` has right rank $n$ while `transposeSubspace top2` has right rank $\le 2$ (its right kernel contains $e_2, \dots, e_{n-1}$). Applying `quotient_rrank_elim` eliminates at least $(n - 2)m$ AND gates and leaves a circuit for `top2`; zero-padding $A \in \mathbb{F}_2^{2 \times m}$ to $\mathbb{F}_2^{n \times m}$ (`programPull`) yields a circuit for $\langle 2, m, p \rangle$, which by Theorem C requires at least $(p + 1)m + (p - 1)$ AND gates. Summing:
$$
\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge (n - 2)m + (p + 1)m + (p - 1) = (n + p - 1)m + (p - 1).
$$
Symmetrically, transposing $\langle n, m, p \rangle \leftrightarrow \langle p, m, n \rangle$ (`general_rect_matrix_lower_left`) replaces $(p - 1)$ by $(n - 1)$, giving `general_rect_matrix_lower`:
$$
\mathrm{MC}_\wedge(\langle n, m, p \rangle) \ge (n + p - 1)m + \max(n, p) - 1 \qquad (n \ge 2,\; m \ge 1,\; p \ge 2).
$$
Setting $n = m = p$ (and handling $n = 1$ via `rect_one_row_lower`) yields `general_n_matrix_lower`:
$$
\mathrm{MC}_\wedge(\langle n, n, n \rangle) \ge (2n - 1)n + (n - 1) = 2n^2 - 1 \qquad (\forall n \ge 1).
$$

---

## 3. Comparison Table and Exact Infinite Family $\langle 2, 2, c \rangle$

### 3.1 Square Binary Matrix Multiplication $\langle n, n, n \rangle$

| Dimension $n$ | `GeneralNMatrixLower` (general $n$) | Strongest known unrestricted lower bound | `GeneralSharingUpper` unrestricted upper bound | Known bilinear rank over $\mathbb{F}_2$ |
|---:|---:|---:|---:|---:|
| $1$ | **$1$** (exact) | $1$ | $1$ | $1$ |
| $2$ | **$7$** (exact) | $7$ (`MatrixExact`) | $7$ (Strassen) | $7$ |
| $3$ | **$17$** | $18$ (`ThreeByThreeUnconditional18`) | $21$ (`three_by_three_upper_21`) | $23$ (Laderman) |
| $4$ | **$31$** | **$31$** (`four_by_four_lower_31`) | $46$ (`four_by_four_upper_46`) | $47$ (AlphaTensor) |
| $5$ | **$49$** | **$49$** (`five_by_five_lower_49`) | $85$ (`general_rect_upper 5 5`) | — |
| General $n$ | **$2n^2 - 1$** | **$2n^2 - 1$** | $\frac{n(n-1)}{2} + \frac{n^2(n+1)}{2}$ | $\Theta(n^\omega)$ |

### 3.2 Exact Multiplicative Complexity of $\langle 2, 2, c \rangle$ (`two_by_two_by_c_exact`)

For $\langle 2, 2, c \rangle$ ($c \ge 1$):
- **Upper bound (`GeneralSharingUpper.general_rect_upper 2 c`, cf. Rosowski 2019):** Precomputing the single off-diagonal product $A_{01} \wedge A_{10}$ once ($2 \cdot 1 / 2 = 1$ gate) and computing each of the $c$ columns of $AB$ with $2 \cdot 3 / 2 = 3$ AND gates gives $3c + 1$ AND gates.
- **Lower bound (`general_rect_n_c_lower` at $n = 2$):** $(2 + c - 1) \cdot 2 + (c - 1) = 3c + 1$ AND gates.

Hence $\mathrm{MC}_\wedge(\langle 2, 2, c \rangle) = 3c + 1$ **exactly for all $c \ge 1$** (recovering the $\langle 2, 2, c \rangle$ exact bound of `TwoByTwoBatchLower` as a one-line specialization of our general $\langle n, m, p \rangle$ theorem, with zero case enumeration):

| $c$ | $\langle 2, 2, c \rangle$ exact $\mathrm{MC}_\wedge$ (`two_by_two_by_c_exact`) | Exact bilinear rank over $\mathbb{F}_2$ (Hopcroft–Kerr 1971) |
|---:|---:|---:|
| $1$ | **$4$** | $4$ |
| $2$ | **$7$** | $7$ |
| $3$ | **$10$** | $11$ |
| $4$ | **$13$** | $14$ |
| $c = 2s$ | **$6s + 1$** | $7s$ |

This also provides an entirely search-free algebraic proof of $\mathrm{MC}_\wedge(\langle 2, 2, 2 \rangle) = 7$ ($c = 2$), and shows that for every $c \ge 3$, unrestricted Boolean XOR–AND circuits strictly beat bilinear matrix multiplication while remaining pinned to the exact single AND gate $3c + 1$.

---

## 4. Formal Verification & Reproducibility

### 4.1 Owned Files

- `lean/GeneralNMatrixLower.lean` — self-contained $\mathbb{F}_2$ linear algebra and pure-kernel Lean 4.36.0 proofs of all 17 exported theorems.
- `experiments/general_n_matrix_lower_build.sh` — fresh `mktemp -d` from-scratch compilation across all 12 modules, source hygiene audit, zero-warning and standard-axiom audit, and independent `leanchecker -v` replay on every module.
- `tests/test_general_n_matrix_lower.py` — independent Python verification of the dual-basis construction, exhaustive Grassmann $2 \times p$ case split ($p = 2, 3$) and randomized checks ($p = 4, 5, 6$), truth-table verification of the mixed $2m$-private-variable shift and column-shift identities, explicit $(3c+1)$-AND circuits for $\langle 2, 2, c \rangle$, and Lean source hygiene.
- `paper/general-n-matrix-lower.md` — this write-up.

### 4.2 Exact Verification Commands

From the repository root:

```bash
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
bash experiments/general_n_matrix_lower_build.sh
python3 -m unittest tests/test_general_n_matrix_lower.py -v
```

Expected outputs:
1. `general_n_matrix_lower_build.sh`: passes `[1/4]` hygiene audit (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `ofReduceBool`, 0 `unsafe`, 0 `implemented_by`, 0 `extern`), `[2/4]` fresh compilation of all 12 modules, `[3/4]` zero compiler warnings/errors and `[Classical.choice, Quot.sound, propext]` only across all 17 exported theorems, and `[4/4]` `leanchecker -v` replay on all 12 modules, cleaning up its temporary build directory automatically on exit.
2. `tests/test_general_n_matrix_lower.py`: all 8 unit tests pass (`OK`).
