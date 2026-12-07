module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Sivakanth Gopi, "A construction
   of Maximally Recoverable LRCs for small number of local groups", arXiv:2212.12123 (v2),
   https://arxiv.org/abs/2212.12123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.MooreMatrix
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.InformationTheory.LocallyRepairableCode.MaximalRecoverability
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dhar–Gopi Maximally Recoverable LRC Construction: Definitions and Foundational Lemmas

This module defines the algebraic parameters, local and global parity-check blocks, full
parity-check matrix, and checked linear code of the Dhar–Gopi construction of Maximally
Recoverable Locally Repairable Codes (MR-LRCs) for a small number of local groups, together with
the foundational linear-algebraic and combinatorial lemmas used in its analysis.

Given $g$ local groups of size $r$, $a$ local parity checks per group, and $h$ global parity
checks, the construction sets the group-size threshold $t = a + \lceil h / g \rceil$, extension
degree $m = h + g a - t$, and effective extension degree $m' = \max(1, m)$ so that an extension
field $L / K$ of degree $m'$ exists for all parameters. From injective evaluation points
$x : \mathrm{Fin}\,g \times \mathrm{Fin}\,r \hookrightarrow K$ and a $K$-basis
$b : \mathrm{Module.Basis}\,(\mathrm{Fin}\,m')\,K\,L$, each group $i \in \mathrm{Fin}\,g$ receives:

- an $a \times r$ Vandermonde-type local parity-check matrix $A_i$ over $K$ with $(l, j)$-entry
  $x_{i, j}^l$ ($0 \le l < a$), and its base-change $A_{i, L}$ over $L$;
- evaluation-power elements $\beta_{i, j} = \sum_{u = 0}^{m - 1} x_{i, j}^{t + u} b_u \in L$;
- a $(t - a) \times r$ Vandermonde-type block $V_i$ over $K$ with $(l, j)$-entry $x_{i, j}^{a + l}$
  ($0 \le l < t - a$);
- an $(h + a - t) \times r$ Moore/Gabidulin block $G_i = M_{h + a - t}(\beta_i)$ over $L$ with
  $(l, j)$-entry $\beta_{i, j}^{|K|^l}$ ($0 \le l < h + a - t$);
- the $h \times r$ global parity-check matrix $B_i$ obtained by stacking $V_{i, L}$ above $G_i$,
  assembling into the $(g a + h) \times (g r)$ parity-check matrix $H$ and code $C$.

## Main declarations

- `Papers.arxiv_2212_12123.dgThreshold`, `Papers.arxiv_2212_12123.dgExtDeg`,
  `Papers.arxiv_2212_12123.dgEffectiveDeg`: construction parameters $t = a + \lceil h / g \rceil$,
  $m = h + g a - t$, and $m' = \max(1, m)$, with unfolding and inequality lemmas.
- `Papers.arxiv_2212_12123.dgLocalMatrix`, `Papers.arxiv_2212_12123.dgLocalMatrixExt`,
  `Papers.arxiv_2212_12123.dgBeta`, `Papers.arxiv_2212_12123.dgVandermondeBlock`,
  `Papers.arxiv_2212_12123.dgGabidulinBlock`, `Papers.arxiv_2212_12123.dgGlobalRowEquiv`,
  `Papers.arxiv_2212_12123.dgGlobalMatrix`, `Papers.arxiv_2212_12123.dgParityCheckMatrix`,
  `Papers.arxiv_2212_12123.dgCode`: matrices, basis coordinates, row reindexing, and linear code
  of the Dhar–Gopi MR-LRC construction.
- `Papers.arxiv_2212_12123.prop_parity`: parity-check column-independence characterization of
  block-structured MR-LRCs.
- `Papers.arxiv_2212_12123.lem_gabidulin`: column linear independence of rectangular Moore
  matrices over finite field extensions.
- `Papers.arxiv_2212_12123.lem_schur_mul`,
  `Papers.arxiv_2212_12123.isUnit_fromBlocks_iff_of_isUnit`: Schur-complement column elimination
  identity and block-matrix invertibility criterion.
- `Papers.arxiv_2212_12123.isUnit_pow_matrix_of_injective`,
  `Papers.arxiv_2212_12123.isUnit_dgLocalMatrix_submatrix`,
  `Papers.arxiv_2212_12123.isUnit_dgLocalMatrixExt_submatrix`: Vandermonde invertibility for
  distinct evaluation points and local MDS submatrix invertibility.
- `Papers.arxiv_2212_12123.exists_group_card_dgThreshold_le`: pigeonhole existence of a heavy
  local group containing at least $t = a + \lceil h / g \rceil$ erasures.
- `Papers.arxiv_2212_12123.exists_dgCode_benchmark_witness`: non-vacuity witness on a
  $(6, 3, 2, 1, 2)$ parameter tuple over $\mathbb{F}_7$ and its quadratic extension.

## Source correspondence

- `MAIN.tex` (`arXiv:2212.12123v2`):
  - Section 1 (`\label{prop-parity}`, `\eqref{eq-MR}`): `prop_parity`, `dgParityCheckMatrix`,
    `dgCode`.
  - Section 2: `lem_gabidulin`.
  - Section 2: `lem_schur_mul`, `isUnit_fromBlocks_iff_of_isUnit`.
  - Section 2 (Construction parameters and matrices in the proof of `\label{thm-mrsk}`):
    `dgThreshold`, `dgExtDeg`, `dgEffectiveDeg`, `dgLocalMatrix`, `dgLocalMatrixExt`, `dgBeta`,
    `dgVandermondeBlock`, `dgGabidulinBlock`, `dgGlobalRowEquiv`, `dgGlobalMatrix`.
  - Section 2 (Local MDS submatrices and heavy-group pigeonhole step):
    `isUnit_pow_matrix_of_injective`, `isUnit_dgLocalMatrix_submatrix`,
    `isUnit_dgLocalMatrixExt_submatrix`, `exists_group_card_dgThreshold_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_12123

/-! ### 1. Construction Parameters -/

section Parameters

/-- The heavy-group erasure threshold $t = a + \lceil h / g \rceil$ in the Dhar–Gopi MR-LRC
construction. -/
def dgThreshold (h a g : ℕ) : ℕ :=
  a + ⌈(h : ℚ) / (g : ℚ)⌉₊

/-- Definitional unfolding of `dgThreshold`. -/
theorem dgThreshold_def (h a g : ℕ) :
    dgThreshold h a g = a + ⌈(h : ℚ) / (g : ℚ)⌉₊ :=
  rfl

/-- Integer ceiling-division formula for `dgThreshold` when `1 ≤ g`. -/
theorem dgThreshold_eq_add_div {h a g : ℕ} (hg : 1 ≤ g) :
    dgThreshold h a g = a + (h + g - 1) / g := by
  rw [dgThreshold_def, TauCeti.ceil_rat_div_eq h hg]

/-- The local check count `a` never exceeds `dgThreshold h a g`. -/
theorem le_dgThreshold (h a g : ℕ) : a ≤ dgThreshold h a g :=
  Nat.le_add_right a _

/-- For all `h, a, g : ℕ`, `dgThreshold h a g ≤ h + a`. -/
theorem dgThreshold_le_add (h a g : ℕ) : dgThreshold h a g ≤ h + a := by
  rw [dgThreshold_def]
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · rw [TauCeti.ceil_rat_div_eq h hg]
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hlt : g - 1 < g := by omega
      simp [Nat.div_eq_of_lt hlt]
    · have hle : (h + g - 1) / g ≤ h := by
        refine Nat.div_le_of_le_mul ?_
        have h1 : h = (h - 1) + 1 := (Nat.sub_add_cancel hh).symm
        have h2 : g = (g - 1) + 1 := (Nat.sub_add_cancel hg).symm
        calc
          h + g - 1 = (h - 1) + (g - 1) + 1 := by omega
          _ ≤ (h - 1) * (g - 1) + (h - 1) + (g - 1) + 1 := by omega
          _ = ((g - 1) + 1) * ((h - 1) + 1) := by ring
          _ = g * h := by rw [← h1, ← h2]
      omega

/-- The Vandermonde row count `dgThreshold h a g - a` is at most `h`. -/
theorem dgThreshold_sub_le (h a g : ℕ) : dgThreshold h a g - a ≤ h := by
  have h1 := dgThreshold_le_add h a g
  omega

/-- The Vandermonde row count `dgThreshold h a g - a` and Gabidulin row count
`h + a - dgThreshold h a g` sum to `h`. -/
theorem dgThreshold_sub_add_sub (h a g : ℕ) :
    (dgThreshold h a g - a) + (h + a - dgThreshold h a g) = h := by
  have h1 := le_dgThreshold h a g
  have h2 := dgThreshold_le_add h a g
  omega

/-- When `1 ≤ g`, the threshold `dgThreshold h a g` is at most `h + g * a`. -/
theorem dgThreshold_le_add_mul {h a g : ℕ} (hg : 1 ≤ g) :
    dgThreshold h a g ≤ h + g * a := by
  have h1 := dgThreshold_le_add h a g
  have hga : a ≤ g * a := by
    calc
      a = 1 * a := (one_mul a).symm
      _ ≤ g * a := Nat.mul_le_mul_right a hg
  omega

/-- When `1 ≤ g` and `g * a + h ≤ g * r`, the threshold `dgThreshold h a g` is at most the local
group size `r`. -/
theorem dgThreshold_le_of_mul_le {h a g r : ℕ} (hg : 1 ≤ g) (hmul : g * a + h ≤ g * r) :
    dgThreshold h a g ≤ r := by
  have har : a ≤ r := by
    by_contra hlt
    push Not at hlt
    have hstep : g * (r + 1) ≤ g * a := Nat.mul_le_mul_left g hlt
    have hexp : g * (r + 1) = g * r + g := by ring
    omega
  have hh : h ≤ g * (r - a) := by
    have hprod : g * a + g * (r - a) = g * r := by
      calc
        g * a + g * (r - a) = g * (a + (r - a)) := by ring
        _ = g * r := by rw [Nat.add_sub_of_le har]
    omega
  have hdiv : (h + g - 1) / g ≤ r - a := by
    have hlt : (h + g - 1) / g < (r - a) + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      have hexp : (r - a + 1) * g = g * (r - a) + g := by ring
      omega
    omega
  rw [dgThreshold_eq_add_div hg]
  omega

/-- The field-extension degree $m = h + g a - t$ in the Dhar–Gopi MR-LRC construction. -/
def dgExtDeg (h a g : ℕ) : ℕ :=
  h + g * a - dgThreshold h a g

/-- Definitional unfolding of `dgExtDeg`. -/
theorem dgExtDeg_def (h a g : ℕ) :
    dgExtDeg h a g = h + g * a - dgThreshold h a g :=
  rfl

/-- Expanded formula $m = h + (g - 1) a - \lceil h / g \rceil$ for `dgExtDeg` when `1 ≤ g`. -/
theorem dgExtDeg_eq {h a g : ℕ} (hg : 1 ≤ g) :
    dgExtDeg h a g = h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊ := by
  rw [dgExtDeg_def, dgThreshold_def]
  have hga : g * a = (g - 1) * a + a := by
    have hg1 : g = (g - 1) + 1 := (Nat.sub_add_cancel hg).symm
    calc
      g * a = ((g - 1) + 1) * a := by rw [← hg1]
      _ = (g - 1) * a + a := by ring
  rw [hga]
  omega

/-- When `1 ≤ g`, the threshold and extension degree sum to `h + g * a`. -/
theorem dgThreshold_add_dgExtDeg {h a g : ℕ} (hg : 1 ≤ g) :
    dgThreshold h a g + dgExtDeg h a g = h + g * a := by
  rw [dgExtDeg_def]
  exact Nat.add_sub_of_le (dgThreshold_le_add_mul hg)

/-- When `1 ≤ g`, the Gabidulin row count `h + a - dgThreshold h a g` is at most `dgExtDeg h a g`.
-/
theorem sub_dgThreshold_le_dgExtDeg {h a g : ℕ} (hg : 1 ≤ g) :
    h + a - dgThreshold h a g ≤ dgExtDeg h a g := by
  rw [dgExtDeg_def]
  have hga : a ≤ g * a := by
    calc
      a = 1 * a := (one_mul a).symm
      _ ≤ g * a := Nat.mul_le_mul_right a hg
  exact Nat.sub_le_sub_right (by omega) _

/-- The positive extension degree $m' = \max(1, m)$ ensuring an inhabited field extension
$L / K$ even in degenerate parameter regimes where $m = 0$. -/
def dgEffectiveDeg (h a g : ℕ) : ℕ :=
  max 1 (dgExtDeg h a g)

/-- Definitional unfolding of `dgEffectiveDeg`. -/
theorem dgEffectiveDeg_def (h a g : ℕ) :
    dgEffectiveDeg h a g = max 1 (dgExtDeg h a g) :=
  rfl

/-- `dgEffectiveDeg h a g` is always at least `1`. -/
theorem one_le_dgEffectiveDeg (h a g : ℕ) : 1 ≤ dgEffectiveDeg h a g :=
  Nat.le_max_left 1 _

/-- When `1 ≤ dgExtDeg h a g`, `dgEffectiveDeg h a g` equals `dgExtDeg h a g`. -/
theorem dgEffectiveDeg_eq_of_one_le {h a g : ℕ} (hm : 1 ≤ dgExtDeg h a g) :
    dgEffectiveDeg h a g = dgExtDeg h a g :=
  Nat.max_eq_right hm

/-- `dgExtDeg h a g` is always at most `dgEffectiveDeg h a g`. -/
theorem dgExtDeg_le_dgEffectiveDeg (h a g : ℕ) : dgExtDeg h a g ≤ dgEffectiveDeg h a g :=
  Nat.le_max_right 1 _

end Parameters

/-! ### 2. Local Matrices, Extension Elements, and Global Blocks -/

section Construction

/-- The $a \times r$ local parity-check matrix $A_i$ over the base field $K$ for group $i$, with
$(l, j)$-entry $x_{i, j}^l$. -/
def dgLocalMatrix (K : Type*) [Semiring K] {g r a : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) : Matrix (Fin a) (Fin r) K :=
  Matrix.of fun l j ↦ x (i, j) ^ (l : ℕ)

/-- Definitional unfolding of `dgLocalMatrix`. -/
theorem dgLocalMatrix_def (K : Type*) [Semiring K] {g r a : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) :
    dgLocalMatrix K x i = Matrix.of fun (l : Fin a) (j : Fin r) ↦ x (i, j) ^ (l : ℕ) :=
  rfl

/-- Entry evaluation of `dgLocalMatrix`. -/
@[simp, grind =]
theorem dgLocalMatrix_apply (K : Type*) [Semiring K] {g r a : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) (l : Fin a) (j : Fin r) :
    dgLocalMatrix K x i l j = x (i, j) ^ (l : ℕ) :=
  rfl

/-- The $a \times r$ local parity-check matrix $A_i$ mapped into the extension field $L$. -/
def dgLocalMatrixExt (K L : Type*) [CommSemiring K] [Semiring L] [Algebra K L] {g r a : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) : Matrix (Fin a) (Fin r) L :=
  (dgLocalMatrix (a := a) K x i).map (algebraMap K L)

/-- Definitional unfolding of `dgLocalMatrixExt`. -/
theorem dgLocalMatrixExt_def (K L : Type*) [CommSemiring K] [Semiring L] [Algebra K L]
    {g r a : ℕ} (x : Fin g × Fin r ↪ K) (i : Fin g) :
    dgLocalMatrixExt K L x i = (dgLocalMatrix (a := a) K x i).map (algebraMap K L) :=
  rfl

/-- Entry evaluation of `dgLocalMatrixExt`. -/
@[simp, grind =]
theorem dgLocalMatrixExt_apply (K L : Type*) [CommSemiring K] [Semiring L] [Algebra K L]
    {g r a : ℕ} (x : Fin g × Fin r ↪ K) (i : Fin g) (l : Fin a) (j : Fin r) :
    dgLocalMatrixExt K L x i l j = (algebraMap K L (x (i, j))) ^ (l : ℕ) :=
  map_pow (algebraMap K L) (x (i, j)) (l : ℕ)

/-- The extension-field element $\beta_{i, j} = \sum_{u = 0}^{m - 1} x_{i, j}^{t + u} b_u \in L$
encoding the powers $x_{i, j}^t, \dots, x_{i, j}^{t + m - 1}$ in the $K$-basis `b`. -/
noncomputable def dgBeta (K L : Type*) [CommSemiring K] [AddCommMonoid L] [Module K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    (i : Fin g) (j : Fin r) : L :=
  ∑ u : Fin (dgExtDeg h a g),
    x (i, j) ^ (dgThreshold h a g + (u : ℕ)) •
      b (Fin.castLE (dgExtDeg_le_dgEffectiveDeg h a g) u)

/-- Definitional unfolding of `dgBeta`. -/
theorem dgBeta_def (K L : Type*) [CommSemiring K] [AddCommMonoid L] [Module K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) (j : Fin r) :
    dgBeta K L x b i j =
      ∑ u : Fin (dgExtDeg h a g),
        x (i, j) ^ (dgThreshold h a g + (u : ℕ)) •
          b (Fin.castLE (dgExtDeg_le_dgEffectiveDeg h a g) u) :=
  rfl

/-- The `u`-th basis coordinate of `dgBeta K L x b i j` is $x_{i, j}^{t + u}$. -/
@[simp, grind =]
theorem dgBeta_repr (K L : Type*) [CommSemiring K] [AddCommMonoid L] [Module K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    (i : Fin g) (j : Fin r) (u : Fin (dgExtDeg h a g)) :
    b.repr (dgBeta K L x b i j) (Fin.castLE (dgExtDeg_le_dgEffectiveDeg h a g) u) =
      x (i, j) ^ (dgThreshold h a g + (u : ℕ)) := by
  let eval : (Fin (dgEffectiveDeg h a g) →₀ K) →+ K :=
    Finsupp.applyAddHom (Fin.castLE (dgExtDeg_le_dgEffectiveDeg h a g) u)
  change eval (b.repr (dgBeta K L x b i j)) = _
  rw [dgBeta_def, map_sum, map_sum, Finset.sum_eq_single u]
  · simp [eval]
  · intro v _ hvu
    have hne : Fin.castLE (dgExtDeg_le_dgEffectiveDeg h a g) u ≠
        Fin.castLE (dgExtDeg_le_dgEffectiveDeg h a g) v :=
      fun heq ↦ hvu (Fin.castLE_injective _ heq).symm
    simp [eval, Finsupp.single_eq_of_ne hne]
  · intro hu
    exact False.elim (hu (Finset.mem_univ u))

/-- The $(t - a) \times r$ Vandermonde-type block $V_i$ over $K$ with $(l, j)$-entry
$x_{i, j}^{a + l}$. -/
def dgVandermondeBlock (K : Type*) [Semiring K] {g r a h : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) :
    Matrix (Fin (dgThreshold h a g - a)) (Fin r) K :=
  Matrix.of fun l j ↦ x (i, j) ^ (a + (l : ℕ))

/-- Definitional unfolding of `dgVandermondeBlock`. -/
theorem dgVandermondeBlock_def (K : Type*) [Semiring K] {g r a h : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) :
    dgVandermondeBlock K x i =
      Matrix.of fun (l : Fin (dgThreshold h a g - a)) (j : Fin r) ↦
        x (i, j) ^ (a + (l : ℕ)) :=
  rfl

/-- Entry evaluation of `dgVandermondeBlock`. -/
@[simp, grind =]
theorem dgVandermondeBlock_apply (K : Type*) [Semiring K] {g r a h : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g)
    (l : Fin (dgThreshold h a g - a)) (j : Fin r) :
    dgVandermondeBlock K x i l j = x (i, j) ^ (a + (l : ℕ)) :=
  rfl

/-- The $(h + a - t) \times r$ Moore/Gabidulin block $G_i = M_{h + a - t}(\beta_i)$ over $L$. -/
noncomputable def dgGabidulinBlock (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) :
    Matrix (Fin (h + a - dgThreshold h a g)) (Fin r) L :=
  FiniteField.mooreMatrix K L (h + a - dgThreshold h a g) (dgBeta K L x b i)

/-- Definitional unfolding of `dgGabidulinBlock`. -/
theorem dgGabidulinBlock_def (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) :
    dgGabidulinBlock K L x b i =
      FiniteField.mooreMatrix K L (h + a - dgThreshold h a g) (dgBeta K L x b i) :=
  rfl

/-- Entry evaluation of `dgGabidulinBlock`. -/
@[simp, grind =]
theorem dgGabidulinBlock_apply (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    (i : Fin g) (l : Fin (h + a - dgThreshold h a g)) (j : Fin r) :
    dgGabidulinBlock K L x b i l j =
      dgBeta K L x b i j ^ (Fintype.card K ^ (l : ℕ)) :=
  rfl

/-- Column restriction of `dgGabidulinBlock` is the Moore matrix of the restricted `dgBeta`
tuple. -/
theorem dgGabidulinBlock_submatrix_cols (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] {g r a h k : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) (e : Fin k → Fin r) :
    (dgGabidulinBlock K L x b i).submatrix id e =
      FiniteField.mooreMatrix K L (h + a - dgThreshold h a g) (fun l ↦ dgBeta K L x b i (e l)) :=
  rfl

/-- Canonical equivalence identifying the stacked row index type
`Fin (dgThreshold h a g - a) ⊕ Fin (h + a - dgThreshold h a g)` of $B_i$ with `Fin h`. -/
def dgGlobalRowEquiv (h a g : ℕ) :
    Fin (dgThreshold h a g - a) ⊕ Fin (h + a - dgThreshold h a g) ≃ Fin h :=
  finSumFinEquiv.trans (finCongr (dgThreshold_sub_add_sub h a g))

/-- Value of `dgGlobalRowEquiv` on the top Vandermonde block `Sum.inl l`. -/
@[simp, grind =]
theorem dgGlobalRowEquiv_apply_inl (h a g : ℕ) (l : Fin (dgThreshold h a g - a)) :
    (dgGlobalRowEquiv h a g (Sum.inl l) : ℕ) = l := by
  simp [dgGlobalRowEquiv]

/-- Value of `dgGlobalRowEquiv` on the bottom Gabidulin block `Sum.inr l`. -/
@[simp, grind =]
theorem dgGlobalRowEquiv_apply_inr (h a g : ℕ) (l : Fin (h + a - dgThreshold h a g)) :
    (dgGlobalRowEquiv h a g (Sum.inr l) : ℕ) = dgThreshold h a g - a + l := by
  simp [dgGlobalRowEquiv]

/-- The $h \times r$ global parity-check matrix $B_i$ over $L$ for group $i$, obtained by stacking
$V_{i, L}$ above $G_i$. -/
noncomputable def dgGlobalMatrix (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) :
    Matrix (Fin h) (Fin r) L :=
  (((dgVandermondeBlock K x i).map (algebraMap K L)).fromRows
    (dgGabidulinBlock K L x b i)).submatrix (dgGlobalRowEquiv h a g).symm id

/-- Definitional unfolding of `dgGlobalMatrix`. -/
theorem dgGlobalMatrix_def (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) :
    dgGlobalMatrix K L x b i =
      (((dgVandermondeBlock K x i).map (algebraMap K L)).fromRows
        (dgGabidulinBlock K L x b i)).submatrix (dgGlobalRowEquiv h a g).symm id :=
  rfl

/-- Top-block entry evaluation of `dgGlobalMatrix` along `dgGlobalRowEquiv h a g (Sum.inl l)`. -/
theorem dgGlobalMatrix_apply_inl (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    (i : Fin g) (l : Fin (dgThreshold h a g - a)) (j : Fin r) :
    dgGlobalMatrix K L x b i (dgGlobalRowEquiv h a g (Sum.inl l)) j =
      algebraMap K L (dgVandermondeBlock K x i l j) := by
  simp [dgGlobalMatrix]

/-- Bottom-block entry evaluation of `dgGlobalMatrix` along `dgGlobalRowEquiv h a g (Sum.inr l)`.
-/
theorem dgGlobalMatrix_apply_inr (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    (i : Fin g) (l : Fin (h + a - dgThreshold h a g)) (j : Fin r) :
    dgGlobalMatrix K L x b i (dgGlobalRowEquiv h a g (Sum.inr l)) j =
      dgGabidulinBlock K L x b i l j := by
  simp [dgGlobalMatrix]

/-- Reindexing the rows of `dgGlobalMatrix` by `dgGlobalRowEquiv` recovers the stacked block matrix
`fromRows (V_i.map (algebraMap K L)) G_i`. -/
theorem dgGlobalMatrix_submatrix_rowEquiv (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) :
    (dgGlobalMatrix K L x b i).submatrix (dgGlobalRowEquiv h a g) id =
      ((dgVandermondeBlock K x i).map (algebraMap K L)).fromRows
        (dgGabidulinBlock K L x b i) := by
  ext (l | l) j <;> simp [dgGlobalMatrix]

/-- Reindexing both the rows (by `dgGlobalRowEquiv`) and columns (by `e`) of `dgGlobalMatrix`
splits into stacked Vandermonde and Gabidulin column submatrices. -/
theorem dgGlobalMatrix_submatrix (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] {g r a h k : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) (i : Fin g) (e : Fin k → Fin r) :
    (dgGlobalMatrix K L x b i).submatrix (dgGlobalRowEquiv h a g) e =
      (((dgVandermondeBlock K x i).submatrix id e).map (algebraMap K L)).fromRows
        ((dgGabidulinBlock K L x b i).submatrix id e) := by
  ext (l | l) j <;> simp [dgGlobalMatrix]

/-- The full $(g a + h) \times (g r)$ parity-check matrix $H$ over $L$ of the Dhar–Gopi MR-LRC
construction. -/
noncomputable def dgParityCheckMatrix (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    Matrix ((Fin g × Fin a) ⊕ Fin h) (Fin g × Fin r) L :=
  CodingTheory.lrcParityCheckMatrix (dgLocalMatrixExt K L x) (dgGlobalMatrix K L x b)

/-- Definitional unfolding of `dgParityCheckMatrix`. -/
theorem dgParityCheckMatrix_def (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    dgParityCheckMatrix K L x b =
      CodingTheory.lrcParityCheckMatrix (dgLocalMatrixExt K L x) (dgGlobalMatrix K L x b) :=
  rfl

/-- The linear code $C \le L^{\mathrm{Fin}\,g \times \mathrm{Fin}\,r}$ checked by
`dgParityCheckMatrix K L x b`. -/
noncomputable def dgCode (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    TauCeti.LinearCode L (Fin g × Fin r) :=
  CodingTheory.lrcCode (dgLocalMatrixExt (a := a) K L x) (dgGlobalMatrix (h := h) K L x b)

/-- Definitional unfolding of `dgCode`. -/
theorem dgCode_def (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    dgCode K L x b =
      CodingTheory.lrcCode (dgLocalMatrixExt (a := a) K L x) (dgGlobalMatrix (h := h) K L x b) :=
  rfl

/-- `dgParityCheckMatrix K L x b` is a parity-check matrix for `dgCode K L x b`. -/
theorem isParityCheckMatrix_dgCode (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    (dgCode K L x b).IsParityCheckMatrix (dgParityCheckMatrix K L x b) :=
  CodingTheory.isParityCheckMatrix_lrcCode
    (dgLocalMatrixExt (a := a) K L x) (dgGlobalMatrix (h := h) K L x b)

/-- Syndrome membership characterization of `dgCode K L x b`. -/
@[simp, grind =]
theorem mem_dgCode_iff (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} {x : Fin g × Fin r ↪ K}
    {b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L} {c : Fin g × Fin r → L} :
    c ∈ dgCode K L x b ↔
      (∀ i : Fin g, dgLocalMatrixExt (a := a) K L x i *ᵥ (fun j ↦ c (i, j)) = 0) ∧
        ∑ i : Fin g, dgGlobalMatrix (h := h) K L x b i *ᵥ (fun j ↦ c (i, j)) = 0 :=
  CodingTheory.mem_lrcCode_iff

end Construction

/-! ### 3. Foundational Linear-Algebraic and Combinatorial Lemmas -/

section FoundationalLemmas

/-- Parity-check column-independence characterization of block-structured MR-LRCs: local and
global parity-check matrices `(A, B)` form a block-structured MR-LRC if and only if every `a`
columns of each local matrix `A i` are linearly independent and the columns of
`CodingTheory.lrcParityCheckMatrix A B` indexed by any local erasure pattern `E` of size `g * a + h`
are linearly independent. -/
theorem prop_parity {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    CodingTheory.IsBlockMRLRC A B ↔
      (∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
        LinearIndependent F (fun j : S ↦ (A i).col j)) ∧
      (∀ E : Finset (Fin g × Fin r), CodingTheory.IsLocalErasureFinset g r a h E →
        LinearIndependent F (fun e : E ↦ (CodingTheory.lrcParityCheckMatrix A B).col e)) :=
  CodingTheory.isBlockMRLRC_iff_finset A B

/-- Rectangular Moore matrix column independence: if `n ≤ m` and `β : Fin n → L` is linearly
independent over the finite field `K`, then the `m × n` Moore matrix
`FiniteField.mooreMatrix K L m β` has `L`-linearly independent columns. -/
theorem lem_gabidulin {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {n m : ℕ} (hnm : n ≤ m) {β : Fin n → L} (hβ : LinearIndependent K β) :
    LinearIndependent L (FiniteField.mooreMatrix K L m β).col :=
  FiniteField.linearIndependent_col_mooreMatrix hnm hβ

/-- Schur-complement right column-operation identity: when the top-left square block `A` is
invertible, right multiplication by the unit upper block-triangular matrix
`Matrix.fromBlocks 1 (-A⁻¹ * B) 0 1` eliminates `B` and replaces `D` by the Schur complement
`D - C * A⁻¹ * B`. -/
theorem lem_schur_mul {l m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix l m R} {D : Matrix l n R}
    (hA : IsUnit A) :
    Matrix.fromBlocks A B C D * Matrix.fromBlocks 1 (-A⁻¹ * B) 0 1 =
      Matrix.fromBlocks A 0 C (D - C * A⁻¹ * B) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · rw [← Matrix.mul_assoc, Matrix.mul_neg, Matrix.mul_nonsing_inv A hAdet,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, neg_add_cancel]
  · simp
  · rw [← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      add_comm, ← sub_eq_add_neg]

/-- Square block-matrix invertibility via the Schur complement: when `A` is invertible,
`Matrix.fromBlocks A B C D` is invertible if and only if `D - C * A⁻¹ * B` is invertible. -/
theorem isUnit_fromBlocks_iff_of_isUnit {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsUnit A) :
    IsUnit (Matrix.fromBlocks A B C D) ↔ IsUnit (D - C * A⁻¹ * B) := by
  cases hA.nonempty_invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Any square power matrix `Matrix.of fun (l : Fin k) (j : Fin k) ↦ v j ^ (l : ℕ)` over a field
`R` associated to an injective tuple `v : Fin k → R` is invertible. -/
theorem isUnit_pow_matrix_of_injective {R : Type*} [Field R] {k : ℕ}
    {v : Fin k → R} (hv : Function.Injective v) :
    IsUnit (Matrix.of fun (l : Fin k) (j : Fin k) ↦ v j ^ (l : ℕ)) := by
  have heq : (Matrix.of fun (l : Fin k) (j : Fin k) ↦ v j ^ (l : ℕ)) =
      (Matrix.vandermonde v)ᵀ := by
    ext l j
    rfl
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]
  exact hv

/-- Every $a \times a$ column submatrix of the local parity-check matrix `dgLocalMatrix K x i` is
invertible over `K`. -/
theorem isUnit_dgLocalMatrix_submatrix {K : Type*} [Field K] {g r a : ℕ}
    (x : Fin g × Fin r ↪ K) (i : Fin g) {S : Finset (Fin r)} (eS : Fin a ≃ S) :
    IsUnit ((dgLocalMatrix (a := a) K x i).submatrix id (fun l ↦ (eS l).1)) := by
  have hv : Function.Injective (fun l : Fin a ↦ x (i, (eS l).1)) := by
    intro l₁ l₂ hEq
    exact eS.injective (Subtype.ext (Prod.mk.inj (x.injective hEq)).2)
  exact isUnit_pow_matrix_of_injective hv

/-- Every $a \times a$ column submatrix of the extended local parity-check matrix
`dgLocalMatrixExt K L x i` is invertible over `L`. -/
theorem isUnit_dgLocalMatrixExt_submatrix {K L : Type*} [Field K] [Field L] [Algebra K L]
    {g r a : ℕ} (x : Fin g × Fin r ↪ K) (i : Fin g) {S : Finset (Fin r)} (eS : Fin a ≃ S) :
    IsUnit ((dgLocalMatrixExt (a := a) K L x i).submatrix id (fun l ↦ (eS l).1)) := by
  have hv : Function.Injective (fun l : Fin a ↦ algebraMap K L (x (i, (eS l).1))) := by
    intro l₁ l₂ hEq
    exact eS.injective (Subtype.ext (Prod.mk.inj (x.injective ((algebraMap K L).injective hEq))).2)
  have heq : (dgLocalMatrixExt (a := a) K L x i).submatrix id (fun l ↦ (eS l).1) =
      Matrix.of fun (l : Fin a) (j : Fin a) ↦ (algebraMap K L (x (i, (eS j).1))) ^ (l : ℕ) := by
    ext l j
    simp
  rw [heq]
  exact isUnit_pow_matrix_of_injective hv

/-- Pigeonhole lemma for local erasure patterns: whenever `1 ≤ g` and `E` is a local erasure
pattern of size `g * a + h`, at least one local group `i₀ : Fin g` contains at least
`dgThreshold h a g = a + ⌈h / g⌉` erased coordinates. -/
theorem exists_group_card_dgThreshold_le {g r a h : ℕ} (hg : 1 ≤ g)
    {E : Finset (Fin g × Fin r)} (hE : CodingTheory.IsLocalErasureFinset g r a h E) :
    ∃ i₀ : Fin g, dgThreshold h a g ≤ (Finset.univ.filter fun j : Fin r ↦ (i₀, j) ∈ E).card := by
  classical
  have hsum :
      ∑ i : Fin g, (Finset.univ.filter fun j : Fin r ↦ (i, j) ∈ E).card = E.card := by
    have hcard : E.card = ∑ p : Fin g × Fin r, if p ∈ E then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp
    rw [hcard, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  by_contra! hlt
  have ht_pos : 1 ≤ dgThreshold h a g := by
    have h0 := hlt ⟨0, hg⟩
    omega
  have hle_sum : E.card ≤ g * (dgThreshold h a g - 1) := by
    rw [← hsum]
    calc
      ∑ i : Fin g, (Finset.univ.filter fun j : Fin r ↦ (i, j) ∈ E).card ≤
          ∑ _i : Fin g, (dgThreshold h a g - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hlt i
        omega
      _ = g * (dgThreshold h a g - 1) := by simp
  rw [hE.1, dgThreshold_eq_add_div hg] at hle_sum
  set c : ℕ := (h + g - 1) / g
  rcases Nat.eq_zero_or_pos c with hc0 | hc1
  · have hlt_g : h + g - 1 < g := by
      rcases Nat.div_eq_zero_iff.mp hc0 with hg0 | hlt_g
      · omega
      · exact hlt_g
    have hh0 : h = 0 := by omega
    rw [dgThreshold_eq_add_div hg] at ht_pos
    have ha_pos : 1 ≤ a := by omega
    have hga : g * (a - 1) + g = g * a := by
      have ha1 : (a - 1) + 1 = a := Nat.sub_add_cancel ha_pos
      calc
        g * (a - 1) + g = g * ((a - 1) + 1) := by ring
        _ = g * a := by rw [ha1]
    rw [hh0, hc0] at hle_sum
    simp only [add_zero] at hle_sum
    omega
  · have hmul_div : g * c ≤ h + g - 1 := Nat.mul_div_le (h + g - 1) g
    have hga : g * (a + c - 1) + g = g * a + g * c := by
      have hac : (a + c - 1) + 1 = a + c := by omega
      calc
        g * (a + c - 1) + g = g * ((a + c - 1) + 1) := by ring
        _ = g * (a + c) := by rw [hac]
        _ = g * a + g * c := by ring
    omega

end FoundationalLemmas

/-! ### 4. Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Non-vacuity witness on $(n = 6, r = 3, h = 2, a = 1, g = 2)$ over $\mathbb{F}_7$ and a
quadratic extension $L / \mathbb{F}_7$: the construction parameters evaluate to $t = 2$, $m = 2$,
$m' = 2$, and the evaluation-point embedding, basis, parity-check matrix, and linear code are all
inhabited. -/
theorem exists_dgCode_benchmark_witness :
    dgThreshold 2 1 2 = 2 ∧
      dgExtDeg 2 1 2 = 2 ∧
      dgEffectiveDeg 2 1 2 = 2 ∧
      ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Field L) (_ : Fintype L)
        (_ : Algebra K L) (x : Fin 2 × Fin 3 ↪ K)
        (b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) K L),
        Fintype.card K = 7 ∧
          (dgCode K L x b).IsParityCheckMatrix (dgParityCheckMatrix K L x b) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : dgThreshold 2 1 2 = 2 := by
    rw [dgThreshold_eq_add_div (by omega)]
  have hm : dgExtDeg 2 1 2 = 2 := by
    rw [dgExtDeg_def, ht]
  have hm' : dgEffectiveDeg 2 1 2 = 2 := by
    rw [dgEffectiveDeg_def, hm]
    norm_num
  obtain ⟨L, instF, instFT, instA, hdeg⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 7) (one_le_dgEffectiveDeg 2 1 2)
  let b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) (ZMod 7) L :=
    Module.finBasisOfFinrankEq (ZMod 7) L hdeg
  let f : Fin 2 × Fin 3 → ZMod 7 := fun p ↦ ((3 * (p.1 : ℕ) + (p.2 : ℕ) : ℕ) : ZMod 7)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    have hz : ((3 * (p₁.1 : ℕ) + (p₁.2 : ℕ) : ℕ) : ZMod 7).val =
        ((3 * (p₂.1 : ℕ) + (p₂.2 : ℕ) : ℕ) : ZMod 7).val :=
      congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let x : Fin 2 × Fin 3 ↪ ZMod 7 := ⟨f, hf_inj⟩
  exact ⟨ht, hm, hm', ZMod 7, L, inferInstance, inferInstance, instF, instFT, instA, x, b,
    ZMod.card 7, isParityCheckMatrix_dgCode (ZMod 7) L x b⟩

end BenchmarkWitness

end Papers.arxiv_2212_12123
