module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Jing Ma, Feng Wang, Xian-Yuan Wu,
   Kai-Yuan Cai, "Minimal Joint Entropy and Order-Preserving Couplings", arXiv:2206.03676 (v1),
   https://arxiv.org/abs/2206.03676. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2206_03676.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Local 2x2 Entropy Optimization Lemmas

This module formalizes the binary negative entropy function and the 2x2 local entropy
optimization transformation together with its monotonicity and strict monotonicity results.

## Main declarations

* `binaryNegEntropy`: the binary negative entropy `h_c(x) = x * log x + (c - x) * log (c - x)`.
* `strictConvexOn_binaryNegEntropy`: strict convexity of `binaryNegEntropy c` on `[0, c]`.
* `sSup_binaryNegEntropy_Icc` and `sSup_binaryNegEntropy_Icc_eq_ite`: interval maximum formula.
* `localOpt2x2`: the 2x2 local mass-shifting transformation preserving row and column sums.
* `entropy_localOpt2x2_le_of_diagDom` and `entropy_localOpt2x2_lt_of_diagDom`: entropy reduction
  under diagonal entry dominance.
* `entropy_localOpt2x2_le_of_marginalOrdered`: entropy reduction under marginal ordering.

## Source correspondence

Formalizes Section 2 of `arXiv:2206.03676v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2206_03676

section BinaryNegEntropy

/-- Binary negative entropy `h_c(x) = x * log x + (c - x) * log (c - x)` for total mass `c`
and component `x`. -/
@[nolint defsWithUnderscore]
def binaryNegEntropy (c x : ℝ) : ℝ :=
  x * Real.log x + (c - x) * Real.log (c - x)

/-- Unfolding identity for `binaryNegEntropy`. -/
theorem binaryNegEntropy_def (c x : ℝ) :
    binaryNegEntropy c x = x * Real.log x + (c - x) * Real.log (c - x) := by rfl

/-- Symmetry of binary negative entropy around `c / 2`. -/
theorem binaryNegEntropy_symm (c x : ℝ) :
    binaryNegEntropy c (c - x) = binaryNegEntropy c x := by
  rw [binaryNegEntropy_def, binaryNegEntropy_def, sub_sub_cancel, add_comm]

/-- Strict convexity of `binaryNegEntropy c` on `[0, c]`. -/
theorem strictConvexOn_binaryNegEntropy (c : ℝ) :
    StrictConvexOn ℝ (Set.Icc 0 c) (binaryNegEntropy c) := by
  refine ⟨convex_Icc 0 c, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 : (a * x + b * y) * Real.log (a * x + b * y) <
      a * (x * Real.log x) + b * (y * Real.log y) := by
    simpa only [smul_eq_mul] using
      Real.strictConvexOn_mul_log.2 hx.1 hy.1 hxy ha hb hab
  have hcx : c - x ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2
  have hcy : c - y ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2
  have hcxy : c - x ≠ c - y := fun h => hxy (by linarith)
  have hcomb : a * (c - x) + b * (c - y) = c - (a * x + b * y) := by
    calc
      a * (c - x) + b * (c - y) = (a + b) * c - (a * x + b * y) := by ring
      _ = c - (a * x + b * y) := by rw [hab, one_mul]
  have h2 : (c - (a * x + b * y)) * Real.log (c - (a * x + b * y)) <
      a * ((c - x) * Real.log (c - x)) + b * ((c - y) * Real.log (c - y)) := by
    simpa only [smul_eq_mul, hcomb] using
      Real.strictConvexOn_mul_log.2 hcx hcy hcxy ha hb hab
  simp only [binaryNegEntropy, smul_eq_mul]
  linarith

private lemma strictConvexOn_Icc_lt_max {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConvexOn ℝ s f) {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hax : a < x) (hxb : x < b) : f x < max (f a) (f b) := by
  have hab : a < b := hax.trans hxb
  have hba : 0 < b - a := sub_pos.mpr hab
  set t₁ : ℝ := (b - x) / (b - a)
  set t₂ : ℝ := (x - a) / (b - a)
  have ht₁ : 0 < t₁ := div_pos (sub_pos.mpr hxb) hba
  have ht₂ : 0 < t₂ := div_pos (sub_pos.mpr hax) hba
  have ht₁₂ : t₁ + t₂ = 1 := by
    dsimp only [t₁, t₂]
    rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hx_eq : t₁ * a + t₂ * b = x := by
    dsimp only [t₁, t₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : (b - x) * a + (x - a) * b = x * (b - a) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hba.ne']
  have hlt : f x < t₁ * f a + t₂ * f b := by
    have h := hf.2 ha hb hab.ne ht₁ ht₂ ht₁₂
    simpa only [smul_eq_mul, hx_eq] using h
  set M : ℝ := max (f a) (f b)
  have hle : t₁ * f a + t₂ * f b ≤ M := by
    calc
      t₁ * f a + t₂ * f b ≤ t₁ * M + t₂ * M :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₂.le)
      _ = (t₁ + t₂) * M := by ring
      _ = M := by rw [ht₁₂, one_mul]
  exact hlt.trans_le hle

private lemma strictConvexOn_Icc_le_max {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConvexOn ℝ s f) {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hx : x ∈ Set.Icc a b) : f x ≤ max (f a) (f b) := by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact le_max_left _ _
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact le_max_right _ _
  exact (strictConvexOn_Icc_lt_max hf ha hb hax hxb).le

/-- Supremum of `binaryNegEntropy c` over `[a, b] ⊆ [0, c]` equals the maximum of its
endpoint values. -/
theorem sSup_binaryNegEntropy_Icc {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    sSup (binaryNegEntropy c '' Set.Icc a b) =
      max (binaryNegEntropy c a) (binaryNegEntropy c b) := by
  have has : a ∈ Set.Icc 0 c := ⟨ha, hab.trans hbc⟩
  have hbs : b ∈ Set.Icc 0 c := ⟨ha.trans hab, hbc⟩
  have hmem : ∀ x ∈ Set.Icc a b,
      binaryNegEntropy c x ≤ max (binaryNegEntropy c a) (binaryNegEntropy c b) :=
    fun x hx => strictConvexOn_Icc_le_max (strictConvexOn_binaryNegEntropy c) has hbs hx
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨binaryNegEntropy c a, a, ⟨le_rfl, hab⟩, rfl⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    exact hmem x hx
  · refine le_csSup ⟨max (binaryNegEntropy c a) (binaryNegEntropy c b), ?_⟩ ?_
    · rintro y ⟨x, hx, rfl⟩
      exact hmem x hx
    · rcases le_total (binaryNegEntropy c a) (binaryNegEntropy c b) with h | h
      · rw [max_eq_right h]
        exact ⟨b, ⟨hab, le_rfl⟩, rfl⟩
      · rw [max_eq_left h]
        exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩

/-- Strict comparison for `binaryNegEntropy` when `a < b` and `a + b < c`. -/
theorem binaryNegEntropy_lt_of_add_lt {c a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c)
    (hsum : a + b < c) : binaryNegEntropy c b < binaryNegEntropy c a := by
  have has : a ∈ Set.Icc 0 c := ⟨ha, hab.le.trans hbc⟩
  have hcas : c - a ∈ Set.Icc 0 c := ⟨sub_nonneg.mpr (hab.le.trans hbc), sub_le_self c ha⟩
  have hlt := strictConvexOn_Icc_lt_max (strictConvexOn_binaryNegEntropy c) has hcas hab
    (by linarith)
  rwa [binaryNegEntropy_symm, max_self] at hlt

/-- Strict comparison for `binaryNegEntropy` when `a < b` and `c < a + b`. -/
theorem binaryNegEntropy_lt_of_lt_add {c a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c)
    (hsum : c < a + b) : binaryNegEntropy c a < binaryNegEntropy c b := by
  have hcbs : c - b ∈ Set.Icc 0 c := ⟨sub_nonneg.mpr hbc, sub_le_self c (ha.trans hab.le)⟩
  have hbs : b ∈ Set.Icc 0 c := ⟨ha.trans hab.le, hbc⟩
  have hlt := strictConvexOn_Icc_lt_max (strictConvexOn_binaryNegEntropy c) hcbs hbs
    (by linarith) hab
  rwa [binaryNegEntropy_symm, max_self] at hlt

/-- Weak comparison for `binaryNegEntropy` when `a ≤ b` and `a + b ≤ c`. -/
theorem binaryNegEntropy_le_of_add_le {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a + b ≤ c) : binaryNegEntropy c b ≤ binaryNegEntropy c a := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  rcases hsum.eq_or_lt with heq | hlt
  · have hb : b = c - a := by linarith
    rw [hb, binaryNegEntropy_symm]
  · exact (binaryNegEntropy_lt_of_add_lt ha hab_lt hbc hlt).le

/-- Weak comparison for `binaryNegEntropy` when `a ≤ b` and `c ≤ a + b`. -/
theorem binaryNegEntropy_le_of_le_add {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : c ≤ a + b) : binaryNegEntropy c a ≤ binaryNegEntropy c b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  rcases hsum.eq_or_lt with heq | hlt
  · have ha' : a = c - b := by linarith
    rw [ha', binaryNegEntropy_symm]
  · exact (binaryNegEntropy_lt_of_lt_add ha hab_lt hbc hlt).le

/-- Conditional expression for the maximum of `binaryNegEntropy c` at the endpoints of
`[a, b] ⊆ [0, c]`. -/
theorem max_binaryNegEntropy_eq_ite {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    max (binaryNegEntropy c a) (binaryNegEntropy c b) =
      if a ≤ c - b then binaryNegEntropy c a else binaryNegEntropy c b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · split_ifs <;> exact max_self _
  · split_ifs with h
    · exact max_eq_left (binaryNegEntropy_le_of_add_le ha hab_lt.le hbc (by linarith))
    · exact max_eq_right (binaryNegEntropy_lt_of_lt_add ha hab_lt hbc (by linarith)).le

/-- Conditional formula for the supremum of `binaryNegEntropy c` over `[a, b] ⊆ [0, c]`. -/
theorem sSup_binaryNegEntropy_Icc_eq_ite {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    sSup (binaryNegEntropy c '' Set.Icc a b) =
      if a ≤ c - b then binaryNegEntropy c a else binaryNegEntropy c b := by
  rw [sSup_binaryNegEntropy_Icc ha hab hbc, max_binaryNegEntropy_eq_ite ha hab hbc]

end BinaryNegEntropy

section MatrixEntropyAndLocalOpt

/-- Row-wise decomposition of `matrixNegEntropy` on `2 × 2` matrices in terms of
`binaryNegEntropy`. -/
theorem matrixNegEntropy_eq_row_sum (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixNegEntropy A =
      binaryNegEntropy (A 0 0 + A 0 1) (A 0 0) +
        binaryNegEntropy (A 1 0 + A 1 1) (A 1 0) := by
  simp only [matrixNegEntropy_def, binaryNegEntropy_def, Fin.sum_univ_two, add_sub_cancel_left]

/-- Column-wise decomposition of `matrixNegEntropy` on `2 × 2` matrices in terms of
`binaryNegEntropy`. -/
theorem matrixNegEntropy_eq_col_sum (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixNegEntropy A =
      binaryNegEntropy (A 0 0 + A 1 0) (A 0 0) +
        binaryNegEntropy (A 0 1 + A 1 1) (A 0 1) := by
  simp only [matrixNegEntropy_def, binaryNegEntropy_def, Fin.sum_univ_two, add_sub_cancel_left]
  ring

/-- Invariance of `matrixNegEntropy` under matrix transposition. -/
theorem matrixNegEntropy_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixNegEntropy Aᵀ = matrixNegEntropy A := by
  simp only [matrixNegEntropy_def, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Invariance of `matrixEntropy` under matrix transposition. -/
@[simp]
theorem matrixEntropy_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntropy Aᵀ = matrixEntropy A := by
  simp only [matrixEntropy_def, matrixNegEntropy_transpose]

/-- The `2 × 2` local entropy optimization transformation, shifting mass `b = min (A 0 1) (A 1 0)`
from `(0, 1)` and `(1, 0)` onto `(0, 0)` and `(1, 1)` while preserving all row and column
sums. -/
@[nolint defsWithUnderscore]
def localOpt2x2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := min (A 0 1) (A 1 0)
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => A 0 0 + b
    | 0, 1 => A 0 1 - b
    | 1, 0 => A 1 0 - b
    | 1, 1 => A 1 1 + b

@[simp]
theorem localOpt2x2_zero_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    localOpt2x2 A 0 0 = A 0 0 + min (A 0 1) (A 1 0) := by rfl

@[simp]
theorem localOpt2x2_zero_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    localOpt2x2 A 0 1 = A 0 1 - min (A 0 1) (A 1 0) := by rfl

@[simp]
theorem localOpt2x2_one_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    localOpt2x2 A 1 0 = A 1 0 - min (A 0 1) (A 1 0) := by rfl

@[simp]
theorem localOpt2x2_one_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    localOpt2x2 A 1 1 = A 1 1 + min (A 0 1) (A 1 0) := by rfl

/-- Nonnegativity preservation under `localOpt2x2`. -/
theorem localOpt2x2_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ localOpt2x2 A i j := by
  intro i j
  have hb0 : 0 ≤ min (A 0 1) (A 1 0) := le_min (hA 0 1) (hA 1 0)
  fin_cases i <;> fin_cases j
  · exact add_nonneg (hA 0 0) hb0
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact add_nonneg (hA 1 1) hb0

/-- Row-sum invariance under `localOpt2x2`. -/
theorem localOpt2x2_row_sum (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    ∑ j : Fin 2, localOpt2x2 A i j = ∑ j : Fin 2, A i j := by
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Column-sum invariance under `localOpt2x2`. -/
theorem localOpt2x2_col_sum (A : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    ∑ i : Fin 2, localOpt2x2 A i j = ∑ i : Fin 2, A i j := by
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- Fixed-point property of `localOpt2x2` when the minimum off-diagonal entry is zero. -/
theorem localOpt2x2_eq_self_of_min_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : min (A 0 1) (A 1 0) = 0) : localOpt2x2 A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb]

/-- Commutativity of `localOpt2x2` with matrix transposition. -/
theorem localOpt2x2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    localOpt2x2 Aᵀ = (localOpt2x2 A)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [min_comm]

/-- Commutativity of `localOpt2x2` with simultaneous swap of the two rows and columns. -/
theorem localOpt2x2_submatrix_swap (A : Matrix (Fin 2) (Fin 2) ℝ) :
    localOpt2x2 (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) =
      (localOpt2x2 A).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [min_comm]

end MatrixEntropyAndLocalOpt

section DiagDomOptimization

/-- Diagonal entry dominance on a `2 × 2` real matrix: the maximum off-diagonal entry is at
most the maximum diagonal entry. -/
@[nolint defsWithUnderscore]
def IsDiagDom2x2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  max (A 0 1) (A 1 0) ≤ max (A 0 0) (A 1 1)

/-- Unfolding identity for `IsDiagDom2x2`. -/
theorem IsDiagDom2x2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiagDom2x2 A = (max (A 0 1) (A 1 0) ≤ max (A 0 0) (A 1 1)) := by rfl

@[simp]
theorem IsDiagDom2x2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiagDom2x2 A ↔ max (A 0 1) (A 1 0) ≤ max (A 0 0) (A 1 1) := Iff.rfl

/-- Strict entropy reduction under `localOpt2x2` for a nonnegative `2 × 2` matrix with
diagonal dominance and strictly positive off-diagonal entries. -/
theorem entropy_localOpt2x2_lt_of_diagDom {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdom : max (A 0 1) (A 1 0) ≤ max (A 0 0) (A 1 1))
    (hb : 0 < min (A 0 1) (A 1 0)) :
    matrixEntropy (localOpt2x2 A) < matrixEntropy A := by
  wlog hdiag : A 1 1 ≤ A 0 0 generalizing A
  · have hdiag' : A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 1 1 ≤
        A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 0 0 := by
      simp only [Matrix.submatrix_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      linarith
    have hA' : ∀ i j, 0 ≤ A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) i j :=
      fun i j => hA _ _
    have hdom' : max (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 0 1)
        (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 1 0) ≤
        max (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 0 0)
        (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 1 1) := by
      simpa only [Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        max_comm (A 1 0) (A 0 1), max_comm (A 1 1) (A 0 0)] using hdom
    have hb' : 0 < min (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 0 1)
        (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) 1 0) := by
      simpa only [Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        min_comm (A 1 0) (A 0 1)] using hb
    have hlt := this hA' hdom' hb' hdiag'
    rwa [localOpt2x2_submatrix_swap, matrixEntropy_submatrix_perm,
      matrixEntropy_submatrix_perm] at hlt
  wlog hoff : A 0 1 ≤ A 1 0 generalizing A
  · have hoff' : Aᵀ 0 1 ≤ Aᵀ 1 0 := by
      simp only [Matrix.transpose_apply]
      linarith
    have hdiag' : Aᵀ 1 1 ≤ Aᵀ 0 0 := hdiag
    have hA' : ∀ i j, 0 ≤ Aᵀ i j := fun i j => hA j i
    have hdom' : max (Aᵀ 0 1) (Aᵀ 1 0) ≤ max (Aᵀ 0 0) (Aᵀ 1 1) := by
      simpa only [Matrix.transpose_apply, max_comm (A 1 0) (A 0 1)] using hdom
    have hb' : 0 < min (Aᵀ 0 1) (Aᵀ 1 0) := by
      simpa only [Matrix.transpose_apply, min_comm (A 1 0) (A 0 1)] using hb
    have hlt := this hA' hdom' hb' hdiag' hoff'
    rwa [localOpt2x2_transpose, matrixEntropy_transpose, matrixEntropy_transpose] at hlt
  have hb_eq : min (A 0 1) (A 1 0) = A 0 1 := min_eq_left hoff
  have ha01_pos : 0 < A 0 1 := by rwa [hb_eq] at hb
  have ha10_le : A 1 0 ≤ A 0 0 := by
    have h1 := (le_max_right (A 0 1) (A 1 0)).trans hdom
    rwa [max_eq_left hdiag] at h1
  set c₀ := A 0 0 + A 1 0
  set c₁ := A 0 1 + A 1 1
  have hnegA : matrixNegEntropy A =
      binaryNegEntropy c₀ (A 0 0) + binaryNegEntropy c₁ (A 0 1) :=
    matrixNegEntropy_eq_col_sum A
  have hnegA' : matrixNegEntropy (localOpt2x2 A) =
      binaryNegEntropy c₀ (A 0 0 + A 0 1) + binaryNegEntropy c₁ 0 := by
    rw [matrixNegEntropy_eq_col_sum]
    simp only [localOpt2x2_zero_zero, localOpt2x2_zero_one, localOpt2x2_one_zero,
      localOpt2x2_one_one, hb_eq, sub_self, zero_add]
    have hc₀ : (A 0 0 + A 0 1) + (A 1 0 - A 0 1) = c₀ := by ring
    have hc₁ : A 1 1 + A 0 1 = c₁ := by ring
    rw [hc₀, hc₁]
  have h0 : binaryNegEntropy c₀ (A 0 0) < binaryNegEntropy c₀ (A 0 0 + A 0 1) :=
    binaryNegEntropy_lt_of_lt_add (hA 0 0) (lt_add_of_pos_right _ ha01_pos)
      (by linarith) (by linarith)
  have h1 : binaryNegEntropy c₁ (A 0 1) ≤ binaryNegEntropy c₁ 0 :=
    binaryNegEntropy_le_of_add_le le_rfl (hA 0 1) (le_add_of_nonneg_right (hA 1 1))
      (by linarith [hA 1 1])
  rw [matrixEntropy_def, matrixEntropy_def, neg_lt_neg_iff, hnegA, hnegA']
  exact add_lt_add_of_lt_of_le h0 h1

/-- Weak entropy reduction under `localOpt2x2` for a nonnegative `2 × 2` matrix with
diagonal dominance. -/
theorem entropy_localOpt2x2_le_of_diagDom {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdom : max (A 0 1) (A 1 0) ≤ max (A 0 0) (A 1 1)) :
    matrixEntropy (localOpt2x2 A) ≤ matrixEntropy A := by
  have hb0 : 0 ≤ min (A 0 1) (A 1 0) := le_min (hA 0 1) (hA 1 0)
  rcases hb0.eq_or_lt with hbeq | hbpos
  · rw [localOpt2x2_eq_self_of_min_eq_zero hbeq.symm]
  · exact (entropy_localOpt2x2_lt_of_diagDom hA hdom hbpos).le

end DiagDomOptimization

section MarginalOrderedOptimization

/-- Marginal ordering condition on a `2 × 2` real matrix `A`: the first row sum dominates the
second row sum, the first column sum dominates the second column sum, and the first row sum
dominates the first column sum. -/
@[nolint defsWithUnderscore]
def IsMarginalOrdered2x2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A 1 0 + A 1 1 ≤ A 0 0 + A 0 1 ∧
    A 0 1 + A 1 1 ≤ A 0 0 + A 1 0 ∧
    A 0 0 + A 1 0 ≤ A 0 0 + A 0 1

/-- Unfolding identity for `IsMarginalOrdered2x2`. -/
theorem IsMarginalOrdered2x2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMarginalOrdered2x2 A =
      (A 1 0 + A 1 1 ≤ A 0 0 + A 0 1 ∧
        A 0 1 + A 1 1 ≤ A 0 0 + A 1 0 ∧
        A 0 0 + A 1 0 ≤ A 0 0 + A 0 1) := by rfl

theorem IsMarginalOrdered2x2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMarginalOrdered2x2 A ↔
      A 1 0 + A 1 1 ≤ A 0 0 + A 0 1 ∧
        A 0 1 + A 1 1 ≤ A 0 0 + A 1 0 ∧
        A 0 0 + A 1 0 ≤ A 0 0 + A 0 1 := Iff.rfl

/-- Under marginal ordering, `localOpt2x2 A` zeroes out the `(1, 0)` entry. -/
theorem localOpt2x2_one_zero_eq_zero_of_marginalOrdered {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hord : IsMarginalOrdered2x2 A) : localOpt2x2 A 1 0 = 0 := by
  have ha10_le : A 1 0 ≤ A 0 1 := by linarith [hord.2.2]
  simp [min_eq_right ha10_le]

/-- Weak entropy reduction under `localOpt2x2` for a nonnegative `2 × 2` matrix satisfying the
marginal ordering condition. -/
theorem entropy_localOpt2x2_le_of_marginalOrdered {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hord : IsMarginalOrdered2x2 A) :
    matrixEntropy (localOpt2x2 A) ≤ matrixEntropy A := by
  have ha10_le : A 1 0 ≤ A 0 1 := by linarith [hord.2.2]
  have hb_eq : min (A 0 1) (A 1 0) = A 1 0 := min_eq_right ha10_le
  set r₀ := A 0 0 + A 0 1
  set r₁ := A 1 0 + A 1 1
  set c₀ := A 0 0 + A 1 0
  have hnegA : matrixNegEntropy A =
      binaryNegEntropy r₀ (A 0 0) + binaryNegEntropy r₁ (A 1 0) :=
    matrixNegEntropy_eq_row_sum A
  have hnegA' : matrixNegEntropy (localOpt2x2 A) =
      binaryNegEntropy r₀ c₀ + binaryNegEntropy r₁ 0 := by
    rw [matrixNegEntropy_eq_row_sum]
    simp only [localOpt2x2_zero_zero, localOpt2x2_zero_one, localOpt2x2_one_zero,
      localOpt2x2_one_one, hb_eq, sub_self, zero_add]
    have hr₀ : (A 0 0 + A 1 0) + (A 0 1 - A 1 0) = r₀ := by ring
    have hr₁ : A 1 1 + A 1 0 = r₁ := by ring
    rw [hr₀, hr₁]
  have h0 : binaryNegEntropy r₀ (A 0 0) ≤ binaryNegEntropy r₀ c₀ :=
    binaryNegEntropy_le_of_le_add (hA 0 0) (le_add_of_nonneg_right (hA 1 0)) hord.2.2
      (by linarith [hord.2.1, hA 1 1])
  have h1 : binaryNegEntropy r₁ (A 1 0) ≤ binaryNegEntropy r₁ 0 :=
    binaryNegEntropy_le_of_add_le le_rfl (hA 1 0) (le_add_of_nonneg_right (hA 1 1))
      (by linarith [hA 1 1])
  rw [matrixEntropy_def, matrixEntropy_def, neg_le_neg_iff, hnegA, hnegA']
  exact add_le_add h0 h1

end MarginalOrderedOptimization

end Papers.arxiv_2206_03676
