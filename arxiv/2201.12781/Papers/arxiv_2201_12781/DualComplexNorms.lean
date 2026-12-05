module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Analysis.StarAlgebra.FordSqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Total Order, Dual Square Root, Dual Complex Magnitude, and Dual Complex Vector `2`-Norm

This module formalizes Section 2 of Qi, Alexander, Chen, Ling, and Luo (`arXiv:2201.12781v1`) on
real dual numbers `ℝ[ε]`, dual complex numbers `ℂ[ε]`, and finite-dimensional dual complex vectors
`n → ℂ[ε]`:

1. **Real dual numbers (`ℝ[ε]`)**: appreciable and infinitesimal predicates (`IsAppreciable`,
   `IsInfinitesimal`), the Qi–Ling–Yan lexicographic total order (`LinearOrder ℝ[ε]`,
   `IsOrderedCancelAddMonoid ℝ[ε]`, `ZeroLEOneClass ℝ[ε]`, `IsOrderedRing ℝ[ε]` as `scoped`
   instances), order-algebra monotonicity and square-reflection laws, and the dual square root
   `dualSqrt`.
2. **Dual complex numbers (`ℂ[ε]`)**: canonical `ℝ`-algebra embedding `ofReal : ℝ[ε] →ₐ[ℝ] ℂ[ε]`,
   self-adjointness characterization `star q = q ↔ q ∈ Set.range ofReal`, Hermitian norm-square
   identity `q * star q = ofReal (dualAbs q ^ 2)`, and the `ℝ[ε]`-valued magnitude `dualAbs`
   satisfying nonnegativity, definiteness, conjugation invariance, multiplicativity, and the
   triangle inequality.
3. **Dual complex vectors (`n → ℂ[ε]`)**: appreciable and infinitesimal vector predicates
   (`IsAppreciableVec`, `IsInfinitesimalVec`), the `ℝ[ε]`-valued `2`-norm `dualVecNorm`, unit dual
   vectors (`IsUnitDualVec`), orthonormal dual bases (`IsOrthonormalDualBasis`), positive
   definiteness, `ℂ[ε]`-homogeneity, Dual Cauchy–Schwarz, the vector triangle inequality, and
   monotonicity on nonnegative real dual vectors.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* `IsAppreciable`, `IsInfinitesimal`, `not_isAppreciable_iff_isInfinitesimal`,
  `not_isInfinitesimal_iff_isAppreciable`: appreciable (`q.fst ≠ 0`) and infinitesimal
  (`q.fst = 0`) predicates on `R[ε]`.
* `instLinearOrderReal`, `instIsOrderedCancelAddMonoidReal`, `instZeroLEOneClassReal`,
  `instIsOrderedRingReal`, `le_iff`, `lt_iff`, `fst_mono`, `fst_nonneg_of_nonneg`, `eps_pos`,
  `inl_le_inl_iff`, `inl_lt_inl_iff`, `inr_le_inr_iff`, `inr_lt_inr_iff`, `dualMul_nonneg`,
  `dualMul_le_mul_of_nonneg_left`, `dualMul_le_mul_of_nonneg_right`, `dualSq_nonneg`,
  `pow_two_le_pow_two_of_nonneg`, `le_of_sq_le_sq_of_fst_pos`, `mul_pos_of_fst_pos`,
  `inv_pos_of_fst_pos`: Qi–Ling–Yan total order and ordered-ring laws on `ℝ[ε]`.
* `dualSqrt`, `dualSqrt_of_fst_pos`, `dualSqrt_nonneg`, `fst_dualSqrt`, `dualSqrt_sq_of_fst_pos`,
  `dualSqrt_sq_of_nonneg_of_isAppreciable`, `eq_dualSqrt_of_sq_eq`,
  `dualSqrt_mono_of_fst_pos_or_zero`: dual square root on `ℝ[ε]`.
* `ofReal`, `ofReal_injective`, `star_eq_self_iff_mem_range_ofReal`, `mul_star_self_eq_ofReal`,
  `star_mul_self_eq_ofReal`: canonical embedding `ℝ[ε] →ₐ[ℝ] ℂ[ε]` and `⋆`-fixed locus.
* `dualAbs`, `dualAbs_eq_re_im`, `dualAbs_of_isAppreciable`, `dualAbs_of_isInfinitesimal`,
  `dualAbs_ofReal_of_nonneg`, `ofReal_dualAbs_sq`, `star_mul_self_eq_ofReal_dualAbs_sq`,
  `dualAbs_nonneg`, `dualAbs_eq_dualSqrt_of_isAppreciable`, `dualAbs_star`, `dualAbs_neg`,
  `dualAbs_eq_zero_iff`, `dualAbs_pos_iff`, `dualAbs_mul`, `dualAbs_add_le`: `ℝ[ε]`-valued
  magnitude on `ℂ[ε]` and its norm axioms.
* `IsAppreciableVec`, `IsInfinitesimalVec`, `dualVecNorm`, `dualVecNorm_of_isAppreciableVec`,
  `dualVecNorm_of_isInfinitesimalVec`, `ofReal_sum_dualAbs_sq`, `dualVecNorm_sq`,
  `ofReal_dualVecNorm_sq`, `ofReal_dualVecNorm_sq_of_isAppreciableVec`, `dualVecNorm_reindex`,
  `dualVecNorm_ofReal_mono`, `IsUnitDualVec`, `isUnitDualVec_iff_dotProduct_self`,
  `IsOrthonormalDualBasis`, `dualVecNorm_nonneg`, `dualVecNorm_eq_zero_iff`,
  `dualVecNorm_pos_iff`, `dualVecNorm_smul`, `dualVecNorm_add_le`, `dualVecNorm_fin_two_witness`:
  dual complex vector `2`-norm, orthonormal bases, and non-vacuity benchmark.

## Source correspondence

* Section 2.1 (`DCMbrain.tex`, lines 141–152):
  - Appreciable and infinitesimal dual numbers: `IsAppreciable`, `IsInfinitesimal`.
  - Qi–Ling–Yan total order on `ℝ[ε]`: `instLinearOrderReal`, `le_iff`, `lt_iff`.
  - Equation (1) (dual square root): `dualSqrt`, `dualSqrt_of_fst_pos`, `dualSqrt_zero`,
    `dualSqrt_sq_of_fst_pos`.
* Section 2.2 (`DCMbrain.tex`, lines 155–205):
  - ,  (standard/infinitesimal parts and complex conjugation on `ℂ[ε]`):
    `ofReal`, `mul_star_self_eq_ofReal`.
  - Equation (4) (dual complex magnitude): `dualAbs`, `dualAbs_eq_re_im`.
  -  and  (Proposition 2.1): `dualAbs_nonneg`,
    `dualAbs_eq_dualSqrt_of_isAppreciable`, `dualAbs_star`, `dualAbs_eq_zero_iff`,
    `dualAbs_mul`, `dualAbs_add_le`.
* Section 2.3 (`DCMbrain.tex`, lines 208–240):
  -  (dual vector `2`-norm): `dualVecNorm`, `dualVecNorm_of_isAppreciableVec`,
    `dualVecNorm_of_isInfinitesimalVec`.
  - Unit dual complex vectors and orthonormal bases (lines 219–224): `IsUnitDualVec`,
    `IsOrthonormalDualBasis`.
  - Proposition 2.2 and appreciable-scaling remark (lines 227–239): `dualVecNorm_nonneg`,
    `dualVecNorm_eq_zero_iff`, `dualVecNorm_smul`, `dualVecNorm_add_le`, `IsAppreciableVec.smul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_12781

open TrivSqZeroExt DualNumber

/-! ### 1. Dual numbers, total order, and dual square root -/

section Appreciable

variable {R : Type*} [Zero R]

/-- A dual number `q : R[ε]` is *appreciable* if its standard part `q.fst` is nonzero. -/
def IsAppreciable (q : R[ε]) : Prop :=
  q.fst ≠ 0

/-- Definitional characterization of `IsAppreciable`. -/
theorem isAppreciable_def (q : R[ε]) : IsAppreciable q ↔ q.fst ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isAppreciable_iff (q : R[ε]) : IsAppreciable q ↔ q.fst ≠ 0 :=
  Iff.rfl

/-- A dual number `q : R[ε]` is *infinitesimal* if its standard part `q.fst` vanishes. -/
def IsInfinitesimal (q : R[ε]) : Prop :=
  q.fst = 0

/-- Definitional characterization of `IsInfinitesimal`. -/
theorem isInfinitesimal_def (q : R[ε]) : IsInfinitesimal q ↔ q.fst = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isInfinitesimal_iff (q : R[ε]) : IsInfinitesimal q ↔ q.fst = 0 :=
  Iff.rfl

/-- A dual number fails to be appreciable if and only if it is infinitesimal. -/
theorem not_isAppreciable_iff_isInfinitesimal (q : R[ε]) :
    ¬IsAppreciable q ↔ IsInfinitesimal q :=
  not_ne_iff

/-- A dual number fails to be infinitesimal if and only if it is appreciable. -/
theorem not_isInfinitesimal_iff_isAppreciable (q : R[ε]) :
    ¬IsInfinitesimal q ↔ IsAppreciable q :=
  Iff.rfl

end Appreciable

section RealDualOrder

/-- Qi–Ling–Yan lexicographic total order on the real dual numbers `ℝ[ε]`, transported from
`ℝ ×ₗ ℝ` along `(q.fst, q.snd)`. -/
noncomputable scoped instance instLinearOrderReal : LinearOrder ℝ[ε] :=
  LinearOrder.lift' (fun q : ℝ[ε] ↦ toLex (q.fst, q.snd)) fun _ _ h ↦
    ext (Prod.ext_iff.mp (congrArg ofLex h)).1 (Prod.ext_iff.mp (congrArg ofLex h)).2

/-- Characterization of `p ≤ q` in the Qi–Ling–Yan total order on `ℝ[ε]`. -/
@[scoped simp]
theorem le_iff (p q : ℝ[ε]) :
    p ≤ q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd) :=
  Prod.Lex.toLex_le_toLex

/-- Characterization of `p < q` in the Qi–Ling–Yan total order on `ℝ[ε]`. -/
@[scoped simp]
theorem lt_iff (p q : ℝ[ε]) :
    p < q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd) :=
  Prod.Lex.toLex_lt_toLex

/-- Addition on `ℝ[ε]` is translation-invariant and cancellative with respect to the Qi–Ling–Yan
total order. -/
scoped instance instIsOrderedCancelAddMonoidReal : IsOrderedCancelAddMonoid ℝ[ε] where
  add_le_add_left p q hpq r := by
    rw [le_iff] at hpq ⊢
    rcases hpq with hlt | ⟨heq, hle⟩
    · exact Or.inl (by simpa using hlt)
    · exact Or.inr ⟨by simpa using heq, by simpa using hle⟩
  le_of_add_le_add_left r p q h := by
    rw [le_iff] at h ⊢
    rcases h with hlt | ⟨heq, hle⟩
    · exact Or.inl (by simpa using hlt)
    · exact Or.inr ⟨by simpa using heq, by simpa using hle⟩

/-- In `ℝ[ε]`, `0 ≤ 1`. -/
scoped instance instZeroLEOneClassReal : ZeroLEOneClass ℝ[ε] where
  zero_le_one := (le_iff 0 1).mpr (Or.inl zero_lt_one)

/-- Standard-part projection `fst : ℝ[ε] → ℝ` is monotone. -/
theorem fst_mono : Monotone (fst : ℝ[ε] → ℝ) := fun p q hpq ↦ by
  rcases (le_iff p q).mp hpq with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Every nonnegative dual number has nonnegative standard part. -/
theorem fst_nonneg_of_nonneg {p : ℝ[ε]} (hp : 0 ≤ p) : 0 ≤ p.fst :=
  fst_mono hp

/-- The infinitesimal unit `ε : ℝ[ε]` is strictly positive (`0 < ε`). -/
theorem eps_pos : (0 : ℝ[ε]) < ε :=
  (lt_iff 0 ε).mpr (Or.inr ⟨rfl, zero_lt_one⟩)

/-- Scalar inclusion `inl : ℝ → ℝ[ε]` reflects and preserves `≤`. -/
theorem inl_le_inl_iff {a b : ℝ} : (inl a : ℝ[ε]) ≤ inl b ↔ a ≤ b := by
  rw [le_iff, fst_inl, fst_inl, snd_inl, snd_inl]
  exact ⟨fun h ↦ h.elim le_of_lt (fun h' ↦ h'.1.le), fun h ↦
    h.lt_or_eq.elim Or.inl fun h' ↦ Or.inr ⟨h', le_rfl⟩⟩

/-- Scalar inclusion `inl : ℝ → ℝ[ε]` reflects and preserves `<`. -/
theorem inl_lt_inl_iff {a b : ℝ} : (inl a : ℝ[ε]) < inl b ↔ a < b := by
  simp [lt_iff]

/-- Infinitesimal inclusion `inr : ℝ → ℝ[ε]` reflects and preserves `≤`. -/
theorem inr_le_inr_iff {a b : ℝ} : (inr a : ℝ[ε]) ≤ inr b ↔ a ≤ b := by
  simp [le_iff]

/-- Infinitesimal inclusion `inr : ℝ → ℝ[ε]` reflects and preserves `<`. -/
theorem inr_lt_inr_iff {a b : ℝ} : (inr a : ℝ[ε]) < inr b ↔ a < b := by
  simp [lt_iff]

/-- The product of two nonnegative real dual numbers is nonnegative. -/
theorem dualMul_nonneg {p q : ℝ[ε]} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p * q := by
  rw [le_iff] at hp hq ⊢
  simp only [fst_zero, snd_zero, fst_mul, DualNumber.snd_mul] at hp hq ⊢
  rcases hp with hp_pos | ⟨hp_zero, hp_snd⟩ <;> rcases hq with hq_pos | ⟨hq_zero, hq_snd⟩
  · exact Or.inl (mul_pos hp_pos hq_pos)
  · right
    rw [← hq_zero]
    simp [_root_.mul_nonneg hp_pos.le hq_snd]
  · right
    rw [← hp_zero]
    simp [_root_.mul_nonneg hp_snd hq_pos.le]
  · right
    rw [← hp_zero, ← hq_zero]
    simp

/-- `ℝ[ε]` is a commutative ordered ring under the Qi–Ling–Yan total order (note that it is not a
strict ordered ring since `0 < ε` while `ε * ε = 0`). -/
scoped instance instIsOrderedRingReal : IsOrderedRing ℝ[ε] :=
  IsOrderedRing.of_mul_nonneg fun _ _ ↦ dualMul_nonneg

/-- Left multiplication by a nonnegative dual number is monotone on `ℝ[ε]`. -/
theorem dualMul_le_mul_of_nonneg_left {a b c : ℝ[ε]} (hbc : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left hbc ha

/-- Right multiplication by a nonnegative dual number is monotone on `ℝ[ε]`. -/
theorem dualMul_le_mul_of_nonneg_right {a b c : ℝ[ε]} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right hab hc

/-- Every square in `ℝ[ε]` is nonnegative. -/
theorem dualSq_nonneg (p : ℝ[ε]) : 0 ≤ p ^ 2 :=
  sq_nonneg p

/-- Squaring is monotone on nonnegative elements of `ℝ[ε]`. -/
theorem pow_two_le_pow_two_of_nonneg {p q : ℝ[ε]} (hp : 0 ≤ p) (hpq : p ≤ q) :
    p ^ 2 ≤ q ^ 2 := by
  rw [sq, sq]
  exact (dualMul_le_mul_of_nonneg_left hpq hp).trans
    (dualMul_le_mul_of_nonneg_right hpq (hp.trans hpq))

/-- If `0 ≤ p`, `0 < q.fst`, and `p ^ 2 ≤ q ^ 2` in `ℝ[ε]`, then `p ≤ q`. -/
theorem le_of_sq_le_sq_of_fst_pos {p q : ℝ[ε]} (hp : 0 ≤ p) (hq : 0 < q.fst)
    (h : p ^ 2 ≤ q ^ 2) : p ≤ q := by
  have hp_fst : 0 ≤ p.fst := fst_nonneg_of_nonneg hp
  have hsq_fst : p.fst ^ 2 ≤ q.fst ^ 2 := by
    simpa only [fst_pow] using fst_mono h
  have h_fst_le : p.fst ≤ q.fst := (sq_le_sq₀ hp_fst hq.le).mp hsq_fst
  rcases h_fst_le.lt_or_eq with hlt | heq
  · exact (le_iff p q).mpr (Or.inl hlt)
  · rw [le_iff] at h ⊢
    right
    refine ⟨heq, ?_⟩
    have hnot_lt : ¬(p ^ 2).fst < (q ^ 2).fst := by simp [heq]
    have hsnd : (p ^ 2).snd ≤ (q ^ 2).snd := (h.resolve_left hnot_lt).2
    simp only [sq, DualNumber.snd_mul, heq] at hsnd
    nlinarith

/-- Multiplying a positive dual number `0 < q` on the left by `p` with `0 < p.fst` yields a
strictly positive dual number `0 < p * q`. -/
theorem mul_pos_of_fst_pos {p q : ℝ[ε]} (hp : 0 < p.fst) (hq : 0 < q) : 0 < p * q := by
  rw [lt_iff] at hq ⊢
  simp only [fst_zero, snd_zero, fst_mul, DualNumber.snd_mul] at hq ⊢
  rcases hq with hq_fst | ⟨hq_zero, hq_snd⟩
  · exact Or.inl (_root_.mul_pos hp hq_fst)
  · right
    rw [← hq_zero]
    simp [_root_.mul_pos hp hq_snd]

/-- The multiplicative inverse `p⁻¹` of `p : ℝ[ε]` with `0 < p.fst` is strictly positive. -/
theorem inv_pos_of_fst_pos {p : ℝ[ε]} (hp : 0 < p.fst) : 0 < p⁻¹ :=
  (lt_iff 0 p⁻¹).mpr (Or.inl (by simpa only [fst_zero, fst_inv] using inv_pos.mpr hp))

/-- Dual square root on `ℝ[ε]`: `√q = √q.fst + (q.snd / (2 * √q.fst)) ε` when `0 < q.fst`, and `0`
otherwise (including `√0 = 0`). -/
noncomputable def dualSqrt (q : ℝ[ε]) : ℝ[ε] :=
  if 0 < q.fst then inl √q.fst + inr (q.snd / (2 * √q.fst)) else 0

/-- Definitional formula for `dualSqrt`. -/
theorem dualSqrt_def (q : ℝ[ε]) :
    dualSqrt q = if 0 < q.fst then inl √q.fst + inr (q.snd / (2 * √q.fst)) else 0 :=
  rfl

/-- Explicit coordinate formula for `dualSqrt q` when `0 < q.fst`. -/
theorem dualSqrt_of_fst_pos {q : ℝ[ε]} (hq : 0 < q.fst) :
    dualSqrt q = inl √q.fst + inr (q.snd / (2 * √q.fst)) :=
  ite_eq_left hq

@[simp, grind =]
theorem dualSqrt_zero : dualSqrt 0 = 0 := by
  simp [dualSqrt]

@[simp, grind =]
theorem dualSqrt_one : dualSqrt 1 = 1 := by
  rw [dualSqrt_of_fst_pos (by simp)]
  ext <;> simp

/-- `dualSqrt q` is nonnegative for every `q : ℝ[ε]`. -/
theorem dualSqrt_nonneg (q : ℝ[ε]) : 0 ≤ dualSqrt q := by
  by_cases hq : 0 < q.fst
  · rw [dualSqrt_of_fst_pos hq, le_iff]
    simp [Real.sqrt_pos.mpr hq]
  · simp [dualSqrt, hq]

/-- The standard part of `dualSqrt q` equals `√q.fst` (both sides vanish when `q.fst ≤ 0`). -/
@[simp, grind =]
theorem fst_dualSqrt (q : ℝ[ε]) : (dualSqrt q).fst = √q.fst := by
  by_cases hq : 0 < q.fst
  · simp [dualSqrt_of_fst_pos hq]
  · simp [dualSqrt, hq, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hq)]

/-- For any `q : ℝ[ε]` with `0 < q.fst`, `dualSqrt q ^ 2 = q`. -/
theorem dualSqrt_sq_of_fst_pos {q : ℝ[ε]} (hq : 0 < q.fst) : dualSqrt q ^ 2 = q := by
  have hsqrt_ne : √q.fst ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [dualSqrt_of_fst_pos hq, sq]
  ext
  · simp [Real.mul_self_sqrt hq.le]
  · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
      snd_inr, zero_add]
    field_simp
    ring

/-- For any nonnegative appreciable `q : ℝ[ε]`, `dualSqrt q ^ 2 = q`. -/
theorem dualSqrt_sq_of_nonneg_of_isAppreciable {q : ℝ[ε]} (hq0 : 0 ≤ q) (hq : IsAppreciable q) :
    dualSqrt q ^ 2 = q :=
  dualSqrt_sq_of_fst_pos (lt_of_le_of_ne (fst_nonneg_of_nonneg hq0) hq.symm)

/-- Uniqueness of positive-standard-part square roots in `ℝ[ε]`: if `0 < r.fst` and `r ^ 2 = q`,
then `r = dualSqrt q`. -/
theorem eq_dualSqrt_of_sq_eq {r q : ℝ[ε]} (hr : 0 < r.fst) (h : r ^ 2 = q) :
    r = dualSqrt q := by
  subst h
  have hsq_pos : 0 < (r ^ 2).fst := by
    rw [fst_pow]
    exact sq_pos_of_pos hr
  have hr_ne : r.fst ≠ 0 := hr.ne'
  rw [dualSqrt_of_fst_pos hsq_pos]
  ext
  · simp [Real.sqrt_sq hr.le]
  · simp only [snd_add, snd_inl, snd_inr, zero_add, sq, fst_mul, DualNumber.snd_mul]
    rw [← sq, Real.sqrt_sq hr.le]
    field_simp
    ring

/-- Monotonicity of `dualSqrt` on `{0} ∪ {q : ℝ[ε] | 0 < q.fst}`. -/
theorem dualSqrt_mono_of_fst_pos_or_zero {p q : ℝ[ε]} (hp : p = 0 ∨ 0 < p.fst)
    (hq : q = 0 ∨ 0 < q.fst) (hpq : p ≤ q) : dualSqrt p ≤ dualSqrt q := by
  rcases hp with rfl | hp_pos
  · rw [dualSqrt_zero]
    exact dualSqrt_nonneg q
  · rcases hq with rfl | hq_pos
    · exact absurd (fst_mono hpq) (not_le.mpr hp_pos)
    · refine le_of_sq_le_sq_of_fst_pos (dualSqrt_nonneg p) ?_ ?_
      · rw [fst_dualSqrt]
        exact Real.sqrt_pos.mpr hq_pos
      · rwa [dualSqrt_sq_of_fst_pos hp_pos, dualSqrt_sq_of_fst_pos hq_pos]

end RealDualOrder

/-! ### 2. Dual complex numbers and dual complex magnitude -/

section DualComplex

/-- Canonical `ℝ`-algebra embedding `ℝ[ε] →ₐ[ℝ] ℂ[ε]` induced by `ℝ ↪ ℂ`. -/
def ofReal : ℝ[ε] →ₐ[ℝ] ℂ[ε] :=
  Complex.ofRealAm.dualNumberMap

/-- Definitional identity for `ofReal`. -/
theorem ofReal_def : ofReal = Complex.ofRealAm.dualNumberMap :=
  rfl

@[simp, grind =]
theorem fst_ofReal (p : ℝ[ε]) : (ofReal p).fst = p.fst :=
  Complex.ofRealAm.dualNumberMap_fst p

@[simp, grind =]
theorem snd_ofReal (p : ℝ[ε]) : (ofReal p).snd = p.snd :=
  Complex.ofRealAm.dualNumberMap_snd p

@[simp, grind =]
theorem ofReal_inl (a : ℝ) : ofReal (inl a) = inl (a : ℂ) := by
  ext <;> simp

/-- `ofReal` maps infinitesimal reals `inr b` to `inr (b : ℂ)`. -/
@[grind =]
theorem ofReal_inr (b : ℝ) : ofReal (inr b) = inr (b : ℂ) := by
  ext
  · rw [fst_ofReal, fst_inr, fst_inr, Complex.ofReal_zero]
  · rw [snd_ofReal, snd_inr, snd_inr]

@[simp, grind =]
theorem ofReal_eps : ofReal ε = ε :=
  Complex.ofRealAm.dualNumberMap_eps

/-- `ofReal` is injective. -/
theorem ofReal_injective : Function.Injective ofReal := fun p q h ↦
  ext (Complex.ofReal_injective (by simpa using congrArg fst h))
    (Complex.ofReal_injective (by simpa using congrArg snd h))

@[simp, grind =]
theorem ofReal_inj {p q : ℝ[ε]} : ofReal p = ofReal q ↔ p = q :=
  ofReal_injective.eq_iff

@[simp, grind =]
theorem star_ofReal (p : ℝ[ε]) : star (ofReal p) = ofReal p := by
  ext <;> simp

/-- A dual complex number `q : ℂ[ε]` is fixed by complex conjugation `star` if and only if it lies
in the range of `ofReal`. -/
theorem star_eq_self_iff_mem_range_ofReal (q : ℂ[ε]) :
    star q = q ↔ q ∈ Set.range ofReal := by
  constructor
  · intro h
    refine ⟨inl q.fst.re + inr q.snd.re, ?_⟩
    have h1 : star q.fst = q.fst := congrArg fst h
    have h2 : star q.snd = q.snd := congrArg snd h
    have him1 : q.fst.im = 0 := by
      have him := congrArg Complex.im h1
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have him2 : q.snd.im = 0 := by
      have him := congrArg Complex.im h2
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    ext
    · apply Complex.ext <;> simp [him1]
    · apply Complex.ext <;> simp [him2]
  · rintro ⟨p, rfl⟩
    exact star_ofReal p

/-- Explicit real-dual formula for `q * star q` in `ℂ[ε]`. -/
theorem mul_star_self_eq_ofReal (q : ℂ[ε]) :
    q * star q =
      ofReal (inl (Complex.normSq q.fst) +
        inr (2 * (q.fst.re * q.snd.re + q.fst.im * q.snd.im))) := by
  ext
  · simp [Complex.mul_conj]
  · apply Complex.ext
    · simp only [DualNumber.snd_mul, Complex.add_re, Complex.mul_re, snd_ofReal, snd_add, snd_inl,
        snd_inr, zero_add, Complex.ofReal_re, fst_star, snd_star, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    · simp only [DualNumber.snd_mul, Complex.add_im, Complex.mul_im, snd_ofReal, snd_add, snd_inl,
        snd_inr, zero_add, Complex.ofReal_im, fst_star, snd_star, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring

/-- Explicit real-dual formula for `star q * q` in `ℂ[ε]`. -/
theorem star_mul_self_eq_ofReal (q : ℂ[ε]) :
    star q * q =
      ofReal (inl (Complex.normSq q.fst) +
        inr (2 * (q.fst.re * q.snd.re + q.fst.im * q.snd.im))) := by
  rw [mul_comm, mul_star_self_eq_ofReal]

/-- Magnitude `|q| : ℝ[ε]` of a dual complex number `q : ℂ[ε]`, equal to
`‖q.fst‖ + ((q.fst.re * q.snd.re + q.fst.im * q.snd.im) / ‖q.fst‖) ε` when `q.fst ≠ 0` and
`‖q.snd‖ ε` when `q.fst = 0`. -/
noncomputable def dualAbs (q : ℂ[ε]) : ℝ[ε] :=
  if q.fst ≠ 0 then
    inl ‖q.fst‖ + inr ((q.fst.re * q.snd.re + q.fst.im * q.snd.im) / ‖q.fst‖)
  else inr ‖q.snd‖

/-- Definitional formula for `dualAbs`. -/
theorem dualAbs_def (q : ℂ[ε]) :
    dualAbs q =
      if q.fst ≠ 0 then
        inl ‖q.fst‖ + inr ((q.fst.re * q.snd.re + q.fst.im * q.snd.im) / ‖q.fst‖)
      else inr ‖q.snd‖ :=
  rfl

/-- Real/imaginary coordinate formula for `dualAbs q`, matching `√(q_1^2 + q_2^2) + ...` in the
appreciable branch and `√(q_3^2 + q_4^2) ε` in the infinitesimal branch. -/
theorem dualAbs_eq_re_im (q : ℂ[ε]) :
    dualAbs q =
      if q.fst ≠ 0 then
        inl √(q.fst.re ^ 2 + q.fst.im ^ 2) +
          ((q.fst.re * q.snd.re + q.fst.im * q.snd.im) / √(q.fst.re ^ 2 + q.fst.im ^ 2)) • ε
      else √(q.snd.re ^ 2 + q.snd.im ^ 2) • ε := by
  have hnorm (z : ℂ) : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  by_cases hq : q.fst ≠ 0
  · rw [dualAbs_def, ite_eq_left hq, ite_eq_left hq, hnorm q.fst, ← inr_eq_smul_eps]
  · rw [dualAbs_def, ite_eq_right hq, ite_eq_right hq, hnorm q.snd, ← inr_eq_smul_eps]

/-- Coordinate formula for `dualAbs q` when `q` is appreciable. -/
theorem dualAbs_of_isAppreciable {q : ℂ[ε]} (hq : IsAppreciable q) :
    dualAbs q = inl ‖q.fst‖ + inr ((q.fst.re * q.snd.re + q.fst.im * q.snd.im) / ‖q.fst‖) :=
  ite_eq_left hq

/-- Coordinate formula for `dualAbs q` when `q` is infinitesimal. -/
theorem dualAbs_of_isInfinitesimal {q : ℂ[ε]} (hq : IsInfinitesimal q) :
    dualAbs q = ‖q.snd‖ • ε := by
  have hq0 : ¬q.fst ≠ 0 := not_not.mpr hq
  rw [dualAbs_def, ite_eq_right hq0, ← inr_eq_smul_eps]

@[simp, grind =]
theorem fst_dualAbs (q : ℂ[ε]) : (dualAbs q).fst = ‖q.fst‖ := by
  by_cases hq : q.fst ≠ 0
  · simp [dualAbs_def, hq]
  · push Not at hq
    simp [dualAbs_def, hq]

@[simp, grind =]
theorem dualAbs_zero : dualAbs 0 = 0 := by
  simp [dualAbs_def]

@[simp, grind =]
theorem dualAbs_one : dualAbs 1 = 1 := by
  have h1 : (1 : ℂ[ε]).fst ≠ 0 := one_ne_zero
  rw [dualAbs_def, ite_eq_left h1]
  ext <;> simp

@[simp, grind =]
theorem dualAbs_eps : dualAbs ε = ε := by
  have h0 : ¬(ε : ℂ[ε]).fst ≠ 0 := by simp
  rw [dualAbs_def, ite_eq_right h0]
  ext <;> simp

/-- On nonnegative real dual numbers `0 ≤ p`, `dualAbs (ofReal p) = p`. -/
theorem dualAbs_ofReal_of_nonneg {p : ℝ[ε]} (hp : 0 ≤ p) : dualAbs (ofReal p) = p := by
  rcases (le_iff 0 p).mp hp with hp_pos | ⟨hp_zero, hp_snd⟩
  · simp only [fst_zero] at hp_pos
    have hne : (ofReal p).fst ≠ 0 := by simp [hp_pos.ne']
    have hp_ne : p.fst ≠ 0 := hp_pos.ne'
    rw [dualAbs_def, ite_eq_left hne]
    ext
    · simp [abs_of_pos hp_pos]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, fst_ofReal, snd_ofReal, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp_pos]
      exact mul_div_cancel_left₀ p.snd hp_ne
  · simp only [fst_zero, snd_zero] at hp_zero hp_snd
    have hzero : (ofReal p).fst = 0 := by simp [← hp_zero]
    rw [dualAbs_def, ite_eq_right (not_not.mpr hzero)]
    ext
    · simp [← hp_zero]
    · simp [abs_of_nonneg hp_snd]

/-- Algebraic identity `ofReal (dualAbs q ^ 2) = q * star q` valid for all `q : ℂ[ε]` (both
appreciable and infinitesimal). -/
theorem ofReal_dualAbs_sq (q : ℂ[ε]) : ofReal (dualAbs q ^ 2) = q * star q := by
  rw [mul_star_self_eq_ofReal, ofReal_inj]
  by_cases hq : q.fst ≠ 0
  · have hnorm_ne : ‖q.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    rw [dualAbs_of_isAppreciable hq, sq]
    ext
    · simp [← sq, Complex.normSq_eq_norm_sq]
    · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add]
      field_simp
      ring
  · push Not at hq
    rw [dualAbs_def, ite_eq_right (not_not.mpr hq), sq]
    ext <;> simp [hq]

/-- Conjugate-first variant `star q * q = ofReal (dualAbs q ^ 2)` for all `q : ℂ[ε]`. -/
theorem star_mul_self_eq_ofReal_dualAbs_sq (q : ℂ[ε]) :
    star q * q = ofReal (dualAbs q ^ 2) := by
  rw [mul_comm, ofReal_dualAbs_sq]

/-- `dualAbs q` is a nonnegative real dual number for every `q : ℂ[ε]`. -/
theorem dualAbs_nonneg (q : ℂ[ε]) : 0 ≤ dualAbs q := by
  by_cases hq : q.fst ≠ 0
  · rw [dualAbs_of_isAppreciable hq, le_iff]
    exact Or.inl (by simpa using norm_pos_iff.mpr hq)
  · push Not at hq
    rw [dualAbs_def, ite_eq_right (not_not.mpr hq), le_iff]
    exact Or.inr ⟨rfl, norm_nonneg q.snd⟩

/-- When `q : ℂ[ε]` is appreciable, `dualAbs q` agrees with the dual square root of `q * star q`. -/
theorem dualAbs_eq_dualSqrt_of_isAppreciable {q : ℂ[ε]} (hq : IsAppreciable q) :
    dualAbs q =
      dualSqrt (inl (Complex.normSq q.fst) +
        inr (2 * (q.fst.re * q.snd.re + q.fst.im * q.snd.im))) := by
  refine eq_dualSqrt_of_sq_eq ?_ ?_
  · rw [fst_dualAbs]
    exact norm_pos_iff.mpr hq
  · exact ofReal_injective ((ofReal_dualAbs_sq q).trans (mul_star_self_eq_ofReal q))

@[simp, grind =]
theorem dualAbs_star (q : ℂ[ε]) : dualAbs (star q) = dualAbs q := by
  by_cases hq : q.fst ≠ 0
  · have hsq : (star q).fst ≠ 0 := by simpa using hq
    rw [dualAbs_of_isAppreciable hsq, dualAbs_of_isAppreciable hq]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, fst_star, snd_star, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.norm_conj]
      ring
  · push Not at hq
    have hsq : (star q).fst = 0 := by simp [hq]
    rw [dualAbs_def, ite_eq_right (not_not.mpr hsq), dualAbs_def, ite_eq_right (not_not.mpr hq)]
    ext <;> simp

@[simp, grind =]
theorem dualAbs_neg (q : ℂ[ε]) : dualAbs (-q) = dualAbs q := by
  by_cases hq : q.fst ≠ 0
  · have hnq : (-q).fst ≠ 0 := by simpa using hq
    rw [dualAbs_of_isAppreciable hnq, dualAbs_of_isAppreciable hq]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, fst_neg, snd_neg, Complex.neg_re,
        Complex.neg_im, norm_neg]
      ring
  · push Not at hq
    have hnq : (-q).fst = 0 := by simp [hq]
    rw [dualAbs_def, ite_eq_right (not_not.mpr hnq), dualAbs_def, ite_eq_right (not_not.mpr hq)]
    ext <;> simp

@[simp, grind =]
theorem dualAbs_eq_zero_iff (q : ℂ[ε]) : dualAbs q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hfst : q.fst = 0 := norm_eq_zero.mp (by simpa using congrArg fst h)
    rw [dualAbs_def, ite_eq_right (not_not.mpr hfst)] at h
    have hsnd : q.snd = 0 := norm_eq_zero.mp (by simpa using congrArg snd h)
    exact ext hfst hsnd
  · rintro rfl
    exact dualAbs_zero

/-- `0 < dualAbs q` holds if and only if `q ≠ 0`. -/
theorem dualAbs_pos_iff {q : ℂ[ε]} : 0 < dualAbs q ↔ q ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (dualAbs_nonneg q), ne_comm, Ne, dualAbs_eq_zero_iff]

@[simp, grind =]
theorem dualAbs_mul (p q : ℂ[ε]) : dualAbs (p * q) = dualAbs p * dualAbs q := by
  by_cases hp : p.fst ≠ 0
  · by_cases hq : q.fst ≠ 0
    · have hpq : (p * q).fst ≠ 0 := mul_ne_zero hp hq
      refine (eq_dualSqrt_of_sq_eq (q := (dualAbs p * dualAbs q) ^ 2) ?_ ?_).trans
        (eq_dualSqrt_of_sq_eq ?_ rfl).symm
      · rw [fst_dualAbs]
        exact norm_pos_iff.mpr hpq
      · apply ofReal_injective
        rw [ofReal_dualAbs_sq, star_mul, mul_pow, map_mul, ofReal_dualAbs_sq, ofReal_dualAbs_sq]
        ring
      · simp only [fst_mul, fst_dualAbs]
        exact mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
    · push Not at hq
      have hpq : (p * q).fst = 0 := by simp [hq]
      rw [dualAbs_def, ite_eq_right (not_not.mpr hpq), dualAbs_of_isAppreciable hp, dualAbs_def,
        ite_eq_right (not_not.mpr hq)]
      ext <;> simp [hq, mul_comm]
  · push Not at hp
    by_cases hq : q.fst ≠ 0
    · have hpq : (p * q).fst = 0 := by simp [hp]
      rw [dualAbs_def, ite_eq_right (not_not.mpr hpq), dualAbs_def, ite_eq_right (not_not.mpr hp),
        dualAbs_of_isAppreciable hq]
      ext <;> simp [hp, mul_comm]
    · push Not at hq
      have hpq : p * q = 0 := by ext <;> simp [hp, hq]
      rw [hpq, dualAbs_zero, dualAbs_def, ite_eq_right (not_not.mpr hp), dualAbs_def,
        ite_eq_right (not_not.mpr hq)]
      ext <;> simp

private lemma re_dual_le_dualAbs (z : ℂ[ε]) :
    (inl z.fst.re + inr z.snd.re : ℝ[ε]) ≤ dualAbs z := by
  by_cases hz : z.fst ≠ 0
  · rw [dualAbs_of_isAppreciable hz, le_iff]
    rcases (Complex.re_le_norm z.fst).lt_or_eq with hlt | heq
    · exact Or.inl (by simpa using hlt)
    · right
      refine ⟨by simpa using heq, ?_⟩
      have him_sq : z.fst.im ^ 2 = 0 := by
        have hnsq := Complex.normSq_eq_norm_sq z.fst
        rw [Complex.normSq_apply, ← heq] at hnsq
        nlinarith
      have him : z.fst.im = 0 := sq_eq_zero_iff.mp him_sq
      have hnorm_ne : ‖z.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      simp only [snd_add, snd_inl, snd_inr, zero_add, him, heq, zero_mul, add_zero,
        mul_div_cancel_left₀ z.snd.re hnorm_ne, le_rfl]
  · push Not at hz
    rw [dualAbs_def, ite_eq_right (not_not.mpr hz), le_iff]
    exact Or.inr ⟨by simp [hz], by simpa using Complex.re_le_norm z.snd⟩

private lemma fst_ofNat_dual {R : Type*} [AddMonoidWithOne R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : R[ε]).fst = OfNat.ofNat n :=
  fst_natCast n

private lemma snd_ofNat_dual {R : Type*} [AddMonoidWithOne R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : R[ε]).snd = 0 :=
  snd_natCast n

private lemma inl_ofNat_dual {R : Type*} [AddMonoidWithOne R] (n : ℕ) [n.AtLeastTwo] :
    (inl (OfNat.ofNat n) : R[ε]) = OfNat.ofNat n :=
  inl_natCast n

private lemma dualAbs_add_sq_le (p q : ℂ[ε]) :
    dualAbs (p + q) ^ 2 ≤ (dualAbs p + dualAbs q) ^ 2 := by
  have hexp : dualAbs (p + q) ^ 2 =
      dualAbs p ^ 2 + dualAbs q ^ 2 + 2 * (inl (p * star q).fst.re + inr (p * star q).snd.re) := by
    apply ofReal_injective
    rw [ofReal_dualAbs_sq, star_add, add_mul, mul_add, mul_add, map_add, map_add, map_mul,
      map_ofNat, ofReal_dualAbs_sq, ofReal_dualAbs_sq]
    have hre (z : ℂ[ε]) : z + star z = 2 * ofReal (inl z.fst.re + inr z.snd.re) := by
      have h2f : (2 : ℂ[ε]).fst = 2 := fst_ofNat_dual 2
      have h2s : (2 : ℂ[ε]).snd = 0 := snd_ofNat_dual 2
      ext
      · apply Complex.ext
        · simp [Complex.mul_re, h2f]
          ring
        · simp [h2f]
      · apply Complex.ext
        · simp [h2f, h2s]
          ring
        · simp [h2f, h2s]
    have hstar : q * star p = star (p * star q) := by simp [mul_comm]
    rw [hstar]
    calc p * star p + p * star q + (star (p * star q) + q * star q)
        = p * star p + q * star q + (p * star q + star (p * star q)) := by ring
      _ = p * star p + q * star q +
            2 * ofReal (inl (p * star q).fst.re + inr (p * star q).snd.re) := by
          rw [hre]
  have hrhs : (dualAbs p + dualAbs q) ^ 2 =
      dualAbs p ^ 2 + dualAbs q ^ 2 + 2 * dualAbs (p * star q) := by
    rw [add_sq, dualAbs_mul, dualAbs_star]
    ring
  rw [hexp, hrhs]
  have h2 : (0 : ℝ[ε]) ≤ 2 := (le_iff 0 2).mpr (Or.inl (by norm_num [fst_ofNat_dual 2]))
  exact add_le_add_right (dualMul_le_mul_of_nonneg_left (re_dual_le_dualAbs _) h2) _

/-- Triangle inequality `dualAbs (p + q) ≤ dualAbs p + dualAbs q` on `ℂ[ε]`. -/
theorem dualAbs_add_le (p q : ℂ[ε]) : dualAbs (p + q) ≤ dualAbs p + dualAbs q := by
  by_cases h : p.fst = 0 ∧ q.fst = 0
  · obtain ⟨hp, hq⟩ := h
    have hpq : (p + q).fst = 0 := by simp [hp, hq]
    rw [dualAbs_def, ite_eq_right (not_not.mpr hpq), dualAbs_def, ite_eq_right (not_not.mpr hp),
      dualAbs_def, ite_eq_right (not_not.mpr hq), ← inr_add, inr_le_inr_iff]
    exact norm_add_le p.snd q.snd
  · have hpos : 0 < (dualAbs p + dualAbs q).fst := by
      rw [fst_add, fst_dualAbs, fst_dualAbs]
      by_cases hp : p.fst = 0
      · have hq : q.fst ≠ 0 := fun hq ↦ h ⟨hp, hq⟩
        exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hq)
      · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hp) (norm_nonneg _)
    exact le_of_sq_le_sq_of_fst_pos (dualAbs_nonneg _) hpos (dualAbs_add_sq_le p q)

end DualComplex

/-! ### 3. Dual complex vectors, `2`-norm, and orthonormal bases -/

section DualComplexVecPredicates

variable {n : Type*}

/-- A dual complex vector `x : n → ℂ[ε]` is *appreciable* if at least one coordinate is
appreciable. -/
def IsAppreciableVec (x : n → ℂ[ε]) : Prop :=
  ∃ i, IsAppreciable (x i)

/-- Definitional characterization of `IsAppreciableVec`. -/
theorem isAppreciableVec_def (x : n → ℂ[ε]) :
    IsAppreciableVec x ↔ ∃ i, IsAppreciable (x i) :=
  Iff.rfl

/-- `x : n → ℂ[ε]` is appreciable if and only if its standard-part vector `fun i ↦ (x i).fst` is
nonzero. -/
theorem isAppreciableVec_iff_fst_ne_zero (x : n → ℂ[ε]) :
    IsAppreciableVec x ↔ (fun i ↦ (x i).fst) ≠ 0 := by
  simp [IsAppreciableVec, Function.ne_iff]

/-- A dual complex vector `x : n → ℂ[ε]` is *infinitesimal* if every coordinate is infinitesimal. -/
def IsInfinitesimalVec (x : n → ℂ[ε]) : Prop :=
  ∀ i, IsInfinitesimal (x i)

/-- Definitional characterization of `IsInfinitesimalVec`. -/
theorem isInfinitesimalVec_def (x : n → ℂ[ε]) :
    IsInfinitesimalVec x ↔ ∀ i, IsInfinitesimal (x i) :=
  Iff.rfl

/-- `x : n → ℂ[ε]` is infinitesimal if and only if its standard-part vector `fun i ↦ (x i).fst`
is zero. -/
theorem isInfinitesimalVec_iff_fst_eq_zero (x : n → ℂ[ε]) :
    IsInfinitesimalVec x ↔ (fun i ↦ (x i).fst) = 0 := by
  simp [IsInfinitesimalVec, funext_iff]

/-- A dual complex vector fails to be appreciable if and only if it is infinitesimal. -/
theorem not_isAppreciableVec_iff_isInfinitesimalVec (x : n → ℂ[ε]) :
    ¬IsAppreciableVec x ↔ IsInfinitesimalVec x := by
  simp [IsAppreciableVec, IsInfinitesimalVec]

/-- Scaling an appreciable dual complex vector by an appreciable dual complex scalar produces an
appreciable dual complex vector. -/
theorem IsAppreciableVec.smul {q : ℂ[ε]} {x : n → ℂ[ε]} (hq : IsAppreciable q)
    (hx : IsAppreciableVec x) : IsAppreciableVec (q • x) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, mul_ne_zero hq hi⟩

end DualComplexVecPredicates

section DualComplexVecNorm

variable {n : Type*} [Fintype n]

private lemma fst_sum_univ {R M : Type*} [AddCommMonoid R] [AddCommMonoid M]
    (f : n → TrivSqZeroExt R M) : (∑ i, f i).fst = ∑ i, (f i).fst :=
  TrivSqZeroExt.fst_sum Finset.univ f

private lemma snd_sum_univ {R M : Type*} [AddCommMonoid R] [AddCommMonoid M]
    (f : n → TrivSqZeroExt R M) : (∑ i, f i).snd = ∑ i, (f i).snd :=
  TrivSqZeroExt.snd_sum Finset.univ f

private lemma sum_dualAbs_sq_fst_pos {x : n → ℂ[ε]} (hx : IsAppreciableVec x) :
    0 < (∑ i, dualAbs (x i) ^ 2).fst := by
  obtain ⟨i₀, hi₀⟩ := hx
  rw [fst_sum_univ]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [fst_pow, fst_dualAbs]
    exact sq_nonneg ‖(x i).fst‖
  · rw [fst_pow, fst_dualAbs]
    exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)

/-- The `ℝ[ε]`-valued `2`-norm `‖x‖₂` of a dual complex vector `x : n → ℂ[ε]`, defined as
`dualSqrt (∑ i, dualAbs (x i) ^ 2)` when `x` is appreciable and `√(∑ i, ‖(x i).snd‖ ^ 2) ε` when
`x` is infinitesimal. -/
noncomputable def dualVecNorm (x : n → ℂ[ε]) : ℝ[ε] :=
  if (fun i ↦ (x i).fst) ≠ 0 then dualSqrt (∑ i, dualAbs (x i) ^ 2)
  else inr √(∑ i, ‖(x i).snd‖ ^ 2)

/-- Definitional formula for `dualVecNorm`. -/
theorem dualVecNorm_def (x : n → ℂ[ε]) :
    dualVecNorm x =
      if (fun i ↦ (x i).fst) ≠ 0 then dualSqrt (∑ i, dualAbs (x i) ^ 2)
      else inr √(∑ i, ‖(x i).snd‖ ^ 2) :=
  rfl

/-- On an appreciable vector `x : n → ℂ[ε]`, `dualVecNorm x = dualSqrt (∑ i, dualAbs (x i) ^ 2)`. -/
theorem dualVecNorm_of_isAppreciableVec {x : n → ℂ[ε]} (hx : IsAppreciableVec x) :
    dualVecNorm x = dualSqrt (∑ i, dualAbs (x i) ^ 2) :=
  ite_eq_left ((isAppreciableVec_iff_fst_ne_zero x).mp hx)

/-- On an infinitesimal vector `x : n → ℂ[ε]`, `dualVecNorm x` equals `‖x_I‖₂ • ε`, where `‖x_I‖₂`
is the `EuclideanSpace ℂ n` norm of the infinitesimal part `fun i ↦ (x i).snd`. -/
theorem dualVecNorm_of_isInfinitesimalVec {x : n → ℂ[ε]} (hx : IsInfinitesimalVec x) :
    dualVecNorm x = ‖WithLp.toLp 2 (fun i ↦ (x i).snd)‖ • ε := by
  rw [dualVecNorm_def, ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero x).mp hx)),
    EuclideanSpace.norm_eq, ← inr_eq_smul_eps]

@[simp, grind =]
theorem fst_dualVecNorm (x : n → ℂ[ε]) :
    (dualVecNorm x).fst = √(∑ i, ‖(x i).fst‖ ^ 2) := by
  by_cases hx : IsAppreciableVec x
  · rw [dualVecNorm_of_isAppreciableVec hx, fst_dualSqrt, fst_sum_univ]
    simp
  · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
    rw [dualVecNorm_of_isInfinitesimalVec hx]
    have hzero : ∀ i, (x i).fst = 0 := hx
    simp [hzero]

@[simp, grind =]
theorem dualVecNorm_zero : dualVecNorm (0 : n → ℂ[ε]) = 0 := by
  have h0 : ¬(fun i : n ↦ ((0 : n → ℂ[ε]) i).fst) ≠ 0 := by
    simp [funext_iff]
  rw [dualVecNorm_def, ite_eq_right h0]
  ext <;> simp

@[simp, grind =]
theorem dualVecNorm_neg (x : n → ℂ[ε]) : dualVecNorm (-x) = dualVecNorm x := by
  have hfst : ((fun i ↦ ((-x) i).fst) ≠ 0) ↔ ((fun i ↦ (x i).fst) ≠ 0) := by
    simp [Function.ne_iff]
  by_cases hx : (fun i ↦ (x i).fst) ≠ 0
  · rw [dualVecNorm_def, ite_eq_left (hfst.mpr hx), dualVecNorm_def, ite_eq_left hx]
    simp
  · rw [dualVecNorm_def, ite_eq_right (mt hfst.mp hx), dualVecNorm_def, ite_eq_right hx]
    simp

/-- Embedding `∑ i, dualAbs (x i) ^ 2` into `ℂ[ε]` yields the Hermitian inner product
`star x ⬝ᵥ x`. -/
theorem ofReal_sum_dualAbs_sq (x : n → ℂ[ε]) :
    ofReal (∑ i, dualAbs (x i) ^ 2) = star x ⬝ᵥ x := by
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, star_mul_self_eq_ofReal_dualAbs_sq]

/-- For every dual complex vector `x : n → ℂ[ε]`, `dualVecNorm x ^ 2 = ∑ i, dualAbs (x i) ^ 2`. -/
theorem dualVecNorm_sq (x : n → ℂ[ε]) : dualVecNorm x ^ 2 = ∑ i, dualAbs (x i) ^ 2 := by
  by_cases hx : IsAppreciableVec x
  · rw [dualVecNorm_of_isAppreciableVec hx,
      dualSqrt_sq_of_fst_pos (sum_dualAbs_sq_fst_pos hx)]
  · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
    have hfst_zero : (fun i ↦ (x i).fst) = 0 := (isInfinitesimalVec_iff_fst_eq_zero x).mp hx
    rw [dualVecNorm_def, ite_eq_right (not_not.mpr hfst_zero)]
    have hlhs : (inr √(∑ i, ‖(x i).snd‖ ^ 2) : ℝ[ε]) ^ 2 = 0 := by
      ext <;> simp [sq]
    have hrhs : (∑ i, dualAbs (x i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (x i).fst = 0 := hx i
      rw [dualAbs_def, ite_eq_right (not_not.mpr hi)]
      ext <;> simp [sq]
    rw [hlhs, hrhs]

/-- For every dual complex vector `x : n → ℂ[ε]`, `ofReal (dualVecNorm x ^ 2) = star x ⬝ᵥ x`. -/
theorem ofReal_dualVecNorm_sq (x : n → ℂ[ε]) :
    ofReal (dualVecNorm x ^ 2) = star x ⬝ᵥ x := by
  rw [dualVecNorm_sq, ofReal_sum_dualAbs_sq]

/-- For an appreciable dual complex vector `x : n → ℂ[ε]`,
`ofReal (dualVecNorm x ^ 2) = star x ⬝ᵥ x`. -/
theorem ofReal_dualVecNorm_sq_of_isAppreciableVec {x : n → ℂ[ε]} (hx : IsAppreciableVec x) :
    ofReal (dualVecNorm x ^ 2) = star x ⬝ᵥ x := by
  rw [dualVecNorm_of_isAppreciableVec hx, dualSqrt_sq_of_fst_pos (sum_dualAbs_sq_fst_pos hx),
    ofReal_sum_dualAbs_sq]

/-- Reindexing coordinates along a bijection `e : m ≃ n` preserves `dualVecNorm`. -/
theorem dualVecNorm_reindex {m : Type*} [Fintype m] (e : m ≃ n) (x : n → ℂ[ε]) :
    dualVecNorm (x ∘ e) = dualVecNorm x := by
  have hfst : ((fun i : m ↦ (x (e i)).fst) ≠ 0) ↔ ((fun j : n ↦ (x j).fst) ≠ 0) := by
    simp only [Function.ne_iff, Pi.zero_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  change (if (fun i ↦ (x (e i)).fst) ≠ 0 then _ else _) = dualVecNorm x
  by_cases hx : (fun j : n ↦ (x j).fst) ≠ 0
  · rw [ite_eq_left (hfst.mpr hx), dualVecNorm_def, ite_eq_left hx]
    congr 1
    exact Equiv.sum_comp e fun j ↦ dualAbs (x j) ^ 2
  · rw [ite_eq_right (mt hfst.mp hx), dualVecNorm_def, ite_eq_right hx]
    congr 2
    exact Equiv.sum_comp e fun j ↦ ‖(x j).snd‖ ^ 2

/-- `dualVecNorm x` is nonnegative for every `x : n → ℂ[ε]`. -/
theorem dualVecNorm_nonneg (x : n → ℂ[ε]) : 0 ≤ dualVecNorm x := by
  by_cases hx : IsAppreciableVec x
  · rw [dualVecNorm_of_isAppreciableVec hx]
    exact dualSqrt_nonneg _
  · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
    rw [dualVecNorm_def, ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero x).mp hx)),
      le_iff]
    exact Or.inr ⟨rfl, by simp [Real.sqrt_nonneg]⟩

@[simp, grind =]
theorem dualVecNorm_eq_zero_iff (x : n → ℂ[ε]) : dualVecNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : IsAppreciableVec x
    · have hpos : 0 < (dualVecNorm x).fst := by
        rw [dualVecNorm_of_isAppreciableVec hx, fst_dualSqrt]
        exact Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hx)
      rw [h] at hpos
      exact absurd hpos (lt_irrefl 0)
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
      rw [dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero x).mp hx))] at h
      have hsqrt : √(∑ i, ‖(x i).snd‖ ^ 2) = 0 := by simpa using congrArg snd h
      have hsum_nonneg : 0 ≤ ∑ i, ‖(x i).snd‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖(x i).snd‖
      have hsum_zero : ∑ i, ‖(x i).snd‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero hsum_nonneg).mp hsqrt
      have hsnd_zero : ∀ i, (x i).snd = 0 := by
        intro i
        have hi_sq : ‖(x i).snd‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖(x j).snd‖).mp hsum_zero i
            (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi_sq)
      funext i
      exact ext (hx i) (hsnd_zero i)
  · rintro rfl
    exact dualVecNorm_zero

/-- `0 < dualVecNorm x` holds if and only if `x ≠ 0`. -/
theorem dualVecNorm_pos_iff {x : n → ℂ[ε]} : 0 < dualVecNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (dualVecNorm_nonneg x), ne_comm, Ne, dualVecNorm_eq_zero_iff]

/-- Componentwise monotonicity of `dualVecNorm` on nonnegative real dual vectors: if `0 ≤ u i ≤ v i`
for all `i`, then `dualVecNorm (ofReal ∘ u) ≤ dualVecNorm (ofReal ∘ v)`. -/
theorem dualVecNorm_ofReal_mono {u v : n → ℝ[ε]} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    dualVecNorm (ofReal ∘ u) ≤ dualVecNorm (ofReal ∘ v) := by
  have hv : ∀ i, 0 ≤ v i := fun i ↦ (hu i).trans (huv i)
  by_cases hu_app : IsAppreciableVec (ofReal ∘ u)
  · obtain ⟨i₀, hi₀⟩ := hu_app
    simp only [IsAppreciable, Function.comp_apply, fst_ofReal, ne_eq,
      Complex.ofReal_eq_zero] at hi₀
    have hu_pos : 0 < (u i₀).fst := lt_of_le_of_ne (fst_nonneg_of_nonneg (hu i₀)) (Ne.symm hi₀)
    have hv_pos : 0 < (v i₀).fst := hu_pos.trans_le (fst_mono (huv i₀))
    have hv_app : IsAppreciableVec (ofReal ∘ v) :=
      ⟨i₀, by simp [hv_pos.ne']⟩
    rw [dualVecNorm_of_isAppreciableVec ⟨i₀, by simp [hu_pos.ne']⟩,
      dualVecNorm_of_isAppreciableVec hv_app]
    refine dualSqrt_mono_of_fst_pos_or_zero
      (Or.inr (sum_dualAbs_sq_fst_pos ⟨i₀, by simp [hu_pos.ne']⟩))
      (Or.inr (sum_dualAbs_sq_fst_pos hv_app)) (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [Function.comp_apply, dualAbs_ofReal_of_nonneg (hu i),
      dualAbs_ofReal_of_nonneg (hv i)]
    exact pow_two_le_pow_two_of_nonneg (hu i) (huv i)
  · by_cases hv_app : IsAppreciableVec (ofReal ∘ v)
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hu_app
      have hu_fst : (dualVecNorm (ofReal ∘ u)).fst = 0 := by
        rw [dualVecNorm_of_isInfinitesimalVec hu_app]
        simp
      have hv_fst : 0 < (dualVecNorm (ofReal ∘ v)).fst := by
        rw [dualVecNorm_of_isAppreciableVec hv_app, fst_dualSqrt]
        exact Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hv_app)
      exact (le_iff _ _).mpr (Or.inl (hu_fst ▸ hv_fst))
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hu_app hv_app
      rw [dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero _).mp hu_app)),
        dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero _).mp hv_app)), le_iff]
      refine Or.inr ⟨rfl, ?_⟩
      simp only [snd_inr]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have hui_fst : (u i).fst = 0 := by simpa using hu_app i
      have hvi_fst : (v i).fst = 0 := by simpa using hv_app i
      have hui_snd : 0 ≤ (u i).snd := by
        have h := (le_iff 0 (u i)).mp (hu i)
        simpa [hui_fst] using h
      have huv_snd : (u i).snd ≤ (v i).snd := by
        have h := (le_iff (u i) (v i)).mp (huv i)
        simpa [hui_fst, hvi_fst] using h
      simp only [Function.comp_apply, snd_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hui_snd, abs_of_nonneg (hui_snd.trans huv_snd)]
      exact pow_le_pow_left₀ hui_snd huv_snd 2

/-- A dual complex vector `x : n → ℂ[ε]` is a *unit dual complex vector* if `dualVecNorm x = 1`. -/
def IsUnitDualVec (x : n → ℂ[ε]) : Prop :=
  dualVecNorm x = 1

/-- Definitional characterization of `IsUnitDualVec`. -/
theorem isUnitDualVec_def (x : n → ℂ[ε]) : IsUnitDualVec x ↔ dualVecNorm x = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isUnitDualVec_iff (x : n → ℂ[ε]) : IsUnitDualVec x ↔ dualVecNorm x = 1 :=
  Iff.rfl

/-- Every unit dual complex vector is appreciable. -/
theorem IsUnitDualVec.isAppreciableVec {x : n → ℂ[ε]} (hx : IsUnitDualVec x) :
    IsAppreciableVec x := by
  by_contra hnot
  rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hnot
  have hfst : (dualVecNorm x).fst = 0 := by
    rw [dualVecNorm_of_isInfinitesimalVec hnot]
    simp
  rw [hx, fst_one] at hfst
  exact one_ne_zero hfst

/-- `x : n → ℂ[ε]` is a unit dual complex vector if and only if `star x ⬝ᵥ x = 1`. -/
theorem isUnitDualVec_iff_dotProduct_self (x : n → ℂ[ε]) :
    IsUnitDualVec x ↔ star x ⬝ᵥ x = 1 := by
  constructor
  · intro hx
    rw [← ofReal_dualVecNorm_sq, hx]
    simp
  · intro h
    have hsq : dualVecNorm x ^ 2 = 1 :=
      ofReal_injective (by rw [ofReal_dualVecNorm_sq, h, map_one])
    have hfst_sq : (dualVecNorm x).fst ^ 2 = 1 := by
      simpa only [fst_pow, fst_one] using congrArg fst hsq
    have hfst_nonneg : 0 ≤ (dualVecNorm x).fst :=
      fst_nonneg_of_nonneg (dualVecNorm_nonneg x)
    have hfst_pos : 0 < (dualVecNorm x).fst := by nlinarith
    rw [IsUnitDualVec, eq_dualSqrt_of_sq_eq hfst_pos hsq, dualSqrt_one]

/-- Scalar homogeneity `dualVecNorm (q • x) = dualAbs q * dualVecNorm x` for all `q : ℂ[ε]` and
`x : n → ℂ[ε]`. -/
theorem dualVecNorm_smul (q : ℂ[ε]) (x : n → ℂ[ε]) :
    dualVecNorm (q • x) = dualAbs q * dualVecNorm x := by
  by_cases hq : IsAppreciable q
  · by_cases hx : IsAppreciableVec x
    · have hqx : IsAppreciableVec (q • x) := IsAppreciableVec.smul hq hx
      have hlhs_pos : 0 < (dualVecNorm (q • x)).fst := by
        rw [dualVecNorm_of_isAppreciableVec hqx, fst_dualSqrt]
        exact Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hqx)
      have hrhs_pos : 0 < (dualAbs q * dualVecNorm x).fst := by
        rw [fst_mul, fst_dualAbs, dualVecNorm_of_isAppreciableVec hx, fst_dualSqrt]
        exact mul_pos (norm_pos_iff.mpr hq)
          (Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hx))
      have hsq : dualVecNorm (q • x) ^ 2 = (dualAbs q * dualVecNorm x) ^ 2 := by
        rw [dualVecNorm_sq, mul_pow, dualVecNorm_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, dualAbs_mul, mul_pow]
      exact (eq_dualSqrt_of_sq_eq hlhs_pos hsq).trans (eq_dualSqrt_of_sq_eq hrhs_pos rfl).symm
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
      have hqx : IsInfinitesimalVec (q • x) := fun i ↦ by
        have hxi : (x i).fst = 0 := hx i
        simp [IsInfinitesimal, hxi]
      rw [dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero _).mp hqx)),
        dualAbs_of_isAppreciable hq, dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero _).mp hx))]
      have hsum : (∑ i, ‖((q • x) i).snd‖ ^ 2) = ‖q.fst‖ ^ 2 * ∑ i, ‖(x i).snd‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : (x i).fst = 0 := hx i
        simp [Pi.smul_apply, smul_eq_mul, hxi, mul_pow]
      ext
      · simp
      · simp only [snd_inr, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add,
          snd_inl, zero_add, mul_zero]
        rw [hsum, Real.sqrt_mul (sq_nonneg ‖q.fst‖), Real.sqrt_sq (norm_nonneg _), mul_comm]
  · rw [not_isAppreciable_iff_isInfinitesimal] at hq
    have hqf : q.fst = 0 := hq
    by_cases hx : IsAppreciableVec x
    · have hqx : IsInfinitesimalVec (q • x) := fun i ↦ by
        simp [IsInfinitesimal, hqf]
      rw [dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero _).mp hqx)),
        dualAbs_def, ite_eq_right (not_not.mpr hqf)]
      have hsum : (∑ i, ‖((q • x) i).snd‖ ^ 2) = ‖q.snd‖ ^ 2 * ∑ i, ‖(x i).fst‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul, hqf, mul_pow]
      ext
      · simp
      · simp only [snd_inr, DualNumber.snd_mul, fst_inr, zero_mul, fst_dualVecNorm, zero_add]
        rw [hsum, Real.sqrt_mul (sq_nonneg ‖q.snd‖), Real.sqrt_sq (norm_nonneg _)]
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
      have hqx_zero : q • x = 0 := by
        funext i
        have hxi : (x i).fst = 0 := hx i
        ext <;> simp [Pi.smul_apply, smul_eq_mul, hqf, hxi]
      rw [hqx_zero, dualVecNorm_zero, dualAbs_def, ite_eq_right (not_not.mpr hqf), dualVecNorm_def,
        ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero _).mp hx))]
      ext <;> simp

private lemma lagrange_sum_sq {R : Type*} [CommRing R] (a b : n → R) :
    2 * ((∑ i, a i ^ 2) * (∑ j, b j ^ 2) - (∑ i, a i * b i) ^ 2) =
      ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 := by
  have hexp : ∀ i j, (a i * b j - a j * b i) ^ 2 =
      a i ^ 2 * b j ^ 2 - 2 * (a i * b i * (a j * b j)) + a j ^ 2 * b i ^ 2 := fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ x, a x ^ 2 * ∑ j, b j ^ 2) = (∑ i, a i ^ 2) * ∑ j, b j ^ 2 := by
    rw [← Finset.sum_mul]
  have h2 : (∑ x, ∑ y, a y ^ 2 * b x ^ 2) = (∑ i, a i ^ 2) * ∑ j, b j ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul_sum]
  have h3 : (∑ x, a x * b x * ∑ j, a j * b j) = (∑ i, a i * b i) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  rw [h1, h2, h3]
  ring

private lemma sum_mul_sq_le_sum_sq_mul_sum_sq_realDual (a b : n → ℝ[ε]) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  set D : ℝ[ε] := (∑ i, a i ^ 2) * (∑ j, b j ^ 2) - (∑ i, a i * b i) ^ 2
  have h2D : 0 ≤ 2 * D := by
    rw [lagrange_sum_sq]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ dualSq_nonneg _
  have hhalf_nonneg : (0 : ℝ[ε]) ≤ inl (2⁻¹ : ℝ) :=
    (le_iff 0 (inl 2⁻¹)).mpr (Or.inl (by norm_num))
  have hhalf_mul : (inl (2⁻¹ : ℝ) : ℝ[ε]) * 2 = 1 := by
    have h2f : (2 : ℝ[ε]).fst = 2 := fst_ofNat_dual 2
    have h2s : (2 : ℝ[ε]).snd = 0 := snd_ofNat_dual 2
    ext
    · simp [h2f]
    · simp [h2f, h2s]
  have hD : 0 ≤ D := by
    have hmul := dualMul_le_mul_of_nonneg_left h2D hhalf_nonneg
    rwa [mul_zero, ← mul_assoc, hhalf_mul, one_mul] at hmul
  exact sub_nonneg.mp hD

private lemma real_cauchy_schwarz (a b : n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, a i * b i) ≤ √(∑ i, a i ^ 2) * √(∑ j, b j ^ 2) := by
  have hsq : (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
    have hlag := lagrange_sum_sq a b
    have hnn : 0 ≤ ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  have hsum_nn : 0 ≤ ∑ i, a i * b i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i)
  have hA : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  have hB : 0 ≤ ∑ j, b j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (b j)
  rw [← Real.sqrt_mul hA]
  exact (Real.le_sqrt hsum_nn (mul_nonneg hA hB)).mpr hsq

private lemma sum_dualAbs_mul_le_dualVecNorm_mul (x y : n → ℂ[ε]) :
    (∑ i, dualAbs (x i) * dualAbs (y i)) ≤ dualVecNorm x * dualVecNorm y := by
  by_cases hx : IsAppreciableVec x
  · by_cases hy : IsAppreciableVec y
    · refine le_of_sq_le_sq_of_fst_pos
        (Finset.sum_nonneg fun i _ ↦ dualMul_nonneg (dualAbs_nonneg _) (dualAbs_nonneg _))
        ?_ ?_
      · rw [fst_mul, dualVecNorm_of_isAppreciableVec hx, dualVecNorm_of_isAppreciableVec hy,
          fst_dualSqrt, fst_dualSqrt]
        exact mul_pos (Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hx))
          (Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hy))
      · rw [mul_pow, dualVecNorm_sq, dualVecNorm_sq]
        exact sum_mul_sq_le_sum_sq_mul_sum_sq_realDual (fun i ↦ dualAbs (x i))
          (fun i ↦ dualAbs (y i))
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hy
      have hlhs : (∑ i, dualAbs (x i) * dualAbs (y i)) =
          inr (∑ i, ‖(x i).fst‖ * ‖(y i).snd‖) := by
        ext
        · rw [fst_sum_univ]
          simp only [fst_inr]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hyi : (y i).fst = 0 := hy i
          simp [hyi]
        · rw [snd_sum_univ, snd_inr]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hyi : (y i).fst = 0 := hy i
          rw [dualAbs_def (y i), ite_eq_right (not_not.mpr hyi)]
          simp [mul_comm]
      have hrhs : dualVecNorm x * dualVecNorm y =
          inr (√(∑ i, ‖(x i).fst‖ ^ 2) * √(∑ j, ‖(y j).snd‖ ^ 2)) := by
        rw [dualVecNorm_def y,
          ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero y).mp hy))]
        ext <;> simp [mul_comm]
      rw [hlhs, hrhs, inr_le_inr_iff]
      exact real_cauchy_schwarz _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
    by_cases hy : IsAppreciableVec y
    · have hlhs : (∑ i, dualAbs (x i) * dualAbs (y i)) =
          inr (∑ i, ‖(x i).snd‖ * ‖(y i).fst‖) := by
        ext
        · rw [fst_sum_univ]
          simp only [fst_inr]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hxi : (x i).fst = 0 := hx i
          simp [hxi]
        · rw [snd_sum_univ, snd_inr]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxi : (x i).fst = 0 := hx i
          rw [dualAbs_def (x i), ite_eq_right (not_not.mpr hxi)]
          simp
      have hrhs : dualVecNorm x * dualVecNorm y =
          inr (√(∑ i, ‖(x i).snd‖ ^ 2) * √(∑ j, ‖(y j).fst‖ ^ 2)) := by
        rw [dualVecNorm_def x,
          ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero x).mp hx))]
        ext <;> simp [mul_comm]
      rw [hlhs, hrhs, inr_le_inr_iff]
      exact real_cauchy_schwarz _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hy
      have hlhs : (∑ i, dualAbs (x i) * dualAbs (y i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hxi : (x i).fst = 0 := hx i
        have hyi : (y i).fst = 0 := hy i
        rw [dualAbs_def (x i), ite_eq_right (not_not.mpr hxi),
          dualAbs_def (y i), ite_eq_right (not_not.mpr hyi)]
        ext <;> simp
      have hrhs : dualVecNorm x * dualVecNorm y = 0 := by
        rw [dualVecNorm_def x,
          ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero x).mp hx)),
          dualVecNorm_def y,
          ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero y).mp hy))]
        ext <;> simp
      rw [hlhs, hrhs]

/-- Vector triangle inequality `dualVecNorm (x + y) ≤ dualVecNorm x + dualVecNorm y` on
`n → ℂ[ε]`. -/
theorem dualVecNorm_add_le (x y : n → ℂ[ε]) :
    dualVecNorm (x + y) ≤ dualVecNorm x + dualVecNorm y := by
  by_cases hboth : IsInfinitesimalVec x ∧ IsInfinitesimalVec y
  · obtain ⟨hx, hy⟩ := hboth
    have hxy : IsInfinitesimalVec (x + y) := fun i ↦ by
      have hxi : (x i).fst = 0 := hx i
      have hyi : (y i).fst = 0 := hy i
      simp [IsInfinitesimal, hxi, hyi]
    rw [dualVecNorm_of_isInfinitesimalVec hxy, dualVecNorm_of_isInfinitesimalVec hx,
      dualVecNorm_of_isInfinitesimalVec hy]
    simp only [← inr_eq_smul_eps, ← inr_add, inr_le_inr_iff]
    have hlp : WithLp.toLp 2 (fun i ↦ ((x + y) i).snd) =
        WithLp.toLp 2 (fun i ↦ (x i).snd) + WithLp.toLp 2 (fun i ↦ (y i).snd) := rfl
    rw [hlp]
    exact norm_add_le _ _
  · have hpos : 0 < (dualVecNorm x + dualVecNorm y).fst := by
      rw [fst_add]
      by_cases hx : IsAppreciableVec x
      · have hx_pos : 0 < (dualVecNorm x).fst := by
          rw [dualVecNorm_of_isAppreciableVec hx, fst_dualSqrt]
          exact Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hx)
        exact add_pos_of_pos_of_nonneg hx_pos (fst_nonneg_of_nonneg (dualVecNorm_nonneg y))
      · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
        have hy : IsAppreciableVec y := by
          by_contra hy_not
          rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hy_not
          exact hboth ⟨hx, hy_not⟩
        have hy_pos : 0 < (dualVecNorm y).fst := by
          rw [dualVecNorm_of_isAppreciableVec hy, fst_dualSqrt]
          exact Real.sqrt_pos.mpr (sum_dualAbs_sq_fst_pos hy)
        exact add_pos_of_nonneg_of_pos (fst_nonneg_of_nonneg (dualVecNorm_nonneg x)) hy_pos
    refine le_of_sq_le_sq_of_fst_pos (dualVecNorm_nonneg _) hpos ?_
    calc dualVecNorm (x + y) ^ 2
        = ∑ i, dualAbs (x i + y i) ^ 2 := dualVecNorm_sq (x + y)
      _ ≤ ∑ i, (dualAbs (x i) + dualAbs (y i)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_two_le_pow_two_of_nonneg (dualAbs_nonneg _) (dualAbs_add_le (x i) (y i))
      _ = (∑ i, dualAbs (x i) ^ 2) + (∑ i, dualAbs (y i) ^ 2) +
            2 * ∑ i, dualAbs (x i) * dualAbs (y i) := by
          have hexp : ∀ i, (dualAbs (x i) + dualAbs (y i)) ^ 2 =
              dualAbs (x i) ^ 2 + dualAbs (y i) ^ 2 + 2 * (dualAbs (x i) * dualAbs (y i)) :=
            fun i ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ dualVecNorm x ^ 2 + dualVecNorm y ^ 2 + 2 * (dualVecNorm x * dualVecNorm y) := by
          rw [← dualVecNorm_sq x, ← dualVecNorm_sq y]
          have h2 : (0 : ℝ[ε]) ≤ 2 := (le_iff 0 2).mpr (Or.inl (by norm_num [fst_ofNat_dual 2]))
          exact add_le_add_right
            (dualMul_le_mul_of_nonneg_left (sum_dualAbs_mul_le_dualVecNorm_mul x y) h2) _
      _ = (dualVecNorm x + dualVecNorm y) ^ 2 := by ring

end DualComplexVecNorm

section OrthonormalDualBasis

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An indexed family `v : n → n → ℂ[ε]` of `n` vectors in `n → ℂ[ε]` is an *orthonormal basis* of
`(ℂ[ε])^n` if `star (v i) ⬝ᵥ v j = δ_{ij}` for all `i, j : n`. -/
def IsOrthonormalDualBasis (v : n → n → ℂ[ε]) : Prop :=
  ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0

/-- Definitional characterization of `IsOrthonormalDualBasis`. -/
theorem isOrthonormalDualBasis_def (v : n → n → ℂ[ε]) :
    IsOrthonormalDualBasis v ↔ ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 :=
  Iff.rfl

@[simp, grind =]
theorem isOrthonormalDualBasis_iff (v : n → n → ℂ[ε]) :
    IsOrthonormalDualBasis v ↔ ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 :=
  Iff.rfl

/-- Every member `v i` of an orthonormal dual complex basis is a unit dual complex vector. -/
theorem IsOrthonormalDualBasis.isUnitDualVec {v : n → n → ℂ[ε]} (hv : IsOrthonormalDualBasis v)
    (i : n) : IsUnitDualVec (v i) := by
  rw [isUnitDualVec_iff_dotProduct_self]
  simpa using hv i i

end OrthonormalDualBasis

section BenchmarkWitness

/-- Concrete non-vacuity benchmark on `Fin 2 → ℂ[ε]` exhibiting appreciable vectors `x = ![3, 0]`
and `y = ![0, 4i]` satisfying the strict triangle inequality
`dualVecNorm (x + y) = 5 < 7 = dualVecNorm x + dualVecNorm y`, together with a nonzero
infinitesimal vector `z = ![3ε, 4iε]` whose norm `5 • ε` satisfies `0 < dualVecNorm z < 1`. -/
theorem dualVecNorm_fin_two_witness :
    ∃ x y z : Fin 2 → ℂ[ε],
      IsAppreciableVec x ∧ IsAppreciableVec y ∧ z ≠ 0 ∧ IsInfinitesimalVec z ∧
        dualVecNorm x = 3 ∧ dualVecNorm y = 4 ∧ dualVecNorm (x + y) = 5 ∧
        dualVecNorm (x + y) < dualVecNorm x + dualVecNorm y ∧
        dualVecNorm z = (5 : ℝ) • ε ∧ 0 < dualVecNorm z ∧ dualVecNorm z < 1 := by
  let x : Fin 2 → ℂ[ε] := ![3, 0]
  let y : Fin 2 → ℂ[ε] := ![0, 4 * inl Complex.I]
  let z : Fin 2 → ℂ[ε] := ![3 * ε, 4 * inl Complex.I * ε]
  have h3 : (3 : ℂ[ε]) = ofReal 3 := by
    rw [← inl_ofNat_dual 3, ← inl_ofNat_dual (R := ℝ) 3, ofReal_inl]
    simp
  have h4 : (4 : ℂ[ε]) = ofReal 4 := by
    rw [← inl_ofNat_dual 4, ← inl_ofNat_dual (R := ℝ) 4, ofReal_inl]
    simp
  have h3_re : (3 : ℝ[ε]) = inl 3 := (inl_ofNat_dual 3).symm
  have h4_re : (4 : ℝ[ε]) = inl 4 := (inl_ofNat_dual 4).symm
  have h5_re : (5 : ℝ[ε]) = inl 5 := (inl_ofNat_dual 5).symm
  have h7_re : (7 : ℝ[ε]) = inl 7 := (inl_ofNat_dual 7).symm
  have h9_re : (9 : ℝ[ε]) = inl 9 := (inl_ofNat_dual 9).symm
  have h16_re : (16 : ℝ[ε]) = inl 16 := (inl_ofNat_dual 16).symm
  have h25_re : (25 : ℝ[ε]) = inl 25 := (inl_ofNat_dual 25).symm
  have hI : dualAbs (inl Complex.I) = 1 := by
    rw [dualAbs_of_isAppreciable (by simp [IsAppreciable])]
    ext <;> simp
  have hnx : dualVecNorm x = 3 := by
    refine (eq_dualSqrt_of_sq_eq ?_ (dualVecNorm_sq x)).trans ?_
    · rw [fst_dualVecNorm, Fin.sum_univ_two]
      simp [x, fst_ofNat_dual 3]
    · have hsum : (∑ i : Fin 2, dualAbs (x i) ^ 2) = 9 := by
        rw [Fin.sum_univ_two]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          dualAbs_zero]
        rw [h3, dualAbs_ofReal_of_nonneg (h3_re ▸ (le_iff 0 (inl 3)).mpr (Or.inl (by norm_num)))]
        norm_num
      rw [hsum, h9_re, dualSqrt_of_fst_pos (by simp), h3_re]
      ext
      · simp [show (9 : ℝ) = 3 ^ 2 by norm_num]
      · simp
  have hny : dualVecNorm y = 4 := by
    refine (eq_dualSqrt_of_sq_eq ?_ (dualVecNorm_sq y)).trans ?_
    · rw [fst_dualVecNorm, Fin.sum_univ_two]
      simp [y, fst_ofNat_dual 4]
    · have hsum : (∑ i : Fin 2, dualAbs (y i) ^ 2) = 16 := by
        rw [Fin.sum_univ_two]
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          dualAbs_zero, dualAbs_mul, hI]
        rw [h4, dualAbs_ofReal_of_nonneg (h4_re ▸ (le_iff 0 (inl 4)).mpr (Or.inl (by norm_num)))]
        norm_num
      rw [hsum, h16_re, dualSqrt_of_fst_pos (by simp), h4_re]
      ext
      · simp [show (16 : ℝ) = 4 ^ 2 by norm_num]
      · simp
  have hnxy : dualVecNorm (x + y) = 5 := by
    refine (eq_dualSqrt_of_sq_eq ?_ (dualVecNorm_sq (x + y))).trans ?_
    · rw [fst_dualVecNorm, Fin.sum_univ_two]
      simp only [Pi.add_apply, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_zero, zero_add, fst_mul, fst_inl, fst_ofNat_dual 3,
        fst_ofNat_dual 4]
      norm_num
    · have hsum : (∑ i : Fin 2, dualAbs ((x + y) i) ^ 2) = 25 := by
        rw [Fin.sum_univ_two]
        simp only [Pi.add_apply, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, add_zero, zero_add, dualAbs_mul, hI]
        rw [h3, h4,
          dualAbs_ofReal_of_nonneg (h3_re ▸ (le_iff 0 (inl 3)).mpr (Or.inl (by norm_num))),
          dualAbs_ofReal_of_nonneg (h4_re ▸ (le_iff 0 (inl 4)).mpr (Or.inl (by norm_num)))]
        norm_num
      rw [hsum, h25_re, dualSqrt_of_fst_pos (by simp), h5_re]
      ext
      · simp [show (25 : ℝ) = 5 ^ 2 by norm_num]
      · simp
  have hz_inf : IsInfinitesimalVec z := fun i ↦ by
    fin_cases i <;> simp [z, IsInfinitesimal]
  have hnz : dualVecNorm z = (5 : ℝ) • ε := by
    rw [dualVecNorm_def,
      ite_eq_right (not_not.mpr ((isInfinitesimalVec_iff_fst_eq_zero z).mp hz_inf)),
      ← inr_eq_smul_eps]
    ext
    · rfl
    · rw [snd_inr, snd_inr, Fin.sum_univ_two]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        DualNumber.snd_mul, fst_ofNat_dual 3, fst_ofNat_dual 4, fst_mul, fst_inl, snd_eps,
        mul_one, snd_ofNat_dual 3, snd_ofNat_dual 4, snd_inl, mul_zero, add_zero, fst_eps,
        zero_mul]
      norm_num
      simp [show (25 : ℝ) = 5 ^ 2 by norm_num]
  refine ⟨x, y, z, ⟨0, by simp [x, IsAppreciable, fst_ofNat_dual 3]⟩,
    ⟨1, by simp [y, IsAppreciable, fst_ofNat_dual 4]⟩, ?_, hz_inf, hnx, hny, hnxy, ?_, hnz, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : Fin 2 → ℂ[ε] ↦ (v 0).snd) h
    simp [z, fst_ofNat_dual 3] at h0
  · rw [hnxy, hnx, hny, show (3 : ℝ[ε]) + 4 = 7 by norm_num, h5_re, h7_re, inl_lt_inl_iff]
    norm_num
  · rw [hnz, ← inr_eq_smul_eps, lt_iff]
    right
    norm_num
  · rw [hnz, ← inr_eq_smul_eps, lt_iff]
    left
    norm_num

end BenchmarkWitness

end Papers.arxiv_2201_12781
