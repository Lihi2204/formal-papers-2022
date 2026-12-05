module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Linear and Abstract Incremental Gains

Formalizes Sections 1–2 and Eq. (9) in Section 3.2 of Kousoulidis and Forni (`arXiv:2207.04334v1`)
inside `Papers.arxiv_2207_04334`.

## Main declarations

`IsEntrywiseNonneg`, `IsOffDiagNonneg`, `exists_entrywiseNonneg_add_smul_of_isOffDiagNonneg`,
`hStack`, `vStack`, `triSign`, `vecSgn`, `vecL1Norm`, `vecL1Norm_eq_piLp_norm`,
`exists_nonneg_hStack_mulVec_eq`, `abs_dotProduct_le_vecL1Norm_mul_norm`,
`norm_mulVec_le_iff_vStack_le`, `l1SignalNorm`, `IsL1VecSignal`, `truncatedL1SignalNorm`,
`l1SignalNorm_le_of_forall_truncated_le`, `linftySignalNorm`, `IsLinftyVecSignal`,
`loneIncrGainRel`, `loneIncrGain`, `linftyIncrGainRel`, `linftyIncrGain`, `impulseResponseOp`,
`impulseLoneFormula`, `impulseLinftyFormula`, `loneIncrGainRel_impulseResponseOp`,
`linftyIncrGainRel_impulseResponseOp`, `lpSignalNorm`, `lpSignalNorm_impulseResponseOp_le`,
`integral_abs_eq_integral_of_nonneg`, `IsOpenStateSpaceTraj`, `openStateSpaceRel`,
`loneIncrGainRel_openStateSpaceRel_le`, `linftySignalNorm_output_le_of_unit_invariance`,
`linftyIncrGainRel_openStateSpaceRel_le`, `IsVariationalTraj`,
`linftySignalNorm_sub_le_of_variational`, `l1SignalNorm_sub_le_of_variational`.

## Source correspondence & errata

`{preamble,paper}.tex` Sections 1–2, 3.2 (Eq. (9)). Errata: none.
-/

@[expose] public section
namespace Papers.arxiv_2207_04334
open Filter MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### 1. Matrix Notation Helpers -/
section Nonneg
variable {r c m : Type*}
/-- Entrywise nonnegativity of a real matrix: `0 ≤ M i j` for all `i` and `j`. -/
def IsEntrywiseNonneg (M : Matrix r c ℝ) : Prop := ∀ i j, 0 ≤ M i j
theorem isEntrywiseNonneg_def (M : Matrix r c ℝ) : IsEntrywiseNonneg M ↔ ∀ i j, 0 ≤ M i j := Iff.rfl
@[simp, grind =] theorem isEntrywiseNonneg_iff {M : Matrix r c ℝ} :
    IsEntrywiseNonneg M ↔ ∀ i j, 0 ≤ M i j := Iff.rfl
/-- Transposition preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.transpose {M : Matrix r c ℝ} (hM : IsEntrywiseNonneg M) :
    IsEntrywiseNonneg Mᵀ := fun i j ↦ hM j i
/-- Off-diagonal nonnegativity of a square real matrix: `0 ≤ M i j` for all `i ≠ j`. -/
def IsOffDiagNonneg (M : Matrix m m ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ M i j
theorem isOffDiagNonneg_def (M : Matrix m m ℝ) : IsOffDiagNonneg M ↔ ∀ i j, i ≠ j → 0 ≤ M i j :=
  Iff.rfl
@[simp, grind =] theorem isOffDiagNonneg_iff {M : Matrix m m ℝ} :
    IsOffDiagNonneg M ↔ ∀ i j, i ≠ j → 0 ≤ M i j := Iff.rfl
/-- Transposition preserves off-diagonal nonnegativity. -/
theorem IsOffDiagNonneg.transpose {M : Matrix m m ℝ} (hM : IsOffDiagNonneg M) :
    IsOffDiagNonneg Mᵀ := fun i j hij ↦ hM j i hij.symm
/-- Diagonal-shift decomposition of an off-diagonally nonnegative square matrix. -/
theorem exists_entrywiseNonneg_add_smul_of_isOffDiagNonneg [Fintype m] {M : Matrix m m ℝ}
    (hM : IsOffDiagNonneg M) : ∃ (Q : Matrix m m ℝ) (c : ℝ), IsEntrywiseNonneg Q ∧
      (∀ v : m → ℝ, M *ᵥ v = Q *ᵥ v + c • v) ∧ (∀ v : m → ℝ, Mᵀ *ᵥ v = Qᵀ *ᵥ v + c • v) := by
  classical
  let α : ℝ := ∑ k : m, max (-M k k) 0; let Q : Matrix m m ℝ := M + α • (1 : Matrix m m ℝ)
  refine ⟨Q, -α, fun i j ↦ ?_, fun v ↦ by ext i; simp [Q, Matrix.add_mulVec, Matrix.smul_mulVec],
    fun v ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; have ht : -M i i ≤ α := (le_max_left _ 0).trans <|
        Finset.single_le_sum (fun k _ ↦ le_max_right (-M k k) 0) (Finset.mem_univ i)
      simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · simp [Q, hij, hM i j hij]
  · have hQT : Qᵀ = Mᵀ + α • (1 : Matrix m m ℝ) := by
      ext a b; by_cases hab : a = b; · subst hab; simp [Q]
      · simp [Q, hab, Ne.symm hab]
    ext i; simp [hQT, Matrix.add_mulVec, Matrix.smul_mulVec]
end Nonneg
section Stack
variable {r r₁ r₂ c c₁ c₂ R : Type*}
/-- Horizontal stacking `[A, B]` of two matrices with the same row index type. -/
def hStack (A : Matrix r c₁ R) (B : Matrix r c₂ R) : Matrix r (c₁ ⊕ c₂) R :=
  Matrix.of fun i j ↦ Sum.elim (A i) (B i) j
/-- Vertical stacking `[A; B]` of two matrices with the same column index type. -/
def vStack (A : Matrix r₁ c R) (B : Matrix r₂ c R) : Matrix (r₁ ⊕ r₂) c R :=
  Matrix.of fun i j ↦ Sum.elim (fun r ↦ A r j) (fun r ↦ B r j) i
theorem hStack_def (A : Matrix r c₁ R) (B : Matrix r c₂ R) :
    hStack A B = Matrix.of fun i j ↦ Sum.elim (A i) (B i) j := rfl
theorem vStack_def (A : Matrix r₁ c R) (B : Matrix r₂ c R) :
    vStack A B = Matrix.of fun i j ↦ Sum.elim (fun r ↦ A r j) (fun r ↦ B r j) i := rfl
@[simp, grind =] theorem hStack_apply_inl (A : Matrix r c₁ R) (B : Matrix r c₂ R) (i : r)
    (j : c₁) : hStack A B i (.inl j) = A i j := rfl
@[simp, grind =] theorem hStack_apply_inr (A : Matrix r c₁ R) (B : Matrix r c₂ R) (i : r)
    (j : c₂) : hStack A B i (.inr j) = B i j := rfl
@[simp, grind =] theorem vStack_apply_inl (A : Matrix r₁ c R) (B : Matrix r₂ c R) (i : r₁)
    (j : c) : vStack A B (.inl i) j = A i j := rfl
@[simp, grind =] theorem vStack_apply_inr (A : Matrix r₁ c R) (B : Matrix r₂ c R) (i : r₂)
    (j : c) : vStack A B (.inr i) j = B i j := rfl
@[simp] theorem transpose_hStack (A : Matrix r c₁ R) (B : Matrix r c₂ R) :
    (hStack A B)ᵀ = vStack Aᵀ Bᵀ := by ext i j; cases i <;> rfl
@[simp] theorem transpose_vStack (A : Matrix r₁ c R) (B : Matrix r₂ c R) :
    (vStack A B)ᵀ = hStack Aᵀ Bᵀ := by ext i j; cases j <;> rfl
@[simp] theorem hStack_mulVec_sumElim [Fintype c₁] [Fintype c₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix r c₁ R) (B : Matrix r c₂ R) (u : c₁ → R) (v : c₂ → R) :
    hStack A B *ᵥ Sum.elim u v = A *ᵥ u + B *ᵥ v := by
  ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
@[simp] theorem vStack_mulVec [Fintype c] [NonUnitalNonAssocSemiring R] (A : Matrix r₁ c R)
    (B : Matrix r₂ c R) (v : c → R) : vStack A B *ᵥ v = Sum.elim (A *ᵥ v) (B *ᵥ v) := by
  ext i; cases i <;> rfl
end Stack

/-! ### 2. Sign Functions and Vector Norms -/
/-- Three-valued real sign function: `-1` if `x < 0`, `0` if `x = 0`, `1` if `0 < x`. -/
noncomputable def triSign (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0
theorem triSign_def (x : ℝ) : triSign x = if x < 0 then -1 else if 0 < x then 1 else 0 := rfl
@[simp] theorem triSign_of_neg {x : ℝ} (hx : x < 0) : triSign x = -1 := by simp [triSign, hx]
@[simp] theorem triSign_zero : triSign 0 = 0 := by simp [triSign]
@[simp] theorem triSign_of_pos {x : ℝ} (hx : 0 < x) : triSign x = 1 := by
  simp [triSign, hx, hx.not_gt]
@[simp] theorem triSign_mul_self_eq_abs (x : ℝ) : triSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [*, abs_of_neg, abs_of_pos]
/-- The absolute value of `triSign x` is at most `1`. -/
theorem abs_triSign_le_one (x : ℝ) : |triSign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [*]
/-- `triSign` is Borel measurable. -/
theorem measurable_triSign : Measurable triSign := Measurable.ite measurableSet_Iio
  measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

section VecNorms
variable {ι : Type*}
/-- Componentwise sign vector `vecSgn v i = triSign (v i)`. -/
noncomputable def vecSgn (v : ι → ℝ) : ι → ℝ := fun i ↦ triSign (v i)
theorem vecSgn_def (v : ι → ℝ) : vecSgn v = fun i ↦ triSign (v i) := rfl
@[simp] theorem vecSgn_apply (v : ι → ℝ) (i : ι) : vecSgn v i = triSign (v i) := rfl
section FintypeVec
variable [Fintype ι]
/-- Finite-dimensional `ℓ₁` vector norm `|v|₁ = ∑ i, |v i|`. -/
noncomputable def vecL1Norm (v : ι → ℝ) : ℝ := ∑ i, |v i|
theorem vecL1Norm_def (v : ι → ℝ) : vecL1Norm v = ∑ i, |v i| := rfl
@[simp, grind =] theorem vecL1Norm_zero : vecL1Norm (0 : ι → ℝ) = 0 := by simp [vecL1Norm]
@[simp, grind =] theorem vecL1Norm_neg (v : ι → ℝ) : vecL1Norm (-v) = vecL1Norm v := by
  simp [vecL1Norm]
@[simp, grind =] theorem vecL1Norm_smul (c : ℝ) (v : ι → ℝ) :
    vecL1Norm (c • v) = |c| * vecL1Norm v := by simp [vecL1Norm, abs_mul, Finset.mul_sum]
/-- Nonnegativity of `Dynamics.vecL1Norm`. -/
theorem vecL1Norm_nonneg (v : ι → ℝ) : 0 ≤ vecL1Norm v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Triangle inequality for `Dynamics.vecL1Norm`. -/
theorem vecL1Norm_add_le (u v : ι → ℝ) : vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v :=
  (Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)).trans_eq Finset.sum_add_distrib
/-- Identification of `Dynamics.vecL1Norm` with the canonical `PiLp 1` norm. -/
theorem vecL1Norm_eq_piLp_norm (v : ι → ℝ) : ‖WithLp.toLp 1 v‖ = vecL1Norm v := by
  rw [PiLp.norm_eq_of_L1, vecL1Norm_def]; simp only [Real.norm_eq_abs]
@[simp] theorem vecSgn_dotProduct_self_eq_vecL1Norm (v : ι → ℝ) :
    vecSgn v ⬝ᵥ v = vecL1Norm v := by simp [dotProduct, vecSgn, vecL1Norm]
/-- The `ℓ_∞` sup norm of a vector is bounded above by its `ℓ₁` norm. -/
theorem norm_le_vecL1Norm (v : ι → ℝ) : ‖v‖ ≤ vecL1Norm v :=
  (pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg v)).mpr fun i ↦ (Real.norm_eq_abs (v i)).trans_le <|
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)
/-- Hölder's `(ℓ₁, ℓ_∞)` inequality for the dot product on finite index types. -/
theorem abs_dotProduct_le_vecL1Norm_mul_norm (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ vecL1Norm u * ‖v‖ :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| by
    rw [vecL1Norm_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v i)) (abs_nonneg _))
end FintypeVec
/-- Positive-negative decomposition of an input vector `w : n_w → ℝ` through `[B, -B]`. -/
theorem exists_nonneg_hStack_mulVec_eq {n n_w : Type*} [Fintype n_w] (w : n_w → ℝ) :
    ∃ p : n_w ⊕ n_w → ℝ, 0 ≤ p ∧ (1 : n_w ⊕ n_w → ℝ) ⬝ᵥ p = vecL1Norm w ∧
      ∀ (B : Matrix n n_w ℝ), hStack B (-B) *ᵥ p = B *ᵥ w := by
  let wP : n_w → ℝ := fun j ↦ max (w j) 0; let wN : n_w → ℝ := fun j ↦ max (-w j) 0
  refine ⟨Sum.elim wP wN, fun k ↦ by cases k <;> exact le_max_right _ _, ?_, fun B ↦ ?_⟩
  · simp only [dotProduct, Fintype.sum_sum_type, Pi.one_apply, one_mul, Sum.elim_inl,
      Sum.elim_inr, ← Finset.sum_add_distrib, vecL1Norm_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases le_total 0 (w j) with hj | hj <;> simp [wP, wN, hj, abs_of_nonneg, abs_of_nonpos]
  · rw [hStack_mulVec_sumElim, Matrix.neg_mulVec, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
    congr 1; ext j; rcases le_total 0 (w j) with hj | hj <;>
      simp [wP, wN, hj, neg_nonpos.mpr, neg_nonneg.mpr]
/-- Sup-norm bound `‖C *ᵥ x‖ ≤ c` characterized via vertical stacking `[C; -C] *ᵥ x ≤ c • 1`. -/
theorem norm_mulVec_le_iff_vStack_le {n n_z : Type*} [Fintype n] [Fintype n_z]
    {C : Matrix n_z n ℝ} {x : n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖C *ᵥ x‖ ≤ c ↔ vStack C (-C) *ᵥ x ≤ c • 1 := by
  rw [pi_norm_le_iff_of_nonneg hc, vStack_mulVec, Pi.le_def]
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Matrix.neg_mulVec, Pi.neg_apply, Real.norm_eq_abs, abs_le]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ neg_le.mp (h i).1⟩, fun h i ↦ ⟨neg_le.mp (h.2 i), h.1 i⟩⟩
end VecNorms

/-! ### 3. Signal Spaces and Incremental Gains -/
section Signals
variable {ι n_w n_z : Type*} [Fintype ι] [Fintype n_w] [Fintype n_z]
/-- Extended-nonnegative `ℒ₁` norm of a vector-valued signal on `[0, ∞)`. -/
noncomputable def l1SignalNorm (w : ℝ → ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecL1Norm (w t))
theorem l1SignalNorm_def (w : ℝ → ι → ℝ) :
    l1SignalNorm w = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecL1Norm (w t)) := rfl
/-- Membership of a vector signal in `ℒ₁([0, ∞))`: measurable on `[0, ∞)` with finite norm. -/
def IsL1VecSignal (w : ℝ → ι → ℝ) : Prop :=
  AEStronglyMeasurable w (volume.restrict (Set.Ici 0)) ∧ l1SignalNorm w < ⊤
theorem isL1VecSignal_def (w : ℝ → ι → ℝ) : IsL1VecSignal w ↔
    AEStronglyMeasurable w (volume.restrict (Set.Ici 0)) ∧ l1SignalNorm w < ⊤ := Iff.rfl
/-- The zero signal belongs to `ℒ₁([0, ∞))`. -/
theorem isL1VecSignal_zero : IsL1VecSignal (0 : ℝ → ι → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp [l1SignalNorm]⟩

private theorem aestronglyMeasurable_vecL1Norm {w : ℝ → ι → ℝ} {μ : Measure ℝ}
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (fun t ↦ vecL1Norm (w t)) μ := by
  rw [show (fun t ↦ vecL1Norm (w t)) = ∑ i : ι, fun t ↦ |w t i| from by ext t; simp [vecL1Norm_def]]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (continuous_abs.comp (continuous_apply i)).comp_aestronglyMeasurable hw

/-- `IsL1VecSignal` is closed under subtraction. -/
theorem IsL1VecSignal.sub {w₁ w₂ : ℝ → ι → ℝ} (hw₁ : IsL1VecSignal w₁) (hw₂ : IsL1VecSignal w₂) :
    IsL1VecSignal (w₁ - w₂) := ⟨hw₁.1.sub hw₂.1, lt_of_le_of_lt ((lintegral_mono fun t ↦ by
  dsimp only [Function.comp_def]
  rw [← ENNReal.ofReal_add (vecL1Norm_nonneg _) (vecL1Norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [sub_eq_add_neg] using vecL1Norm_add_le (w₁ t) (-w₂ t))).trans_eq
  (lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable
    (aestronglyMeasurable_vecL1Norm hw₁.1).aemeasurable) _))
  (ENNReal.add_lt_top.mpr ⟨hw₁.2, hw₂.2⟩)⟩
/-- An `IsL1VecSignal` is Bochner integrable on `[0, ∞)`. -/
theorem IsL1VecSignal.integrableOn {w : ℝ → ι → ℝ} (hw : IsL1VecSignal w) :
    IntegrableOn w (Set.Ici 0) := ⟨hw.1, lt_of_le_of_lt (lintegral_mono fun t ↦ by
  rw [← eNorm_norm (w t), Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_le_vecL1Norm (w t))) hw.2⟩
/-- The scalar `ℓ₁`-norm profile of an `IsL1VecSignal` is Bochner integrable on `[0, ∞)`. -/
theorem IsL1VecSignal.integrableOn_vecL1Norm {w : ℝ → ι → ℝ} (hw : IsL1VecSignal w) :
    IntegrableOn (fun t ↦ vecL1Norm (w t)) (Set.Ici 0) :=
  ⟨aestronglyMeasurable_vecL1Norm hw.1, by
    simpa [HasFiniteIntegral, show (∫⁻ t in Set.Ici (0 : ℝ), ‖vecL1Norm (w t)‖ₑ) = l1SignalNorm w
      from lintegral_congr fun t ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (vecL1Norm_nonneg _)]] using hw.2⟩
/-- An `IsL1VecSignal` is interval integrable on `0..T` for every `T ≥ 0`. -/
theorem IsL1VecSignal.intervalIntegrable {w : ℝ → ι → ℝ} (hw : IsL1VecSignal w)
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable w volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hw.integrableOn.mono_set fun x (h : x ∈ Set.Ioc 0 T) ↦ h.1.le)
/-- Finite-horizon truncated `ℒ₁` norm `∫ t in 0..T, |w t|₁`. -/
noncomputable def truncatedL1SignalNorm (w : ℝ → ι → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, vecL1Norm (w t)
theorem truncatedL1SignalNorm_def (w : ℝ → ι → ℝ) (T : ℝ) :
    truncatedL1SignalNorm w T = ∫ t in (0 : ℝ)..T, vecL1Norm (w t) := rfl
/-- For `T ≥ 0` and an `IsL1VecSignal`, `truncatedL1SignalNorm w T ≤ (l1SignalNorm w).toReal`. -/
theorem truncatedL1SignalNorm_le_toReal_l1SignalNorm {w : ℝ → ι → ℝ} (hw : IsL1VecSignal w)
    {T : ℝ} (hT : 0 ≤ T) : truncatedL1SignalNorm w T ≤ (l1SignalNorm w).toReal := by
  rw [truncatedL1SignalNorm_def, intervalIntegral.integral_of_le hT]
  have h1 := setIntegral_mono_set hw.integrableOn_vecL1Norm (ae_of_all _ fun t ↦ vecL1Norm_nonneg _)
    (ae_of_all _ fun x (h : x ∈ Set.Ioc 0 T) ↦ h.1.le)
  have h2 := ofReal_integral_eq_lintegral_ofReal hw.integrableOn_vecL1Norm
    (ae_of_all _ fun t ↦ vecL1Norm_nonneg _)
  rw [← l1SignalNorm_def w] at h2
  rw [← h2, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun t _ ↦
    vecL1Norm_nonneg _)]; exact h1

private lemma lintegral_Ici_eq_iSup_Ioc {f : ℝ → ℝ≥0∞}
    (hf : ∀ n : ℕ, AEMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) ((n : ℝ) + 1)))) :
    (∫⁻ t in Set.Ici (0 : ℝ), f t) = ⨆ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), f t := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Ioc (0 : ℝ) ((n : ℝ) + 1)).indicator f
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (by
      obtain ⟨n, htn⟩ := exists_nat_gt t
      exact le_antisymm (iSup_le fun k ↦ by by_cases hk : t ∈ Set.Ioc (0 : ℝ) ((k : ℝ) + 1) <;>
        simp [g, hk]) (le_iSup_of_le n (by simp [g, show t ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) from
          ⟨ht, by linarith⟩])) : (⨆ n : ℕ, g n t) = f t).symm,
    lintegral_iSup' (fun n ↦ ((aemeasurable_indicator_iff measurableSet_Ioc).mpr
      (hf n)).mono_measure Measure.restrict_le_self) (ae_of_all _ fun t a b hab ↦ by
        by_cases ht : t ∈ Set.Ioc (0 : ℝ) ((a : ℝ) + 1)
        · have htb : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) + 1) := ⟨ht.1, ht.2.trans (by gcongr)⟩
          dsimp only [g]; rw [Set.indicator_of_mem ht, Set.indicator_of_mem htb]
        · dsimp only [g]; rw [Set.indicator_of_notMem ht]; exact zero_le)]
  exact iSup_congr fun n ↦ by rw [setLIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_left.mpr fun x (h : x ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1)) ↦ h.1]

/-- Monotone-limit characterization bounding `l1SignalNorm w` by uniform finite-horizon bounds. -/
theorem l1SignalNorm_le_of_forall_truncated_le (w : ℝ → ι → ℝ) {B : ℝ}
    (hint : ∀ T ≥ 0, IntervalIntegrable (fun t ↦ vecL1Norm (w t)) volume 0 T)
    (hle : ∀ T ≥ 0, truncatedL1SignalNorm w T ≤ B) : l1SignalNorm w ≤ ENNReal.ofReal B := by
  have hint_n : ∀ n : ℕ, IntegrableOn (fun t ↦ vecL1Norm (w t)) (Set.Ioc 0 ((n : ℝ) + 1)) :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (hint ((n : ℝ) + 1) (by positivity))
  rw [l1SignalNorm_def, lintegral_Ici_eq_iSup_Ioc (f := fun t ↦ ENNReal.ofReal (vecL1Norm (w t)))
    fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (hint_n n).aestronglyMeasurable.aemeasurable]
  refine iSup_le fun n ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n) (ae_of_all _ fun t ↦ vecL1Norm_nonneg _),
    ← intervalIntegral.integral_of_le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hle ((n : ℝ) + 1) (by positivity))

/-- Extended-nonnegative `ℒ_∞` norm of a vector-valued signal on `[0, ∞)`. -/
noncomputable def linftySignalNorm (w : ℝ → ι → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ici (0 : ℝ), ENNReal.ofReal ‖w t‖
theorem linftySignalNorm_def (w : ℝ → ι → ℝ) :
    linftySignalNorm w = ⨆ t : Set.Ici (0 : ℝ), ENNReal.ofReal ‖w t‖ := rfl
/-- Boundedness of a vector signal in `ℒ_∞([0, ∞))`. -/
def IsLinftyVecSignal (w : ℝ → ι → ℝ) : Prop := linftySignalNorm w < ⊤
theorem isLinftyVecSignal_def (w : ℝ → ι → ℝ) : IsLinftyVecSignal w ↔ linftySignalNorm w < ⊤ :=
  Iff.rfl
@[simp] theorem linftySignalNorm_le_ofReal_iff (w : ℝ → ι → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    linftySignalNorm w ≤ ENNReal.ofReal γ ↔ ∀ t ≥ 0, ‖w t‖ ≤ γ := by
  simp only [linftySignalNorm_def, iSup_le_iff, Subtype.forall, Set.mem_Ici,
    ENNReal.ofReal_le_ofReal_iff hγ]
/-- The zero signal belongs to `ℒ_∞([0, ∞))`. -/
theorem isLinftyVecSignal_zero : IsLinftyVecSignal (0 : ℝ → ι → ℝ) := by
  simp [IsLinftyVecSignal, linftySignalNorm]
/-- `IsLinftyVecSignal` is closed under subtraction. -/
theorem IsLinftyVecSignal.sub {w₁ w₂ : ℝ → ι → ℝ} (hw₁ : IsLinftyVecSignal w₁)
    (hw₂ : IsLinftyVecSignal w₂) : IsLinftyVecSignal (w₁ - w₂) :=
  lt_of_le_of_lt (iSup_le fun t ↦ (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans <|
    (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).le.trans <| add_le_add
      (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖w₁ s‖) t)
      (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖w₂ s‖) t))
    (ENNReal.add_lt_top.mpr ⟨hw₁, hw₂⟩)

/-- Incremental `ℒ₁` gain of an input-output signal relation `R`. -/
noncomputable def loneIncrGainRel (R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop) : ℝ≥0∞ :=
  sSup {q | ∃ w₁ z₁ w₂ z₂, R w₁ z₁ ∧ R w₂ z₂ ∧ IsL1VecSignal (w₁ - w₂) ∧
    0 < l1SignalNorm (w₁ - w₂) ∧ q = l1SignalNorm (z₁ - z₂) / l1SignalNorm (w₁ - w₂)}
/-- Incremental `ℒ₁` gain of an input-output operator `G`. -/
noncomputable def loneIncrGain (G : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ)) : ℝ≥0∞ :=
  loneIncrGainRel fun w z ↦ z = G w
/-- Incremental `ℒ_∞` gain of an input-output signal relation `R`. -/
noncomputable def linftyIncrGainRel (R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop) : ℝ≥0∞ :=
  sSup {q | ∃ w₁ z₁ w₂ z₂, R w₁ z₁ ∧ R w₂ z₂ ∧ IsLinftyVecSignal (w₁ - w₂) ∧
    0 < linftySignalNorm (w₁ - w₂) ∧
    q = linftySignalNorm (z₁ - z₂) / linftySignalNorm (w₁ - w₂)}
/-- Incremental `ℒ_∞` gain of an input-output operator `G`. -/
noncomputable def linftyIncrGain (G : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ)) : ℝ≥0∞ :=
  linftyIncrGainRel fun w z ↦ z = G w

omit [Fintype n_w] [Fintype n_z] in
private lemma incrGainRel_le_ofReal_iff (nw : (ℝ → n_w → ℝ) → ℝ≥0∞)
    (nz : (ℝ → n_z → ℝ) → ℝ≥0∞) (isSig : (ℝ → n_w → ℝ) → Prop)
    (hfin : ∀ w, isSig w → nw w < ⊤) (R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop) (γ : ℝ) :
    sSup {q | ∃ w₁ z₁ w₂ z₂, R w₁ z₁ ∧ R w₂ z₂ ∧ isSig (w₁ - w₂) ∧ 0 < nw (w₁ - w₂) ∧
      q = nz (z₁ - z₂) / nw (w₁ - w₂)} ≤ ENNReal.ofReal γ ↔
      ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ → isSig (w₁ - w₂) → 0 < nw (w₁ - w₂) →
        nz (z₁ - z₂) ≤ ENNReal.ofReal γ * nw (w₁ - w₂) := by
  simp only [sSup_le_iff, Set.mem_ofPred_eq]
  exact ⟨fun h w₁ z₁ w₂ z₂ hr₁ hr₂ hS hpos ↦ (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne')
    (Or.inl (hfin _ hS).ne)).mp (h _ ⟨w₁, z₁, w₂, z₂, hr₁, hr₂, hS, hpos, rfl⟩),
    fun h q ⟨w₁, z₁, w₂, z₂, hr₁, hr₂, hS, hpos, hq⟩ ↦ hq ▸ (ENNReal.div_le_iff_le_mul
      (Or.inl hpos.ne') (Or.inl (hfin _ hS).ne)).mpr (h w₁ z₁ w₂ z₂ hr₁ hr₂ hS hpos)⟩

omit [Fintype n_w] [Fintype n_z] in
private lemma incrGain_eq_induced_of_sub (nw : (ℝ → n_w → ℝ) → ℝ≥0∞)
    (nz : (ℝ → n_z → ℝ) → ℝ≥0∞) (isSig : (ℝ → n_w → ℝ) → Prop)
    (G : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ)) (hsub : ∀ w₁ w₂, G (w₁ - w₂) = G w₁ - G w₂) :
    sSup {q | ∃ w₁ z₁ w₂ z₂, z₁ = G w₁ ∧ z₂ = G w₂ ∧ isSig (w₁ - w₂) ∧ 0 < nw (w₁ - w₂) ∧
      q = nz (z₁ - z₂) / nw (w₁ - w₂)} =
      sSup {q | ∃ w, isSig w ∧ 0 < nw w ∧ q = nz (G w) / nw w} := by
  have hzero : G 0 = 0 := by simpa using hsub 0 0
  congr 1; ext q; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨w₁, _, w₂, _, h1, h2, hS, hpos, hq⟩ ↦ ⟨w₁ - w₂, hS, hpos, by rw [hq, h1, h2, hsub]⟩,
    fun ⟨w, hS, hpos, hq⟩ ↦ ⟨w, G w, 0, G 0, rfl, rfl, by simpa using hS,
      by simpa using hpos, by simp [hzero, hq]⟩⟩

/-- Exact characterization of `loneIncrGainRel R ≤ ENNReal.ofReal γ₁`. -/
theorem loneIncrGainRel_le_ofReal_iff (R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop) (γ₁ : ℝ) :
    loneIncrGainRel R ≤ ENNReal.ofReal γ₁ ↔
      ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ → IsL1VecSignal (w₁ - w₂) →
        0 < l1SignalNorm (w₁ - w₂) →
        l1SignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ₁ * l1SignalNorm (w₁ - w₂) :=
  incrGainRel_le_ofReal_iff l1SignalNorm l1SignalNorm IsL1VecSignal (fun _ h ↦ h.2) R γ₁
/-- Upper bound on `loneIncrGainRel R` from an incremental `ℒ₁` Lipschitz inequality. -/
theorem loneIncrGainRel_le_ofReal_of_lip {R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop} {γ₁ : ℝ}
    (hlip : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ → IsL1VecSignal (w₁ - w₂) →
      l1SignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ₁ * l1SignalNorm (w₁ - w₂)) :
    loneIncrGainRel R ≤ ENNReal.ofReal γ₁ :=
  (loneIncrGainRel_le_ofReal_iff R γ₁).mpr fun w₁ z₁ w₂ z₂ hr₁ hr₂ hL1 _ ↦
    hlip w₁ z₁ w₂ z₂ hr₁ hr₂ hL1
/-- Exact characterization of `linftyIncrGainRel R ≤ ENNReal.ofReal γ_inf`. -/
theorem linftyIncrGainRel_le_ofReal_iff (R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop) (γ_inf : ℝ) :
    linftyIncrGainRel R ≤ ENNReal.ofReal γ_inf ↔
      ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ → IsLinftyVecSignal (w₁ - w₂) →
        0 < linftySignalNorm (w₁ - w₂) →
        linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ_inf * linftySignalNorm (w₁ - w₂) :=
  incrGainRel_le_ofReal_iff linftySignalNorm linftySignalNorm IsLinftyVecSignal
    (fun _ h ↦ h) R γ_inf
/-- Upper bound on `linftyIncrGainRel R` from an incremental `ℒ_∞` Lipschitz inequality. -/
theorem linftyIncrGainRel_le_ofReal_of_lip {R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop} {γ_inf : ℝ}
    (hlip : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ → IsLinftyVecSignal (w₁ - w₂) →
      linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ_inf * linftySignalNorm (w₁ - w₂)) :
    linftyIncrGainRel R ≤ ENNReal.ofReal γ_inf :=
  (linftyIncrGainRel_le_ofReal_iff R γ_inf).mpr fun w₁ z₁ w₂ z₂ hr₁ hr₂ hLinf _ ↦
    hlip w₁ z₁ w₂ z₂ hr₁ hr₂ hLinf
/-- For an additive operator `G`, incremental `ℒ₁` gain equals standard induced `ℒ₁` gain. -/
theorem loneIncrGain_eq_induced_of_sub {G : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ)}
    (hsub : ∀ w₁ w₂, G (w₁ - w₂) = G w₁ - G w₂) : loneIncrGain G = sSup {q | ∃ w, IsL1VecSignal w ∧
      0 < l1SignalNorm w ∧ q = l1SignalNorm (G w) / l1SignalNorm w} :=
  incrGain_eq_induced_of_sub l1SignalNorm l1SignalNorm IsL1VecSignal G hsub
/-- For an additive operator `G`, incremental `ℒ_∞` gain equals standard induced `ℒ_∞` gain. -/
theorem linftyIncrGain_eq_induced_of_sub {G : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ)}
    (hsub : ∀ w₁ w₂, G (w₁ - w₂) = G w₁ - G w₂) : linftyIncrGain G =
      sSup {q | ∃ w, IsLinftyVecSignal w ∧ 0 < linftySignalNorm w ∧
        q = linftySignalNorm (G w) / linftySignalNorm w} :=
  incrGain_eq_induced_of_sub linftySignalNorm linftySignalNorm IsLinftyVecSignal G hsub
end Signals

/-! ### 4. Linear Systems and Impulse-Response Gains -/
section LinearSystems
/-- Extended-nonnegative `ℒ_p` norm `(∫₀^∞ ∑_i |w_i(t)|^p dt)^{1/p}` on `[0, ∞)`. -/
noncomputable def lpSignalNorm {ι : Type*} [Fintype ι] (p : ℝ) (w : ℝ → ι → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ici (0 : ℝ), ∑ i : ι, ENNReal.ofReal |w t i| ^ p) ^ (1 / p)

variable {m n : Type*}

private lemma continuousOn_entry {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0))
    (i : m) (j : n) : ContinuousOn (fun t ↦ H t i j) (Set.Ici 0) :=
  (continuousOn_pi.mp ((continuousOn_pi.mp hH) i)) j

private lemma measurable_entry_indicator {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0))
    (i : m) (j : n) :
    Measurable ((Set.Ici (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal |H u i j|) := by
  have hm := (continuousOn_entry hH i j).measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    measurableSet_Ici
  rw [show ((Set.Ici (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal |H u i j|) =
      (Set.Ici (0 : ℝ)).indicator (ENNReal.ofReal ∘ abs ∘
        (Set.Ici (0 : ℝ)).piecewise (fun t ↦ H t i j) 0) from by
      ext u; by_cases hu : u ∈ Set.Ici (0 : ℝ) <;> simp [hu]]
  exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)).indicator
    measurableSet_Ici

private lemma aemeasurable_ofReal_abs_sub_mul {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) {w : ℝ → n → ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Set.Ici 0))) (t : ℝ) (i : m) (j : n) :
    AEMeasurable (fun τ ↦ ENNReal.ofReal |H (t - τ) i j|) (volume.restrict (Set.Ioc 0 t)) ∧
      AEMeasurable (fun τ ↦ ENNReal.ofReal |w τ j|) (volume.restrict (Set.Ioc 0 t)) :=
  ⟨ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.comp_aestronglyMeasurable
      (((continuousOn_entry hH i j).comp (continuous_const.sub continuous_id).continuousOn
        fun _ (hτ : _ ∈ Set.Ioc 0 t) ↦ sub_nonneg.mpr hτ.2).aestronglyMeasurable
        measurableSet_Ioc)).aemeasurable,
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.comp_aestronglyMeasurable
      ((continuous_apply j).comp_aestronglyMeasurable (hw.mono_measure (Measure.restrict_mono
        (fun _ (h : _ ∈ Set.Ioc 0 t) ↦ h.1.le) le_rfl)))).aemeasurable⟩

private lemma lintegral_Ioc_sub_le_Ici (f : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ τ in Set.Ioc (0 : ℝ) t, f (t - τ)) ≤ ∫⁻ u in Set.Ici (0 : ℝ), f u := by
  let g : ℝ → ℝ≥0∞ := (Set.Ici (0 : ℝ)).indicator f
  have hsub : (∫⁻ τ, g (t - τ)) = ∫⁻ u, g u := by
    rw [show (∫⁻ τ, g (t - τ)) = ∫⁻ τ, g (t + -τ) from
        lintegral_congr fun τ ↦ by rw [sub_eq_add_neg],
      show (∫⁻ τ, g (t + -τ)) = ∫⁻ u, g (t + u) from by
        simpa [Measure.map_neg_eq_self (volume : Measure ℝ)] using
          (lintegral_map_equiv (μ := volume) (fun u ↦ g (t + u)) (MeasurableEquiv.neg ℝ)).symm,
      lintegral_add_left_eq_self g t]
  exact (setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun τ hτ ↦ by
    simp [g, sub_nonneg.mpr hτ.2])).trans ((setLIntegral_le_lintegral _ _).trans
      (hsub.trans (lintegral_indicator measurableSet_Ici _)).le)

/-- Remark 1: for positive linear systems (`(H t).IsEntrywiseNonneg`),
`∫₀^∞ |h_{ij}(t)| dt = ∫₀^∞ h_{ij}(t) dt`, matching the DC frequency response at `0`. -/
theorem integral_abs_eq_integral_of_nonneg {H : ℝ → Matrix m n ℝ}
    (hpos : ∀ t ≥ 0, IsEntrywiseNonneg (H t)) (i : m) (j : n) :
    (∫ t in Set.Ici (0 : ℝ), |H t i j|) = ∫ t in Set.Ici (0 : ℝ), H t i j :=
  setIntegral_congr_fun measurableSet_Ici fun t ht ↦ abs_of_nonneg (hpos t ht i j)

section FintypeLin
variable [Fintype m] [Fintype n]

/-- Causal convolution operator `(H * w)(t) = ∫ τ in 0..t, H (t - τ) *ᵥ w τ` for `t ≥ 0`. -/
noncomputable def impulseResponseOp (H : ℝ → Matrix m n ℝ) (w : ℝ → n → ℝ) (t : ℝ) : m → ℝ :=
  if 0 ≤ t then ∫ τ in (0 : ℝ)..t, H (t - τ) *ᵥ w τ else 0
theorem impulseResponseOp_def (H : ℝ → Matrix m n ℝ) (w : ℝ → n → ℝ) (t : ℝ) :
    impulseResponseOp H w t = if 0 ≤ t then ∫ τ in (0 : ℝ)..t, H (t - τ) *ᵥ w τ else 0 := rfl

/-- Exact `ℒ₁` gain formula `max_j ∑_i ∫₀^∞ |h_{ij}(t)| dt` in `ℝ≥0∞`. -/
noncomputable def impulseLoneFormula (H : ℝ → Matrix m n ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun j : n ↦ ∑ i : m, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal |H t i j|
/-- Exact `ℒ_∞` gain formula `max_i ∑_j ∫₀^∞ |h_{ij}(t)| dt` in `ℝ≥0∞`. -/
noncomputable def impulseLinftyFormula (H : ℝ → Matrix m n ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun i : m ↦ ∑ j : n, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal |H t i j|
/-- Transpose symmetry between the linear `ℒ₁` and `ℒ_∞` impulse-response gain formulas. -/
theorem impulseLoneFormula_eq_impulseLinftyFormula_transpose (H : ℝ → Matrix m n ℝ) :
    impulseLoneFormula H = impulseLinftyFormula (fun t ↦ (H t)ᵀ) := rfl
/-- For SISO linear systems (`[Subsingleton m] [Subsingleton n]`), `ℒ₁` and `ℒ_∞` gains match. -/
theorem impulseLoneFormula_eq_impulseLinftyFormula_of_subsingleton [Subsingleton m] [Subsingleton n]
    (H : ℝ → Matrix m n ℝ) : impulseLoneFormula H = impulseLinftyFormula H := by
  classical
  by_cases hm : IsEmpty m; · simp [impulseLoneFormula, impulseLinftyFormula, Finset.univ_eq_empty]
  by_cases hn : IsEmpty n
  · simp only [impulseLoneFormula, impulseLinftyFormula, Finset.univ_eq_empty, Finset.sup_empty,
      Finset.sum_empty]; exact (le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) zero_le).symm
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hm; obtain ⟨j₀⟩ := not_isEmpty_iff.mp hn
  simp [impulseLoneFormula, impulseLinftyFormula, show (Finset.univ : Finset m) = {i₀} from by
    ext i; simp [Subsingleton.elim i i₀], show (Finset.univ : Finset n) = {j₀} from by
    ext j; simp [Subsingleton.elim j j₀]]

private lemma integrableOn_mulVec_of_continuousOn_of_integrableOn {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) {w : ℝ → n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : IntervalIntegrable w volume 0 t) :
    IntervalIntegrable (fun τ ↦ H (t - τ) *ᵥ w τ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hw ⊢
  have hH_ij : ∀ i : m, ∀ j : n, ContinuousOn (fun τ ↦ H (t - τ) i j) (Set.Icc 0 t) :=
    fun i j ↦ (continuousOn_entry hH i j).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hτ ↦ sub_nonneg.mpr hτ.2
  choose C hC using fun i j ↦ isCompact_Icc.exists_bound_of_continuousOn (hH_ij i j)
  let M : ℝ := ∑ i : m, ∑ j : n, max (C i j) 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun i ↦ by
    rw [show (fun τ ↦ (H (t - τ) *ᵥ w τ) i) = ∑ j : n, fun τ ↦ H (t - τ) i j * w τ j from by
      ext τ; simp [Matrix.mulVec, dotProduct]]
    exact (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ (((hH_ij i j).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        ((continuous_apply j).comp_aestronglyMeasurable hw.1)).aemeasurable),
    HasFiniteIntegral.mono' (hw.norm.const_mul M).hasFiniteIntegral ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : n, H (t - τ) i j * w τ j| ≤ ∑ j : n, |H (t - τ) i j| * |w τ j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : n, max (C i j) 0 * ‖w τ‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
        (((Real.norm_eq_abs _).symm.trans_le (hC i j τ (Set.Ioc_subset_Icc_self hτ))).trans
          (le_max_left _ _)) ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (w τ) j))
        (abs_nonneg _) (le_max_right _ _)
    _ ≤ M * ‖w τ‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)) (norm_nonneg _)

private lemma impulseResponseOp_apply_eq {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0))
    {w : ℝ → n → ℝ} {t : ℝ} (ht : 0 ≤ t) (hw : IntervalIntegrable w volume 0 t) (i : m) :
    impulseResponseOp H w t i = ∫ τ in (0 : ℝ)..t, ∑ j, H (t - τ) i j * w τ j := by
  rw [impulseResponseOp_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; symm
  simpa [Matrix.mulVec, dotProduct] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i).intervalIntegral_comp_comm
      (integrableOn_mulVec_of_continuousOn_of_integrableOn hH ht hw)

private lemma impulseResponseOp_sub_eq {H : ℝ → Matrix m n ℝ} (_hH : ContinuousOn H (Set.Ici 0))
    {w₁ w₂ : ℝ → n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h1 : IntervalIntegrable (fun τ ↦ H (t - τ) *ᵥ w₁ τ) volume 0 t)
    (h2 : IntervalIntegrable (fun τ ↦ H (t - τ) *ᵥ w₂ τ) volume 0 t) :
    impulseResponseOp H w₁ t - impulseResponseOp H w₂ t = impulseResponseOp H (w₁ - w₂) t := by
  simp only [impulseResponseOp_def, ht, ↓reduceIte, ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun τ _ ↦ by simp [Matrix.mulVec_sub]

private lemma impulseResponseOp_aestronglyMeasurable {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) {w : ℝ → n → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici 0)))
    (hw_int : ∀ t ≥ 0, IntervalIntegrable w volume 0 t) :
    AEStronglyMeasurable (impulseResponseOp H w) (volume.restrict (Set.Ici 0)) := by
  refine aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun i ↦ ?_)
  let H₀ : n → ℝ → ℝ := fun j ↦ (Set.Ici (0 : ℝ)).piecewise (fun t ↦ H t i j) 0
  let w₀ : n → ℝ → ℝ := fun j ↦ (Set.Ici (0 : ℝ)).indicator (fun t ↦ w t j)
  have hF : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∑ j : n, H₀ j (p.1 - p.2) * w₀ j p.2)
      (volume.prod volume) := Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (((continuousOn_entry hH i j).measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      measurableSet_Ici).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (((aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
        ((continuous_apply j).comp_aestronglyMeasurable hw_meas)).comp_snd)
  refine (hF.integral_prod_right'.mono_measure Measure.restrict_le_self |>.congr ?_).aemeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [impulseResponseOp_apply_eq hH ht (hw_int t ht) i, intervalIntegral.integral_of_le ht,
    ← eq_comm, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) from by rw [ae_iff]; simp] with τ hτ0
  by_cases hτ : τ ∈ Set.Ioc 0 t
  · simp [Set.indicator_of_mem hτ, H₀, w₀, hτ.1.le, sub_nonneg.mpr hτ.2]
  · rw [Set.indicator_of_notMem hτ]; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hτ
    symm; rcases hτ with hle | hgt
    · have hnot : τ ∉ Set.Ici (0 : ℝ) := not_le.mpr (lt_of_le_of_ne hle hτ0)
      exact Finset.sum_eq_zero fun j _ ↦ by simp [w₀, Set.indicator_of_notMem hnot]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [H₀, not_le.mpr (sub_neg.mpr hgt)]

private lemma impulseResponseOp_enorm_bound {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0))
    {w : ℝ → n → ℝ} (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici 0)))
    (hw_int : ∀ T ≥ 0, IntervalIntegrable w volume 0 T) (t : ℝ) (ht : 0 ≤ t) (i : m) :
    ENNReal.ofReal |(impulseResponseOp H w t) i| ≤ ∑ j : n,
      ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |H (t - τ) i j| * ENNReal.ofReal |w τ j| := by
  rw [impulseResponseOp_apply_eq hH ht (hw_int t ht) i, intervalIntegral.integral_of_le ht,
    ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun τ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, show (∑ j : n, ENNReal.ofReal |H (t - τ) i j| *
      ENNReal.ofReal |w τ j|) = ENNReal.ofReal (∑ j : n, |H (t - τ) i j| * |w τ j|) from by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
        exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (abs_nonneg _)).symm]
    exact ENNReal.ofReal_le_ofReal <| (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)).trans_eq (lintegral_finsetSum' Finset.univ
        fun j _ ↦ let hm := aemeasurable_ofReal_abs_sub_mul hH hw_meas t i j; hm.1.mul hm.2))

private lemma lintegral_conv_swap_mul {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0))
    {g : ℝ → n → ℝ≥0∞} (hg : ∀ j : n, AEMeasurable (fun τ ↦ g τ j) (volume.restrict (Set.Ici 0)))
    (c : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : ∀ t ∈ Set.Ici (0 : ℝ), f t ≤ c * ∑ i : m, ∑ j : n,
      ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |H (t - τ) i j| * g τ j) :
    (∫⁻ t in Set.Ici (0 : ℝ), f t) ≤
      c * impulseLoneFormula H * ∫⁻ τ in Set.Ici (0 : ℝ), ∑ j : n, g τ j := by
  let H₀ : m → n → ℝ → ℝ≥0∞ :=
    fun i j ↦ (Set.Ici (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal |H u i j|
  let g₀ : n → ℝ → ℝ≥0∞ := fun j ↦ (Set.Ici (0 : ℝ)).indicator fun τ ↦ g τ j
  have hg₀ : ∀ j, AEMeasurable (g₀ j) volume := fun j ↦
    (aemeasurable_indicator_iff measurableSet_Ici).mpr (hg j)
  have hprod : ∀ i j, AEMeasurable (fun p : ℝ × ℝ ↦ H₀ i j (p.1 - p.2) * g₀ j p.2)
      (volume.prod volume) := fun i j ↦ ((measurable_entry_indicator hH i j).comp
    (measurable_fst.sub measurable_snd)).aemeasurable.mul (hg₀ j).comp_snd
  have hsum_meas : AEMeasurable (fun t ↦ ∑ i : m, ∑ j : n, ∫⁻ τ, H₀ i j (t - τ) * g₀ j τ)
      (volume.restrict (Set.Ici 0)) := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hprod i j).lintegral_prod_right'.mono_measure Measure.restrict_le_self
  calc (∫⁻ t in Set.Ici (0 : ℝ), f t)
      ≤ ∫⁻ t in Set.Ici (0 : ℝ), c * ∑ i : m, ∑ j : n, ∫⁻ τ, H₀ i j (t - τ) * g₀ j τ :=
        setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun t ht ↦ (hf t ht).trans <|
          mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_mono fun τ ↦ ?_
            by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) t
            · simp [H₀, g₀, hτ, hτ.1.le, sub_nonneg.mpr hτ.2]
            · simp [hτ]) _)
    _ = c * ∑ i : m, ∑ j : n, ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ τ, H₀ i j (t - τ) * g₀ j τ := by
        rw [lintegral_const_mul'' _ hsum_meas, lintegral_finsetSum' Finset.univ fun i _ ↦
          Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
            (hprod i j).lintegral_prod_right'.mono_measure Measure.restrict_le_self]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ lintegral_finsetSum' Finset.univ fun j _ ↦
          (hprod i j).lintegral_prod_right'.mono_measure Measure.restrict_le_self
    _ ≤ c * ∑ i : m, ∑ j : n, (∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal |H u i j|) *
          (∫⁻ τ in Set.Ici (0 : ℝ), g τ j) := by
        gcongr with i _ j _
        calc (∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ τ, H₀ i j (t - τ) * g₀ j τ)
            ≤ ∫⁻ t, ∫⁻ τ, H₀ i j (t - τ) * g₀ j τ := setLIntegral_le_lintegral _ _
          _ = ∫⁻ τ, ∫⁻ t, H₀ i j (t - τ) * g₀ j τ := lintegral_lintegral_swap (hprod i j)
          _ = ∫⁻ τ, (∫⁻ t, H₀ i j (t - τ)) * g₀ j τ := lintegral_congr fun τ ↦
              lintegral_mul_const'' _ ((measurable_entry_indicator hH i j).comp
                (measurable_id.sub measurable_const)).aemeasurable
          _ = ∫⁻ τ, (∫⁻ u, H₀ i j u) * g₀ j τ :=
              lintegral_congr fun τ ↦ by rw [lintegral_sub_right_eq_self (H₀ i j) τ]
          _ = (∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal |H u i j|) *
                (∫⁻ τ in Set.Ici (0 : ℝ), g τ j) := by
              rw [lintegral_const_mul'' _ (hg₀ j), lintegral_indicator measurableSet_Ici,
                lintegral_indicator measurableSet_Ici]
    _ = c * ∑ j : n, (∑ i : m, ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal |H u i j|) *
          (∫⁻ τ in Set.Ici (0 : ℝ), g τ j) := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ c * ∑ j : n, impulseLoneFormula H * (∫⁻ τ in Set.Ici (0 : ℝ), g τ j) := by
        gcongr with j _; exact Finset.le_sup (f := fun k : n ↦ ∑ i : m,
          ∫⁻ u in Set.Ici 0, ENNReal.ofReal |H u i k|) (Finset.mem_univ j)
    _ = c * impulseLoneFormula H * ∫⁻ τ in Set.Ici (0 : ℝ), ∑ j : n, g τ j := by
        rw [← Finset.mul_sum, lintegral_finsetSum' Finset.univ fun j _ ↦ hg j, mul_assoc]

/-- `ℒ₁` operator bound for causal convolution:
`l1SignalNorm (impulseResponseOp H w) ≤ impulseLoneFormula H * l1SignalNorm w`. -/
theorem l1SignalNorm_impulseResponseOp_le {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0))
    {w : ℝ → n → ℝ} (hw : IsL1VecSignal w) :
    l1SignalNorm (impulseResponseOp H w) ≤ impulseLoneFormula H * l1SignalNorm w := by
  have h1 := lintegral_conv_swap_mul hH (fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.comp_aestronglyMeasurable
      ((continuous_apply j).comp_aestronglyMeasurable hw.1)).aemeasurable) 1
    (f := fun t ↦ ENNReal.ofReal (vecL1Norm (impulseResponseOp H w t))) fun t ht ↦ by
      rw [one_mul, vecL1Norm_def, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
      exact Finset.sum_le_sum fun i _ ↦
        impulseResponseOp_enorm_bound hH hw.1 (fun _ hT ↦ hw.intervalIntegrable hT) t ht i
  dsimp only [Function.comp_def] at h1; rw [one_mul] at h1
  refine h1.trans_eq (congr_arg _ (lintegral_congr fun τ ↦ ?_))
  rw [vecL1Norm_def, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ abs_nonneg _)]

private noncomputable def boxPulse (j₀ : n) (ε : ℝ) (τ : ℝ) (j : n) : ℝ :=
  let _ := Classical.decEq n; if j = j₀ ∧ τ ∈ Set.Icc (0 : ℝ) ε then ε⁻¹ else 0

private lemma boxPulse_isL1VecSignal (j₀ : n) {ε : ℝ} (hε : 0 < ε) :
    IsL1VecSignal (boxPulse j₀ ε) ∧ l1SignalNorm (boxPulse j₀ ε) = 1 := by
  classical
  have hmeas : Measurable (boxPulse j₀ ε) := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = j₀
    · rw [show (fun τ ↦ boxPulse j₀ ε τ j) = (Set.Icc (0 : ℝ) ε).indicator (fun _ ↦ ε⁻¹) from by
        ext τ; by_cases hτ : τ ∈ Set.Icc (0 : ℝ) ε <;> simp [boxPulse, hj, hτ]]
      exact measurable_const.indicator measurableSet_Icc
    · simp [boxPulse, hj, measurable_const]
  have hnorm : l1SignalNorm (boxPulse j₀ ε) = 1 := by
    rw [l1SignalNorm_def, lintegral_congr fun τ ↦
      show ENNReal.ofReal (vecL1Norm (boxPulse j₀ ε τ)) =
        (Set.Icc (0 : ℝ) ε).indicator (fun _ ↦ ENNReal.ofReal ε⁻¹) τ from by
        rw [vecL1Norm_def, Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [boxPulse, hj])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
        by_cases hτ : τ ∈ Set.Icc 0 ε <;> simp [boxPulse, hτ, abs_of_pos (inv_pos.mpr hε)]]
    rw [setLIntegral_indicator measurableSet_Icc,
      Set.inter_eq_left.mpr (fun x (h : x ∈ Set.Icc (0 : ℝ) ε) ↦ h.1), setLIntegral_const,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
      inv_mul_cancel₀ hε.ne', ENNReal.ofReal_one]
  exact ⟨⟨hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self, by simp [hnorm]⟩, hnorm⟩

private lemma tendsto_boxPulse_impulseResponseOp {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) (j₀ : n) {t : ℝ} (ht : 0 < t) (i : m) :
    Tendsto (fun k : ℕ ↦ impulseResponseOp H (boxPulse j₀ ((k : ℝ) + 1)⁻¹) t i)
      atTop (𝓝 (H t i j₀)) := by
  classical
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousOn_entry hH i j₀) t ht.le) (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min ht hη); refine ⟨K, fun k hk ↦ ?_⟩
  let ε : ℝ := ((k : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := by positivity
  have hk_ge : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_le (α := ℝ)).mpr hk]
  have hε_lt : ε < min t η :=
    (inv_anti₀ (by positivity) hk_ge).trans_lt (by simpa [one_div] using hK)
  have hε_t : ε < t := hε_lt.trans_le (min_le_left _ _)
  rw [impulseResponseOp_apply_eq hH ht.le
    ((boxPulse_isL1VecSignal j₀ hε_pos).1.intervalIntegrable ht.le) i]
  simp_rw [show ∀ τ : ℝ, (∑ j : n, H (t - τ) i j * boxPulse j₀ ε τ j) =
      if τ ∈ Set.Icc 0 ε then H (t - τ) i j₀ * ε⁻¹ else 0 from fun τ ↦ by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [boxPulse, hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    by_cases hτ : τ ∈ Set.Icc 0 ε <;> simp [boxPulse, hτ]]
  have hH_loc : ContinuousOn (fun τ ↦ H (t - τ) i j₀) (Set.Icc 0 ε) :=
    (continuousOn_entry hH i j₀).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hτ ↦ sub_nonneg.mpr (hτ.2.trans hε_t.le)
  have hI_split : (∫ τ in (0 : ℝ)..t, if τ ∈ Set.Icc 0 ε then H (t - τ) i j₀ * ε⁻¹ else 0) =
      (∫ τ in (0 : ℝ)..ε, H (t - τ) i j₀) * ε⁻¹ := by
    rw [intervalIntegral.integral_of_le ht.le, ← integral_indicator measurableSet_Ioc,
      show (Set.Ioc 0 t).indicator
          (fun τ ↦ if τ ∈ Set.Icc 0 ε then H (t - τ) i j₀ * ε⁻¹ else 0) =
          (Set.Ioc 0 ε).indicator (fun τ ↦ H (t - τ) i j₀ * ε⁻¹) from by
        ext τ; by_cases h1 : τ ∈ Set.Ioc 0 t <;> by_cases h2 : τ ∈ Set.Ioc 0 ε
        · simp [h1, h2, h2.1.le, h2.2]
        · have hnc : τ ∉ Set.Icc 0 ε := fun hc ↦ h2 ⟨h1.1, hc.2⟩
          simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, hnc, ↓reduceIte]
        · exact absurd ⟨h2.1, h2.2.trans hε_t.le⟩ h1
        · simp [h1, h2],
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hε_pos.le,
      intervalIntegral.integral_mul_const]
  rw [hI_split, Real.dist_eq, show H t i j₀ = (∫ _τ in (0 : ℝ)..ε, H t i j₀) * ε⁻¹ from by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc, mul_comm (H t i j₀),
      ← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul], ← sub_mul, ← intervalIntegral.integral_sub
    (hH_loc.intervalIntegrable_of_Icc hε_pos.le) intervalIntegrable_const,
    abs_mul, abs_of_pos (inv_pos.mpr hε_pos)]
  have hle : |∫ τ in (0 : ℝ)..ε, H (t - τ) i j₀ - H t i j₀| ≤ (δ / 2) * ε :=
    ((Real.norm_eq_abs _).symm.trans_le (intervalIntegral.norm_integral_le_integral_norm
      hε_pos.le)).trans ((intervalIntegral.integral_mono_on hε_pos.le
        ((hH_loc.sub continuousOn_const).norm.intervalIntegrable_of_Icc hε_pos.le)
        intervalIntegrable_const fun τ hτ ↦ (hη_ball (sub_nonneg.mpr (hτ.2.trans hε_t.le))
          (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hτ.1]
              exact hτ.2.trans_lt (hε_lt.trans_le (min_le_right _ _)))).le).trans_eq
        (by simp [intervalIntegral.integral_const]; ring))
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hε_pos.le)).trans_eq
    (by rw [mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one])) (half_lt_self hδ)

private lemma lone_lower_bound_of_continuousOn {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) {R : (ℝ → n → ℝ) → (ℝ → m → ℝ) → Prop}
    (hR : ∀ w, IsL1VecSignal w → R w (impulseResponseOp H w)) :
    impulseLoneFormula H ≤ loneIncrGainRel R := by
  refine Finset.sup_le fun j₀ _ ↦ ?_
  have hIoi : (volume.restrict (Set.Ici (0 : ℝ))) = volume.restrict (Set.Ioi (0 : ℝ)) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hlim : ∀ t ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (vecL1Norm (impulseResponseOp H (boxPulse j₀ (ε k)) t)))
        atTop (𝓝 (ENNReal.ofReal (∑ i : m, |H t i j₀|))) := fun t ht ↦
    (ENNReal.continuous_ofReal.tendsto _).comp <| by
      rw [funext fun k ↦ vecL1Norm_def (impulseResponseOp H (boxPulse j₀ (ε k)) t)]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        continuous_abs.continuousAt.tendsto.comp (tendsto_boxPulse_impulseResponseOp hH j₀ ht i)
  have hm_ij : ∀ i : m, AEMeasurable (fun t ↦ ENNReal.ofReal |H t i j₀|)
      (volume.restrict (Set.Ioi 0)) := fun i ↦ ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.comp_aestronglyMeasurable (((continuousOn_entry hH i j₀).mono
      Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)).aemeasurable
  have hfatou : (∑ i : m, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal |H t i j₀|) ≤
      liminf (fun k : ℕ ↦ l1SignalNorm (impulseResponseOp H (boxPulse j₀ (ε k)))) atTop := by
    rw [show (∑ i : m, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal |H t i j₀|) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∑ i : m, |H t i j₀|) by
      simp_rw [hIoi, ← lintegral_finsetSum' Finset.univ fun i _ ↦ hm_ij i]
      exact lintegral_congr fun t ↦ (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _).symm,
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        (hlim t ht).liminf_eq.symm)]
    refine (lintegral_liminf_le' fun k ↦ ?_).trans_eq (by simp_rw [l1SignalNorm_def, hIoi])
    have hε : 0 < ε k := by dsimp [ε]; positivity
    exact ENNReal.measurable_ofReal.comp_aemeasurable (aestronglyMeasurable_vecL1Norm
      ((impulseResponseOp_aestronglyMeasurable hH (boxPulse_isL1VecSignal j₀ hε).1.1
        (fun _ ht ↦ (boxPulse_isL1VecSignal j₀ hε).1.intervalIntegrable ht)).mono_measure
        (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl))).aemeasurable
  refine hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_))
  have hbp := boxPulse_isL1VecSignal j₀ (by dsimp [ε]; positivity : 0 < ε k)
  have hz0 : impulseResponseOp H 0 = 0 := by
    ext t i; by_cases ht : 0 ≤ t <;> simp [impulseResponseOp_def, ht]
  refine le_sSup ⟨boxPulse j₀ (ε k), impulseResponseOp H (boxPulse j₀ (ε k)), 0,
    impulseResponseOp H 0, hR _ hbp.1, hR 0 isL1VecSignal_zero, by simpa using hbp.1,
    by simp [hbp.2], by simp [hz0, hbp.2]⟩

/-- Exact `ℒ₁` incremental gain of a causal linear convolution system on `IsL1VecSignal`. -/
theorem loneIncrGainRel_impulseResponseOp {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0)) :
    loneIncrGainRel (fun w z ↦ IsL1VecSignal w ∧ z = impulseResponseOp H w) =
      impulseLoneFormula H := by
  refine le_antisymm ?_ (lone_lower_bound_of_continuousOn hH fun w hw ↦ ⟨hw, rfl⟩)
  refine sSup_le ?_; rintro q ⟨w₁, _, w₂, _, ⟨hw₁, rfl⟩, ⟨hw₂, rfl⟩, hL1, hpos, rfl⟩
  refine (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl hL1.2.ne)).mpr ?_
  rw [show l1SignalNorm (impulseResponseOp H w₁ - impulseResponseOp H w₂) =
      l1SignalNorm (impulseResponseOp H (w₁ - w₂)) from setLIntegral_congr_fun measurableSet_Ici
    fun t ht ↦ by rw [Pi.sub_apply, impulseResponseOp_sub_eq hH ht
      (integrableOn_mulVec_of_continuousOn_of_integrableOn hH ht (hw₁.intervalIntegrable ht))
      (integrableOn_mulVec_of_continuousOn_of_integrableOn hH ht (hw₂.intervalIntegrable ht))]]
  exact l1SignalNorm_impulseResponseOp_le hH hL1

/-- Exact unrestricted `ℒ₁` incremental gain of `impulseResponseOp H`. -/
theorem loneIncrGain_impulseResponseOp {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0)) :
    loneIncrGain (impulseResponseOp H) = impulseLoneFormula H := by
  refine le_antisymm ?_ (lone_lower_bound_of_continuousOn hH fun _ _ ↦ rfl)
  refine sSup_le ?_; rintro q ⟨w₁, _, w₂, _, rfl, rfl, hL1, hpos, rfl⟩
  refine (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl hL1.2.ne)).mpr
    ((setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun t ht ↦
      ENNReal.ofReal_le_ofReal <| by
        have hint12 := integrableOn_mulVec_of_continuousOn_of_integrableOn hH ht
          (hL1.intervalIntegrable ht)
        by_cases h1 : IntervalIntegrable (fun τ ↦ H (t - τ) *ᵥ w₁ τ) volume 0 t
        · rw [Pi.sub_apply, impulseResponseOp_sub_eq hH ht h1
            (by simpa [Matrix.mulVec_sub] using h1.sub hint12)]
        · have h2 : ¬ IntervalIntegrable (fun τ ↦ H (t - τ) *ᵥ w₂ τ) volume 0 t :=
            fun h2 ↦ h1 (by simpa [Matrix.mulVec_sub] using hint12.add h2)
          simp [Pi.sub_apply, impulseResponseOp_def,
            intervalIntegral.integral_undef h1, intervalIntegral.integral_undef h2,
            vecL1Norm_nonneg])).trans (l1SignalNorm_impulseResponseOp_le hH hL1))

private lemma intervalIntegrable_of_aestronglyMeasurable_isLinfty
    {w : ℝ → n → ℝ} (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici 0)))
    (hw_inf : IsLinftyVecSignal w) {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable w volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine ⟨hw_meas.mono_measure (Measure.restrict_mono (fun x (h : x ∈ Set.Ioc 0 T) ↦ h.1.le)
    le_rfl), (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := (linftySignalNorm w).toReal)).hasFiniteIntegral.mono'
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ((linftySignalNorm_le_ofReal_iff w
        ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal hw_inf.ne])) τ hτ.1.le)⟩

/-- `ℒ_∞` operator bound for causal convolution:
`linftySignalNorm (impulseResponseOp H w) ≤ impulseLinftyFormula H * linftySignalNorm w`. -/
theorem linftySignalNorm_impulseResponseOp_le {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) {w : ℝ → n → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici 0)))
    (hw_inf : IsLinftyVecSignal w) :
    linftySignalNorm (impulseResponseOp H w) ≤ impulseLinftyFormula H * linftySignalNorm w := by
  by_cases htop : impulseLinftyFormula H * linftySignalNorm w = ⊤
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop, linftySignalNorm_le_ofReal_iff _ ENNReal.toReal_nonneg]
  intro t ht; refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal htop]
  have h1 : (∑ j : n, ∫⁻ τ in Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal |H (t - τ) i j| * ENNReal.ofReal |w τ j|) ≤
      (∑ j : n, ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal |H (t - τ) i j|) *
        linftySignalNorm w := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← lintegral_mul_const'' _ (aemeasurable_ofReal_abs_sub_mul hH hw_meas t i j).1]
    exact setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun τ (hτ : τ ∈ Set.Ioc 0 t) ↦
      mul_le_mul_right ((ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).symm.trans_le
        (norm_le_pi_norm (w τ) j))).trans
        (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖w s‖) ⟨τ, hτ.1.le⟩)) _)
  refine (impulseResponseOp_enorm_bound hH hw_meas
    (fun _ hT ↦ intervalIntegrable_of_aestronglyMeasurable_isLinfty hw_meas hw_inf hT)
    t ht i).trans (h1.trans ?_)
  unfold impulseLinftyFormula; gcongr
  exact (Finset.sum_le_sum fun j _ ↦ lintegral_Ioc_sub_le_Ici _ t).trans
    (Finset.le_sup (f := fun r : m ↦ ∑ j : n,
      ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal |H u r j|) (Finset.mem_univ i))

/-- Exact `ℒ_∞` incremental gain of a causal linear convolution system on measurable `ℒ_∞`
signals. -/
theorem linftyIncrGainRel_impulseResponseOp {H : ℝ → Matrix m n ℝ}
    (hH : ContinuousOn H (Set.Ici 0)) :
    linftyIncrGainRel (fun w z ↦ AEStronglyMeasurable w (volume.restrict (Set.Ici 0)) ∧
      IsLinftyVecSignal w ∧ z = impulseResponseOp H w) = impulseLinftyFormula H := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_; rintro q ⟨w₁, _, w₂, _, ⟨hm₁, hi₁, rfl⟩, ⟨hm₂, hi₂, rfl⟩, hLinf, hpos, rfl⟩
    refine (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl hLinf.ne)).mpr ?_
    rw [show linftySignalNorm (impulseResponseOp H w₁ - impulseResponseOp H w₂) =
        linftySignalNorm (impulseResponseOp H (w₁ - w₂)) from by
      congr 1; ext t; by_cases ht : 0 ≤ t
      · rw [Pi.sub_apply, impulseResponseOp_sub_eq hH ht
          (integrableOn_mulVec_of_continuousOn_of_integrableOn hH ht
            (intervalIntegrable_of_aestronglyMeasurable_isLinfty hm₁ hi₁ ht))
          (integrableOn_mulVec_of_continuousOn_of_integrableOn hH ht
            (intervalIntegrable_of_aestronglyMeasurable_isLinfty hm₂ hi₂ ht))]
      · simp [impulseResponseOp_def, ht]]
    exact linftySignalNorm_impulseResponseOp_le hH (hm₁.sub hm₂) hLinf
  · refine Finset.sup_le fun i₀ _ ↦ ?_
    have hm_j : ∀ j : n, AEMeasurable (fun u ↦ ENNReal.ofReal |H u i₀ j|)
        (volume.restrict (Set.Ici 0)) := fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable
        ((continuousOn_entry hH i₀ j).aestronglyMeasurable measurableSet_Ici)).aemeasurable
    rw [← lintegral_finsetSum' Finset.univ fun j _ ↦ hm_j j, lintegral_Ici_eq_iSup_Ioc fun k ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hm_j j).mono_measure
        (Measure.restrict_mono (fun x (h : x ∈ Set.Ioc (0 : ℝ) ((k : ℝ) + 1)) ↦ h.1.le) le_rfl)]
    refine iSup_le fun k ↦ ?_
    rw [lintegral_finsetSum' Finset.univ fun j _ ↦ (hm_j j).mono_measure
      (Measure.restrict_mono (fun x (h : x ∈ Set.Ioc (0 : ℝ) ((k : ℝ) + 1)) ↦ h.1.le) le_rfl)]
    let T : ℝ := (k : ℝ) + 1; have hT : 0 ≤ T := by positivity
    let wT : ℝ → n → ℝ := fun τ j ↦
      triSign (if τ ∈ Set.Icc (0 : ℝ) T then H (T - τ) i₀ j else 0)
    have hm_wT : AEStronglyMeasurable wT (volume.restrict (Set.Ici 0)) :=
      aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun j ↦ by
        have hm := ((continuousOn_entry hH i₀ j).comp (continuous_const.sub
          continuous_id).continuousOn fun x (hτ : x ∈ Set.Icc (0 : ℝ) T) ↦
            sub_nonneg.mpr hτ.2).measurable_piecewise
          (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
        have hpc : (fun τ ↦ wT τ j) =
            triSign ∘ (Set.Icc (0 : ℝ) T).piecewise (fun τ ↦ H (T - τ) i₀ j) 0 := by
          ext τ; by_cases hτ : τ ∈ Set.Icc (0 : ℝ) T
          · simp [wT, hτ.1, hτ.2]
          · have hτ' : ¬(0 ≤ τ ∧ τ ≤ T) := hτ; simp [wT, hτ, hτ']
        rw [hpc]; exact (measurable_triSign.comp hm).aemeasurable.mono_measure
          Measure.restrict_le_self)
    have hle1 : linftySignalNorm wT ≤ 1 := by
      rw [← ENNReal.ofReal_one, linftySignalNorm_le_ofReal_iff _ zero_le_one]
      intro τ _; exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        rw [Real.norm_eq_abs]; exact abs_triSign_le_one _
    have hinf_wT : IsLinftyVecSignal wT := lt_of_le_of_lt hle1 ENNReal.one_lt_top
    by_cases hzero : linftySignalNorm wT = 0
    · have hint0 : ∀ j : n, (∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal |H u i₀ j|) = 0 := fun j ↦
        setLIntegral_eq_zero measurableSet_Ioc fun u hu ↦ by
          have hτ : T - u ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1.le⟩
          have h0 := abs_eq_zero.mp (le_antisymm (((Real.norm_eq_abs _).symm.trans_le
            (norm_le_pi_norm (wT (T - u)) j)).trans ((linftySignalNorm_le_ofReal_iff wT le_rfl).mp
              (by simp [hzero]) (T - u) hτ.1)) (abs_nonneg _))
          have hj0 : triSign (H u i₀ j) = 0 := by simpa [wT, hτ.1, hτ.2] using h0
          rcases lt_trichotomy (H u i₀ j) 0 with h | h | h <;> simp [h] at hj0 ⊢
      simp [T, hint0]
    · have hpos : 0 < linftySignalNorm wT := pos_iff_ne_zero.mpr hzero
      have h_int_eq : (impulseResponseOp H wT T) i₀ = ∑ j : n, ∫ u in (0 : ℝ)..T, |H u i₀ j| := by
        rw [impulseResponseOp_apply_eq hH hT
          (intervalIntegrable_of_aestronglyMeasurable_isLinfty hm_wT hinf_wT hT) i₀,
          intervalIntegral.integral_finsetSum fun j _ ↦ by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
            exact (((continuousOn_entry hH i₀ j).comp (continuous_const.sub
              continuous_id).continuousOn fun x (hτ : x ∈ Set.Icc (0 : ℝ) T) ↦
                sub_nonneg.mpr hτ.2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_bdd
              ((continuous_apply j).comp_aestronglyMeasurable (hm_wT.mono_measure
                (Measure.restrict_mono (fun x (h : x ∈ Set.Ioc (0 : ℝ) T) ↦ h.1.le) le_rfl)))
              (ae_of_all _ fun τ ↦ by rw [Real.norm_eq_abs]; exact abs_triSign_le_one _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcongr : (∫ τ in (0 : ℝ)..T, H (T - τ) i₀ j * wT τ j) =
            ∫ τ in (0 : ℝ)..T, |H (T - τ) i₀ j| := intervalIntegral.integral_congr_ae <|
          ae_of_all _ fun τ hτ ↦ by
            rw [Set.uIoc_of_le hT] at hτ; have hτcc : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
            simp only [wT, hτcc, ↓reduceIte]; rw [mul_comm, triSign_mul_self_eq_abs]
        rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ |H u i₀ j|) T, sub_self,
          sub_zero]
      have h_lhs_eq : (∑ j : n, ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal |H u i₀ j|) =
          ENNReal.ofReal |(impulseResponseOp H wT T) i₀| := by
        rw [h_int_eq, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
          intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦
            intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hint_u : IntegrableOn (fun u ↦ |H u i₀ j|) (Set.Ioc 0 T) :=
          ((continuous_abs.comp_continuousOn ((continuousOn_entry hH i₀ j).mono
            (fun x (h : x ∈ Set.Icc 0 T) ↦ h.1))).integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le hT,
          ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ abs_nonneg _)]
      have hz0 : impulseResponseOp H 0 = 0 := by
        ext t i; by_cases ht : 0 ≤ t <;> simp [impulseResponseOp_def, ht]
      calc ∑ j : n, ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal |H u i₀ j|
          = ENNReal.ofReal |(impulseResponseOp H wT T) i₀| := h_lhs_eq
        _ ≤ linftySignalNorm (impulseResponseOp H wT) :=
            (ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).symm.trans_le
              (norm_le_pi_norm (impulseResponseOp H wT T) i₀))).trans
              (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖impulseResponseOp H wT s‖)
                ⟨T, hT⟩)
        _ = linftySignalNorm (impulseResponseOp H wT) / 1 := (div_one _).symm
        _ ≤ linftySignalNorm (impulseResponseOp H wT) / linftySignalNorm wT :=
            ENNReal.div_le_div_left hle1 _
        _ ≤ _ := by
            unfold linftyIncrGainRel
            exact le_sSup ⟨wT, impulseResponseOp H wT, 0, impulseResponseOp H 0,
              ⟨hm_wT, hinf_wT, rfl⟩, ⟨aestronglyMeasurable_zero, isLinftyVecSignal_zero, rfl⟩,
              by simpa using hinf_wT, by simpa using hpos, by simp [hz0]⟩

private lemma sup_lintegral_abs_eq_ofReal {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (f : α → β → ℝ → ℝ) (hInt : ∀ a b, IntegrableOn (f a b) (Set.Ici 0)) :
    (Finset.univ.sup fun a : α ↦ ∑ b : β, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal |f a b t|) =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        fun a : α ↦ ∑ b : β, ∫ t in Set.Ici (0 : ℝ), |f a b t|) := by
  have heq : ∀ a : α, (∑ b : β, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal |f a b t|) =
      ENNReal.ofReal (∑ b : β, ∫ t in Set.Ici (0 : ℝ), |f a b t|) := fun a ↦ by
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
      setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun b _ ↦
      (ofReal_integral_eq_lintegral_ofReal (hInt a b).abs (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  simp_rw [heq, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a ha ↦ ENNReal.ofReal_le_ofReal
    (Finset.le_sup' (fun x : α ↦ ∑ b : β, ∫ t in Set.Ici (0 : ℝ), |f x b t|) ha)) ?_
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun a : α ↦ ∑ b : β, ∫ t in Set.Ici (0 : ℝ), |f a b t|
  rw [hmax]; exact Finset.le_sup' (fun a : α ↦ ENNReal.ofReal (∑ b : β,
    ∫ t in Set.Ici (0 : ℝ), |f a b t|)) ha₀

/-- Under entrywise `IntegrableOn` on `[0, ∞)`, `impulseLoneFormula H` matches `ENNReal.ofReal`
of the real-valued integral formula `\eqref{eq:lone-tf}`. -/
theorem impulseLoneFormula_eq_ofReal_sup' [Nonempty n] {H : ℝ → Matrix m n ℝ}
    (hInt : ∀ i j, IntegrableOn (fun t ↦ H t i j) (Set.Ici 0)) : impulseLoneFormula H =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        fun j : n ↦ ∑ i : m, ∫ t in Set.Ici (0 : ℝ), |H t i j|) :=
  sup_lintegral_abs_eq_ofReal (fun j i t ↦ H t i j) fun j i ↦ hInt i j

/-- Under entrywise `IntegrableOn` on `[0, ∞)`, `impulseLinftyFormula H` matches `ENNReal.ofReal`
of the real-valued integral formula `\eqref{eq:linfty-tf}`. -/
theorem impulseLinftyFormula_eq_ofReal_sup' [Nonempty m] {H : ℝ → Matrix m n ℝ}
    (hInt : ∀ i j, IntegrableOn (fun t ↦ H t i j) (Set.Ici 0)) : impulseLinftyFormula H =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        fun i : m ↦ ∑ j : n, ∫ t in Set.Ici (0 : ℝ), |H t i j|) :=
  sup_lintegral_abs_eq_ofReal (fun i j t ↦ H t i j) hInt

/-- For a positive linear system with integrable impulse response, `impulseLoneFormula H` equals the
maximum column sum of the DC gain `∫₀^∞ h_{ij}(t) dt`. -/
theorem impulseLoneFormula_eq_of_isEntrywiseNonneg [Nonempty n] {H : ℝ → Matrix m n ℝ}
    (hpos : ∀ t ≥ 0, IsEntrywiseNonneg (H t))
    (hInt : ∀ i j, IntegrableOn (fun t ↦ H t i j) (Set.Ici 0)) : impulseLoneFormula H =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        fun j : n ↦ ∑ i : m, ∫ t in Set.Ici (0 : ℝ), H t i j) := by
  rw [impulseLoneFormula_eq_ofReal_sup' hInt]; simp_rw [integral_abs_eq_integral_of_nonneg hpos]

/-- Desoer--Vidyasagar / Young convolution `ℒ_p` interpolation bound `\eqref{eq:desoer-lp-bound}`:
for `1 < p` and `1 / p + 1 / q = 1`, `‖H * w‖_p ≤ γ₁^{1/p} γ_∞^{1/q} ‖w‖_p`. -/
theorem lpSignalNorm_impulseResponseOp_le {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    {H : ℝ → Matrix m n ℝ} (hH : ContinuousOn H (Set.Ici 0)) {w : ℝ → n → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ici 0)))
    (hw_int : ∀ T ≥ 0, IntervalIntegrable w volume 0 T) :
    lpSignalNorm p (impulseResponseOp H w) ≤
      impulseLoneFormula H ^ (1 / p) * impulseLinftyFormula H ^ (1 / q) * lpSignalNorm p w := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := one_div_pos.mp (by linarith [(div_lt_one hp_pos).mpr hp])
  have hconj : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  have hpt : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : m,
      ENNReal.ofReal |(impulseResponseOp H w t) i| ^ p ≤ impulseLinftyFormula H ^ (p / q) *
        ∑ j : n, ∫⁻ τ in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal |H (t - τ) i j| * ENNReal.ofReal |w τ j| ^ p := fun t ht i ↦ by
    let a : ℝ → n → ℝ≥0∞ := fun τ j ↦ ENNReal.ofReal |H (t - τ) i j|
    let b : ℝ → n → ℝ≥0∞ := fun τ j ↦ ENNReal.ofReal |w τ j|
    have hm_ab := fun j ↦ aemeasurable_ofReal_abs_sub_mul hH hw_meas t i j
    have h1 : ENNReal.ofReal |(impulseResponseOp H w t) i| ≤
        (∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j * b τ j ^ p) ^ (1 / p) *
          (∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j) ^ (1 / q) := calc
      ENNReal.ofReal |(impulseResponseOp H w t) i|
        ≤ ∑ j : n, ∫⁻ τ in Set.Ioc (0 : ℝ) t, a τ j * b τ j :=
          impulseResponseOp_enorm_bound hH hw_meas hw_int t ht i
      _ = ∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j * b τ j :=
          (lintegral_finsetSum' Finset.univ fun j _ ↦ (hm_ab j).1.mul (hm_ab j).2).symm
      _ ≤ ∫⁻ τ in Set.Ioc (0 : ℝ) t,
            (∑ j : n, a τ j * b τ j ^ p) ^ (1 / p) * (∑ j : n, a τ j) ^ (1 / q) :=
          lintegral_mono fun τ ↦ (ENNReal.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp.le _
            _).trans_eq <| by
            have h1q : 1 - p⁻¹ = 1 / q := by linarith [show (1 : ℝ) / p = p⁻¹ from one_div p]
            rw [h1q, ← one_div p, mul_comm]
      _ ≤ (∫⁻ τ in Set.Ioc (0 : ℝ) t, ((∑ j : n, a τ j * b τ j ^ p) ^ (1 / p)) ^ p) ^ (1 / p) *
            (∫⁻ τ in Set.Ioc (0 : ℝ) t, ((∑ j : n, a τ j) ^ (1 / q)) ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hconj
            ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
              (hm_ab j).1.mul ((hm_ab j).2.pow_const p)).pow_const (1 / p))
            ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hm_ab j).1).pow_const (1 / q))
      _ = (∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j * b τ j ^ p) ^ (1 / p) *
            (∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j) ^ (1 / q) := by
          congr 2 <;> refine lintegral_congr fun τ ↦ by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one]
    have h_a_le : (∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j) ≤ impulseLinftyFormula H := by
      rw [lintegral_finsetSum' Finset.univ fun j _ ↦ (hm_ab j).1]
      exact (Finset.sum_le_sum fun j _ ↦ lintegral_Ioc_sub_le_Ici _ t).trans
        (Finset.le_sup (f := fun r : m ↦ ∑ j : n, ∫⁻ u in Set.Ici 0, ENNReal.ofReal |H u r j|)
          (Finset.mem_univ i))
    have h2 : ENNReal.ofReal |(impulseResponseOp H w t) i| ≤
        (∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j * b τ j ^ p) ^ (1 / p) *
          impulseLinftyFormula H ^ (1 / q) := h1.trans (by gcongr)
    calc ENNReal.ofReal |(impulseResponseOp H w t) i| ^ p
        ≤ ((∫⁻ τ in Set.Ioc (0 : ℝ) t, ∑ j : n, a τ j * b τ j ^ p) ^ (1 / p) *
            impulseLinftyFormula H ^ (1 / q)) ^ p := ENNReal.rpow_le_rpow h2 hp_pos.le
      _ = impulseLinftyFormula H ^ (p / q) *
            ∑ j : n, ∫⁻ τ in Set.Ioc (0 : ℝ) t, a τ j * b τ j ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, show (1 / q) * p = p / q by ring,
            mul_comm]
          congr 1; exact lintegral_finsetSum' Finset.univ fun j _ ↦
            (hm_ab j).1.mul ((hm_ab j).2.pow_const p)
  have h_main := lintegral_conv_swap_mul hH (fun j ↦ (ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.comp_aestronglyMeasurable
      ((continuous_apply j).comp_aestronglyMeasurable hw_meas)).aemeasurable).pow_const p)
    (impulseLinftyFormula H ^ (p / q))
    (f := fun t ↦ ∑ i : m, ENNReal.ofReal |(impulseResponseOp H w t) i| ^ p) fun t ht ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hpt t ht i
  dsimp only [Function.comp_def] at h_main
  calc lpSignalNorm p (impulseResponseOp H w)
      ≤ (impulseLinftyFormula H ^ (p / q) * impulseLoneFormula H *
          ∫⁻ τ in Set.Ici (0 : ℝ), ∑ j : n, ENNReal.ofReal |w τ j| ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h_main (by positivity)
    _ = impulseLoneFormula H ^ (1 / p) * impulseLinftyFormula H ^ (1 / q) * lpSignalNorm p w := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, lpSignalNorm,
          show (p / q) * (1 / p) = 1 / q from by field_simp [hp_pos.ne'],
          mul_comm (impulseLinftyFormula H ^ (1 / q))]
end FintypeLin

/-- For self-adjoint linear impulse responses (`(H t)ᵀ = H t`), `ℒ₁` and `ℒ_∞` gains match. -/
theorem impulseLoneFormula_eq_impulseLinftyFormula_of_transpose_eq [Fintype m]
    {H : ℝ → Matrix m m ℝ} (hsym : ∀ t ≥ 0, (H t)ᵀ = H t) :
    impulseLoneFormula H = impulseLinftyFormula H := by
  rw [impulseLoneFormula_eq_impulseLinftyFormula_transpose]
  refine congr_arg Finset.univ.sup (funext fun i ↦ Finset.sum_congr rfl fun j _ ↦
    setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      simpa using congr_arg (fun x : ℝ ↦ ENNReal.ofReal |x|)
        (congr_fun (congr_fun (hsym t ht) i) j))
end LinearSystems

/-! ### 5. Nonlinear State-Space Systems, Abstract Gain Bounds, and Variational Homotopy -/
section NonlinearAndVariational
variable {n n_w n_z : Type*}

section StateSpaceBase
variable [Fintype n_w] [Fintype n]

/-- Trajectory predicate for `\eqref{eq:open-state-space}`:
`ẋ(t) = f(x(t)) + B w(t)` on `[0, ∞)`, `x(0) = 0`, and `z(t) = C x(t)` on `[0, ∞)`. -/
def IsOpenStateSpaceTraj (f : (n → ℝ) → (n → ℝ)) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (x : ℝ → n → ℝ) (w : ℝ → n_w → ℝ) (z : ℝ → n_z → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t) + B *ᵥ w t) (Set.Ici 0) t) ∧
    x 0 = 0 ∧ ∀ t ∈ Set.Ici (0 : ℝ), z t = C *ᵥ x t
/-- Input-output relation induced by `\eqref{eq:open-state-space}`. -/
def openStateSpaceRel (f : (n → ℝ) → (n → ℝ)) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (w : ℝ → n_w → ℝ) (z : ℝ → n_z → ℝ) : Prop :=
  ∃ x : ℝ → n → ℝ, IsOpenStateSpaceTraj f B C x w z
/-- State continuity on `[0, ∞)` for trajectories of `\eqref{eq:open-state-space}`. -/
theorem IsOpenStateSpaceTraj.continuousOn_state {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {x : ℝ → n → ℝ} {w : ℝ → n_w → ℝ} {z : ℝ → n_z → ℝ}
    (htraj : IsOpenStateSpaceTraj f B C x w z) : ContinuousOn x (Set.Ici 0) :=
  fun t ht ↦ (htraj.1 t ht).continuousWithinAt
/-- Output continuity on `[0, ∞)` for trajectories of `\eqref{eq:open-state-space}`. -/
theorem IsOpenStateSpaceTraj.continuousOn_output {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {x : ℝ → n → ℝ} {w : ℝ → n_w → ℝ} {z : ℝ → n_z → ℝ}
    (htraj : IsOpenStateSpaceTraj f B C x w z) : ContinuousOn z (Set.Ici 0) := by
  have hmul : Continuous fun v : n → ℝ ↦ C *ᵥ v := continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact (hmul.comp_continuousOn htraj.continuousOn_state).congr fun t ht ↦ htraj.2.2 t ht
/-- Variational trajectory predicate (`\eqref{eq:open-state-space-var}`) along `(x, w)`:
`d(δx)/dt = ∂f(x) δx + B δw`, `δx(0) = 0`, `δz = C δx`. -/
def IsVariationalTraj (f : (n → ℝ) → (n → ℝ)) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (x dx : ℝ → n → ℝ) (dw : ℝ → n_w → ℝ) (dz : ℝ → n_z → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt dx (fderiv ℝ f (x t) (dx t) + B *ᵥ dw t) (Set.Ici 0) t) ∧
    dx 0 = 0 ∧ ∀ t ∈ Set.Ici (0 : ℝ), dz t = C *ᵥ dx t
end StateSpaceBase

variable [Fintype n_w] [Fintype n] [Fintype n_z]

private lemma continuousOn_vecL1Norm_of_continuousOn {α : Type*} [TopologicalSpace α]
    {z : α → n_z → ℝ} {s : Set α} (hz : ContinuousOn z s) :
    ContinuousOn (fun t ↦ vecL1Norm (z t)) s := by
  rw [show (fun t ↦ vecL1Norm (z t)) = fun t ↦ ∑ i : n_z, |z t i| from by
    ext t; simp [vecL1Norm_def]]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    continuous_abs.comp_continuousOn ((continuous_apply i).comp_continuousOn hz)

/-- Finite-horizon abstract `ℒ₁` dissipation bound (`\eqref{eq:lone-dissipation-gen}`). -/
theorem truncatedL1SignalNorm_output_le_of_dissipation {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {ψ : (n → ℝ) → ℝ} (hψ_zero : ψ 0 = 0) {γ₁ : ℝ}
    {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ} {z₁ z₂ : ℝ → n_z → ℝ}
    (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁) (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂)
    (hw_L1 : IsL1VecSignal (w₁ - w₂)) (hcont : ContinuousOn (fun t ↦ ψ (x₁ t - x₂ t)) (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ ψ (x₁ s - x₂ s)) d (Set.Ioi t) t ∧
      d ≤ -vecL1Norm (z₁ t - z₂ t) + γ₁ * vecL1Norm (w₁ t - w₂ t)) {T : ℝ} (hT : 0 ≤ T) :
    truncatedL1SignalNorm (z₁ - z₂) T ≤
      -ψ (x₁ T - x₂ T) + γ₁ * truncatedL1SignalNorm (w₁ - w₂) T := by
  choose d hd using show ∀ t : ℝ, ∃ d : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      HasDerivWithinAt (fun s ↦ ψ (x₁ s - x₂ s)) d (Set.Ioi t) t ∧
      d ≤ -vecL1Norm (z₁ t - z₂ t) + γ₁ * vecL1Norm (w₁ t - w₂ t) from fun t ↦
    if ht : t ∈ Set.Ioi (0 : ℝ) then let ⟨d, hd⟩ := hderiv t ht; ⟨d, fun _ ↦ hd⟩
    else ⟨0, fun h ↦ absurd h ht⟩
  have hz_int : IntervalIntegrable (fun t ↦ vecL1Norm (z₁ t - z₂ t)) volume 0 T :=
    ((continuousOn_vecL1Norm_of_continuousOn
      (htraj₁.continuousOn_output.sub htraj₂.continuousOn_output)).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hw_int : IntervalIntegrable (fun t ↦ vecL1Norm (w₁ t - w₂ t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hw_L1.integrableOn_vecL1Norm.mono_set fun x (h : x ∈ Set.Ioc 0 T) ↦ h.1.le)
  have hsub_le := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
    (hcont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ (hd t ht.1).1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hz_int.neg.add (hw_int.const_mul γ₁)))
    fun t ht ↦ (hd t ht.1).2
  rw [htraj₁.2.1, htraj₂.2.1, sub_self, hψ_zero, sub_zero] at hsub_le
  have hint_eq : (∫ t in (0 : ℝ)..T, -vecL1Norm (z₁ t - z₂ t) + γ₁ * vecL1Norm (w₁ t - w₂ t)) =
      -truncatedL1SignalNorm (z₁ - z₂) T + γ₁ * truncatedL1SignalNorm (w₁ - w₂) T := by
    calc (∫ t in (0 : ℝ)..T, -vecL1Norm (z₁ t - z₂ t) + γ₁ * vecL1Norm (w₁ t - w₂ t))
        = (∫ t in (0 : ℝ)..T, -vecL1Norm (z₁ t - z₂ t)) +
            ∫ t in (0 : ℝ)..T, γ₁ * vecL1Norm (w₁ t - w₂ t) :=
          intervalIntegral.integral_add hz_int.neg (hw_int.const_mul γ₁)
      _ = -truncatedL1SignalNorm (z₁ - z₂) T + γ₁ * truncatedL1SignalNorm (w₁ - w₂) T := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]; rfl
  linarith [hsub_le.trans_eq hint_eq]

/-- Global `ℒ₁` output bound from `\eqref{eq:lone-dissipation-gen}`. -/
theorem l1SignalNorm_output_le_of_dissipation {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {ψ : (n → ℝ) → ℝ} (hψ_nonneg : ∀ v, 0 ≤ ψ v) (hψ_zero : ψ 0 = 0)
    {γ₁ : ℝ} (hγ : 0 ≤ γ₁) {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ} {z₁ z₂ : ℝ → n_z → ℝ}
    (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁) (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂)
    (hw_L1 : IsL1VecSignal (w₁ - w₂)) (hcont : ContinuousOn (fun t ↦ ψ (x₁ t - x₂ t)) (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ ψ (x₁ s - x₂ s)) d (Set.Ioi t) t ∧
      d ≤ -vecL1Norm (z₁ t - z₂ t) + γ₁ * vecL1Norm (w₁ t - w₂ t)) :
    l1SignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ₁ * l1SignalNorm (w₁ - w₂) := by
  have htrunc : ∀ T ≥ 0,
      truncatedL1SignalNorm (z₁ - z₂) T ≤ γ₁ * (l1SignalNorm (w₁ - w₂)).toReal := fun T hT ↦ by
    have h1 := truncatedL1SignalNorm_output_le_of_dissipation hψ_zero htraj₁ htraj₂ hw_L1 hcont
      hderiv hT
    have h2 : -ψ (x₁ T - x₂ T) ≤ 0 := neg_nonpos.mpr (hψ_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (truncatedL1SignalNorm_le_toReal_l1SignalNorm hw_L1 hT) hγ]
  have h_le := l1SignalNorm_le_of_forall_truncated_le (z₁ - z₂)
    (fun T hT ↦ ((continuousOn_vecL1Norm_of_continuousOn
      (htraj₁.continuousOn_output.sub htraj₂.continuousOn_output)).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT) htrunc
  rwa [ENNReal.ofReal_mul hγ, ENNReal.ofReal_toReal hw_L1.2.ne] at h_le

/-- Abstract `ℒ₁` incremental gain bound for `\eqref{eq:open-state-space}` via storage `ψ`. -/
theorem loneIncrGainRel_openStateSpaceRel_le {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {ψ : (n → ℝ) → ℝ} (hψ_nonneg : ∀ v, 0 ≤ ψ v) (hψ_zero : ψ 0 = 0)
    {γ₁ : ℝ} (hγ : 0 ≤ γ₁) (hdiss : ∀ w₁ z₁ w₂ z₂ x₁ x₂,
      IsOpenStateSpaceTraj f B C x₁ w₁ z₁ → IsOpenStateSpaceTraj f B C x₂ w₂ z₂ →
      IsL1VecSignal (w₁ - w₂) → ContinuousOn (fun t ↦ ψ (x₁ t - x₂ t)) (Set.Ici 0) ∧
        ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ,
          HasDerivWithinAt (fun s ↦ ψ (x₁ s - x₂ s)) d (Set.Ioi t) t ∧
          d ≤ -vecL1Norm (z₁ t - z₂ t) + γ₁ * vecL1Norm (w₁ t - w₂ t)) :
    loneIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal γ₁ :=
  loneIncrGainRel_le_ofReal_of_lip fun w₁ z₁ w₂ z₂ ⟨x₁, h1⟩ ⟨x₂, h2⟩ hw ↦
    let ⟨hcont, hderiv⟩ := hdiss w₁ z₁ w₂ z₂ x₁ x₂ h1 h2 hw
    l1SignalNorm_output_le_of_dissipation hψ_nonneg hψ_zero hγ h1 h2 hw hcont hderiv

/-- Unit-ball abstract `ℒ_∞` set-invariance bound (`\eqref{eq:linfty-gen}`). -/
theorem linftySignalNorm_output_le_of_unit_invariance {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {X : Set (n → ℝ)} {γ_inf : ℝ} (hγ : 0 ≤ γ_inf)
    (hX_out : ∀ v ∈ X, ‖C *ᵥ v‖ ≤ γ_inf) {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ}
    {z₁ z₂ : ℝ → n_z → ℝ} (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁)
    (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂)
    (hX_inv : linftySignalNorm (w₁ - w₂) ≤ 1 → ∀ t ≥ 0, x₁ t - x₂ t ∈ X)
    (hw : linftySignalNorm (w₁ - w₂) ≤ 1) :
    linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ_inf := by
  rw [linftySignalNorm_le_ofReal_iff _ hγ]; intro t ht
  rw [Pi.sub_apply, htraj₁.2.2 t ht, htraj₂.2.2 t ht, ← Matrix.mulVec_sub]
  exact hX_out _ (hX_inv hw t ht)

/-- Scaled set-invariance output bound for `\eqref{eq:open-state-space}`. -/
theorem linftySignalNorm_output_le_of_scaled_invariance {f : (n → ℝ) → (n → ℝ)}
    {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {X : Set (n → ℝ)} {γ_inf : ℝ} (hγ : 0 ≤ γ_inf)
    (hX_out : ∀ v ∈ X, ‖C *ᵥ v‖ ≤ γ_inf) {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ}
    {z₁ z₂ : ℝ → n_z → ℝ} (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁)
    (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂) (hw_inf : IsLinftyVecSignal (w₁ - w₂))
    (hX_scaled : ∀ R > 0, linftySignalNorm (w₁ - w₂) ≤ ENNReal.ofReal R →
      ∀ t ≥ 0, x₁ t - x₂ t ∈ R • X) :
    linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ_inf * linftySignalNorm (w₁ - w₂) := by
  by_cases h0 : linftySignalNorm (w₁ - w₂) = 0
  · rw [h0, mul_zero, ← ENNReal.ofReal_zero, linftySignalNorm_le_ofReal_iff _ le_rfl]; intro t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hR_pos : 0 < ε / (γ_inf + 1) := div_pos hε (by linarith)
    obtain ⟨v, hv, hv_eq⟩ := hX_scaled _ hR_pos (by simp [h0]) t ht; dsimp only at hv_eq
    rw [Pi.sub_apply, htraj₁.2.2 t ht, htraj₂.2.2 t ht, ← Matrix.mulVec_sub, ← hv_eq,
      Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg hR_pos.le, zero_add]
    exact (mul_le_mul_of_nonneg_left ((hX_out v hv).trans (by linarith)) hR_pos.le).trans_eq
      (div_mul_cancel₀ _ (by linarith))
  · let R : ℝ := (linftySignalNorm (w₁ - w₂)).toReal
    have hR_pos : 0 < R := ENNReal.toReal_pos h0 hw_inf.ne
    have hR_eq : ENNReal.ofReal R = linftySignalNorm (w₁ - w₂) := ENNReal.ofReal_toReal hw_inf.ne
    rw [← hR_eq, ← ENNReal.ofReal_mul hγ,
      linftySignalNorm_le_ofReal_iff _ (mul_nonneg hγ hR_pos.le)]
    intro t ht
    obtain ⟨v, hv, hv_eq⟩ := hX_scaled R hR_pos (by rw [hR_eq]) t ht; dsimp only at hv_eq
    rw [Pi.sub_apply, htraj₁.2.2 t ht, htraj₂.2.2 t ht, ← Matrix.mulVec_sub, ← hv_eq,
      Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg hR_pos.le]
    exact (mul_le_mul_of_nonneg_left (hX_out v hv) hR_pos.le).trans_eq (mul_comm _ _)

/-- Abstract `ℒ_∞` incremental gain bound (`\eqref{eq:linfty-gen}`) from scaled set invariance. -/
theorem linftyIncrGainRel_openStateSpaceRel_le {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {X : Set (n → ℝ)} {γ_inf : ℝ} (hγ : 0 ≤ γ_inf)
    (hX_out : ∀ v ∈ X, ‖C *ᵥ v‖ ≤ γ_inf) (hX_scaled : ∀ w₁ z₁ w₂ z₂ x₁ x₂,
      IsOpenStateSpaceTraj f B C x₁ w₁ z₁ → IsOpenStateSpaceTraj f B C x₂ w₂ z₂ → ∀ R > 0,
        linftySignalNorm (w₁ - w₂) ≤ ENNReal.ofReal R → ∀ t ≥ 0, x₁ t - x₂ t ∈ R • X) :
    linftyIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal γ_inf :=
  linftyIncrGainRel_le_ofReal_of_lip fun w₁ z₁ w₂ z₂ ⟨x₁, h1⟩ ⟨x₂, h2⟩ hw ↦
    linftySignalNorm_output_le_of_scaled_invariance hγ hX_out h1 h2 hw
      (hX_scaled w₁ z₁ w₂ z₂ x₁ x₂ h1 h2)

private lemma variational_homotopy_ftc {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {w₀ w₁ : ℝ → n_w → ℝ} {x δx : ℝ → ℝ → n → ℝ} {z δz : ℝ → ℝ → n_z → ℝ}
    (htraj : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsOpenStateSpaceTraj f B C (x s) (fun t ↦ s • w₁ t + (1 - s) • w₀ t) (z s))
    (hvar : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsVariationalTraj f B C (x s) (δx s) (w₁ - w₀) (δz s))
    {t : ℝ} (ht : 0 ≤ t) (hx_cont : ContinuousOn (fun s ↦ x s t) (Set.Icc 0 1))
    (hx_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u ↦ x u t) (δx s t) (Set.Ioi s) s)
    (hδx_cont : ContinuousOn (fun s ↦ δx s t) (Set.Icc 0 1)) :
    ContinuousOn (fun s ↦ δz s t) (Set.Icc 0 1) ∧ ∫ s in (0 : ℝ)..1, δz s t = z 1 t - z 0 t := by
  let CL : (n → ℝ) →L[ℝ] (n_z → ℝ) := (Matrix.mulVecLin C).toContinuousLinearMap
  have hδz_cont : ContinuousOn (fun s ↦ δz s t) (Set.Icc 0 1) :=
    (CL.continuous.comp_continuousOn hδx_cont).congr fun s hs ↦ (hvar s hs).2.2 t ht
  refine ⟨hδz_cont, intervalIntegral.integral_eq_sub_of_hasDeriv_right (by
    rw [Set.uIcc_of_le zero_le_one]
    exact (CL.continuous.comp_continuousOn hx_cont).congr fun s hs ↦ (htraj s hs).2.2 t ht)
    (fun s hs ↦ by
      have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hs
      have hd := CL.hasFDerivAt.comp_hasDerivWithinAt s (hx_deriv s hs')
      rw [show CL (δx s t) = δz s t from ((hvar s (Set.Ioo_subset_Icc_self hs')).2.2 t ht).symm]
        at hd
      exact hd.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhdsGT hs'.2) fun u hu ↦
        (htraj u ⟨hs'.1.le.trans hu.1.le, hu.2.le⟩).2.2 t ht)
        ((htraj s (Set.Ioo_subset_Icc_self hs')).2.2 t ht))
    (hδz_cont.intervalIntegrable_of_Icc zero_le_one)⟩

/-- Variational homotopy inequality Eq. (9) in `ℒ_∞`. -/
theorem linftySignalNorm_sub_le_of_variational {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {w₀ w₁ : ℝ → n_w → ℝ}
    (hw_inf : IsLinftyVecSignal (w₁ - w₀)) {x δx : ℝ → ℝ → n → ℝ} {z δz : ℝ → ℝ → n_z → ℝ}
    (htraj : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsOpenStateSpaceTraj f B C (x s) (fun t ↦ s • w₁ t + (1 - s) • w₀ t) (z s))
    (hvar : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsVariationalTraj f B C (x s) (δx s) (w₁ - w₀) (δz s))
    (hx_cont : ∀ t ≥ 0, ContinuousOn (fun s ↦ x s t) (Set.Icc 0 1))
    (hx_deriv : ∀ t ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ x u t) (δx s t) (Set.Ioi s) s)
    (hδx_cont : ∀ t ≥ 0, ContinuousOn (fun s ↦ δx s t) (Set.Icc 0 1))
    (hvar_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      linftySignalNorm (δz s) ≤ ENNReal.ofReal γ * linftySignalNorm (w₁ - w₀)) :
    linftySignalNorm (z 1 - z 0) ≤ ENNReal.ofReal γ * linftySignalNorm (w₁ - w₀) := by
  let M : ℝ := γ * (linftySignalNorm (w₁ - w₀)).toReal
  have hM : 0 ≤ M := mul_nonneg hγ ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = ENNReal.ofReal γ * linftySignalNorm (w₁ - w₀) := by
    rw [ENNReal.ofReal_mul hγ, ENNReal.ofReal_toReal hw_inf.ne]
  rw [← hM_eq, linftySignalNorm_le_ofReal_iff _ hM]; intro t ht
  obtain ⟨hδz_cont, hftc⟩ := variational_homotopy_ftc htraj hvar ht (hx_cont t ht)
    (hx_deriv t ht) (hδx_cont t ht)
  rw [Pi.sub_apply, ← hftc]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (hδz_cont.norm.intervalIntegrable_of_Icc
      zero_le_one) intervalIntegrable_const fun s hs ↦ (linftySignalNorm_le_ofReal_iff
        (δz s) hM).mp ((hvar_bd s hs).trans_eq hM_eq.symm) t ht).trans_eq (by simp))

/-- Variational homotopy inequality Eq. (9) in `ℒ₁`. -/
theorem l1SignalNorm_sub_le_of_variational {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {γ : ℝ} {w₀ w₁ : ℝ → n_w → ℝ} {x δx : ℝ → ℝ → n → ℝ}
    {z δz : ℝ → ℝ → n_z → ℝ} (htraj : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsOpenStateSpaceTraj f B C (x s) (fun t ↦ s • w₁ t + (1 - s) • w₀ t) (z s))
    (hvar : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsVariationalTraj f B C (x s) (δx s) (w₁ - w₀) (δz s))
    (hx_cont : ∀ t ≥ 0, ContinuousOn (fun s ↦ x s t) (Set.Icc 0 1))
    (hx_deriv : ∀ t ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ x u t) (δx s t) (Set.Ioi s) s)
    (hδx_cont : ContinuousOn (Function.uncurry δx) (Set.Icc 0 1 ×ˢ Set.Ici 0))
    (hvar_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      l1SignalNorm (δz s) ≤ ENNReal.ofReal γ * l1SignalNorm (w₁ - w₀)) :
    l1SignalNorm (z 1 - z 0) ≤ ENNReal.ofReal γ * l1SignalNorm (w₁ - w₀) := by
  let CL : (n → ℝ) →L[ℝ] (n_z → ℝ) := (Matrix.mulVecLin C).toContinuousLinearMap
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (vecL1Norm (δz p.2 p.1))
  have hg_meas :
      AEMeasurable g ((volume.restrict (Set.Ici 0)).prod (volume.restrict (Set.Icc 0 1))) := by
    rw [Measure.prod_restrict (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1)]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (ContinuousOn.aestronglyMeasurable
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (continuousOn_vecL1Norm_of_continuousOn ((CL.continuous.comp_continuousOn <|
        hδx_cont.comp continuous_swap.continuousOn
          fun p (hp : p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ↦ ⟨hp.2, hp.1⟩).congr
        fun p hp ↦ (hvar p.2 hp.2).2.2 p.1 hp.1))
      (measurableSet_Ici.prod measurableSet_Icc)).aemeasurable
  have hpt : ∀ t ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (vecL1Norm ((z 1 - z 0) t)) ≤
      ∫⁻ s in Set.Icc (0 : ℝ) 1, g (t, s) := fun t ht ↦ by
    obtain ⟨hδz_t, hftc⟩ := variational_homotopy_ftc htraj hvar ht (hx_cont t ht)
      (hx_deriv t ht) (hδx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, ht⟩)
    have h_coord : ∀ i : n_z, |(z 1 - z 0) t i| ≤ ∫ s in (0 : ℝ)..1, |δz s t i| := fun i ↦ by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n_z ↦ ℝ)
        i).intervalIntegral_comp_comm (hδz_t.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      rw [Pi.sub_apply, ← hftc]
      change |ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n_z ↦ ℝ) i
        (∫ s in (0 : ℝ)..1, δz s t)| ≤ _
      rw [← hproj]; simpa only [ContinuousLinearMap.proj_apply, Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm zero_le_one (f := fun s ↦ δz s t i)
    have hsum_int : vecL1Norm ((z 1 - z 0) t) ≤ ∫ s in Set.Icc (0 : ℝ) 1, vecL1Norm (δz s t) := by
      calc vecL1Norm ((z 1 - z 0) t) ≤ ∑ i : n_z, ∫ s in (0 : ℝ)..1, |δz s t i| :=
            Finset.sum_le_sum fun i _ ↦ h_coord i
        _ = ∫ s in (0 : ℝ)..1, ∑ i : n_z, |δz s t i| :=
            (intervalIntegral.integral_finsetSum fun i _ ↦ (continuous_abs.comp_continuousOn
              ((continuous_apply i).comp_continuousOn hδz_t)).intervalIntegrable_of_Icc
              zero_le_one).symm
        _ = ∫ s in Set.Icc (0 : ℝ) 1, vecL1Norm (δz s t) := by
            rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]; rfl
    rw [← ofReal_integral_eq_lintegral_ofReal ((continuousOn_vecL1Norm_of_continuousOn
      hδz_t).integrableOn_Icc) (ae_of_all _ fun _ ↦ vecL1Norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsum_int
  calc l1SignalNorm (z 1 - z 0)
      ≤ ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ s in Set.Icc (0 : ℝ) 1, g (t, s) :=
        setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ hpt)
    _ = ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ t in Set.Ici (0 : ℝ), g (t, s) :=
        lintegral_lintegral_swap hg_meas
    _ ≤ ∫⁻ _s in Set.Icc (0 : ℝ) 1, ENNReal.ofReal γ * l1SignalNorm (w₁ - w₀) :=
        setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs ↦ hvar_bd s hs)
    _ = ENNReal.ofReal γ * l1SignalNorm (w₁ - w₀) := by simp [Real.volume_Icc]

end NonlinearAndVariational
end Papers.arxiv_2207_04334
