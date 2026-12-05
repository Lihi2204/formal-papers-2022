module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Discrete-Velocity-Direction Models of BGK-Type: Core Euclidean Decomposition and Bregman Term

This module provides the foundational `(1, D, 1)` Euclidean coordinate splitting and pointwise
Bregman divergence inequalities used throughout the formalization of Qian Huang, Yihong Chen, and
Wen-An Yong, *Discrete-velocity-direction models of BGK-type with minimum entropy: I. Basic idea*
(`arXiv:2206.00572v1`), under standard Lean axioms:

* **Canonical `(1, D, 1)` Euclidean splitting**: `dvdmPack`, `dvdmHead`, `dvdmMid`, `dvdmLast`,
  continuous linear equivalence `dvdmSplitCLE` on `EuclideanSpace ℝ (Fin (D + 2))`, and spatial
  projection `dvdmSpatialProj` for `Dx ≤ D`.
* **Pointwise Bregman entropy divergence**: `dvdmBregmanTerm`, nonnegativity
  (`dvdmBregmanTerm_nonneg`), strict positivity (`dvdmBregmanTerm_pos`), and equality
  characterization (`dvdmBregmanTerm_eq_zero_iff`).
-/

public section

namespace Papers.arxiv_2206_00572

open scoped InnerProductSpace

/-! ## Canonical `(1, D, 1)` Euclidean Decomposition on `Fin (D + 2)` -/

/-- Pack scalar head `a₀`, middle vector `aHat ∈ ℝ^D`, and scalar tail `aLast` into a vector in
`EuclideanSpace ℝ (Fin (D + 2))`. -/
noncomputable def dvdmPack {D : ℕ} (a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    EuclideanSpace ℝ (Fin (D + 2)) :=
  WithLp.toLp 2 (Fin.cases a₀ (Fin.lastCases aLast (fun i ↦ aHat i)))

theorem dvdmPack_def {D : ℕ} (a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    dvdmPack a₀ aHat aLast =
      WithLp.toLp 2 (Fin.cases a₀ (Fin.lastCases aLast (fun i ↦ aHat i))) := by rfl

/-- First scalar component `α 0` of a vector `α ∈ ℝ^{D+2}`. -/
def dvdmHead {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) : ℝ := α 0

theorem dvdmHead_def {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead α = α 0 := by rfl

/-- Middle `D`-dimensional Euclidean subvector `(α₁, …, α_D)` of `α ∈ ℝ^{D+2}`. -/
noncomputable def dvdmMid {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i ↦ α i.succ.castSucc)

theorem dvdmMid_def {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid α = WithLp.toLp 2 (fun i ↦ α i.succ.castSucc) := by rfl

/-- Coordinate evaluation of `dvdmMid`. -/
theorem dvdmMid_apply {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) (i : Fin D) :
    dvdmMid α i = α i.succ.castSucc := by rfl

/-- Final scalar component `α (D + 1)` of a vector `α ∈ ℝ^{D+2}`. -/
def dvdmLast {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) : ℝ := α (Fin.last (D + 1))

theorem dvdmLast_def {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast α = α (Fin.last (D + 1)) := by rfl

private lemma sum_fin_add_two {D : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin (D + 2) → M) :
    (∑ k : Fin (D + 2), F k) =
      F 0 + (∑ i : Fin D, F i.succ.castSucc) + F (Fin.last (D + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : (∑ i : Fin D, F i.castSucc.succ) = ∑ i : Fin D, F i.succ.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ congrArg F (Fin.succ_castSucc i)
  have hlast : F (Fin.last D).succ = F (Fin.last (D + 1)) := congrArg F (Fin.succ_last D)
  rw [hmid, hlast, ← add_assoc]

/-- Extracting the head of `dvdmPack a₀ aHat aLast` yields `a₀`. -/
@[simp, grind =]
theorem dvdmHead_dvdmPack {D : ℕ} (a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    dvdmHead (dvdmPack a₀ aHat aLast) = a₀ := by
  rw [dvdmHead_def, dvdmPack_def, WithLp.ofLp_toLp, Fin.cases_zero]

/-- Extracting the middle vector of `dvdmPack a₀ aHat aLast` yields `aHat`. -/
@[simp, grind =]
theorem dvdmMid_dvdmPack {D : ℕ} (a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    dvdmMid (dvdmPack a₀ aHat aLast) = aHat := by
  ext i
  rw [dvdmMid_apply, dvdmPack_def, WithLp.ofLp_toLp, ← Fin.succ_castSucc, Fin.cases_succ,
    Fin.lastCases_castSucc]

/-- Extracting the last component of `dvdmPack a₀ aHat aLast` yields `aLast`. -/
@[simp, grind =]
theorem dvdmLast_dvdmPack {D : ℕ} (a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    dvdmLast (dvdmPack a₀ aHat aLast) = aLast := by
  rw [dvdmLast_def, dvdmPack_def, WithLp.ofLp_toLp, ← Fin.succ_last D, Fin.cases_succ,
    Fin.lastCases_last]

/-- Reassembling the head, middle, and last components of `α` recovers `α`. -/
@[simp, grind =]
theorem dvdmPack_eta {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmPack (dvdmHead α) (dvdmMid α) (dvdmLast α) = α := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [dvdmPack_def, WithLp.ofLp_toLp, Fin.cases_zero, dvdmHead_def]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [dvdmPack_def, dvdmLast_def, WithLp.ofLp_toLp, Fin.cases_succ, Fin.lastCases_last,
        Fin.succ_last]
    · rw [dvdmPack_def, WithLp.ofLp_toLp, Fin.cases_succ, Fin.lastCases_castSucc, dvdmMid_apply,
        Fin.succ_castSucc]

/-- Two vectors in `ℝ^{D+2}` are equal iff their head, middle, and last parts agree. -/
theorem dvdm_ext {D : ℕ} {α β : EuclideanSpace ℝ (Fin (D + 2))}
    (h₀ : dvdmHead α = dvdmHead β) (hM : dvdmMid α = dvdmMid β)
    (hL : dvdmLast α = dvdmLast β) : α = β := by
  rw [← dvdmPack_eta α, ← dvdmPack_eta β, h₀, hM, hL]

/-- Head of the zero vector. -/
@[simp]
theorem dvdmHead_zero {D : ℕ} : dvdmHead (0 : EuclideanSpace ℝ (Fin (D + 2))) = 0 := by rfl

/-- Middle subvector of the zero vector. -/
@[simp]
theorem dvdmMid_zero {D : ℕ} : dvdmMid (0 : EuclideanSpace ℝ (Fin (D + 2))) = 0 := by
  ext i; simp [dvdmMid]

/-- Last component of the zero vector. -/
@[simp]
theorem dvdmLast_zero {D : ℕ} : dvdmLast (0 : EuclideanSpace ℝ (Fin (D + 2))) = 0 := by rfl

/-- Head of a sum of vectors. -/
@[simp]
theorem dvdmHead_add {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead (α + β) = dvdmHead α + dvdmHead β := by rfl

/-- Middle subvector of a sum of vectors. -/
@[simp]
theorem dvdmMid_add {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid (α + β) = dvdmMid α + dvdmMid β := by
  ext i; simp [dvdmMid]

/-- Last component of a sum of vectors. -/
@[simp]
theorem dvdmLast_add {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast (α + β) = dvdmLast α + dvdmLast β := by rfl

/-- Head of a scalar multiple. -/
@[simp]
theorem dvdmHead_smul {D : ℕ} (c : ℝ) (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead (c • α) = c * dvdmHead α := by rfl

/-- Middle subvector of a scalar multiple. -/
@[simp]
theorem dvdmMid_smul {D : ℕ} (c : ℝ) (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid (c • α) = c • dvdmMid α := by
  ext i; simp [dvdmMid]

/-- Last component of a scalar multiple. -/
@[simp]
theorem dvdmLast_smul {D : ℕ} (c : ℝ) (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast (c • α) = c * dvdmLast α := by rfl

/-- Head of a difference of vectors. -/
@[simp]
theorem dvdmHead_sub {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead (α - β) = dvdmHead α - dvdmHead β := by rfl

/-- Middle subvector of a difference of vectors. -/
@[simp]
theorem dvdmMid_sub {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid (α - β) = dvdmMid α - dvdmMid β := by
  ext i; simp [dvdmMid]

/-- Last component of a difference of vectors. -/
@[simp]
theorem dvdmLast_sub {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast (α - β) = dvdmLast α - dvdmLast β := by rfl

/-- Head of a negated vector. -/
@[simp]
theorem dvdmHead_neg {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead (-α) = -dvdmHead α := by rfl

/-- Middle subvector of a negated vector. -/
@[simp]
theorem dvdmMid_neg {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid (-α) = -dvdmMid α := by
  ext i; simp [dvdmMid]

/-- Last component of a negated vector. -/
@[simp]
theorem dvdmLast_neg {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast (-α) = -dvdmLast α := by rfl

/-- Head of a finite sum of vectors. -/
@[simp]
theorem dvdmHead_sum {D : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead (∑ i ∈ s, g i) = ∑ i ∈ s, dvdmHead (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Middle subvector of a finite sum of vectors. -/
@[simp]
theorem dvdmMid_sum {D : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid (∑ i ∈ s, g i) = ∑ i ∈ s, dvdmMid (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Last component of a finite sum of vectors. -/
@[simp]
theorem dvdmLast_sum {D : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast (∑ i ∈ s, g i) = ∑ i ∈ s, dvdmLast (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Packing all zeros produces the zero vector. -/
@[simp]
theorem dvdmPack_zero {D : ℕ} :
    dvdmPack (0 : ℝ) (0 : EuclideanSpace ℝ (Fin D)) (0 : ℝ) = 0 :=
  dvdm_ext (by simp) (by simp) (by simp)

/-- Packing commutes with addition. -/
@[simp]
theorem dvdmPack_add {D : ℕ} (a₀ b₀ : ℝ) (aHat bHat : EuclideanSpace ℝ (Fin D))
    (aLast bLast : ℝ) :
    dvdmPack a₀ aHat aLast + dvdmPack b₀ bHat bLast =
      dvdmPack (a₀ + b₀) (aHat + bHat) (aLast + bLast) :=
  dvdm_ext (by simp) (by simp) (by simp)

/-- Packing commutes with scalar multiplication. -/
@[simp]
theorem dvdmPack_smul {D : ℕ} (c a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    c • dvdmPack a₀ aHat aLast = dvdmPack (c * a₀) (c • aHat) (c * aLast) :=
  dvdm_ext (by simp) (by simp) (by simp)

/-- Packing commutes with subtraction. -/
@[simp]
theorem dvdmPack_sub {D : ℕ} (a₀ b₀ : ℝ) (aHat bHat : EuclideanSpace ℝ (Fin D))
    (aLast bLast : ℝ) :
    dvdmPack a₀ aHat aLast - dvdmPack b₀ bHat bLast =
      dvdmPack (a₀ - b₀) (aHat - bHat) (aLast - bLast) :=
  dvdm_ext (by simp) (by simp) (by simp)

/-- Packing commutes with negation. -/
@[simp]
theorem dvdmPack_neg {D : ℕ} (a₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin D)) (aLast : ℝ) :
    -dvdmPack a₀ aHat aLast = dvdmPack (-a₀) (-aHat) (-aLast) :=
  dvdm_ext (by simp) (by simp) (by simp)

/-- Packing commutes with finite sums. -/
theorem dvdmPack_sum {D : ℕ} {ι : Type*} (s : Finset ι) (a₀ : ι → ℝ)
    (aHat : ι → EuclideanSpace ℝ (Fin D)) (aLast : ι → ℝ) :
    (∑ i ∈ s, dvdmPack (a₀ i) (aHat i) (aLast i)) =
      dvdmPack (∑ i ∈ s, a₀ i) (∑ i ∈ s, aHat i) (∑ i ∈ s, aLast i) :=
  dvdm_ext (by simp) (by simp) (by simp)

/-- Two packed vectors are equal iff all three components are equal. -/
@[simp]
theorem dvdmPack_eq_iff {D : ℕ} {a₀ b₀ : ℝ} {aHat bHat : EuclideanSpace ℝ (Fin D)}
    {aLast bLast : ℝ} :
    dvdmPack a₀ aHat aLast = dvdmPack b₀ bHat bLast ↔
      a₀ = b₀ ∧ aHat = bHat ∧ aLast = bLast := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg dvdmHead h, by simpa using congrArg dvdmMid h,
      by simpa using congrArg dvdmLast h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Decomposition of the Euclidean inner product on `ℝ^{D+2}` into head, middle, and last parts. -/
theorem inner_eq_dvdmHead_mid_last {D : ℕ} (α β : EuclideanSpace ℝ (Fin (D + 2))) :
    ⟪α, β⟫_ℝ = dvdmHead α * dvdmHead β + ⟪dvdmMid α, dvdmMid β⟫_ℝ + dvdmLast α * dvdmLast β := by
  rw [PiLp.inner_apply, sum_fin_add_two]
  simp [dvdmHead, dvdmMid, dvdmLast, PiLp.inner_apply, mul_comm]

/-- Inner product of two `dvdmPack` vectors. -/
@[simp]
theorem inner_dvdmPack {D : ℕ} (a₀ b₀ : ℝ) (aHat bHat : EuclideanSpace ℝ (Fin D))
    (aLast bLast : ℝ) :
    ⟪dvdmPack a₀ aHat aLast, dvdmPack b₀ bHat bLast⟫_ℝ =
      a₀ * b₀ + ⟪aHat, bHat⟫_ℝ + aLast * bLast := by
  rw [inner_eq_dvdmHead_mid_last]; simp

/-- Decomposition of the squared Euclidean norm on `ℝ^{D+2}` into head, middle, and last parts. -/
theorem norm_sq_eq_dvdmHead_mid_last {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    ‖α‖ ^ 2 = dvdmHead α ^ 2 + ‖dvdmMid α‖ ^ 2 + dvdmLast α ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dvdmHead_mid_last, real_inner_self_eq_norm_sq]
  ring

/-- Canonical continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (D + 2))` into
`ℝ × EuclideanSpace ℝ (Fin D) × ℝ`. -/
noncomputable def dvdmSplitCLE (D : ℕ) :
    EuclideanSpace ℝ (Fin (D + 2)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin D) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun α ↦ (dvdmHead α, dvdmMid α, dvdmLast α)
      map_add' := fun α β ↦ by simp
      map_smul' := fun c α ↦ by simp
      invFun := fun p ↦ dvdmPack p.1 p.2.1 p.2.2
      left_inv := fun α ↦ dvdmPack_eta α
      right_inv := fun p ↦ by rcases p with ⟨a₀, aHat, aLast⟩; simp }

/-- Forward evaluation of `dvdmSplitCLE`. -/
@[simp]
theorem dvdmSplitCLE_apply (D : ℕ) (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmSplitCLE D α = (dvdmHead α, dvdmMid α, dvdmLast α) := by rfl

/-- Inverse evaluation of `dvdmSplitCLE`. -/
@[simp]
theorem dvdmSplitCLE_symm_apply (D : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin D) × ℝ) :
    (dvdmSplitCLE D).symm p = dvdmPack p.1 p.2.1 p.2.2 := by rfl

/-- Continuity of `dvdmHead`. -/
@[fun_prop]
theorem continuous_dvdmHead {D : ℕ} :
    Continuous (dvdmHead (D := D)) :=
  continuous_fst.comp (dvdmSplitCLE D).continuous

/-- Continuity of `dvdmMid`. -/
@[fun_prop]
theorem continuous_dvdmMid {D : ℕ} :
    Continuous (dvdmMid (D := D)) :=
  (continuous_fst.comp continuous_snd).comp (dvdmSplitCLE D).continuous

/-- Continuity of `dvdmLast`. -/
@[fun_prop]
theorem continuous_dvdmLast {D : ℕ} :
    Continuous (dvdmLast (D := D)) :=
  (continuous_snd.comp continuous_snd).comp (dvdmSplitCLE D).continuous

/-- Spatial projection continuous linear map from velocity space `ℝ^D` onto the first `Dx`
spatial coordinates `ℝ^{Dx}` for `Dx ≤ D`. -/
noncomputable def dvdmSpatialProj {Dx D : ℕ} (hDx : Dx ≤ D) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin Dx) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (Fin.castLE hDx i))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }

/-- Definition of `dvdmSpatialProj`. -/
theorem dvdmSpatialProj_def {Dx D : ℕ} (hDx : Dx ≤ D) :
    (dvdmSpatialProj hDx : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin Dx)) =
      fun v ↦ WithLp.toLp 2 (fun i ↦ v (Fin.castLE hDx i)) := by rfl

/-- Coordinate evaluation of `dvdmSpatialProj`. -/
@[simp, grind =]
theorem dvdmSpatialProj_apply {Dx D : ℕ} (hDx : Dx ≤ D) (v : EuclideanSpace ℝ (Fin D))
    (i : Fin Dx) :
    dvdmSpatialProj hDx v i = v (Fin.castLE hDx i) := by rfl

/-! ## Pointwise Bregman Entropy Divergence -/

/-- Pointwise Bregman divergence generated by `x ↦ x * log x - x`:
`(a * log a - a) - (b * log b - b + log b * (a - b))`. -/
noncomputable def dvdmBregmanTerm (a b : ℝ) : ℝ :=
  (a * Real.log a - a) - (b * Real.log b - b + Real.log b * (a - b))

theorem dvdmBregmanTerm_def :
    dvdmBregmanTerm = fun a b ↦
      (a * Real.log a - a) - (b * Real.log b - b + Real.log b * (a - b)) := by rfl

@[simp, grind =]
theorem dvdmBregmanTerm_apply (a b : ℝ) :
    dvdmBregmanTerm a b =
      (a * Real.log a - a) - (b * Real.log b - b + Real.log b * (a - b)) := by rfl

private lemma dvdmBregmanTerm_eq_mul_log_ratio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    dvdmBregmanTerm a b = b * ((a / b) * Real.log (a / b) - ((a / b) - 1)) := by
  rw [dvdmBregmanTerm_apply]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp; ring
  · rw [Real.log_div ha_pos.ne' hb.ne']
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
    ring

/-- Pointwise Gibbs / Bregman nonnegativity: `0 ≤ dvdmBregmanTerm a b` for `0 ≤ a` and `0 < b`. -/
theorem dvdmBregmanTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ dvdmBregmanTerm a b := by
  rw [dvdmBregmanTerm_eq_mul_log_ratio ha hb]
  exact mul_nonneg hb.le (sub_nonneg.mpr (Real.self_sub_one_le_mul_log (div_nonneg ha hb.le)))

/-- Strict positivity of `dvdmBregmanTerm a b` for `0 ≤ a`, `0 < b`, and `a ≠ b`. -/
theorem dvdmBregmanTerm_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    0 < dvdmBregmanTerm a b := by
  rw [dvdmBregmanTerm_eq_mul_log_ratio ha hb]
  have hne : a / b ≠ 1 := fun h ↦ hab (by rw [← div_mul_cancel₀ a hb.ne', h, one_mul])
  exact mul_pos hb (sub_pos.mpr (Real.self_sub_one_lt_mul_log (div_nonneg ha hb.le) hne))

/-- Equality in the Bregman divergence holds iff `a = b` when `0 ≤ a` and `0 < b`. -/
theorem dvdmBregmanTerm_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    dvdmBregmanTerm a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    exact (dvdmBregmanTerm_pos ha hb hab).ne' h
  · rintro rfl
    simp [dvdmBregmanTerm_apply]

end Papers.arxiv_2206_00572
