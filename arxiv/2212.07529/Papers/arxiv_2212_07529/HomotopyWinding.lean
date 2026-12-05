module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v1), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.HomotopyReduction
public import PaperLib.Topology.Circle.MapDegree
public import TauCeti.Topology.Covering.Convex

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-!
# Winding-Number Homotopy Classifications

This module establishes the homotopy classifications for the four planar winding symmetry classes
of Avron and Turner's *Homotopy of periodic two by two matrices* (`arXiv:2212.07529v1`):

- **Planar circle projection**: gapped Bloch loops with `z_k = 0` project onto `Circle` with
  homotopy-invariant `circleDegree` (`planarBlochCircle`, `planarCircleMap`, `planarWinding`).
- **`C_+ ∘ Θ_+` and `B ∘ Θ_+`**: `HomotopyPhaseClass S ≃ ℤ`, represented by `{R_n | n ∈ ℤ}`.
- **`C_+ ∧ Θ_+` and `B ∧ Θ_+`**: anchoring at `k = 0` adds a sign invariant `s₀ ∈ ℤˣ`,
  yielding `HomotopyPhaseClass S ≃ ℤˣ × ℤ` represented by `{±R_n | n ∈ ℤ}`.

## Main declarations

- `planarBlochCircle`, `planarCircleMap`, `planarWinding`, `planarWinding_windingMatrix`,
  `planarWinding_neg_windingMatrix`, `planarWinding_eq_of_homotopicWith`.
- `chiralWinding`, `gappedSymmHomotopic_chiral_windingMatrix`, `equiv_homotopyPhaseClass_chiral`,
  `homotopyPhaseClass_chiral_eq_windingMatrices`.
- `bondThetaPlusWinding`, `gappedSymmHomotopic_bondThetaPlus_windingMatrix`,
  `equiv_homotopyPhaseClass_bondThetaPlus`, `homotopyPhaseClass_bondThetaPlus_eq_windingMatrices`.
- `signedWindingGappedLoop`, `cPlusAndThetaPlusSign`, `cPlusAndThetaPlusWinding`,
  `gappedSymmHomotopic_cPlusAndThetaPlus_signedWinding`,
  `equiv_homotopyPhaseClass_cPlusAndThetaPlus`,
  `homotopyPhaseClass_cPlusAndThetaPlus_eq_signed_windingMatrices`.
- `signedWindingGappedLoopBondAndThetaPlus`, `bondAndThetaPlusSign`, `bondAndThetaPlusWinding`,
  `gappedSymmHomotopic_bondAndThetaPlus_signedWinding`,
  `equiv_homotopyPhaseClass_bondAndThetaPlus`,
  `homotopyPhaseClass_bondAndThetaPlus_eq_signed_windingMatrices`.

## Source correspondence

- `main.tex`:
  - Appendix A.1–A.4 (`main.tex:981–1039`): `chiralWinding`,
    `bondThetaPlusWinding`, `cPlusAndThetaPlusSign`, `cPlusAndThetaPlusWinding`,
    `bondAndThetaPlusSign`, `bondAndThetaPlusWinding`, and `equiv_homotopyPhaseClass_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate

/-! ### Planar circle projection and winding number -/

private lemma normSq_blochVecL2_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖blochVecL2 A‖ ^ 2 = blochVec A 0 ^ 2 + blochVec A 1 ^ 2 + blochVec A 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs]

private lemma complex_xy_norm_eq_sqrt (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp

private lemma complex_xy_div_sqrt_mem_circle {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    ((x : ℂ) + (y : ℂ) * I) / (Real.sqrt (x ^ 2 + y ^ 2) : ℂ) ∈ Submonoid.unitSphere ℂ := by
  refine mem_sphere_zero_iff_norm.mpr ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    complex_xy_norm_eq_sqrt]
  exact div_self (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hxy.symm)).ne'

private lemma complex_xy_div_sqrt_conj {x₀ y₀ x₁ y₁ : ℝ} (hx : x₀ = x₁) (hy : y₀ = -y₁) :
    ((x₀ : ℂ) + (y₀ : ℂ) * I) / (Real.sqrt (x₀ ^ 2 + y₀ ^ 2) : ℂ) =
      (starRingEnd ℂ) (((x₁ : ℂ) + (y₁ : ℂ) * I) / (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) : ℂ)) := by
  subst hx; rw [hy, show (-y₁) ^ 2 = y₁ ^ 2 by ring]; simp [Complex.conj_ofReal, map_div₀]

private noncomputable def circleProj {X : Type*} [TopologicalSpace X] (x y : X → ℝ)
    (hx : Continuous x) (hy : Continuous y) (hxy : ∀ p, x p ^ 2 + y p ^ 2 ≠ 0) : C(X, Circle) where
  toFun p := ⟨((x p : ℂ) + (y p : ℂ) * I) / (Real.sqrt (x p ^ 2 + y p ^ 2) : ℂ),
    complex_xy_div_sqrt_mem_circle (hxy p)⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.div
    ((Complex.continuous_ofReal.comp hx).add ((Complex.continuous_ofReal.comp hy).mul
      continuous_const))
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((hx.pow 2).add (hy.pow 2))))
    fun p ↦ Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (hxy p).symm)).ne') _

private lemma coe_circleProj_apply {X : Type*} [TopologicalSpace X] (x y : X → ℝ)
    (hx : Continuous x) (hy : Continuous y) (hxy : ∀ p, x p ^ 2 + y p ^ 2 ≠ 0) (p : X) :
    (circleProj x y hx hy hxy p : ℂ) =
      ((x p : ℂ) + (y p : ℂ) * I) / (Real.sqrt (x p ^ 2 + y p ^ 2) : ℂ) := by
  unfold circleProj; rfl

private lemma continuous_blochCoord {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin 2) (Fin 2) ℂ} (hA : Continuous A) (i : Fin 3) :
    Continuous fun p ↦ blochVec (A p) i := (continuous_apply i).comp (continuous_blochVec.comp hA)

private lemma blochVec_smul_unit (s : ℤˣ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec ((s : ℂ) • A) = (s : ℝ) • blochVec A := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private lemma circle_exp_pi_eq_neg_one : Circle.exp Real.pi = -1 := by
  ext1; rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

/-- In any gapped planar Bloch loop (`blochVec (H z) 2 = 0`), `(x, y)` never vanishes. -/
theorem blochXY_sq_add_sq_ne_zero {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hgap : IsGappedBlochLoop H) (hz : ∀ z, blochVec (H z) 2 = 0) (z : Circle) :
    blochVec (H z) 0 ^ 2 + blochVec (H z) 1 ^ 2 ≠ 0 := by
  have hn : 0 < ‖blochVecL2 (H z)‖ ^ 2 :=
    sq_pos_of_pos ((isGappedBlochLoop_def H).mp hgap z).norm_blochVecL2_pos
  rw [normSq_blochVecL2_eq, hz z, zero_pow two_ne_zero, add_zero] at hn; exact hn.ne'

/-- Project a continuous Bloch loop whose `(x, y)` Bloch vector never vanishes onto `Circle`. -/
noncomputable def planarBlochCircle (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hxy : ∀ z, blochVec (H z) 0 ^ 2 + blochVec (H z) 1 ^ 2 ≠ 0) : C(Circle, Circle) :=
  circleProj _ _ (continuous_blochCoord H.continuous 0) (continuous_blochCoord H.continuous 1) hxy

@[simp] theorem coe_planarBlochCircle_apply (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hxy : ∀ z, blochVec (H z) 0 ^ 2 + blochVec (H z) 1 ^ 2 ≠ 0) (z : Circle) :
    (planarBlochCircle H hxy z : ℂ) = ((blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I) /
      (Real.sqrt (blochVec (H z) 0 ^ 2 + blochVec (H z) 1 ^ 2) : ℂ) := by
  unfold planarBlochCircle; exact coe_circleProj_apply _ _ _ _ hxy z

/-- Two planar Bloch loops agreeing pointwise have identical circle projections. -/
theorem planarBlochCircle_congr {H₀ H₁ : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (h₀ : ∀ z, blochVec (H₀ z) 0 ^ 2 + blochVec (H₀ z) 1 ^ 2 ≠ 0)
    (h₁ : ∀ z, blochVec (H₁ z) 0 ^ 2 + blochVec (H₁ z) 1 ^ 2 ≠ 0)
    (heq : H₀ = H₁) : planarBlochCircle H₀ h₀ = planarBlochCircle H₁ h₁ := by
  subst heq; ext z; simp

/-- Project a gapped planar Bloch loop (`blochVec (H z) 2 = 0`) onto `Circle`. -/
noncomputable def planarCircleMap (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hgap : IsGappedBlochLoop H) (hz : ∀ z, blochVec (H z) 2 = 0) : C(Circle, Circle) :=
  planarBlochCircle H (blochXY_sq_add_sq_ne_zero hgap hz)

theorem planarCircleMap_def (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hgap : IsGappedBlochLoop H) (hz : ∀ z, blochVec (H z) 2 = 0) :
    planarCircleMap H hgap hz = planarBlochCircle H (blochXY_sq_add_sq_ne_zero hgap hz) := by
  unfold planarCircleMap; rfl

@[simp] theorem coe_planarCircleMap_apply (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hgap : IsGappedBlochLoop H) (hz : ∀ z, blochVec (H z) 2 = 0) (z : Circle) :
    (planarCircleMap H hgap hz z : ℂ) = ((blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I) /
      (Real.sqrt (blochVec (H z) 0 ^ 2 + blochVec (H z) 1 ^ 2) : ℂ) := by
  rw [planarCircleMap_def, coe_planarBlochCircle_apply]

/-- The planar winding number `Circle.circleDegree` of a gapped planar Bloch loop. -/
noncomputable def planarWinding (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hgap : IsGappedBlochLoop H) (hz : ∀ z, blochVec (H z) 2 = 0) : ℤ :=
  (planarCircleMap H hgap hz).circleDegree

theorem planarWinding_def (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hgap : IsGappedBlochLoop H) (hz : ∀ z, blochVec (H z) 2 = 0) :
    planarWinding H hgap hz = (planarCircleMap H hgap hz).circleDegree := by
  unfold planarWinding; rfl

/-- Proof-irrelevance and congruence for `planarWinding`. -/
theorem planarWinding_congr {H₀ H₁ : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (h₀ : IsGappedBlochLoop H₀) (hz₀ : ∀ z, blochVec (H₀ z) 2 = 0)
    (h₁ : IsGappedBlochLoop H₁) (hz₁ : ∀ z, blochVec (H₁ z) 2 = 0) (heq : H₀ = H₁) :
    planarWinding H₀ h₀ hz₀ = planarWinding H₁ h₁ hz₁ := by
  rw [planarWinding_def, planarWinding_def, planarCircleMap_def, planarCircleMap_def,
    planarBlochCircle_congr _ _ heq]

/-- The third Bloch component of `(s : ℂ) • windingMatrix n` vanishes identically for `s : ℤˣ`. -/
theorem blochVec_smul_windingMatrix_z_eq_zero (s : ℤˣ) (n : ℤ) (z : Circle) :
    blochVec (((s : ℂ) • windingMatrix n) z) 2 = 0 := by
  obtain ⟨k, rfl⟩ := Circle.exp_surjective z
  rw [ContinuousMap.smul_apply, blochVec_smul_unit, Pi.smul_apply, smul_eq_mul,
    blochVec_windingMatrix_exp]; simp

/-- The third Bloch component of `windingMatrix n` vanishes identically. -/
@[simp] theorem blochVec_windingMatrix_z_eq_zero (n : ℤ) (z : Circle) :
    blochVec (windingMatrix n z) 2 = 0 := by simpa using blochVec_smul_windingMatrix_z_eq_zero 1 n z

/-- For every `s : ℤˣ` and `n : ℤ`, `(s : ℂ) • windingMatrix n` is gapped. -/
@[simp] theorem isGappedBlochLoop_smul_windingMatrix (s : ℤˣ) (n : ℤ) :
    IsGappedBlochLoop ((s : ℂ) • windingMatrix n) := by
  rw [isGappedBlochLoop_def]; intro z
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [(isGappedBlochLoop_def _).mp (isGappedBlochLoop_windingMatrix n) z]

/-- The planar circle projection of `(s : ℂ) • windingMatrix n` is `(±1) * zpowContinuousMap n`. -/
theorem planarCircleMap_smul_windingMatrix (s : ℤˣ) (n : ℤ) :
    planarCircleMap ((s : ℂ) • windingMatrix n) (isGappedBlochLoop_smul_windingMatrix s n)
      (blochVec_smul_windingMatrix_z_eq_zero s n) =
      if s = 1 then Circle.zpowContinuousMap n else -Circle.zpowContinuousMap n := by
  ext z; obtain ⟨k, rfl⟩ := Circle.exp_surjective z
  rw [coe_planarCircleMap_apply, ContinuousMap.smul_apply, blochVec_smul_unit, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, blochVec_windingMatrix_exp]
  have hsq : ((s : ℝ) * Real.cos (n * k)) ^ 2 + ((s : ℝ) * Real.sin (n * k)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Real.cos_sq_add_sin_sq]
  have hexp : (Real.cos (n * k) : ℂ) + (Real.sin (n * k) : ℂ) * I =
      ((Circle.zpowContinuousMap n (Circle.exp k) : Circle) : ℂ) := by
    rw [Circle.zpowContinuousMap_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I]
  change ((↑((s : ℝ) * Real.cos (n * k)) : ℂ) + ↑((s : ℝ) * Real.sin (n * k)) * I) /
      (Real.sqrt (((s : ℝ) * Real.cos (n * k)) ^ 2 +
        ((s : ℝ) * Real.sin (n * k)) ^ 2) : ℂ) = _
  rw [hsq, Real.sqrt_one, Complex.ofReal_one, div_one]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [↓reduceIte, Units.val_one, Int.cast_one, one_mul, hexp]
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, ContinuousMap.neg_apply, Circle.coe_neg,
      ← hexp, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Complex.ofReal_neg]; ring

/-- The planar winding number of `(s : ℂ) • windingMatrix n` equals `n` for every unit `s : ℤˣ`. -/
@[simp] theorem planarWinding_smul_windingMatrix (s : ℤˣ) (n : ℤ) :
    planarWinding ((s : ℂ) • windingMatrix n) (isGappedBlochLoop_smul_windingMatrix s n)
      (blochVec_smul_windingMatrix_z_eq_zero s n) = n := by
  rw [planarWinding_def, planarCircleMap_smul_windingMatrix]; split_ifs <;> simp

/-- The planar winding number of `windingMatrix n` equals `n`. -/
@[simp] theorem planarWinding_windingMatrix (n : ℤ) :
    planarWinding (windingMatrix n) (isGappedBlochLoop_windingMatrix n)
      (blochVec_windingMatrix_z_eq_zero n) = n :=
  (planarWinding_congr _ _ _ _
      (show windingMatrix n = ((1 : ℤˣ) : ℂ) • windingMatrix n by simp)).trans
    (planarWinding_smul_windingMatrix 1 n)

/-- The planar winding number of `-windingMatrix n` equals `n`. -/
@[simp] theorem planarWinding_neg_windingMatrix (n : ℤ) : planarWinding (-windingMatrix n)
    ((isGappedBlochLoop_def _).mpr fun z ↦
      isGappedHermitian_neg.mpr (isGappedHermitian_windingMatrix n z)) (by simp) = n :=
  (planarWinding_congr _ _ _ _
      (show -windingMatrix n = (((-1 : ℤˣ) : ℂ) • windingMatrix n) by
        ext z i j; simp [Units.val_neg])).trans
    (planarWinding_smul_windingMatrix (-1) n)

/-- Any `HomotopicWith` homotopy of Bloch loops preserving gappedness and `blochVec _ 2 = 0`
preserves `planarWinding`. -/
theorem planarWinding_eq_of_homotopicWith {P : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) → Prop}
    (hP : ∀ H, P H → IsGappedBlochLoop H ∧ ∀ z, blochVec (H z) 2 = 0)
    {H₀ H₁ : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)} (h : ContinuousMap.HomotopicWith H₀ H₁ P)
    (h₀ : IsGappedBlochLoop H₀) (hz₀ : ∀ z, blochVec (H₀ z) 2 = 0)
    (h₁ : IsGappedBlochLoop H₁) (hz₁ : ∀ z, blochVec (H₁ z) 2 = 0) :
    planarWinding H₀ h₀ hz₀ = planarWinding H₁ h₁ hz₁ := by
  obtain ⟨F⟩ := h
  have hxy : ∀ p : unitInterval × Circle, blochVec (F p) 0 ^ 2 + blochVec (F p) 1 ^ 2 ≠ 0 :=
    fun p ↦ let ⟨hg, hz⟩ := hP (F.curry p.1) (F.prop' p.1); blochXY_sq_add_sq_ne_zero hg hz p.2
  let M := circleProj _ _ (continuous_blochCoord F.continuous 0)
    (continuous_blochCoord F.continuous 1) hxy
  refine ContinuousMap.circleDegree_eq_of_homotopic ⟨⟨M, fun z ↦ Circle.ext ?_, fun z ↦
    Circle.ext ?_⟩⟩
  · change ((blochVec (F (0, z)) 0 : ℂ) + _) / _ = _; rw [F.apply_zero z, coe_planarCircleMap_apply]
  · change ((blochVec (F (1, z)) 0 : ℂ) + _) / _ = _; rw [F.apply_one z, coe_planarCircleMap_apply]

private noncomputable def circleToPlanarLoop (f : C(Circle, Circle)) :
    C(Circle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun z := TauCeti.pauli ![(f z : ℂ).re, (f z : ℂ).im, 0]
  continuous_toFun := continuous_pauli_comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous)
    · exact continuous_const

private lemma isHermitian_circleToPlanarLoop (f : C(Circle, Circle)) (z : Circle) :
    (circleToPlanarLoop f z).IsHermitian := TauCeti.isHermitian_pauli _

private lemma isGappedBlochLoop_circleToPlanarLoop (f : C(Circle, Circle)) :
    IsGappedBlochLoop (circleToPlanarLoop f) := by
  rw [isGappedBlochLoop_def]; intro z
  rw [circleToPlanarLoop, ContinuousMap.coe_mk, isGappedHermitian_pauli]; intro h
  have hzero : (f z : ℂ) = 0 := Complex.ext (congrFun h 0) (congrFun h 1)
  have hnorm : ‖(f z : ℂ)‖ = 1 := Circle.norm_coe (f z)
  rw [hzero, norm_zero] at hnorm; norm_num at hnorm

private lemma unitBlochLoop_eq_circleToPlanarLoop {S : SymmetryClass} (H : GappedSymmLoop S)
    (hz : ∀ z, blochVec (H.toContinuousMap z) 2 = 0) : (unitBlochLoop H).toContinuousMap =
      circleToPlanarLoop (planarCircleMap H.toContinuousMap H.isGapped hz) := by
  refine ContinuousMap.ext fun z ↦ ?_
  rw [unitBlochLoop_apply]; dsimp only [circleToPlanarLoop, ContinuousMap.coe_mk]
  refine congrArg TauCeti.pauli ?_
  have hnorm : ‖blochVecL2 (H.toContinuousMap z)‖ =
      Real.sqrt (blochVec (H.toContinuousMap z) 0 ^ 2 + blochVec (H.toContinuousMap z) 1 ^ 2) :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _)).mpr (by
      rw [← sq, normSq_blochVecL2_eq, hz z, zero_pow two_ne_zero, add_zero]) |>.symm
  ext i; fin_cases i
  · rw [coe_unitBlochVec, coe_planarCircleMap_apply, hnorm, Complex.div_ofReal_re]
    simp [div_eq_inv_mul]
  · rw [coe_unitBlochVec, coe_planarCircleMap_apply, hnorm, Complex.div_ofReal_im]
    simp [div_eq_inv_mul]
  · simp [coe_unitBlochVec, hz z]

private lemma circleToPlanarLoop_signed_zpow (s : ℤˣ) (n : ℤ) :
    circleToPlanarLoop
        (if s = 1 then Circle.zpowContinuousMap n else -Circle.zpowContinuousMap n) =
      (s : ℂ) • windingMatrix n := by
  refine ContinuousMap.ext fun z ↦ ?_; obtain ⟨k, rfl⟩ := Circle.exp_surjective z
  have hg := (isGappedBlochLoop_def _).mp (isGappedBlochLoop_smul_windingMatrix s n) (Circle.exp k)
  have hpair := pauliDecomp_eq hg.isHermitian
  have htr : traceHalf (((s : ℂ) • windingMatrix n) (Circle.exp k)) = 0 := by
    rw [ContinuousMap.smul_apply, traceHalf_def, trace_smul, trace_windingMatrix]; simp
  rw [htr, Complex.ofReal_zero, zero_smul, add_zero] at hpair
  change TauCeti.pauli _ = (((s : ℂ) • windingMatrix n) (Circle.exp k))
  rw [← hpair]; refine congrArg TauCeti.pauli ?_
  rw [ContinuousMap.smul_apply, blochVec_smul_unit, blochVec_windingMatrix_exp]
  have hre : ((Circle.zpowContinuousMap n (Circle.exp k) : Circle) : ℂ).re = Real.cos (n * k) := by
    rw [Circle.zpowContinuousMap_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.zpowContinuousMap n (Circle.exp k) : Circle) : ℂ).im = Real.sin (n * k) := by
    rw [Circle.zpowContinuousMap_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [↓reduceIte, Units.val_one, Int.cast_one, one_smul]; rw [hre, him]
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, ContinuousMap.neg_apply, Circle.coe_neg,
      Complex.neg_re, Complex.neg_im, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, hre, him]
    ext i; fin_cases i <;> simp

private lemma circleToPlanarLoop_homotopyWith {P : C(Circle, Circle) → Prop}
    {Q : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) → Prop} {f₀ f₁ : C(Circle, Circle)}
    (h : ContinuousMap.HomotopicWith f₀ f₁ P) (hPQ : ∀ g, P g → Q (circleToPlanarLoop g)) :
    ContinuousMap.HomotopicWith (circleToPlanarLoop f₀) (circleToPlanarLoop f₁) Q := by
  obtain ⟨F⟩ := h
  refine ⟨⟨⟨⟨fun p ↦ TauCeti.pauli ![(F p : ℂ).re, (F p : ℂ).im, 0], continuous_pauli_comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact Complex.continuous_re.comp (continuous_subtype_val.comp F.continuous)
      · exact Complex.continuous_im.comp (continuous_subtype_val.comp F.continuous)
      · exact continuous_const⟩,
    fun z ↦ by simp [circleToPlanarLoop, F.apply_zero z],
    fun z ↦ by simp [circleToPlanarLoop, F.apply_one z]⟩,
    fun s ↦ hPQ (F.curry s) (F.prop' s)⟩⟩

private lemma planar_homotopic_windingMatrix {S : SymmetryClass} (H : GappedSymmLoop S)
    (hz : ∀ z, blochVec (H.toContinuousMap z) 2 = 0) (W : GappedSymmLoop S)
    (hW : W.toContinuousMap = windingMatrix (planarWinding H.toContinuousMap H.isGapped hz))
    (hQ : ∀ g : C(Circle, Circle), SatisfiesSymmetry S (circleToPlanarLoop g)) :
    GappedSymmHomotopic S H W := by
  let f := planarCircleMap H.toContinuousMap H.isGapped hz
  obtain ⟨F⟩ := ContinuousMap.homotopic_zpowContinuousMap_circleDegree f
  refine gappedSymmHomotopic_trans (gappedSymmHomotopic_unitBlochLoop H) ?_
  rw [gappedSymmHomotopic_iff, unitBlochLoop_eq_circleToPlanarLoop H hz, hW, planarWinding_def]
  have htar : windingMatrix f.circleDegree =
      circleToPlanarLoop (Circle.zpowContinuousMap f.circleDegree) := by
    simpa using (circleToPlanarLoop_signed_zpow 1 f.circleDegree).symm
  rw [htar]
  exact circleToPlanarLoop_homotopyWith (P := fun _ ↦ True) ⟨⟨F, fun _ ↦ trivial⟩⟩ fun g _ ↦
    ⟨isGappedBlochLoop_circleToPlanarLoop g, hQ g⟩

private noncomputable def planarEquivAux {S : SymmetryClass} (w : GappedSymmLoop S → ℤ)
    (W : ℤ → GappedSymmLoop S) (hw_hom : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → w H₀ = w H₁)
    (hw_rep : ∀ H, GappedSymmHomotopic S H (W (w H))) (hw_W : ∀ n, w (W n) = n) :
    HomotopyPhaseClass S ≃ ℤ where
  toFun := HomotopyPhaseClass.lift w hw_hom; invFun n := HomotopyPhaseClass.mk (W n)
  left_inv q := by
    induction q using HomotopyPhaseClass.ind with
    | h H => simp [gappedSymmHomotopic_symm (hw_rep H)]
  right_inv n := by simp [hw_W n]

/-! ### Chiral `C_+ ∘ Θ_+` and `B ∘ Θ_+` symmetries (Appendices A.1 & A.3) -/

/-- Every canonical winding matrix `windingMatrix n` satisfies chiral symmetry `.chiral`. -/
theorem satisfiesSymmetry_chiral_windingMatrix (n : ℤ) :
    SatisfiesSymmetry .chiral (windingMatrix n) := by
  rw [satisfiesSymmetry_chiral_iff (isHermitian_windingMatrix n)]
  exact fun z ↦ ⟨blochVec_windingMatrix_z_eq_zero n z, by simp [traceHalf_def]⟩

/-- The canonical winding representative `R_n` bundled as a `GappedSymmLoop .chiral`. -/
noncomputable def windingGappedLoopChiral (n : ℤ) : GappedSymmLoop .chiral where
  toContinuousMap := windingMatrix n
  isGapped := isGappedBlochLoop_windingMatrix n
  satisfies := satisfiesSymmetry_chiral_windingMatrix n

theorem windingGappedLoopChiral_def (n : ℤ) :
    (windingGappedLoopChiral n).toContinuousMap = windingMatrix n := by
  unfold windingGappedLoopChiral; rfl

@[simp] theorem windingGappedLoopChiral_apply (n : ℤ) (z : Circle) :
    (windingGappedLoopChiral n).toContinuousMap z = windingMatrix n z := by
  rw [windingGappedLoopChiral_def]

/-- The planar winding number of a chiral gapped Bloch loop. -/
noncomputable def chiralWinding (H : GappedSymmLoop .chiral) : ℤ :=
  planarWinding H.toContinuousMap H.isGapped fun z ↦
    ((satisfiesSymmetry_chiral_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z).1

theorem chiralWinding_def (H : GappedSymmLoop .chiral) :
    chiralWinding H = planarWinding H.toContinuousMap H.isGapped fun z ↦
      ((satisfiesSymmetry_chiral_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z).1 := by
  unfold chiralWinding; rfl

@[simp] theorem chiralWinding_windingGappedLoopChiral (n : ℤ) :
    chiralWinding (windingGappedLoopChiral n) = n :=
  (planarWinding_congr _ _ (isGappedBlochLoop_windingMatrix n)
    (blochVec_windingMatrix_z_eq_zero n) (windingGappedLoopChiral_def n)).trans
    (planarWinding_windingMatrix n)

/-- Chiral winding number is invariant under `.chiral` gapped homotopies. -/
theorem chiralWinding_eq_of_gappedSymmHomotopic {H₀ H₁ : GappedSymmLoop .chiral}
    (h : GappedSymmHomotopic .chiral H₀ H₁) : chiralWinding H₀ = chiralWinding H₁ :=
  planarWinding_eq_of_homotopicWith (fun H ⟨hg, hs⟩ ↦ ⟨hg, fun z ↦
    ((satisfiesSymmetry_chiral_iff fun w ↦ ((isGappedBlochLoop_def H).mp hg w).isHermitian).mp
      hs z).1⟩) ((gappedSymmHomotopic_iff H₀ H₁).mp h) _ _ _ _

/-- Every `.chiral` loop is `.chiral`-homotopic to `windingMatrix (chiralWinding H)`. -/
theorem gappedSymmHomotopic_chiral_windingMatrix (H : GappedSymmLoop .chiral) :
    GappedSymmHomotopic .chiral H (windingGappedLoopChiral (chiralWinding H)) := by
  refine planar_homotopic_windingMatrix H _ _
    (by rw [windingGappedLoopChiral_def, chiralWinding_def]) fun g ↦ ?_
  rw [satisfiesSymmetry_chiral_iff (isHermitian_circleToPlanarLoop g)]
  exact fun z ↦ ⟨by simp [circleToPlanarLoop], by simp [circleToPlanarLoop]⟩

/-- Equivalence classifying `.chiral` homotopy phase classes by `ℤ`. -/
noncomputable def equiv_homotopyPhaseClass_chiral : HomotopyPhaseClass .chiral ≃ ℤ :=
  planarEquivAux chiralWinding windingGappedLoopChiral
    (fun _ _ ↦ chiralWinding_eq_of_gappedSymmHomotopic)
    gappedSymmHomotopic_chiral_windingMatrix chiralWinding_windingGappedLoopChiral

@[simp] theorem equiv_homotopyPhaseClass_chiral_apply (H : GappedSymmLoop .chiral) :
    equiv_homotopyPhaseClass_chiral (HomotopyPhaseClass.mk H) = chiralWinding H := by
  unfold equiv_homotopyPhaseClass_chiral planarEquivAux; simp

@[simp] theorem equiv_homotopyPhaseClass_chiral_symm_apply (n : ℤ) :
    equiv_homotopyPhaseClass_chiral.symm n = HomotopyPhaseClass.mk (windingGappedLoopChiral n) := by
  unfold equiv_homotopyPhaseClass_chiral planarEquivAux; rfl

/-- The winding loops `{R_n | n ∈ ℤ}` represent every `.chiral` homotopy phase class bijectively. -/
theorem homotopyPhaseClass_chiral_eq_windingMatrices :
    Function.Surjective (fun n : ℤ ↦ HomotopyPhaseClass.mk (windingGappedLoopChiral n)) ∧
      Function.Injective (fun n : ℤ ↦ HomotopyPhaseClass.mk (windingGappedLoopChiral n)) :=
  ⟨equiv_homotopyPhaseClass_chiral.symm.surjective,
    equiv_homotopyPhaseClass_chiral.symm.injective⟩

/-- Appendix A.1 remark (`main.tex:986`): if `Θ_+ = U_t ∘ *` and `C_+ = U_c ∘ *` share the same
symmetric unitary `U_c = U_t` (`Uᵀ = U`), then `U := U_c * U_t^* = 1`, forcing `H = 0` and
precluding gappedness. -/
theorem chiral_same_symmetric_unitary_not_gapped {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = U)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hCh : ∀ z, H z = -((U * U.map star) * H z * star (U * U.map star))) :
    U * U.map star = 1 ∧ H = 0 ∧ ¬ IsGappedBlochLoop H := by
  have hstar : U.map star = star U := by
    ext i j; simpa using congrArg star (congrFun₂ hT j i)
  have hUU : U * U.map star = 1 := by rw [hstar]; exact Matrix.mem_unitaryGroup_iff.mp hU
  have hzero : H = 0 := by
    ext z i j; have hz := congrFun₂ (hCh z) i j; rw [hUU, star_one, one_mul, mul_one] at hz
    simp only [Matrix.neg_apply, ContinuousMap.zero_apply, Matrix.zero_apply] at hz ⊢
    linear_combination hz / 2
  refine ⟨hUU, hzero, fun hg ↦ ?_⟩
  have hne := ((isGappedBlochLoop_def H).mp hg 1).blochVec_ne_zero; rw [hzero] at hne
  exact hne (by ext i; fin_cases i <;> simp [blochVec_apply])

/-- Appendix A.1 footnote (`main.tex:992`): choosing chiral unitary `U = σ_y` restricts Hermitian
matrices to the `x-z` plane (`y = 0`, `t = 0`), making `H` a real matrix (`H^* = H`). -/
theorem chiral_sigmaY_iff_and_real {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (A = -(sigmaY * A * sigmaY) ↔ blochVec A 1 = 0 ∧ traceHalf A = 0) ∧
      (A = -(sigmaY * A * sigmaY) → A.map star = A) := by
  have hiff : A = -(sigmaY * A * sigmaY) ↔ blochVec A 1 = 0 ∧ traceHalf A = 0 := by
    refine ⟨fun h ↦ ?_, fun ⟨hy, ht⟩ ↦ ?_⟩
    · have h1 := congrFun (congrArg blochVec h) 1; have ht := congrArg traceHalf h
      rw [blochVec_neg, blochVec_sigmaY_conj hA] at h1
      rw [traceHalf_neg, traceHalf_sigmaY_conj] at ht
      simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact ⟨by linarith, by linarith⟩
    · have hdec := pauliDecomp_eq hA
      rw [ht, Complex.ofReal_zero, zero_smul, add_zero] at hdec
      symm; conv_lhs => rw [← hdec]
      rw [sigmaY_mul_pauli_mul_sigmaY, ← map_neg,
        show -![-blochVec A 0, blochVec A 1, -blochVec A 2] = blochVec A by
          ext i; fin_cases i <;> simp [hy], hdec]
  refine ⟨hiff, fun h ↦ ?_⟩
  obtain ⟨hy, ht⟩ := hiff.mp h; have hdec := pauliDecomp_eq hA
  rw [ht, Complex.ofReal_zero, zero_smul, add_zero] at hdec; rw [← hdec]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, hy]

/-- Every canonical winding matrix `windingMatrix n` satisfies `.bondThetaPlus` symmetry. -/
theorem satisfiesSymmetry_bondThetaPlus_windingMatrix (n : ℤ) :
    SatisfiesSymmetry .bondThetaPlus (windingMatrix n) := by
  rw [satisfiesSymmetry_bondThetaPlus_iff (isHermitian_windingMatrix n)]
  exact blochVec_windingMatrix_z_eq_zero n

/-- The canonical winding representative `R_n` bundled as a `GappedSymmLoop .bondThetaPlus`. -/
noncomputable def windingGappedLoopBondThetaPlus (n : ℤ) : GappedSymmLoop .bondThetaPlus where
  toContinuousMap := windingMatrix n
  isGapped := isGappedBlochLoop_windingMatrix n
  satisfies := satisfiesSymmetry_bondThetaPlus_windingMatrix n

theorem windingGappedLoopBondThetaPlus_def (n : ℤ) :
    (windingGappedLoopBondThetaPlus n).toContinuousMap = windingMatrix n := by
  unfold windingGappedLoopBondThetaPlus; rfl

@[simp] theorem windingGappedLoopBondThetaPlus_apply (n : ℤ) (z : Circle) :
    (windingGappedLoopBondThetaPlus n).toContinuousMap z = windingMatrix n z := by
  rw [windingGappedLoopBondThetaPlus_def]

/-- The planar winding number of a `B ∘ Θ_+` gapped Bloch loop. -/
noncomputable def bondThetaPlusWinding (H : GappedSymmLoop .bondThetaPlus) : ℤ :=
  planarWinding H.toContinuousMap H.isGapped fun z ↦
    (satisfiesSymmetry_bondThetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z

theorem bondThetaPlusWinding_def (H : GappedSymmLoop .bondThetaPlus) :
    bondThetaPlusWinding H = planarWinding H.toContinuousMap H.isGapped fun z ↦
      (satisfiesSymmetry_bondThetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z := by
  unfold bondThetaPlusWinding; rfl

@[simp] theorem bondThetaPlusWinding_windingGappedLoopBondThetaPlus (n : ℤ) :
    bondThetaPlusWinding (windingGappedLoopBondThetaPlus n) = n :=
  (planarWinding_congr _ _ (isGappedBlochLoop_windingMatrix n)
    (blochVec_windingMatrix_z_eq_zero n) (windingGappedLoopBondThetaPlus_def n)).trans
    (planarWinding_windingMatrix n)

/-- Winding number is invariant under `.bondThetaPlus` gapped homotopies. -/
theorem bondThetaPlusWinding_eq_of_gappedSymmHomotopic {H₀ H₁ : GappedSymmLoop .bondThetaPlus}
    (h : GappedSymmHomotopic .bondThetaPlus H₀ H₁) :
    bondThetaPlusWinding H₀ = bondThetaPlusWinding H₁ :=
  planarWinding_eq_of_homotopicWith (fun H ⟨hg, hs⟩ ↦ ⟨hg,
    (satisfiesSymmetry_bondThetaPlus_iff fun w ↦
      ((isGappedBlochLoop_def H).mp hg w).isHermitian).mp hs⟩)
    ((gappedSymmHomotopic_iff H₀ H₁).mp h) _ _ _ _

/-- Every `.bondThetaPlus` loop is `.bondThetaPlus`-homotopic to
`windingMatrix (bondThetaPlusWinding H)`. -/
theorem gappedSymmHomotopic_bondThetaPlus_windingMatrix (H : GappedSymmLoop .bondThetaPlus) :
    GappedSymmHomotopic .bondThetaPlus H
      (windingGappedLoopBondThetaPlus (bondThetaPlusWinding H)) := by
  refine planar_homotopic_windingMatrix H _ _
    (by rw [windingGappedLoopBondThetaPlus_def, bondThetaPlusWinding_def]) fun g ↦ ?_
  rw [satisfiesSymmetry_bondThetaPlus_iff (isHermitian_circleToPlanarLoop g)]
  intro z; simp [circleToPlanarLoop]

/-- Equivalence classifying `.bondThetaPlus` homotopy phase classes by `ℤ`. -/
noncomputable def equiv_homotopyPhaseClass_bondThetaPlus : HomotopyPhaseClass .bondThetaPlus ≃ ℤ :=
  planarEquivAux bondThetaPlusWinding windingGappedLoopBondThetaPlus
    (fun _ _ ↦ bondThetaPlusWinding_eq_of_gappedSymmHomotopic)
    gappedSymmHomotopic_bondThetaPlus_windingMatrix
    bondThetaPlusWinding_windingGappedLoopBondThetaPlus

@[simp] theorem equiv_homotopyPhaseClass_bondThetaPlus_apply (H : GappedSymmLoop .bondThetaPlus) :
    equiv_homotopyPhaseClass_bondThetaPlus (HomotopyPhaseClass.mk H) = bondThetaPlusWinding H := by
  unfold equiv_homotopyPhaseClass_bondThetaPlus planarEquivAux; simp

@[simp] theorem equiv_homotopyPhaseClass_bondThetaPlus_symm_apply (n : ℤ) :
    equiv_homotopyPhaseClass_bondThetaPlus.symm n =
      HomotopyPhaseClass.mk (windingGappedLoopBondThetaPlus n) := by
  unfold equiv_homotopyPhaseClass_bondThetaPlus planarEquivAux; rfl

/-- The winding loops `{R_n | n ∈ ℤ}` represent every `.bondThetaPlus` homotopy phase class
bijectively. -/
theorem homotopyPhaseClass_bondThetaPlus_eq_windingMatrices :
    Function.Surjective (fun n : ℤ ↦ HomotopyPhaseClass.mk (windingGappedLoopBondThetaPlus n)) ∧
      Function.Injective (fun n : ℤ ↦ HomotopyPhaseClass.mk (windingGappedLoopBondThetaPlus n)) :=
  ⟨equiv_homotopyPhaseClass_bondThetaPlus.symm.surjective,
    equiv_homotopyPhaseClass_bondThetaPlus.symm.injective⟩

/-! ### Signed-winding classifications for `C_+ ∧ Θ_+` and `B ∧ Θ_+` (Appendices A.2 & A.4) -/

private lemma circleMap_inv_at_one_sign {f : C(Circle, Circle)} (hinv : ∀ z, f z⁻¹ = (f z)⁻¹) :
    (0 ≤ (f 1 : ℂ).re ∧ f 1 = 1) ∨ (¬ 0 ≤ (f 1 : ℂ).re ∧ f 1 = -1) := by
  have heq : f 1 = (f 1)⁻¹ := by simpa using hinv 1
  have him : (f 1 : ℂ).im = 0 := by
    have hc := congrArg (fun z : Circle ↦ (z : ℂ).im) heq
    rw [Circle.coe_inv_eq_conj, Complex.conj_im] at hc; linarith
  have hnorm : |(f 1 : ℂ).re| = 1 := by
    have hn := Circle.norm_coe (f 1)
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs] at hn; exact hn
  rcases abs_eq zero_le_one |>.mp hnorm with hre | hre
  · exact Or.inl ⟨by linarith, Circle.ext (Complex.ext hre (by simpa using him))⟩
  · exact Or.inr ⟨by linarith, Circle.ext (by
      rw [Circle.coe_neg, Circle.coe_one]; exact Complex.ext hre (by simpa using him))⟩

private lemma circleMap_inv_homotopic_signed_zpow (f : C(Circle, Circle))
    (hinv : ∀ z, f z⁻¹ = (f z)⁻¹) :
    ContinuousMap.HomotopicWith f
      (if (if 0 ≤ (f 1 : ℂ).re then (1 : ℤˣ) else -1) = 1
        then Circle.zpowContinuousMap f.circleDegree
        else -Circle.zpowContinuousMap f.circleDegree) (fun g ↦ ∀ z, g z⁻¹ = (g z)⁻¹) := by
  let θ₀ : ℝ := if 0 ≤ (f 1 : ℂ).re then 0 else Real.pi
  have hθ₀_exp : Circle.exp θ₀ = f 1 := by
    dsimp [θ₀]; split_ifs with h0
    · exact (circleMap_inv_at_one_sign hinv).elim (fun h ↦ by simp [h.2]) (fun h ↦ absurd h0 h.1)
    · exact (circleMap_inv_at_one_sign hinv).elim (fun h ↦ absurd h.1 h0)
        (fun h ↦ by simp [h.2, circle_exp_pi_eq_neg_one])
  have h2θ₀_exp : Circle.exp (2 * θ₀) = 1 := by
    by_cases hpos : 0 ≤ (f 1 : ℂ).re <;> simp [θ₀, hpos, Circle.exp_two_pi]
  obtain ⟨F₀, hF₀⟩ := f.exists_isCircleLift
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (F₀ 0) = Circle.exp θ₀ by
    rw [hF₀.exp_eq 0, Circle.exp_zero, hθ₀_exp])
  let F : ℝ → ℝ := fun t ↦ F₀ t + (-m : ℤ) * (2 * Real.pi)
  have hF : f.IsCircleLift F := hF₀.add_int_mul_const (-m)
  have hF_zero : F 0 = θ₀ := by dsimp [F]; rw [hm, Int.cast_neg]; ring
  have hexp : ∀ t : ℝ, Circle.exp (F (-t)) = Circle.exp (2 * θ₀ - F t) := fun t ↦ by
    rw [hF.exp_eq (-t), Circle.exp_neg, hinv, ← hF.exp_eq t, Circle.exp_sub, h2θ₀_exp, one_div]
  have hF_symm : ∀ t : ℝ, F (-t) = 2 * θ₀ - F t := by
    obtain ⟨k, hk⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (hF.continuous.comp continuous_neg) (continuous_const.sub hF.continuous) hexp
    have hk0 : (k : ℝ) * (2 * Real.pi) = 0 := by
      have h0 := hk 0; dsimp at h0; rw [neg_zero, hF_zero] at h0; linarith
    intro t; have ht := hk t; dsimp at ht; linarith
  have hF_period : F Real.pi = F (-Real.pi) + f.circleDegree * (2 * Real.pi) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hF.add_two_pi (-Real.pi)
  let G : C(unitInterval × Set.Icc (-Real.pi) Real.pi, Circle) :=
    { toFun := fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * F p.2.1 +
        (p.1 : ℝ) * (θ₀ + f.circleDegree * p.2.1))
      continuous_toFun := Circle.exp.continuous.comp <|
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hF.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.add
            (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))) }
  refine descendHomotopyWithFromIccPi G (fun s ↦ by
      dsimp [G]; rw [eq_comm, Circle.exp_eq_exp]; exact ⟨f.circleDegree, by rw [hF_period]; ring⟩)
    (fun k ↦ by dsimp [G]; simp [hF.exp_eq, iccPiToCircle_apply])
    (fun k ↦ by
      dsimp [G]; simp only [sub_self, zero_mul, zero_add, one_mul, Circle.exp_add,
        Circle.exp_intCast_mul, iccPiToCircle_apply]
      by_cases hpos : 0 ≤ (f 1 : ℂ).re <;> simp [θ₀, hpos, circle_exp_pi_eq_neg_one])
    fun s z ↦ ?_
  obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
  let kneg : Set.Icc (-Real.pi) Real.pi :=
    ⟨-k.1, neg_le_neg k.2.2, neg_le.mp (by simpa using k.2.1)⟩
  rw [show (iccPiToCircle k)⁻¹ = iccPiToCircle kneg by
    rw [iccPiToCircle_apply, iccPiToCircle_apply, Circle.exp_neg],
    descendFromIccPi_apply, descendFromIccPi_apply]; dsimp [G, kneg]
  rw [hF_symm k.1, ← Circle.exp_neg, Circle.exp_eq_exp]
  by_cases hpos : 0 ≤ (f 1 : ℂ).re
  · exact ⟨0, by simp only [θ₀, hpos, ↓reduceIte]; ring⟩
  · exact ⟨1, by simp only [θ₀, hpos, ↓reduceIte]; push_cast; ring⟩

private lemma anchorXSign_eq_of_homotopicWith {P : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) → Prop}
    (hP : ∀ H, P H → IsGappedBlochLoop H ∧ blochVec (H 1) 1 = 0 ∧ blochVec (H 1) 2 = 0)
    {H₀ H₁ : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)} (h : ContinuousMap.HomotopicWith H₀ H₁ P) :
    (if 0 ≤ blochVec (H₀ 1) 0 then (1 : ℤˣ) else -1) =
      (if 0 ≤ blochVec (H₁ 1) 0 then (1 : ℤˣ) else -1) := by
  obtain ⟨F⟩ := h; let φ : unitInterval → ℝ := fun s ↦ blochVec (F (s, 1)) 0
  have hφ_ne (s : unitInterval) : φ s ≠ 0 := fun h0 ↦ by
    obtain ⟨hg, h1, h2⟩ := hP (F.curry s) (F.prop' s)
    exact ((isGappedBlochLoop_def _).mp hg 1).blochVec_ne_zero
      (by ext i; fin_cases i <;> assumption)
  have hconn : IsConnected (Set.range φ) := isConnected_range
    ((continuous_blochCoord F.continuous 0).comp (continuous_id.prodMk continuous_const))
  have hiff : 0 ≤ φ 0 ↔ 0 ≤ φ 1 := by
    constructor <;> intro hle <;> by_contra hlt <;> push Not at hlt
    · obtain ⟨s, hs⟩ := hconn.Icc_subset ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨hlt.le, hle⟩; exact hφ_ne s hs
    · obtain ⟨s, hs⟩ := hconn.Icc_subset ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨hlt.le, hle⟩; exact hφ_ne s hs
  rw [show blochVec (H₀ 1) 0 = φ 0 by simp [φ], show blochVec (H₁ 1) 0 = φ 1 by simp [φ]]
  by_cases h0 : 0 ≤ φ 0
  · simp [h0, hiff.mp h0]
  · simp [h0, mt hiff.mpr h0]

private lemma planar_inv_homotopic_signed_winding {S : SymmetryClass} (H : GappedSymmLoop S)
    (hcoords : ∀ z, blochVec (H.toContinuousMap z) 2 = 0 ∧
      blochVec (H.toContinuousMap z) 0 = blochVec (H.toContinuousMap z⁻¹) 0 ∧
      blochVec (H.toContinuousMap z) 1 = -blochVec (H.toContinuousMap z⁻¹) 1)
    (W : GappedSymmLoop S) (hW : W.toContinuousMap =
      ((if 0 ≤ blochVec (H.toContinuousMap 1) 0 then (1 : ℤˣ) else -1 : ℤˣ) : ℂ) •
        windingMatrix (planarWinding H.toContinuousMap H.isGapped (fun z ↦ (hcoords z).1)))
    (hQ : ∀ g : C(Circle, Circle), (∀ z, g z⁻¹ = (g z)⁻¹) →
      SatisfiesSymmetry S (circleToPlanarLoop g)) : GappedSymmHomotopic S H W := by
  have hz : ∀ z, blochVec (H.toContinuousMap z) 2 = 0 := fun z ↦ (hcoords z).1
  let f := planarCircleMap H.toContinuousMap H.isGapped hz
  have hfinv : ∀ z, f z⁻¹ = (f z)⁻¹ := fun z ↦ Circle.ext (by
    rw [Circle.coe_inv_eq_conj, coe_planarCircleMap_apply, coe_planarCircleMap_apply]
    exact complex_xy_div_sqrt_conj (hcoords z).2.1.symm (by linarith [(hcoords z).2.2]))
  have h1 : blochVec (H.toContinuousMap 1) 1 = 0 := by
    have ho := (hcoords 1).2.2; rw [inv_one] at ho; linarith
  have hs_eq : (if 0 ≤ (f 1 : ℂ).re then (1 : ℤˣ) else -1) =
      (if 0 ≤ blochVec (H.toContinuousMap 1) 0 then (1 : ℤˣ) else -1) := by
    have hre : (f 1 : ℂ).re = blochVec (H.toContinuousMap 1) 0 /
        Real.sqrt (blochVec (H.toContinuousMap 1) 0 ^ 2 + 0 ^ 2) := by
      rw [coe_planarCircleMap_apply, h1]; simp [Complex.div_ofReal_re]
    have hne := blochXY_sq_add_sq_ne_zero H.isGapped hz 1; rw [h1] at hne
    have hpos : 0 < Real.sqrt (blochVec (H.toContinuousMap 1) 0 ^ 2 + 0 ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hne.symm)
    have hiff : 0 ≤ (f 1 : ℂ).re ↔ 0 ≤ blochVec (H.toContinuousMap 1) 0 := by
      rw [hre, div_nonneg_iff]
      exact ⟨fun | Or.inl ⟨h, _⟩ => h | Or.inr ⟨_, h⟩ => by linarith, fun h ↦ Or.inl ⟨h, hpos.le⟩⟩
    by_cases h0 : 0 ≤ blochVec (H.toContinuousMap 1) 0 <;> simp [hiff, h0]
  have hcw := circleMap_inv_homotopic_signed_zpow f hfinv; rw [hs_eq] at hcw
  refine gappedSymmHomotopic_trans (gappedSymmHomotopic_unitBlochLoop H) ?_
  rw [gappedSymmHomotopic_iff, unitBlochLoop_eq_circleToPlanarLoop H hz, hW, planarWinding_def,
    ← circleToPlanarLoop_signed_zpow]
  exact circleToPlanarLoop_homotopyWith hcw fun g hg ↦
    ⟨isGappedBlochLoop_circleToPlanarLoop g, hQ g hg⟩

private lemma satisfiesSymmetry_circleToPlanarLoop_inv {g : C(Circle, Circle)}
    (hg : ∀ z, g z⁻¹ = (g z)⁻¹) (z : Circle) :
    blochVec (circleToPlanarLoop g z) 2 = 0 ∧ traceHalf (circleToPlanarLoop g z) = 0 ∧
      blochVec (circleToPlanarLoop g z) 0 = blochVec (circleToPlanarLoop g z⁻¹) 0 ∧
      blochVec (circleToPlanarLoop g z) 1 = -blochVec (circleToPlanarLoop g z⁻¹) 1 := by
  have hgi : (g z⁻¹ : ℂ) = (starRingEnd ℂ) (g z : ℂ) := by rw [hg z, Circle.coe_inv_eq_conj]
  simp [circleToPlanarLoop, show (g z : ℂ).re = (g z⁻¹ : ℂ).re by rw [hgi, Complex.conj_re],
    show (g z : ℂ).im = -(g z⁻¹ : ℂ).im by rw [hgi, Complex.conj_im]; ring]

private lemma invPlanar_smul_windingMatrix_coords (s : ℤˣ) (n : ℤ) (z : Circle) :
    blochVec (((s : ℂ) • windingMatrix n) z) 2 = 0 ∧
      traceHalf (((s : ℂ) • windingMatrix n) z) = 0 ∧
      blochVec (((s : ℂ) • windingMatrix n) z) 0 = blochVec (((s : ℂ) • windingMatrix n) z⁻¹) 0 ∧
      blochVec (((s : ℂ) • windingMatrix n) z) 1 =
        -blochVec (((s : ℂ) • windingMatrix n) z⁻¹) 1 := by
  obtain ⟨k, rfl⟩ := Circle.exp_surjective z; simp_rw [← Circle.exp_neg]
  simp only [ContinuousMap.smul_apply, blochVec_smul_unit, Pi.smul_apply, smul_eq_mul,
    blochVec_windingMatrix_exp, traceHalf_def, trace_smul, trace_windingMatrix, mul_zero,
    Complex.zero_re, zero_div, mul_neg, Real.cos_neg, Real.sin_neg, neg_neg,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_self]

private lemma sign_blochVec_smul_windingMatrix_at_one (s : ℤˣ) (n : ℤ) :
    (if 0 ≤ blochVec (((s : ℂ) • windingMatrix n) 1) 0 then (1 : ℤˣ) else -1) = s := by
  rw [ContinuousMap.smul_apply, blochVec_smul_unit, windingMatrix_at_one, sigmaX_def,
    blochVec_pauli]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private noncomputable def invPlanarEquivAux {S : SymmetryClass}
    (sgn : GappedSymmLoop S → ℤˣ) (wnd : GappedSymmLoop S → ℤ)
    (W : ℤˣ → ℤ → GappedSymmLoop S)
    (hs_hom : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → sgn H₀ = sgn H₁)
    (hw_hom : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → wnd H₀ = wnd H₁)
    (h_rep : ∀ H, GappedSymmHomotopic S H (W (sgn H) (wnd H)))
    (hs_W : ∀ s n, sgn (W s n) = s) (hw_W : ∀ s n, wnd (W s n) = n) :
    HomotopyPhaseClass S ≃ ℤˣ × ℤ where
  toFun := HomotopyPhaseClass.lift (fun H ↦ (sgn H, wnd H))
    fun _ _ h ↦ Prod.ext (hs_hom _ _ h) (hw_hom _ _ h)
  invFun sn := HomotopyPhaseClass.mk (W sn.1 sn.2)
  left_inv q := by
    induction q using HomotopyPhaseClass.ind with
    | h H => simp [gappedSymmHomotopic_symm (h_rep H)]
  right_inv sn := by simp [hs_W, hw_W]

/-- Every signed winding matrix `(s : ℂ) • windingMatrix n` satisfies `.cPlusAndThetaPlus`. -/
theorem satisfiesSymmetry_cPlusAndThetaPlus_smul_windingMatrix (s : ℤˣ) (n : ℤ) :
    SatisfiesSymmetry .cPlusAndThetaPlus ((s : ℂ) • windingMatrix n) := by
  rw [satisfiesSymmetry_cPlusAndThetaPlus_iff fun z ↦
    ((isGappedBlochLoop_def _).mp (isGappedBlochLoop_smul_windingMatrix s n) z).isHermitian]
  exact invPlanar_smul_windingMatrix_coords s n

/-- The signed winding loop `(s : ℂ) • R_n` bundled as a `GappedSymmLoop .cPlusAndThetaPlus`. -/
noncomputable def signedWindingGappedLoop (s : ℤˣ) (n : ℤ) :
    GappedSymmLoop .cPlusAndThetaPlus where
  toContinuousMap := (s : ℂ) • windingMatrix n
  isGapped := isGappedBlochLoop_smul_windingMatrix s n
  satisfies := satisfiesSymmetry_cPlusAndThetaPlus_smul_windingMatrix s n

theorem signedWindingGappedLoop_def (s : ℤˣ) (n : ℤ) :
    (signedWindingGappedLoop s n).toContinuousMap = (s : ℂ) • windingMatrix n := by
  unfold signedWindingGappedLoop; rfl
@[simp] theorem signedWindingGappedLoop_apply (s : ℤˣ) (n : ℤ) (z : Circle) :
    (signedWindingGappedLoop s n).toContinuousMap z = (s : ℂ) • windingMatrix n z := by
  rw [signedWindingGappedLoop_def]; rfl

/-- The anchoring sign `sign(blochVec (H 1) 0) ∈ ℤˣ` of a `C_+ ∧ Θ_+` gapped Bloch loop. -/
noncomputable def cPlusAndThetaPlusSign (H : GappedSymmLoop .cPlusAndThetaPlus) : ℤˣ :=
  if 0 ≤ blochVec (H.toContinuousMap 1) 0 then 1 else -1

theorem cPlusAndThetaPlusSign_def (H : GappedSymmLoop .cPlusAndThetaPlus) :
    cPlusAndThetaPlusSign H = if 0 ≤ blochVec (H.toContinuousMap 1) 0 then 1 else -1 := by
  unfold cPlusAndThetaPlusSign; rfl

/-- The planar winding number of a `C_+ ∧ Θ_+` gapped Bloch loop. -/
noncomputable def cPlusAndThetaPlusWinding (H : GappedSymmLoop .cPlusAndThetaPlus) : ℤ :=
  planarWinding H.toContinuousMap H.isGapped fun z ↦
    ((satisfiesSymmetry_cPlusAndThetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z).1

theorem cPlusAndThetaPlusWinding_def (H : GappedSymmLoop .cPlusAndThetaPlus) :
    cPlusAndThetaPlusWinding H = planarWinding H.toContinuousMap H.isGapped fun z ↦
      ((satisfiesSymmetry_cPlusAndThetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp
        H.satisfies z).1 := by unfold cPlusAndThetaPlusWinding; rfl

@[simp] theorem cPlusAndThetaPlusSign_signedWindingGappedLoop (s : ℤˣ) (n : ℤ) :
    cPlusAndThetaPlusSign (signedWindingGappedLoop s n) = s := by
  rw [cPlusAndThetaPlusSign_def, signedWindingGappedLoop_def]
  exact sign_blochVec_smul_windingMatrix_at_one s n

@[simp] theorem cPlusAndThetaPlusWinding_signedWindingGappedLoop (s : ℤˣ) (n : ℤ) :
    cPlusAndThetaPlusWinding (signedWindingGappedLoop s n) = n :=
  (planarWinding_congr _ _ (isGappedBlochLoop_smul_windingMatrix s n)
    (blochVec_smul_windingMatrix_z_eq_zero s n) (signedWindingGappedLoop_def s n)).trans
    (planarWinding_smul_windingMatrix s n)

/-- The anchoring sign of a `C_+ ∧ Θ_+` loop is homotopy invariant. -/
theorem cPlusAndThetaPlusSign_eq_of_gappedSymmHomotopic
    {H₀ H₁ : GappedSymmLoop .cPlusAndThetaPlus} (h : GappedSymmHomotopic .cPlusAndThetaPlus H₀ H₁) :
    cPlusAndThetaPlusSign H₀ = cPlusAndThetaPlusSign H₁ := by
  refine anchorXSign_eq_of_homotopicWith ?_ ((gappedSymmHomotopic_iff H₀ H₁).mp h)
  intro H ⟨hg, hs⟩
  obtain ⟨hz1, _, _, h1⟩ := (satisfiesSymmetry_cPlusAndThetaPlus_iff
    fun z ↦ ((isGappedBlochLoop_def H).mp hg z).isHermitian).mp hs 1
  rw [inv_one] at h1; exact ⟨hg, by linarith, hz1⟩

/-- The planar winding number of a `C_+ ∧ Θ_+` loop is homotopy invariant. -/
theorem cPlusAndThetaPlusWinding_eq_of_gappedSymmHomotopic
    {H₀ H₁ : GappedSymmLoop .cPlusAndThetaPlus} (h : GappedSymmHomotopic .cPlusAndThetaPlus H₀ H₁) :
    cPlusAndThetaPlusWinding H₀ = cPlusAndThetaPlusWinding H₁ :=
  planarWinding_eq_of_homotopicWith (fun H ⟨hg, hs⟩ ↦ ⟨hg, fun z ↦
    ((satisfiesSymmetry_cPlusAndThetaPlus_iff fun w ↦
      ((isGappedBlochLoop_def H).mp hg w).isHermitian).mp hs z).1⟩)
    ((gappedSymmHomotopic_iff H₀ H₁).mp h) _ _ _ _

/-- Every `C_+ ∧ Θ_+` loop is `.cPlusAndThetaPlus`-homotopic to
`signedWindingGappedLoop (cPlusAndThetaPlusSign H) (cPlusAndThetaPlusWinding H)`. -/
theorem gappedSymmHomotopic_cPlusAndThetaPlus_signedWinding
    (H : GappedSymmLoop .cPlusAndThetaPlus) : GappedSymmHomotopic .cPlusAndThetaPlus H
      (signedWindingGappedLoop (cPlusAndThetaPlusSign H) (cPlusAndThetaPlusWinding H)) := by
  refine planar_inv_homotopic_signed_winding H
    (fun z ↦ let c := (satisfiesSymmetry_cPlusAndThetaPlus_iff
        fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z; ⟨c.1, c.2.2.1, c.2.2.2⟩)
    _ (by rw [signedWindingGappedLoop_def, cPlusAndThetaPlusSign_def, cPlusAndThetaPlusWinding_def])
    fun g hg ↦ ?_
  rw [satisfiesSymmetry_cPlusAndThetaPlus_iff (isHermitian_circleToPlanarLoop g)]
  exact fun z ↦ satisfiesSymmetry_circleToPlanarLoop_inv hg z

/-- Equivalence classifying `.cPlusAndThetaPlus` homotopy phase classes by `ℤˣ × ℤ`. -/
noncomputable def equiv_homotopyPhaseClass_cPlusAndThetaPlus :
    HomotopyPhaseClass .cPlusAndThetaPlus ≃ ℤˣ × ℤ :=
  invPlanarEquivAux cPlusAndThetaPlusSign cPlusAndThetaPlusWinding signedWindingGappedLoop
    (fun _ _ ↦ cPlusAndThetaPlusSign_eq_of_gappedSymmHomotopic)
    (fun _ _ ↦ cPlusAndThetaPlusWinding_eq_of_gappedSymmHomotopic)
    gappedSymmHomotopic_cPlusAndThetaPlus_signedWinding
    cPlusAndThetaPlusSign_signedWindingGappedLoop cPlusAndThetaPlusWinding_signedWindingGappedLoop

@[simp] theorem equiv_homotopyPhaseClass_cPlusAndThetaPlus_apply
    (H : GappedSymmLoop .cPlusAndThetaPlus) :
    equiv_homotopyPhaseClass_cPlusAndThetaPlus (HomotopyPhaseClass.mk H) =
      (cPlusAndThetaPlusSign H, cPlusAndThetaPlusWinding H) := by
  unfold equiv_homotopyPhaseClass_cPlusAndThetaPlus invPlanarEquivAux; simp

@[simp] theorem equiv_homotopyPhaseClass_cPlusAndThetaPlus_symm_apply (sn : ℤˣ × ℤ) :
    equiv_homotopyPhaseClass_cPlusAndThetaPlus.symm sn =
      HomotopyPhaseClass.mk (signedWindingGappedLoop sn.1 sn.2) := by
  unfold equiv_homotopyPhaseClass_cPlusAndThetaPlus invPlanarEquivAux; rfl

/-- The signed winding loops `{±R_n | n ∈ ℤ}` represent `.cPlusAndThetaPlus` bijectively. -/
theorem homotopyPhaseClass_cPlusAndThetaPlus_eq_signed_windingMatrices :
    Function.Surjective
        (fun sn : ℤˣ × ℤ ↦ HomotopyPhaseClass.mk (signedWindingGappedLoop sn.1 sn.2)) ∧
      Function.Injective
        (fun sn : ℤˣ × ℤ ↦ HomotopyPhaseClass.mk (signedWindingGappedLoop sn.1 sn.2)) :=
  ⟨equiv_homotopyPhaseClass_cPlusAndThetaPlus.symm.surjective,
    equiv_homotopyPhaseClass_cPlusAndThetaPlus.symm.injective⟩

/-- Every signed winding matrix `(s : ℂ) • windingMatrix n` satisfies `.bondAndThetaPlus`. -/
theorem satisfiesSymmetry_bondAndThetaPlus_smul_windingMatrix (s : ℤˣ) (n : ℤ) :
    SatisfiesSymmetry .bondAndThetaPlus ((s : ℂ) • windingMatrix n) := by
  rw [satisfiesSymmetry_bondAndThetaPlus_iff fun z ↦
    ((isGappedBlochLoop_def _).mp (isGappedBlochLoop_smul_windingMatrix s n) z).isHermitian]
  exact fun z ↦ let c := invPlanar_smul_windingMatrix_coords s n z
    ⟨c.1, c.2.2.1, c.2.2.2, c.2.1.trans (invPlanar_smul_windingMatrix_coords s n z⁻¹).2.1.symm⟩

/-- The signed winding loop `(s : ℂ) • R_n` bundled as a `GappedSymmLoop .bondAndThetaPlus`. -/
noncomputable def signedWindingGappedLoopBondAndThetaPlus (s : ℤˣ) (n : ℤ) :
    GappedSymmLoop .bondAndThetaPlus where
  toContinuousMap := (s : ℂ) • windingMatrix n
  isGapped := isGappedBlochLoop_smul_windingMatrix s n
  satisfies := satisfiesSymmetry_bondAndThetaPlus_smul_windingMatrix s n

theorem signedWindingGappedLoopBondAndThetaPlus_def (s : ℤˣ) (n : ℤ) :
    (signedWindingGappedLoopBondAndThetaPlus s n).toContinuousMap = (s : ℂ) • windingMatrix n := by
  unfold signedWindingGappedLoopBondAndThetaPlus; rfl
@[simp] theorem signedWindingGappedLoopBondAndThetaPlus_apply (s : ℤˣ) (n : ℤ) (z : Circle) :
    (signedWindingGappedLoopBondAndThetaPlus s n).toContinuousMap z =
      (s : ℂ) • windingMatrix n z := by rw [signedWindingGappedLoopBondAndThetaPlus_def]; rfl

/-- The anchoring sign `sign(blochVec (H 1) 0) ∈ ℤˣ` of a `B ∧ Θ_+` gapped Bloch loop. -/
noncomputable def bondAndThetaPlusSign (H : GappedSymmLoop .bondAndThetaPlus) : ℤˣ :=
  if 0 ≤ blochVec (H.toContinuousMap 1) 0 then 1 else -1

theorem bondAndThetaPlusSign_def (H : GappedSymmLoop .bondAndThetaPlus) :
    bondAndThetaPlusSign H = if 0 ≤ blochVec (H.toContinuousMap 1) 0 then 1 else -1 := by
  unfold bondAndThetaPlusSign; rfl

/-- The planar winding number of a `B ∧ Θ_+` gapped Bloch loop. -/
noncomputable def bondAndThetaPlusWinding (H : GappedSymmLoop .bondAndThetaPlus) : ℤ :=
  planarWinding H.toContinuousMap H.isGapped fun z ↦
    ((satisfiesSymmetry_bondAndThetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z).1

theorem bondAndThetaPlusWinding_def (H : GappedSymmLoop .bondAndThetaPlus) :
    bondAndThetaPlusWinding H = planarWinding H.toContinuousMap H.isGapped fun z ↦
      ((satisfiesSymmetry_bondAndThetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp
        H.satisfies z).1 := by unfold bondAndThetaPlusWinding; rfl

@[simp] theorem bondAndThetaPlusSign_signedWindingGappedLoop (s : ℤˣ) (n : ℤ) :
    bondAndThetaPlusSign (signedWindingGappedLoopBondAndThetaPlus s n) = s := by
  rw [bondAndThetaPlusSign_def, signedWindingGappedLoopBondAndThetaPlus_def]
  exact sign_blochVec_smul_windingMatrix_at_one s n

@[simp] theorem bondAndThetaPlusWinding_signedWindingGappedLoop (s : ℤˣ) (n : ℤ) :
    bondAndThetaPlusWinding (signedWindingGappedLoopBondAndThetaPlus s n) = n :=
  (planarWinding_congr _ _ (isGappedBlochLoop_smul_windingMatrix s n)
    (blochVec_smul_windingMatrix_z_eq_zero s n)
    (signedWindingGappedLoopBondAndThetaPlus_def s n)).trans (planarWinding_smul_windingMatrix s n)

/-- The anchoring sign of a `B ∧ Θ_+` loop is homotopy invariant. -/
theorem bondAndThetaPlusSign_eq_of_gappedSymmHomotopic
    {H₀ H₁ : GappedSymmLoop .bondAndThetaPlus} (h : GappedSymmHomotopic .bondAndThetaPlus H₀ H₁) :
    bondAndThetaPlusSign H₀ = bondAndThetaPlusSign H₁ := by
  refine anchorXSign_eq_of_homotopicWith ?_ ((gappedSymmHomotopic_iff H₀ H₁).mp h)
  intro H ⟨hg, hs⟩
  obtain ⟨hz1, _, h1, _⟩ := (satisfiesSymmetry_bondAndThetaPlus_iff
    fun z ↦ ((isGappedBlochLoop_def H).mp hg z).isHermitian).mp hs 1
  rw [inv_one] at h1; exact ⟨hg, by linarith, hz1⟩

/-- The planar winding number of a `B ∧ Θ_+` loop is homotopy invariant. -/
theorem bondAndThetaPlusWinding_eq_of_gappedSymmHomotopic
    {H₀ H₁ : GappedSymmLoop .bondAndThetaPlus} (h : GappedSymmHomotopic .bondAndThetaPlus H₀ H₁) :
    bondAndThetaPlusWinding H₀ = bondAndThetaPlusWinding H₁ :=
  planarWinding_eq_of_homotopicWith (fun H ⟨hg, hs⟩ ↦ ⟨hg, fun z ↦
    ((satisfiesSymmetry_bondAndThetaPlus_iff fun w ↦
      ((isGappedBlochLoop_def H).mp hg w).isHermitian).mp hs z).1⟩)
    ((gappedSymmHomotopic_iff H₀ H₁).mp h) _ _ _ _

/-- Every `B ∧ Θ_+` loop is `.bondAndThetaPlus`-homotopic to
`signedWindingGappedLoopBondAndThetaPlus (bondAndThetaPlusSign H) (bondAndThetaPlusWinding H)`. -/
theorem gappedSymmHomotopic_bondAndThetaPlus_signedWinding
    (H : GappedSymmLoop .bondAndThetaPlus) : GappedSymmHomotopic .bondAndThetaPlus H
      (signedWindingGappedLoopBondAndThetaPlus (bondAndThetaPlusSign H)
        (bondAndThetaPlusWinding H)) := by
  refine planar_inv_homotopic_signed_winding H
    (fun z ↦ let c := (satisfiesSymmetry_bondAndThetaPlus_iff
        fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z; ⟨c.1, c.2.1, c.2.2.1⟩)
    _ (by rw [signedWindingGappedLoopBondAndThetaPlus_def, bondAndThetaPlusSign_def,
      bondAndThetaPlusWinding_def]) fun g hg ↦ ?_
  rw [satisfiesSymmetry_bondAndThetaPlus_iff (isHermitian_circleToPlanarLoop g)]
  exact fun z ↦ let h := satisfiesSymmetry_circleToPlanarLoop_inv hg z
    ⟨h.1, h.2.2.1, h.2.2.2, by rw [h.2.1]; simp [circleToPlanarLoop]⟩

/-- Equivalence classifying `.bondAndThetaPlus` homotopy phase classes by `ℤˣ × ℤ`. -/
noncomputable def equiv_homotopyPhaseClass_bondAndThetaPlus :
    HomotopyPhaseClass .bondAndThetaPlus ≃ ℤˣ × ℤ :=
  invPlanarEquivAux bondAndThetaPlusSign bondAndThetaPlusWinding
    signedWindingGappedLoopBondAndThetaPlus
    (fun _ _ ↦ bondAndThetaPlusSign_eq_of_gappedSymmHomotopic)
    (fun _ _ ↦ bondAndThetaPlusWinding_eq_of_gappedSymmHomotopic)
    gappedSymmHomotopic_bondAndThetaPlus_signedWinding
    bondAndThetaPlusSign_signedWindingGappedLoop bondAndThetaPlusWinding_signedWindingGappedLoop

@[simp] theorem equiv_homotopyPhaseClass_bondAndThetaPlus_apply
    (H : GappedSymmLoop .bondAndThetaPlus) :
    equiv_homotopyPhaseClass_bondAndThetaPlus (HomotopyPhaseClass.mk H) =
      (bondAndThetaPlusSign H, bondAndThetaPlusWinding H) := by
  unfold equiv_homotopyPhaseClass_bondAndThetaPlus invPlanarEquivAux; simp

@[simp] theorem equiv_homotopyPhaseClass_bondAndThetaPlus_symm_apply (sn : ℤˣ × ℤ) :
    equiv_homotopyPhaseClass_bondAndThetaPlus.symm sn =
      HomotopyPhaseClass.mk (signedWindingGappedLoopBondAndThetaPlus sn.1 sn.2) := by
  unfold equiv_homotopyPhaseClass_bondAndThetaPlus invPlanarEquivAux; rfl

/-- The signed winding loops `{±R_n | n ∈ ℤ}` represent `.bondAndThetaPlus` bijectively. -/
theorem homotopyPhaseClass_bondAndThetaPlus_eq_signed_windingMatrices :
    Function.Surjective (fun sn : ℤˣ × ℤ ↦
        HomotopyPhaseClass.mk (signedWindingGappedLoopBondAndThetaPlus sn.1 sn.2)) ∧
      Function.Injective (fun sn : ℤˣ × ℤ ↦
        HomotopyPhaseClass.mk (signedWindingGappedLoopBondAndThetaPlus sn.1 sn.2)) :=
  ⟨equiv_homotopyPhaseClass_bondAndThetaPlus.symm.surjective,
    equiv_homotopyPhaseClass_bondAndThetaPlus.symm.injective⟩

end Papers.arxiv_2212_07529
