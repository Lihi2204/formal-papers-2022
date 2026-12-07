module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v3), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.SymmetryReduction
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.Homotopy.Quotient

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Traceless/Sphere Loop Reductions and Quotient Descent on the Brillouin Zone

This module provides the loop-space reductions and quotient-descent infrastructure for Sections 2.2
and 4 of Avron and Turner's *Homotopy of periodic two by two matrices* (`arXiv:2212.07529v3`):

- Reduction of any `GappedSymmLoop S` to a traceless loop `tracelessLoop H` and further to a
  unit-Bloch-vector `S²` loop `unitBlochLoop H` (equivalently `1 - 2 P(z)`) within the symmetry
  class `S`.
- Quotient-map descent of continuous loops and homotopies from the unit interval `I` (via
  `TauCeti.unitToCircle`) and from `[-π, π]` (via `iccPiToCircle`) to the Brillouin zone `Circle`,
  together with closed-subinterval gluing at `k = 0` for `k ↔ -k` reflection/anti-unitary arcs.

## Main declarations

- `tracelessLoop`, `unitBlochLoop`, `gappedSymmHomotopic_tracelessLoop`,
  `gappedSymmHomotopic_unitBlochLoop`, `gappedSymmHomotopic_of_blochVec_homotopy`:
  symmetry-preserving deformations onto traceless and `S²` Bloch loops.
- `descendToCircle`, `descendHomotopyWithToCircle`: quotient descent along `TauCeti.unitToCircle`.
- `iccPiToCircle`, `descendFromIccPi`, `descendHomotopyWithFromIccPi`, `glueIccPi`,
  `glueIccPiHomotopy`: quotient descent and `k = 0` gluing on `[-π, π]`.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`\label{s:loops}`, `\ref{e:projection}`, `\ref{e:concatenate}`, `\ref{e:half}`):
    `tracelessLoop`, `unitBlochLoop`, `unitBlochLoop_eq_groundStateProj`.
  - Section 4: `gappedSymmHomotopic_unitBlochLoop`,
    `descendHomotopyWithToCircle`, `descendHomotopyWithFromIccPi`, `glueIccPiHomotopy`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate

/-! ### Algebraic and continuity helpers for Bloch-vector reductions -/

@[simp]
theorem traceHalf_tracelessPart (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceHalf (tracelessPart A) = 0 := by
  simp [traceHalf_def, tracelessPart_def, trace_fin_two]

@[simp]
theorem blochVec_tracelessPart (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec (tracelessPart A) = blochVec A := by
  ext i
  fin_cases i <;> simp [blochVec_apply, tracelessPart_def, traceHalf_def, trace_fin_two]

theorem continuous_pauli_comp {X : Type*} [TopologicalSpace X] {f : X → Fin 3 → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ TauCeti.pauli (f x) :=
  (LinearMap.continuous_of_finiteDimensional TauCeti.pauli).comp hf

theorem continuous_unitBlochVec {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin 2) (Fin 2) ℂ} (hAc : Continuous A)
    (hAg : ∀ x, IsGappedHermitian (A x)) :
    Continuous fun x ↦ (unitBlochVec (A x) (hAg x) : EuclideanSpace ℝ (Fin 3)) := by
  refine Continuous.congr ?_ fun x ↦ (coe_unitBlochVec (A x) (hAg x)).symm
  exact Continuous.smul
    ((continuous_norm.comp (continuous_blochVecL2.comp hAc)).inv₀ fun x ↦
      (hAg x).norm_blochVecL2_pos.ne')
    (continuous_blochVecL2.comp hAc)

theorem GappedSymmLoop.gapped {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    IsGappedHermitian (H.toContinuousMap z) :=
  (isGappedBlochLoop_def _).mp H.isGapped z

private lemma isHermitian_pauli_add_smul (x : Fin 3 → ℝ) (t : ℝ) :
    (TauCeti.pauli x + (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  have h1 : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  exact (TauCeti.isHermitian_pauli x).add h1

private lemma normSq_blochVecL2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖blochVecL2 A‖ ^ 2 = (blochVec A 0) ^ 2 + (blochVec A 1) ^ 2 + (blochVec A 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, sq_abs]

private lemma norm_blochVecL2_inv_of_symm {S : SymmetryClass}
    {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)} (hH : ∀ z, (H z).IsHermitian)
    (hS : SatisfiesSymmetry S H) (z : Circle)
    (hrel : S = .thetaPlus ∨ S = .thetaMinus ∨ S = .cPlus ∨ S = .cMinus ∨
      S = .bondRefl ∨ S = .siteRefl ∨ S = .siteAndThetaPlus ∨
      S = .bondAndThetaPlus ∨ S = .cPlusAndThetaPlus ∨ S = .cMinusAndThetaPlus) :
    ‖blochVecL2 (H z)‖ = ‖blochVecL2 (H z⁻¹)‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [normSq_blochVecL2, normSq_blochVecL2]
  rcases hrel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h0, h1, h2, _⟩ := (satisfiesSymmetry_thetaPlus_iff hH).mp hS z
    rw [h0, h1, h2]; ring
  · obtain ⟨hx, _⟩ := (satisfiesSymmetry_thetaMinus_iff hH).mp hS z
    have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h2 := congrFun hx 2
    simp only [Pi.neg_apply] at h0 h1 h2
    rw [h0, h1, h2]; ring
  · obtain ⟨h0, h1, h2, _⟩ := (satisfiesSymmetry_cPlus_iff hH).mp hS z
    rw [h0, h1, h2]; ring
  · obtain ⟨hx, _⟩ := (satisfiesSymmetry_cMinus_iff hH).mp hS z
    rw [hx]
  · obtain ⟨h0, h1, h2, _⟩ := (satisfiesSymmetry_bondRefl_iff hH).mp hS z
    rw [h0, h1, h2]; ring
  · obtain ⟨hxy, h2, _⟩ := (satisfiesSymmetry_siteRefl_iff hH).mp hS z
    have hns := congrArg Complex.normSq hxy
    have hnz : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_mul, hnz, one_mul] at hns
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add] at hns
    ring_nf at hns ⊢
    rw [h2]; linarith
  · obtain ⟨hxy, _⟩ := (satisfiesSymmetry_siteAndThetaPlus_iff hH).mp hS z
    have hns := congrArg Complex.normSq ((satisfiesSymmetry_siteRefl_iff hH).mp
      ((satisfiesSymmetry_siteAndThetaPlus _).mp hS).1 z).1
    have hnz : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_mul, hnz, one_mul] at hns
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add] at hns
    ring_nf at hns ⊢
    rw [hxy]; linarith
  · obtain ⟨h2, h0, h1, _⟩ := (satisfiesSymmetry_bondAndThetaPlus_iff hH).mp hS z
    have h2' := ((satisfiesSymmetry_bondAndThetaPlus_iff hH).mp hS z⁻¹).1
    rw [h0, h1, h2, h2']; ring
  · obtain ⟨h2, _, h0, h1⟩ := (satisfiesSymmetry_cPlusAndThetaPlus_iff hH).mp hS z
    have h2' := ((satisfiesSymmetry_cPlusAndThetaPlus_iff hH).mp hS z⁻¹).1
    rw [h0, h1, h2, h2']; ring
  · obtain ⟨h1, _, h0, h2⟩ := (satisfiesSymmetry_cMinusAndThetaPlus_iff hH).mp hS z
    have h1' := ((satisfiesSymmetry_cMinusAndThetaPlus_iff hH).mp hS z⁻¹).1
    rw [h0, h1, h1', h2]

private lemma satisfiesSymmetry_scale_bloch_trace_of_inv_eq {S : SymmetryClass}
    {H H' : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)} (hH : ∀ z, (H z).IsHermitian)
    (hS : SatisfiesSymmetry S H) (c : Circle → ℝ) (r : ℝ)
    (hdef : ∀ z, H' z =
      TauCeti.pauli (c z • blochVec (H z)) + ((r * traceHalf (H z) : ℝ) : ℂ) • 1)
    (hc : ∀ z, ‖blochVecL2 (H z)‖ = ‖blochVecL2 (H z⁻¹)‖ → c z = c z⁻¹) :
    SatisfiesSymmetry S H' := by
  have hH' : ∀ z, (H' z).IsHermitian := fun z ↦ by
    rw [hdef]; exact isHermitian_pauli_add_smul _ _
  have hbv (z : Circle) : blochVec (H' z) = c z • blochVec (H z) := by
    rw [hdef, Complex.coe_smul, blochVec_pauli_add_smul]
  have htr (z : Circle) : traceHalf (H' z) = r * traceHalf (H z) := by
    rw [hdef, Complex.coe_smul, traceHalf_pauli_add_smul]
  have hS_thetaPlus (hTp : SatisfiesSymmetry .thetaPlus H) : SatisfiesSymmetry .thetaPlus H' := by
    rw [satisfiesSymmetry_thetaPlus_iff hH']
    intro z
    have hc_eq := hc z (norm_blochVecL2_inv_of_symm hH hTp z (Or.inl rfl))
    obtain ⟨h0, h1, h2, ht⟩ := (satisfiesSymmetry_thetaPlus_iff hH).mp hTp z
    simp only [hbv, htr, Pi.smul_apply, smul_eq_mul, hc_eq]
    exact ⟨by rw [h0], by rw [h1]; ring, by rw [h2], by rw [ht]⟩
  have hS_cPlus (hCp : SatisfiesSymmetry .cPlus H) : SatisfiesSymmetry .cPlus H' := by
    rw [satisfiesSymmetry_cPlus_iff hH']
    intro z
    have hc_eq := hc z (norm_blochVecL2_inv_of_symm hH hCp z (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨h0, h1, h2, ht⟩ := (satisfiesSymmetry_cPlus_iff hH).mp hCp z
    simp only [hbv, htr, Pi.smul_apply, smul_eq_mul, hc_eq]
    exact ⟨by rw [h0], by rw [h1]; ring, by rw [h2]; ring, by rw [ht]; ring⟩
  have hS_cMinus (hCm : SatisfiesSymmetry .cMinus H) : SatisfiesSymmetry .cMinus H' := by
    rw [satisfiesSymmetry_cMinus_iff hH']
    intro z
    have hc_eq := hc z (norm_blochVecL2_inv_of_symm hH hCm z
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    obtain ⟨hx, ht⟩ := (satisfiesSymmetry_cMinus_iff hH).mp hCm z
    simp only [hbv, htr, hc_eq, hx, ht, true_and]
    ring
  have hS_bondRefl (hBr : SatisfiesSymmetry .bondRefl H) : SatisfiesSymmetry .bondRefl H' := by
    rw [satisfiesSymmetry_bondRefl_iff hH']
    intro z
    have hc_eq := hc z (norm_blochVecL2_inv_of_symm hH hBr z
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    obtain ⟨h0, h1, h2, ht⟩ := (satisfiesSymmetry_bondRefl_iff hH).mp hBr z
    simp only [hbv, htr, Pi.smul_apply, smul_eq_mul, hc_eq]
    exact ⟨by rw [h0], by rw [h1]; ring, by rw [h2]; ring, by rw [ht]⟩
  have hS_siteRefl (hSr : SatisfiesSymmetry .siteRefl H) : SatisfiesSymmetry .siteRefl H' := by
    rw [satisfiesSymmetry_siteRefl_iff hH']
    intro z
    have hc_eq := hc z (norm_blochVecL2_inv_of_symm hH hSr z
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    obtain ⟨hxy, h2, ht⟩ := (satisfiesSymmetry_siteRefl_iff hH).mp hSr z
    simp only [hbv, htr, Pi.smul_apply, smul_eq_mul, hc_eq]
    refine ⟨?_, by rw [h2], by rw [ht]⟩
    calc
      ((c z⁻¹ * blochVec (H z) 0 : ℝ) : ℂ) + ((c z⁻¹ * blochVec (H z) 1 : ℝ) : ℂ) * I
        = (c z⁻¹ : ℂ) * ((blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I) := by
            push_cast; ring
      _ = (c z⁻¹ : ℂ) * ((z : ℂ) * ((blochVec (H z⁻¹) 0 : ℂ) +
            (blochVec (H z⁻¹) 1 : ℂ) * I)) := by rw [hxy]
      _ = (z : ℂ) * (((c z⁻¹ * blochVec (H z⁻¹) 0 : ℝ) : ℂ) +
            ((c z⁻¹ * blochVec (H z⁻¹) 1 : ℝ) : ℂ) * I) := by push_cast; ring
  cases S with
  | none => simp
  | thetaPlus => exact hS_thetaPlus hS
  | thetaMinus =>
    rw [satisfiesSymmetry_thetaMinus_iff hH']
    intro z
    have hc_eq := hc z (norm_blochVecL2_inv_of_symm hH hS z (Or.inr (Or.inl rfl)))
    obtain ⟨hx, ht⟩ := (satisfiesSymmetry_thetaMinus_iff hH).mp hS z
    simp only [hbv, htr, hc_eq, hx, ht, smul_neg, and_self]
  | cPlus => exact hS_cPlus hS
  | cMinus => exact hS_cMinus hS
  | bondRefl => exact hS_bondRefl hS
  | siteRefl => exact hS_siteRefl hS
  | chiral =>
    rw [satisfiesSymmetry_chiral_iff hH']
    intro z
    obtain ⟨h2, ht⟩ := (satisfiesSymmetry_chiral_iff hH).mp hS z
    simp only [hbv, htr, Pi.smul_apply, smul_eq_mul, h2, ht, mul_zero, and_self]
  | bondThetaPlus =>
    rw [satisfiesSymmetry_bondThetaPlus_iff hH']
    intro z
    have h2 := (satisfiesSymmetry_bondThetaPlus_iff hH).mp hS z
    simp only [hbv, Pi.smul_apply, smul_eq_mul, h2, mul_zero]
  | siteThetaPlus =>
    rw [satisfiesSymmetry_siteThetaPlus_iff hH']
    intro z
    have hxy := (satisfiesSymmetry_siteThetaPlus_iff hH).mp hS z
    simp only [hbv, Pi.smul_apply, smul_eq_mul]
    calc
      ((c z * blochVec (H z) 0 : ℝ) : ℂ) + ((c z * blochVec (H z) 1 : ℝ) : ℂ) * I
        = (c z : ℂ) * ((blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I) := by
            push_cast; ring
      _ = (c z : ℂ) * ((z : ℂ) * ((blochVec (H z) 0 : ℂ) -
            (blochVec (H z) 1 : ℂ) * I)) := by rw [hxy]
      _ = (z : ℂ) * (((c z * blochVec (H z) 0 : ℝ) : ℂ) -
            ((c z * blochVec (H z) 1 : ℝ) : ℂ) * I) := by push_cast; ring
  | siteAndThetaPlus =>
    rw [satisfiesSymmetry_siteAndThetaPlus] at hS ⊢
    exact ⟨hS_siteRefl hS.1, hS_thetaPlus hS.2⟩
  | bondAndThetaPlus =>
    rw [satisfiesSymmetry_bondAndThetaPlus] at hS ⊢
    exact ⟨hS_bondRefl hS.1, hS_thetaPlus hS.2⟩
  | cPlusAndThetaPlus =>
    rw [satisfiesSymmetry_cPlusAndThetaPlus] at hS ⊢
    exact ⟨hS_cPlus hS.1, hS_thetaPlus hS.2⟩
  | cMinusAndThetaPlus =>
    rw [satisfiesSymmetry_cMinusAndThetaPlus] at hS ⊢
    exact ⟨hS_cMinus hS.1, hS_thetaPlus hS.2⟩

/-! ### Traceless and unit-sphere reductions for `GappedSymmLoop` -/

/-- The traceless gapped Bloch loop `z ↦ H(z) - t(z) • 1` attached to `H` (`\ref{s:loops}`). -/
noncomputable def tracelessLoop {S : SymmetryClass} (H : GappedSymmLoop S) : GappedSymmLoop S where
  toContinuousMap := ⟨fun z ↦ tracelessPart (H.toContinuousMap z),
    continuous_tracelessPart.comp H.toContinuousMap.continuous⟩
  isGapped := (isGappedBlochLoop_def _).mpr fun z ↦ by
    rw [isGappedHermitian_iff]
    exact ⟨isHermitian_tracelessPart (H.gapped z).isHermitian,
      by simpa using (H.gapped z).blochVec_ne_zero⟩
  satisfies := by
    refine satisfiesSymmetry_scale_bloch_trace_of_inv_eq
      (fun z ↦ (H.gapped z).isHermitian) H.satisfies (fun _ ↦ 1) 0 (fun z ↦ ?_)
      (fun _ _ ↦ rfl)
    dsimp only [ContinuousMap.coe_mk]
    rw [one_smul, zero_mul, Complex.ofReal_zero, zero_smul, add_zero, blochVec_def]
    exact (TauCeti.pauli_pauliCoord (isHermitian_tracelessPart (H.gapped z).isHermitian)
      (trace_tracelessPart_of_isHermitian (H.gapped z).isHermitian)).symm

@[simp]
theorem tracelessLoop_apply {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    (tracelessLoop H).toContinuousMap z = tracelessPart (H.toContinuousMap z) := by
  unfold tracelessLoop; rfl

theorem traceHalf_tracelessLoop {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    traceHalf ((tracelessLoop H).toContinuousMap z) = 0 := by
  simp

theorem blochVec_tracelessLoop {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    blochVec ((tracelessLoop H).toContinuousMap z) = blochVec (H.toContinuousMap z) := by
  simp

/-- Any gapped `S`-symmetric Bloch loop is `S`-homotopic to its traceless part. -/
theorem gappedSymmHomotopic_tracelessLoop {S : SymmetryClass} (H : GappedSymmLoop S) :
    GappedSymmHomotopic S H (tracelessLoop H) := by
  rw [gappedSymmHomotopic_iff]
  refine ⟨{
    toFun := fun p ↦ TauCeti.pauli (blochVec (H.toContinuousMap p.2)) +
      (((1 - (p.1 : ℝ)) * traceHalf (H.toContinuousMap p.2) : ℝ) : ℂ) • 1
    continuous_toFun := by
      have h1 : Continuous fun p : unitInterval × Circle ↦
          TauCeti.pauli (blochVec (H.toContinuousMap p.2)) :=
        continuous_pauli_comp (continuous_blochVec.comp (H.toContinuousMap.continuous.comp
          continuous_snd))
      have h2 : Continuous fun p : unitInterval × Circle ↦
          (((1 - (p.1 : ℝ)) * traceHalf (H.toContinuousMap p.2) : ℝ) : ℂ) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
        (Complex.continuous_ofReal.comp ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_traceHalf.comp (H.toContinuousMap.continuous.comp continuous_snd)))).smul
          continuous_const
      exact h1.add h2
    map_zero_left := fun z ↦ by
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
      exact pauliDecomp_eq (H.gapped z).isHermitian
    map_one_left := fun z ↦ by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, Complex.ofReal_zero, zero_smul, add_zero,
        tracelessLoop_apply]
      rw [blochVec_def]
      exact TauCeti.pauli_pauliCoord (isHermitian_tracelessPart (H.gapped z).isHermitian)
        (trace_tracelessPart_of_isHermitian (H.gapped z).isHermitian)
    prop' := fun s ↦ by
      refine ⟨(isGappedBlochLoop_def _).mpr fun z ↦ ?_, ?_⟩
      · dsimp only [ContinuousMap.coe_mk]
        rw [isGappedHermitian_pauli_add_smul]
        exact (H.gapped z).blochVec_ne_zero
      · refine satisfiesSymmetry_scale_bloch_trace_of_inv_eq
          (fun z ↦ (H.gapped z).isHermitian) H.satisfies (fun _ ↦ 1) (1 - (s : ℝ))
          (fun z ↦ by simp [one_smul]) (fun _ _ ↦ rfl) }⟩

/-- The unit-sphere Bloch loop `z ↦ x̂(z) · σ` associated with `H` (`\ref{s:loops}`). -/
noncomputable def unitBlochLoop {S : SymmetryClass} (H : GappedSymmLoop S) : GappedSymmLoop S where
  toContinuousMap := ⟨fun z ↦
    TauCeti.pauli (WithLp.ofLp
      (unitBlochVec (H.toContinuousMap z) (H.gapped z) : EuclideanSpace ℝ (Fin 3))),
    continuous_pauli_comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_unitBlochVec H.toContinuousMap.continuous H.gapped))⟩
  isGapped := (isGappedBlochLoop_def _).mpr fun z ↦ by
    dsimp only [ContinuousMap.coe_mk]
    rw [isGappedHermitian_pauli]
    intro h0
    have hnorm : ‖(unitBlochVec (H.toContinuousMap z) (H.gapped z) :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using
        (unitBlochVec (H.toContinuousMap z) (H.gapped z)).2
    have heq : (unitBlochVec (H.toContinuousMap z) (H.gapped z) :
        EuclideanSpace ℝ (Fin 3)) = 0 :=
      WithLp.ofLp_injective 2 h0
    rw [heq, norm_zero] at hnorm
    exact zero_ne_one hnorm
  satisfies := by
    refine satisfiesSymmetry_scale_bloch_trace_of_inv_eq
      (fun z ↦ (H.gapped z).isHermitian) H.satisfies
      (fun z ↦ ‖blochVecL2 (H.toContinuousMap z)‖⁻¹) 0 (fun z ↦ ?_) (fun z h ↦ by rw [h])
    dsimp only [ContinuousMap.coe_mk]
    rw [zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
    congr 1
    ext i
    simp

@[simp]
theorem unitBlochLoop_apply {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    (unitBlochLoop H).toContinuousMap z =
      TauCeti.pauli (WithLp.ofLp
        (unitBlochVec (H.toContinuousMap z) (H.gapped z) : EuclideanSpace ℝ (Fin 3))) := by
  unfold unitBlochLoop; rfl

theorem traceHalf_unitBlochLoop {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    traceHalf ((unitBlochLoop H).toContinuousMap z) = 0 := by
  rw [unitBlochLoop_apply, traceHalf_pauli]

theorem blochVec_unitBlochLoop {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    blochVec ((unitBlochLoop H).toContinuousMap z) =
      WithLp.ofLp (unitBlochVec (H.toContinuousMap z) (H.gapped z) : EuclideanSpace ℝ (Fin 3)) := by
  simp

theorem unitBlochLoop_eq_groundStateProj {S : SymmetryClass} (H : GappedSymmLoop S) (z : Circle) :
    (unitBlochLoop H).toContinuousMap z =
      1 - (2 : ℂ) • groundStateProj (H.toContinuousMap z) (H.gapped z) := by
  rw [unitBlochLoop_apply, groundStateProj_def, smul_smul]
  norm_num

/-- Every gapped `S`-symmetric Bloch loop is `S`-homotopic to its unit-sphere normalization
`unitBlochLoop H`. -/
theorem gappedSymmHomotopic_unitBlochLoop {S : SymmetryClass} (H : GappedSymmLoop S) :
    GappedSymmHomotopic S H (unitBlochLoop H) := by
  rw [gappedSymmHomotopic_iff]
  let c : unitInterval → Circle → ℝ :=
    fun s z ↦ (1 - (s : ℝ)) + (s : ℝ) * ‖blochVecL2 (H.toContinuousMap z)‖⁻¹
  have hc_pos (s : unitInterval) (z : Circle) : 0 < c s z := by
    have hinv : 0 < ‖blochVecL2 (H.toContinuousMap z)‖⁻¹ :=
      inv_pos.mpr (H.gapped z).norm_blochVecL2_pos
    rcases eq_or_lt_of_le s.2.2 with hs | hs
    · have hs1 : (s : ℝ) = 1 := hs
      simp [c, hs1, hinv]
    · have h1 : 0 < 1 - (s : ℝ) := sub_pos.mpr hs
      have h2 : 0 ≤ (s : ℝ) * ‖blochVecL2 (H.toContinuousMap z)‖⁻¹ := mul_nonneg s.2.1 hinv.le
      linarith [show c s z = (1 - (s : ℝ)) + (s : ℝ) * ‖blochVecL2 (H.toContinuousMap z)‖⁻¹
        from rfl]
  have hc_cont : Continuous fun p : unitInterval × Circle ↦ c p.1 p.2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_norm.comp (continuous_blochVecL2.comp
          (H.toContinuousMap.continuous.comp continuous_snd))).inv₀ fun p ↦
            (H.gapped p.2).norm_blochVecL2_pos.ne'))
  refine ⟨{
    toFun := fun p ↦ TauCeti.pauli (c p.1 p.2 • blochVec (H.toContinuousMap p.2)) +
      (((1 - (p.1 : ℝ)) * traceHalf (H.toContinuousMap p.2) : ℝ) : ℂ) • 1
    continuous_toFun := by
      have hbv : Continuous fun p : unitInterval × Circle ↦
          c p.1 p.2 • blochVec (H.toContinuousMap p.2) :=
        hc_cont.smul (continuous_blochVec.comp (H.toContinuousMap.continuous.comp continuous_snd))
      have htr : Continuous fun p : unitInterval × Circle ↦
          (((1 - (p.1 : ℝ)) * traceHalf (H.toContinuousMap p.2) : ℝ) : ℂ) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
        (Complex.continuous_ofReal.comp ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_traceHalf.comp (H.toContinuousMap.continuous.comp continuous_snd)))).smul
          continuous_const
      exact (continuous_pauli_comp hbv).add htr
    map_zero_left := fun z ↦ by
      simp only [c, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul, one_mul]
      exact pauliDecomp_eq (H.gapped z).isHermitian
    map_one_left := fun z ↦ by
      simp only [c, Set.Icc.coe_one, sub_self, zero_add, one_mul, zero_mul, Complex.ofReal_zero,
        zero_smul, add_zero, unitBlochLoop_apply]
      congr 1
      ext i
      simp
    prop' := fun s ↦ by
      refine ⟨(isGappedBlochLoop_def _).mpr fun z ↦ ?_, ?_⟩
      · dsimp only [ContinuousMap.coe_mk]
        rw [isGappedHermitian_pauli_add_smul]
        exact smul_ne_zero (hc_pos s z).ne' (H.gapped z).blochVec_ne_zero
      · refine satisfiesSymmetry_scale_bloch_trace_of_inv_eq
          (fun z ↦ (H.gapped z).isHermitian) H.satisfies (c s) (1 - (s : ℝ))
          (fun z ↦ rfl) (fun z h ↦ by simp [c, h]) }⟩

/-- Convenience constructor lifting a symmetry-preserving nonvanishing homotopy of Bloch vectors
between `unitBlochLoop H₀` and `unitBlochLoop H₁` to `GappedSymmHomotopic S H₀ H₁`. -/
theorem gappedSymmHomotopic_of_blochVec_homotopy {S : SymmetryClass}
    {H₀ H₁ : GappedSymmLoop S} (F : C(unitInterval × Circle, Fin 3 → ℝ))
    (h0 : ∀ z, F (0, z) = blochVec ((unitBlochLoop H₀).toContinuousMap z))
    (h1 : ∀ z, F (1, z) = blochVec ((unitBlochLoop H₁).toContinuousMap z))
    (hne : ∀ s z, F (s, z) ≠ 0)
    (hS : ∀ s : unitInterval, SatisfiesSymmetry S ⟨fun z ↦ TauCeti.pauli (F (s, z)),
      continuous_pauli_comp (F.continuous.comp (continuous_const.prodMk continuous_id))⟩) :
    GappedSymmHomotopic S H₀ H₁ := by
  refine gappedSymmHomotopic_trans (gappedSymmHomotopic_unitBlochLoop H₀) ?_
  refine gappedSymmHomotopic_trans ?_
    (gappedSymmHomotopic_symm (gappedSymmHomotopic_unitBlochLoop H₁))
  rw [gappedSymmHomotopic_iff]
  refine ⟨{
    toFun := fun p ↦ TauCeti.pauli (F p)
    continuous_toFun := continuous_pauli_comp F.continuous
    map_zero_left := fun z ↦ by simp [h0 z]
    map_one_left := fun z ↦ by simp [h1 z]
    prop' := fun s ↦ ⟨(isGappedBlochLoop_def _).mpr fun z ↦
      (isGappedHermitian_pauli).mpr (hne s z), hS s⟩ }⟩

/-! ### Quotient descent from `I` and `[-π, π]` to `Circle` -/

theorem isQuotientMap_unitToCircle : Topology.IsQuotientMap TauCeti.unitToCircle :=
  TauCeti.unitToCircle.continuous.isClosedMap.isQuotientMap TauCeti.unitToCircle.continuous
    TauCeti.unitToCircle_surjective

private lemma factorsThrough_unitToCircle {Y : Type*} (f : unitInterval → Y) (hf : f 0 = f 1) :
    Function.FactorsThrough f TauCeti.unitToCircle := fun _ _ hab ↦ by
  rcases TauCeti.eq_or_of_unitToCircle_eq hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hf
  · exact hf.symm

/-- Descend a continuous map `f : C(I, Y)` satisfying `f 0 = f 1` along `TauCeti.unitToCircle` to
a continuous map `C(Circle, Y)`. -/
noncomputable def descendToCircle {Y : Type*} [TopologicalSpace Y]
    (f : C(unitInterval, Y)) (hf : f 0 = f 1) : C(Circle, Y) :=
  isQuotientMap_unitToCircle.lift f (factorsThrough_unitToCircle f hf)

@[simp]
theorem descendToCircle_unitToCircle {Y : Type*} [TopologicalSpace Y]
    (f : C(unitInterval, Y)) (hf : f 0 = f 1) (t : unitInterval) :
    descendToCircle f hf (TauCeti.unitToCircle t) = f t := by
  unfold descendToCircle
  exact DFunLike.congr_fun
    (isQuotientMap_unitToCircle.lift_comp f (factorsThrough_unitToCircle f hf)) t

@[simp]
theorem descendToCircle_exp {Y : Type*} [TopologicalSpace Y]
    (f : C(unitInterval, Y)) (hf : f 0 = f 1) (t : unitInterval) :
    descendToCircle f hf (Circle.exp (2 * Real.pi * t)) = f t := by
  rw [← TauCeti.unitToCircle_apply, descendToCircle_unitToCircle]

/-- Descend a homotopy `F : C(I × I, Y)` periodic at `t = 0, 1` to a `HomotopyWith` on
`Circle`. -/
theorem descendHomotopyWithToCircle {Y : Type*} [TopologicalSpace Y]
    (F : C(unitInterval × unitInterval, Y)) (hF : ∀ s : unitInterval, F (s, 0) = F (s, 1))
    {g₀ g₁ : C(Circle, Y)}
    (h₀ : ∀ t : unitInterval, F (0, t) = g₀ (TauCeti.unitToCircle t))
    (h₁ : ∀ t : unitInterval, F (1, t) = g₁ (TauCeti.unitToCircle t))
    {P : C(Circle, Y) → Prop}
    (hP : ∀ s : unitInterval, P (descendToCircle ⟨fun t ↦ F (s, t),
      F.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hF s))) :
    ContinuousMap.HomotopicWith g₀ g₁ P := by
  let f₀ : C(unitInterval, Y) := ⟨fun t ↦ F (0, t),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₁ : C(unitInterval, Y) := ⟨fun t ↦ F (1, t),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H : ContinuousMap.Homotopy f₀ f₁ := ⟨F, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let qH : ContinuousMap.Homotopy g₀ g₁ := isQuotientMap_unitToCircle.liftHomotopy H
    (fun s ↦ factorsThrough_unitToCircle (fun t ↦ H (s, t)) (hF s))
    (fun t ↦ (h₀ t).symm) (fun t ↦ (h₁ t).symm)
  refine ⟨⟨qH, fun s ↦ ?_⟩⟩
  have hcur : qH.curry s = descendToCircle ⟨fun t ↦ F (s, t),
      F.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hF s) := by
    ext z
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    exact (isQuotientMap_unitToCircle.liftHomotopy_apply H _ _ _ s t).trans
      (descendToCircle_unitToCircle ⟨fun t ↦ F (s, t),
        F.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hF s) t).symm
  change P (qH.curry s)
  rw [hcur]
  exact hP s

/-- The standard quotient `[-π, π] → Circle`, `k ↦ Circle.exp k`. -/
noncomputable def iccPiToCircle : C(Set.Icc (-Real.pi) Real.pi, Circle) where
  toFun k := Circle.exp k.1
  continuous_toFun := Circle.exp.continuous.comp continuous_subtype_val

theorem iccPiToCircle_apply (k : Set.Icc (-Real.pi) Real.pi) :
    iccPiToCircle k = Circle.exp k.1 := by
  unfold iccPiToCircle; rfl

theorem iccPiToCircle_surjective : Function.Surjective iccPiToCircle := by
  intro z
  refine ⟨⟨Complex.arg (z : ℂ), (Complex.neg_pi_lt_arg (z : ℂ)).le, Complex.arg_le_pi (z : ℂ)⟩,
    ?_⟩
  ext1
  rw [iccPiToCircle_apply, Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  exact h

theorem eq_or_of_iccPiToCircle_eq {a b : Set.Icc (-Real.pi) Real.pi}
    (h : iccPiToCircle a = iccPiToCircle b) :
    a = b ∨ (a.1 = -Real.pi ∧ b.1 = Real.pi) ∨ (a.1 = Real.pi ∧ b.1 = -Real.pi) := by
  rw [iccPiToCircle_apply, iccPiToCircle_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hpi : 0 < 2 * Real.pi := by positivity
  have hm1 : (-1 : ℝ) ≤ m := by
    have : -(2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) := by linarith [a.2.1, b.2.2]
    nlinarith
  have hm2 : (m : ℝ) ≤ 1 := by
    have : (m : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith [a.2.2, b.2.1]
    nlinarith
  have hm1' : -1 ≤ m := by exact_mod_cast hm1
  have hm2' : m ≤ 1 := by exact_mod_cast hm2
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right; left
    push_cast at hm
    exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.1, b.2.2]⟩
  · left
    push_cast at hm
    exact Subtype.ext (by linarith)
  · right; right
    push_cast at hm
    exact ⟨by linarith [a.2.2, b.2.1], by linarith [a.2.2, b.2.1]⟩

theorem isQuotientMap_iccPiToCircle : Topology.IsQuotientMap iccPiToCircle :=
  iccPiToCircle.continuous.isClosedMap.isQuotientMap iccPiToCircle.continuous
    iccPiToCircle_surjective

lemma neg_pi_mem_iccPi : -Real.pi ∈ Set.Icc (-Real.pi) Real.pi :=
  ⟨le_rfl, by linarith [Real.pi_pos]⟩

lemma pi_mem_iccPi : Real.pi ∈ Set.Icc (-Real.pi) Real.pi :=
  ⟨by linarith [Real.pi_pos], le_rfl⟩

private lemma factorsThrough_iccPiToCircle {Y : Type*}
    (f : Set.Icc (-Real.pi) Real.pi → Y)
    (hf : f ⟨-Real.pi, neg_pi_mem_iccPi⟩ = f ⟨Real.pi, pi_mem_iccPi⟩) :
    Function.FactorsThrough f iccPiToCircle := fun a b hab ↦ by
  rcases eq_or_of_iccPiToCircle_eq hab with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rfl
  · have ha' : a = ⟨-Real.pi, neg_pi_mem_iccPi⟩ := Subtype.ext ha
    have hb' : b = ⟨Real.pi, pi_mem_iccPi⟩ := Subtype.ext hb
    rw [ha', hb']; exact hf
  · have ha' : a = ⟨Real.pi, pi_mem_iccPi⟩ := Subtype.ext ha
    have hb' : b = ⟨-Real.pi, neg_pi_mem_iccPi⟩ := Subtype.ext hb
    rw [ha', hb']; exact hf.symm

/-- Descend a continuous map `f : C([-π, π], Y)` with `f(-π) = f(π)` to `C(Circle, Y)`. -/
noncomputable def descendFromIccPi {Y : Type*} [TopologicalSpace Y]
    (f : C(Set.Icc (-Real.pi) Real.pi, Y))
    (hf : f ⟨-Real.pi, neg_pi_mem_iccPi⟩ = f ⟨Real.pi, pi_mem_iccPi⟩) : C(Circle, Y) :=
  isQuotientMap_iccPiToCircle.lift f (factorsThrough_iccPiToCircle f hf)

@[simp]
theorem descendFromIccPi_apply {Y : Type*} [TopologicalSpace Y]
    (f : C(Set.Icc (-Real.pi) Real.pi, Y))
    (hf : f ⟨-Real.pi, neg_pi_mem_iccPi⟩ = f ⟨Real.pi, pi_mem_iccPi⟩)
    (k : Set.Icc (-Real.pi) Real.pi) :
    descendFromIccPi f hf (iccPiToCircle k) = f k := by
  unfold descendFromIccPi
  exact DFunLike.congr_fun
    (isQuotientMap_iccPiToCircle.lift_comp f (factorsThrough_iccPiToCircle f hf)) k

/-- Descend a homotopy `F : C(I × [-π, π], Y)` matching at `k = ±π` to `HomotopyWith` on
`Circle`. -/
theorem descendHomotopyWithFromIccPi {Y : Type*} [TopologicalSpace Y]
    (F : C(unitInterval × Set.Icc (-Real.pi) Real.pi, Y))
    (hF : ∀ s : unitInterval,
      F (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = F (s, ⟨Real.pi, pi_mem_iccPi⟩))
    {g₀ g₁ : C(Circle, Y)}
    (h₀ : ∀ k : Set.Icc (-Real.pi) Real.pi, F (0, k) = g₀ (iccPiToCircle k))
    (h₁ : ∀ k : Set.Icc (-Real.pi) Real.pi, F (1, k) = g₁ (iccPiToCircle k))
    {P : C(Circle, Y) → Prop}
    (hP : ∀ s : unitInterval, P (descendFromIccPi ⟨fun k ↦ F (s, k),
      F.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hF s))) :
    ContinuousMap.HomotopicWith g₀ g₁ P := by
  let f₀ : C(Set.Icc (-Real.pi) Real.pi, Y) := ⟨fun k ↦ F (0, k),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₁ : C(Set.Icc (-Real.pi) Real.pi, Y) := ⟨fun k ↦ F (1, k),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H : ContinuousMap.Homotopy f₀ f₁ := ⟨F, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let qH : ContinuousMap.Homotopy g₀ g₁ := isQuotientMap_iccPiToCircle.liftHomotopy H
    (fun s ↦ factorsThrough_iccPiToCircle (fun k ↦ H (s, k)) (hF s))
    (fun k ↦ (h₀ k).symm) (fun k ↦ (h₁ k).symm)
  refine ⟨⟨qH, fun s ↦ ?_⟩⟩
  have hcur : qH.curry s = descendFromIccPi ⟨fun k ↦ F (s, k),
      F.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hF s) := by
    ext z
    obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
    exact (isQuotientMap_iccPiToCircle.liftHomotopy_apply H _ _ _ s k).trans
      (descendFromIccPi_apply ⟨fun k ↦ F (s, k),
        F.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hF s) k).symm
  change P (qH.curry s)
  rw [hcur]
  exact hP s

/-! ### Closed-interval gluing at `k = 0` on `[-π, π]` -/

private def clampNegIccPi (k : Set.Icc (-Real.pi) Real.pi) : Set.Icc (-Real.pi) 0 :=
  ⟨min k.1 0, le_min k.2.1 (neg_nonpos.mpr Real.pi_pos.le), min_le_right _ _⟩

private def clampPosIccPi (k : Set.Icc (-Real.pi) Real.pi) : Set.Icc 0 Real.pi :=
  ⟨max k.1 0, le_max_right _ _, max_le k.2.2 Real.pi_pos.le⟩

private lemma continuous_clampNegIccPi : Continuous clampNegIccPi :=
  Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _

private lemma continuous_clampPosIccPi : Continuous clampPosIccPi :=
  Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _

/-- Glue continuous arcs on `[-π, 0]` and `[0, π]` that agree at `0` into a continuous map on
`[-π, π]`. -/
noncomputable def glueIccPi {Y : Type*} [TopologicalSpace Y]
    (fL : C(Set.Icc (-Real.pi) 0, Y)) (fR : C(Set.Icc (0 : ℝ) Real.pi, Y))
    (h0 : fL ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ =
      fR ⟨0, le_rfl, Real.pi_pos.le⟩) :
    C(Set.Icc (-Real.pi) Real.pi, Y) where
  toFun k := by
    classical
    exact if k.1 ≤ 0 then fL (clampNegIccPi k) else fR (clampPosIccPi k)
  continuous_toFun := by
    classical
    let g : Set.Icc (-Real.pi) Real.pi → Y :=
      fun k ↦ if k.1 ≤ 0 then fL (clampNegIccPi k) else fR (clampPosIccPi k)
    let sL : Set (Set.Icc (-Real.pi) Real.pi) := {k | k.1 ≤ 0}
    let sR : Set (Set.Icc (-Real.pi) Real.pi) := {k | 0 ≤ k.1}
    have hsL : IsClosed sL := isClosed_le continuous_subtype_val continuous_const
    have hsR : IsClosed sR := isClosed_le continuous_const continuous_subtype_val
    have hcov : sL ∪ sR = Set.univ := by
      ext k; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, sL, sR]
      exact le_total k.1 0
    have hgL : ContinuousOn g sL := by
      refine (fL.continuous.comp continuous_clampNegIccPi).continuousOn.congr fun k hk ↦ ?_
      change (if k.1 ≤ 0 then fL (clampNegIccPi k) else fR (clampPosIccPi k)) = fL (clampNegIccPi k)
      split_ifs with hle
      · rfl
      · exact absurd hk hle
    have hgR : ContinuousOn g sR := by
      refine (fR.continuous.comp continuous_clampPosIccPi).continuousOn.congr fun k hk ↦ ?_
      change (if k.1 ≤ 0 then fL (clampNegIccPi k) else fR (clampPosIccPi k)) = fR (clampPosIccPi k)
      split_ifs with hle
      · have hk0 : k.1 = 0 := le_antisymm hle hk
        have hL0 : clampNegIccPi k = ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ := by
          ext; simp [clampNegIccPi, hk0]
        have hR0 : clampPosIccPi k = ⟨0, le_rfl, Real.pi_pos.le⟩ := by
          ext; simp [clampPosIccPi, hk0]
        rw [hL0, hR0, h0]
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hgL.union_of_isClosed hgR hsL hsR

theorem glueIccPi_of_nonpos {Y : Type*} [TopologicalSpace Y]
    (fL : C(Set.Icc (-Real.pi) 0, Y)) (fR : C(Set.Icc (0 : ℝ) Real.pi, Y))
    (h0 : fL ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ =
      fR ⟨0, le_rfl, Real.pi_pos.le⟩)
    (k : Set.Icc (-Real.pi) Real.pi) (hk : k.1 ≤ 0) :
    glueIccPi fL fR h0 k = fL ⟨k.1, k.2.1, hk⟩ := by
  unfold glueIccPi
  dsimp only [ContinuousMap.coe_mk]
  split_ifs
  congr 1; ext; simp [clampNegIccPi, hk]

theorem glueIccPi_of_nonneg {Y : Type*} [TopologicalSpace Y]
    (fL : C(Set.Icc (-Real.pi) 0, Y)) (fR : C(Set.Icc (0 : ℝ) Real.pi, Y))
    (h0 : fL ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ =
      fR ⟨0, le_rfl, Real.pi_pos.le⟩)
    (k : Set.Icc (-Real.pi) Real.pi) (hk : 0 ≤ k.1) :
    glueIccPi fL fR h0 k = fR ⟨k.1, hk, k.2.2⟩ := by
  unfold glueIccPi
  dsimp only [ContinuousMap.coe_mk]
  split_ifs with hle
  · have hk0 : k.1 = 0 := le_antisymm hle hk
    have hL0 : clampNegIccPi k = ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ := by
      ext; simp [clampNegIccPi, hk0]
    have hR0 : (⟨k.1, hk, k.2.2⟩ : Set.Icc (0 : ℝ) Real.pi) = ⟨0, le_rfl, Real.pi_pos.le⟩ := by
      ext; exact hk0
    rw [hL0, hR0, h0]
  · congr 1
    ext
    simp [clampPosIccPi, hk]

/-- Glue continuous families on `I × [-π, 0]` and `I × [0, π]` matching along `k = 0` into a
continuous family on `I × [-π, π]`. -/
noncomputable def glueIccPiHomotopy {Y : Type*} [TopologicalSpace Y]
    (FL : C(unitInterval × Set.Icc (-Real.pi) 0, Y))
    (FR : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Y))
    (h0 : ∀ s : unitInterval, FL (s, ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩) =
      FR (s, ⟨0, le_rfl, Real.pi_pos.le⟩)) :
    C(unitInterval × Set.Icc (-Real.pi) Real.pi, Y) where
  toFun p := by
    classical
    exact if p.2.1 ≤ 0 then FL (p.1, clampNegIccPi p.2) else FR (p.1, clampPosIccPi p.2)
  continuous_toFun := by
    classical
    let g : unitInterval × Set.Icc (-Real.pi) Real.pi → Y := fun p ↦
      if p.2.1 ≤ 0 then FL (p.1, clampNegIccPi p.2) else FR (p.1, clampPosIccPi p.2)
    let sL : Set (unitInterval × Set.Icc (-Real.pi) Real.pi) := {p | p.2.1 ≤ 0}
    let sR : Set (unitInterval × Set.Icc (-Real.pi) Real.pi) := {p | 0 ≤ p.2.1}
    have hsL : IsClosed sL :=
      isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    have hsR : IsClosed sR :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have hcov : sL ∪ sR = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, sL, sR]
      exact le_total p.2.1 0
    have hgL : ContinuousOn g sL := by
      refine (FL.continuous.comp (continuous_fst.prodMk
        (continuous_clampNegIccPi.comp continuous_snd))).continuousOn.congr fun p hp ↦ ?_
      change (if p.2.1 ≤ 0 then FL (p.1, clampNegIccPi p.2) else FR (p.1, clampPosIccPi p.2)) =
        FL (p.1, clampNegIccPi p.2)
      split_ifs with hle
      · rfl
      · exact absurd hp hle
    have hgR : ContinuousOn g sR := by
      refine (FR.continuous.comp (continuous_fst.prodMk
        (continuous_clampPosIccPi.comp continuous_snd))).continuousOn.congr fun p hp ↦ ?_
      change (if p.2.1 ≤ 0 then FL (p.1, clampNegIccPi p.2) else FR (p.1, clampPosIccPi p.2)) =
        FR (p.1, clampPosIccPi p.2)
      split_ifs with hle
      · have hk0 : p.2.1 = 0 := le_antisymm hle hp
        have hL0 : clampNegIccPi p.2 = ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ := by
          ext; simp [clampNegIccPi, hk0]
        have hR0 : clampPosIccPi p.2 = ⟨0, le_rfl, Real.pi_pos.le⟩ := by
          ext; simp [clampPosIccPi, hk0]
        rw [hL0, hR0, h0 p.1]
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hgL.union_of_isClosed hgR hsL hsR

theorem glueIccPiHomotopy_of_nonpos {Y : Type*} [TopologicalSpace Y]
    (FL : C(unitInterval × Set.Icc (-Real.pi) 0, Y))
    (FR : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Y))
    (h0 : ∀ s : unitInterval, FL (s, ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩) =
      FR (s, ⟨0, le_rfl, Real.pi_pos.le⟩))
    (s : unitInterval) (k : Set.Icc (-Real.pi) Real.pi) (hk : k.1 ≤ 0) :
    glueIccPiHomotopy FL FR h0 (s, k) = FL (s, ⟨k.1, k.2.1, hk⟩) := by
  unfold glueIccPiHomotopy
  dsimp only [ContinuousMap.coe_mk]
  split_ifs
  congr 1
  ext
  · rfl
  · simp [clampNegIccPi, hk]

theorem glueIccPiHomotopy_of_nonneg {Y : Type*} [TopologicalSpace Y]
    (FL : C(unitInterval × Set.Icc (-Real.pi) 0, Y))
    (FR : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Y))
    (h0 : ∀ s : unitInterval, FL (s, ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩) =
      FR (s, ⟨0, le_rfl, Real.pi_pos.le⟩))
    (s : unitInterval) (k : Set.Icc (-Real.pi) Real.pi) (hk : 0 ≤ k.1) :
    glueIccPiHomotopy FL FR h0 (s, k) = FR (s, ⟨k.1, hk, k.2.2⟩) := by
  unfold glueIccPiHomotopy
  dsimp only [ContinuousMap.coe_mk]
  split_ifs with hle
  · have hk0 : k.1 = 0 := le_antisymm hle hk
    have hL0 : clampNegIccPi k = ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ := by
      ext; simp [clampNegIccPi, hk0]
    have hR0 : (⟨k.1, hk, k.2.2⟩ : Set.Icc (0 : ℝ) Real.pi) = ⟨0, le_rfl, Real.pi_pos.le⟩ := by
      ext; exact hk0
    rw [hL0, hR0, h0 s]
  · congr 1
    ext
    · rfl
    · simp [clampPosIccPi, hk]

end Papers.arxiv_2212_07529
