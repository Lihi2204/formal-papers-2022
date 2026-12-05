module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v1),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01457.PhaseRetrieval
public import Papers.arxiv_2205_01457.FMInverse

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Domain Non-Vacuity Witnesses for Phase Retrieval and Factorization Machines

Concrete, non-degenerate finite-dimensional joint non-vacuity witnesses for the phase retrieval
and factorization-machine CTR proximal recovery theorems, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2205_01457.nonvacuity_phaseRetrieval_fin2`: two-dimensional joint non-vacuity
  witness for `phaseRetrieval_dual_attainment_and_recovery` on a genuinely non-convex objective
  with `a = (1, 1)`, `xₜ = (2, 0)`, `y = 10`, and `η = 1 / 8`, recovering the unique nonzero
  dual maximizer `sStar ∈ (-1, 1)` where `phaseRetrievalDualDeriv` vanishes and matching
  `TauCeti.proximalMap`.
* `Papers.arxiv_2205_01457.nonvacuity_fmCTR_fin2`: sparse three-feature, rank-two joint
  non-vacuity witness (`d = 3`, `k = 2`) for `fmCTR_recovery_of_fmSpectralBound`,
  `fmCTR_recovery_of_zero_or_one`, `fm_phi_decomposed_sparse`, and
  `fm_solve_system_notMem_fmSupport`, verifying inactive-feature parameter invariance and
  non-zero optimal recovery.

## Source correspondence

* Phase retrieval (`sec:app_phase_retrieval`, `proxpt.tex:1012-1022, 1304-1363`):
  `nonvacuity_phaseRetrieval_fin2`.
* Factorization-machine CTR (`sec:app_ctr_prediction`, `proxpt.tex:1023-1039, 1364-1760`):
  `nonvacuity_fmCTR_fin2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### Private Euclidean and calculus helpers -/

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp

private lemma fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma fin3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  by rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]; simp

private lemma ne_left_of_isMaxOn_Icc_of_hasDerivAt_pos {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hmax : IsMaxOn f (Set.Icc a b) a) (hd : HasDerivAt f d a) (hd_pos : 0 < d) : False := by
  have hts : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (a + t) - f a)) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul] using
      hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
  obtain ⟨t, ht_pos, ht_mem⟩ :=
    ((hts.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsGT (sub_pos.mpr hab))).exists
  have hle := isMaxOn_iff.mp hmax (a + t) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hpos_diff : 0 < f (a + t) - f a := by
    have hmul := mul_pos ht_mem.1 ht_pos
    rwa [← mul_assoc, mul_inv_cancel₀ ht_mem.1.ne', one_mul] at hmul
  linarith

private lemma ne_right_of_isMaxOn_Icc_of_hasDerivAt_neg {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hmax : IsMaxOn f (Set.Icc a b) b) (hd : HasDerivAt f d b) (hd_neg : d < 0) : False := by
  have hts : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (b + t) - f b)) (𝓝[<] 0) (𝓝 d) := by
    simpa [smul_eq_mul] using
      hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_lt ht)
  obtain ⟨t, ht_neg, ht_mem⟩ :=
    ((hts.eventually (Iio_mem_nhds hd_neg)).and (Ioo_mem_nhdsLT (sub_neg.mpr hab))).exists
  have hle := isMaxOn_iff.mp hmax (b + t) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hpos_diff : 0 < f (b + t) - f b := by
    have hmul := mul_pos (neg_pos.mpr ht_mem.2) (neg_pos.mpr ht_neg)
    have hid : (-t) * -(t⁻¹ * (f (b + t) - f b)) = f (b + t) - f b := by
      field_simp [ht_mem.2.ne]
    linarith
  linarith

/-! ### Non-vacuity witness for single-sample phase retrieval -/

/-- Non-degenerate two-dimensional joint witness for `phaseRetrieval_dual_attainment_and_recovery`
with `a = (1, 1)`, `xₜ = (2, 0)`, `y = 10`, and `η = 1 / 8`, verifying non-convexity of
`phaseRetrievalLoss a y`, the step-size bound, uniqueness of the interior nonzero dual maximizer
`sStar ∈ (-1, 1)` where `phaseRetrievalDualDeriv` vanishes, non-vanishing primal solution
`phaseRetrievalSolveSystem`, and coincidence with `TauCeti.proximalMap` and the unique global
proximal minimizer. -/
theorem nonvacuity_phaseRetrieval_fin2 :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xₜ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : ℝ := 10
    let η : ℝ := 1 / 8
    a ≠ 0 ∧ ‖a‖ ^ 2 = 2 ∧ xₜ ≠ 0 ∧ 0 < η ∧
      2 * η * ‖a‖ ^ 2 < 1 ∧ η < 1 / (2 * ‖a‖ ^ 2) ∧
      ¬ ConvexOn ℝ Set.univ (phaseRetrievalLoss a y) ∧
      ∃! sStar : ℝ, sStar ∈ Set.Ioo (-1 : ℝ) 1 ∧
        sStar ≠ 0 ∧
        IsMaxOn (phaseRetrievalDualEval a xₜ y η) (Set.Icc (-1) 1) sStar ∧
        phaseRetrievalDualDeriv a xₜ y η sStar = 0 ∧
        phaseRetrievalSolveSystem a xₜ η sStar ≠ 0 ∧
        TauCeti.proximalMap (fun x ↦ (phaseRetrievalLoss a y x : EReal)) η.toNNReal xₜ =
          phaseRetrievalSolveSystem a xₜ η sStar ∧
        IsMinOn (fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ (phaseRetrievalSolveSystem a xₜ η sStar) ∧
        (∀ u, IsMinOn (fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ u → u = phaseRetrievalSolveSystem a xₜ η sStar) ∧
        phaseRetrievalLoss a y (phaseRetrievalSolveSystem a xₜ η sStar) +
          (1 / (2 * η)) * ‖phaseRetrievalSolveSystem a xₜ η sStar - xₜ‖ ^ 2 =
            phaseRetrievalDualEval a xₜ y η sStar + (1 / (2 * η)) * ‖xₜ‖ ^ 2 := by
  intro a xₜ y η
  have ha_ne : a ≠ 0 := fun h0 ↦ by simpa [a] using congrArg (fun u : _ ↦ u 0) h0
  have ha_norm : ‖a‖ ^ 2 = 2 := by rw [fin2_norm_sq]; simp [a]; norm_num
  have hxₜ_ne : xₜ ≠ 0 := fun h0 ↦ by simpa [xₜ] using congrArg (fun u : _ ↦ u 0) h0
  have hη : 0 < η := by norm_num [η]
  have hstep : 2 * η * ‖a‖ ^ 2 < 1 := by rw [ha_norm]; norm_num [η]
  have hstep_div : η < 1 / (2 * ‖a‖ ^ 2) := (phaseRetrieval_step_bound_iff_lt_div ha_ne η).mp hstep
  have hnoncvx : ¬ ConvexOn ℝ Set.univ (phaseRetrievalLoss a y) := by
    intro hcvx
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    have hmid := @hcvx.2 v (mem_univ v) (-v) (mem_univ (-v))
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
      rw [← smul_add, add_neg_cancel, smul_zero]
    have hv_loss : phaseRetrievalLoss a y v = 6 := by
      rw [phaseRetrievalLoss_apply, fin2_inner]; simp [a, v, y]; norm_num
    have hnv_loss : phaseRetrievalLoss a y (-v) = 6 := by
      rw [phaseRetrievalLoss_apply, inner_neg_right, fin2_inner]; simp [a, v, y]; norm_num
    have h0_loss : phaseRetrievalLoss a y 0 = 10 := by
      rw [phaseRetrievalLoss_apply, inner_zero_right]; simp [y]
    rw [hcomb, smul_eq_mul, smul_eq_mul, hv_loss, hnv_loss, h0_loss] at hmid; norm_num at hmid
  have hden_pos : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + 2 * η * s * ‖a‖ ^ 2 := fun s hs ↦
    (phaseRetrieval_posDef_and_strictConvexOn a xₜ y hη hstep hs).1
  have hax : ⟪a, xₜ⟫ = 2 := by rw [fin2_inner]; simp [a, xₜ]
  have hderiv_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      phaseRetrievalDualDeriv a xₜ y η s = (2 / (1 + s / 2)) ^ 2 - 10 := fun s hs ↦ by
    rw [phaseRetrievalDualDeriv_apply, inner_phaseRetrievalSolveSystem_self a xₜ
      (hden_pos s hs).ne', hax, ha_norm]
    simp only [η, y]; ring_nf
  have hderiv_anti : StrictAntiOn (phaseRetrievalDualDeriv a xₜ y η) (Set.Icc (-1 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [hderiv_eq s₁ hs₁, hderiv_eq s₂ hs₂]
    have hdiv_lt := div_lt_div_of_pos_left two_pos (by linarith [hs₁.1] : 0 < 1 + s₁ / 2)
      (by linarith : 1 + s₁ / 2 < 1 + s₂ / 2)
    have hsq := sq_lt_sq'
      (by linarith [div_pos two_pos (by linarith [hs₂.1] : 0 < 1 + s₂ / 2)]) hdiv_lt
    linarith
  have hderiv_interior_zero : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      IsMaxOn (phaseRetrievalDualEval a xₜ y η) (Set.Icc (-1) 1) s →
        s ∈ Set.Ioo (-1 : ℝ) 1 ∧ phaseRetrievalDualDeriv a xₜ y η s = 0 := by
    intro s hs_icc hs_max
    have hne_neg1 : s ≠ -1 := fun h0 ↦ by
      subst h0
      exact ne_left_of_isMaxOn_Icc_of_hasDerivAt_pos (by norm_num) hs_max
        (hasDerivAt_phaseRetrievalDualEval a xₜ y hη (hden_pos (-1) ⟨le_rfl, by norm_num⟩).ne')
        (by rw [hderiv_eq (-1) ⟨le_rfl, by norm_num⟩]; norm_num)
    have hne_1 : s ≠ 1 := fun h0 ↦ by
      subst h0
      exact ne_right_of_isMaxOn_Icc_of_hasDerivAt_neg (by norm_num) hs_max
        (hasDerivAt_phaseRetrievalDualEval a xₜ y hη (hden_pos 1 ⟨by norm_num, le_rfl⟩).ne')
        (by rw [hderiv_eq 1 ⟨by norm_num, le_rfl⟩]; norm_num)
    have hs_ioo : s ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs_icc.1 (Ne.symm hne_neg1), lt_of_le_of_ne hs_icc.2 hne_1⟩
    exact ⟨hs_ioo, (hs_max.isLocalMax (Icc_mem_nhds hs_ioo.1 hs_ioo.2)).hasDerivAt_eq_zero
      (hasDerivAt_phaseRetrievalDualEval a xₜ y hη (hden_pos s hs_icc).ne')⟩
  obtain ⟨⟨sStar, hs_icc, hs_max⟩, hrec⟩ :=
    phaseRetrieval_dual_attainment_and_recovery a xₜ y hη hstep
  obtain ⟨hs_ioo, hs_deriv0⟩ := hderiv_interior_zero sStar hs_icc hs_max
  have hs_ne0 : sStar ≠ 0 := fun h0 ↦ by
    rw [h0, hderiv_eq 0 ⟨by norm_num, by norm_num⟩] at hs_deriv0; norm_num at hs_deriv0
  have hsol_ne : phaseRetrievalSolveSystem a xₜ η sStar ≠ 0 := fun h0 ↦ by
    have hd := hs_deriv0; rw [phaseRetrievalDualDeriv_apply, h0, inner_zero_left] at hd
    norm_num [y] at hd
  obtain ⟨hmin, huniq, hprox, hval⟩ := hrec sStar hs_icc hs_max
  have hnn : (⟨η, hη.le⟩ : ℝ≥0) = η.toNNReal := Subtype.ext (Real.coe_toNNReal η hη.le).symm
  rw [hnn] at hprox
  refine ⟨ha_ne, ha_norm, hxₜ_ne, hη, hstep, hstep_div, hnoncvx, sStar,
    ⟨hs_ioo, hs_ne0, hs_max, hs_deriv0, hsol_ne, hprox, hmin, huniq, hval⟩, fun t ht ↦ ?_⟩
  have ht_icc := Set.Ioo_subset_Icc_self ht.1
  have ht_deriv0 := (hderiv_interior_zero t ht_icc ht.2.2.1).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hderiv_anti ht_icc hs_icc hlt) (by linarith)
  · exact absurd (hderiv_anti hs_icc ht_icc hgt) (by linarith)

/-! ### Non-vacuity witness for sparse FM CTR proximal recovery -/

/-- Non-degenerate three-feature, rank-two joint witness (`d = 3`, `k = 2`) for
`fmCTR_recovery_of_fmSpectralBound`, `fmCTR_recovery_of_zero_or_one`, `fm_phi_decomposed_sparse`,
and `fm_solve_system_notMem_fmSupport`, with `{0, 1}` sparse input `a = (1, 0, 1)`, negative
label `y = -1`, step size `η = 1 / 4`, and nonzero weights at the inactive feature index `1`. -/
theorem nonvacuity_fmCTR_fin2 :
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    let y : ℝ := -1
    let η : ℝ := 1 / 4
    let wₜ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, -1]
    let Vₜ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
    let xₜ : EuclideanSpace ℝ (Fin (1 + 3 + 3 * 2)) := (fmParamEquiv 3 2).symm (1, wₜ, Vₜ)
    let qSparse := fun s : ℝ ↦ fmDualEval a y xₜ η s + Real.binEntropy s
    let proxObj := fun x : EuclideanSpace ℝ (Fin (1 + 3 + 3 * 2)) ↦
      Real.softplus (-y * fmInference (fmParamEquiv 3 2 x).1 (fmParamEquiv 3 2 x).2.1 a
        (fmParamEquiv 3 2 x).2.2) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2
    (∀ i : Fin 3, a i = 0 ∨ a i = 1) ∧
    (y = -1 ∨ y = 1) ∧
    a ≠ 0 ∧ xₜ ≠ 0 ∧
    (fmParamEquiv 3 2 xₜ).1 ≠ 0 ∧
    (fmParamEquiv 3 2 xₜ).2.1 1 ≠ 0 ∧
    (∀ r : Fin 2, (fmParamEquiv 3 2 xₜ).2.2 r 1 ≠ 0) ∧
    (1 : Fin 3) ∉ fmSupport a ∧
    (fmSupport a)ᶜ.Nonempty ∧
    EuclideanSpace.l0Norm a = 2 ∧
    0 < η ∧
    η * fmSpectralBound a < 1 ∧
    η * max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) < 1 ∧
    ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin (1 + 3 + 3 * 2)) ↦
      Real.softplus (-y * fmInference (fmParamEquiv 3 2 x).1 (fmParamEquiv 3 2 x).2.1 a
        (fmParamEquiv 3 2 x).2.2)) ∧
    ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMaxOn qSparse (Set.Icc 0 1) sStar ∧
      IsMinOn proxObj Set.univ (quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar) ∧
      (∀ x, IsMinOn proxObj Set.univ x →
        x = quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar) ∧
      quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar ≠ 0 ∧
      fmDiagVec a y η sStar 1 = η ∧
      fmRVec a y η sStar 1 = 0 ∧
      (fmParamEquiv 3 2 (quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar)).2.1 1 =
        (fmParamEquiv 3 2 xₜ).2.1 1 ∧
      (∀ r : Fin 2, (fmParamEquiv 3 2
        (quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar)).2.2 r 1 =
          (fmParamEquiv 3 2 xₜ).2.2 r 1) ∧
      (let px := fmParamEquiv 3 2 xₜ
       let z := η⁻¹ • xₜ - sStar • fmQuadLin a y 2
       let Z_vecs := η⁻¹ • px.2.2
       ⟪z, (sStar • fmQuadMat a y 2 + η⁻¹ • 1)⁻¹.toEuclideanLin z⟫ =
         (1 / η) * (px.1 + η * sStar * y) ^ 2 +
           (∑ i ∈ fmSupport a, (1 / η) * (px.2.1 i + η * sStar * y * a i) ^ 2) +
           (∑ i ∈ fmSupport a, ∑ r : Fin 2, Z_vecs r i *
             (Z_vecs * (fmDiagMat a y η sStar + fmGamma a y η sStar •
               Matrix.vecMulVec (fmRVec a y η sStar) (fmRVec a y η sStar))) r i) +
           ∑ i ∈ (fmSupport a)ᶜ,
             ((1 / η) * px.2.1 i ^ 2 + (1 / η) * ∑ r : Fin 2, px.2.2 r i ^ 2)) ∧
      (∑ i ∈ (fmSupport a)ᶜ, ((1 / η) * (fmParamEquiv 3 2 xₜ).2.1 i ^ 2 +
        (1 / η) * ∑ r : Fin 2, (fmParamEquiv 3 2 xₜ).2.2 r i ^ 2)) = 24 := by
  intro a y η wₜ Vₜ xₜ qSparse proxObj
  have ha01 : ∀ i : Fin 3, a i = 0 ∨ a i = 1 := fun i ↦ by fin_cases i <;> simp [a]
  have hy : y = -1 ∨ y = 1 := Or.inl rfl
  have ha_ne : a ≠ 0 := fun h0 ↦ by simpa [a] using congrArg (fun u : _ ↦ u 0) h0
  have hxₜ_eq : fmParamEquiv 3 2 xₜ = (1, wₜ, Vₜ) := fmParamEquiv_apply_symm 1 wₜ Vₜ
  have hxₜ_ne : xₜ ≠ 0 := fun h0 ↦ by
    simpa [hxₜ_eq] using congrArg (fun u ↦ (fmParamEquiv 3 2 u).1) h0
  have hw₀_ne : (fmParamEquiv 3 2 xₜ).1 ≠ 0 := by rw [hxₜ_eq]; norm_num
  have hw1_ne : (fmParamEquiv 3 2 xₜ).2.1 1 ≠ 0 := by rw [hxₜ_eq]; simp [wₜ]
  have hV1_ne : ∀ r : Fin 2, (fmParamEquiv 3 2 xₜ).2.2 r 1 ≠ 0 := fun r ↦ by
    rw [hxₜ_eq]; fin_cases r <;> simp [Vₜ]
  have hsupp : fmSupport a = ({0, 2} : Finset (Fin 3)) := by
    ext i; rw [mem_fmSupport_iff]; fin_cases i <;> simp [a]
  have h1_not : (1 : Fin 3) ∉ fmSupport a := by rw [hsupp]; simp
  have hc_ne : (fmSupport a)ᶜ.Nonempty := ⟨1, Finset.mem_compl.mpr h1_not⟩
  have hsupp_compl : (fmSupport a)ᶜ = ({1} : Finset (Fin 3)) := by
    ext i; rw [Finset.mem_compl, hsupp]; fin_cases i <;> simp
  have hnnz : EuclideanSpace.l0Norm a = 2 := by
    rw [← fmSupport_card_eq_l0Norm, hsupp]; decide
  have ha_norm : ‖a‖ ^ 2 = 2 := by rw [fin3_norm_sq]; simp [a]; norm_num
  have hspec_eq : fmSpectralBound a = 2 := le_antisymm
    (by rw [fmSpectralBound_apply, Finset.fold_max_le]
        exact ⟨by norm_num, fun i _ ↦ by fin_cases i <;> simp [a, ha_norm]⟩)
    (by have h2 := norm_sq_sub_sq_le_fmSpectralBound a 1
        have hval : ‖a‖ ^ 2 - a 1 ^ 2 = 2 := by simp [a, ha_norm]
        linarith)
  have hη : 0 < η := by norm_num [η]
  have hstep_spec : η * fmSpectralBound a < 1 := by rw [hspec_eq]; norm_num [η]
  have hstep_zo : η * max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) < 1 := by rw [hnnz]; norm_num [η]
  have hnoncvx : ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin (1 + 3 + 3 * 2)) ↦
      Real.softplus (-y * fmInference (fmParamEquiv 3 2 x).1 (fmParamEquiv 3 2 x).2.1 a
        (fmParamEquiv 3 2 x).2.2)) := by
    intro hcvx
    let V₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, -2], ![0, 0, 0]]
    let v : EuclideanSpace ℝ (Fin (1 + 3 + 3 * 2)) := (fmParamEquiv 3 2).symm (0, 0, V₀)
    have hmid := @hcvx.2 v (mem_univ v) (-v) (mem_univ (-v))
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
      rw [← smul_add, add_neg_cancel, smul_zero]
    have hv_eq : fmParamEquiv 3 2 v = (0, 0, V₀) := fmParamEquiv_apply_symm 0 0 V₀
    have hnv_eq : fmParamEquiv 3 2 (-v) = (0, 0, -V₀) := by rw [map_neg, hv_eq]; ext <;> simp
    have hinf_v : fmInference 0 0 a V₀ = -4 := by
      rw [fmInference_eq_rendle]; simp [Fin.sum_univ_three, Fin.sum_univ_two, a, V₀]; norm_num
    have hinf_nv : fmInference 0 0 a (-V₀) = -4 := by
      rw [fmInference_eq_rendle]; simp [Fin.sum_univ_three, Fin.sum_univ_two, a, V₀]; norm_num
    have hinf_0 : fmInference (fmParamEquiv 3 2 0).1 (fmParamEquiv 3 2 0).2.1 a
        (fmParamEquiv 3 2 0).2.2 = 0 := by rw [map_zero]; simp [fmInference_apply]
    rw [hcomb] at hmid; dsimp only at hmid
    rw [hv_eq, hnv_eq, hinf_v, hinf_nv, hinf_0] at hmid
    simp only [smul_eq_mul, y, Real.softplus_def] at hmid; norm_num at hmid
    have hlog : Real.log (1 + Real.exp (-4)) < Real.log 2 := Real.log_lt_log (by positivity)
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-4 : ℝ) < 0)])
    linarith
  obtain ⟨sStar, ⟨hs_ioo, hs_max, _, _⟩, hs_uniq₁⟩ :=
    fmCTR_recovery_of_fmSpectralBound (k := 2) a hη hy hstep_spec xₜ
  obtain ⟨sStar₂, ⟨hs₂_ioo, hs₂_max, hmin₂, huniq₂⟩, _⟩ :=
    fmCTR_recovery_of_zero_or_one (k := 2) ha01 hη hy hstep_zo xₜ
  have hs_eq : sStar₂ = sStar := hs_uniq₁ sStar₂ ⟨hs₂_ioo, hs₂_max, hmin₂, huniq₂⟩
  rw [hs_eq] at hmin₂ huniq₂
  have hs_icc := Set.Ioo_subset_Icc_self hs_ioo
  obtain ⟨hM, _, hdiag⟩ := posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one 2 ha01 hη hy hstep_zo
    ⟨by linarith [hs_icc.1], hs_icc.2⟩
  have hsol_equiv := fmParamEquiv_quadPrimalSol_eq hM hdiag hη xₜ; dsimp only at hsol_equiv
  have hnotmem := fm_solve_system_notMem_fmSupport a (fmParamEquiv 3 2 xₜ).2.1
    (fmParamEquiv 3 2 xₜ).2.2 y sStar hη.ne' h1_not
  have hsol_w1 : (fmParamEquiv 3 2
      (quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar)).2.1 1 =
      (fmParamEquiv 3 2 xₜ).2.1 1 := by rw [hsol_equiv]; exact hnotmem.2.2.1
  have hsol_V1 : ∀ r : Fin 2, (fmParamEquiv 3 2
      (quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar)).2.2 r 1 =
      (fmParamEquiv 3 2 xₜ).2.2 r 1 := fun r ↦ by rw [hsol_equiv]; exact hnotmem.2.2.2 r
  have hsol_ne : quadPrimalSol (fmQuadMat a y 2) (fmQuadLin a y 2) xₜ η sStar ≠ 0 := fun h0 ↦ by
    have h1 := hsol_w1; rw [h0, map_zero] at h1; exact hw1_ne (by simpa using h1.symm)
  have hcompl_val : (∑ i ∈ (fmSupport a)ᶜ, ((1 / η) * (fmParamEquiv 3 2 xₜ).2.1 i ^ 2 +
      (1 / η) * ∑ r : Fin 2, (fmParamEquiv 3 2 xₜ).2.2 r i ^ 2)) = 24 := by
    rw [hsupp_compl, Finset.sum_singleton, hxₜ_eq]; simp [Fin.sum_univ_two, wₜ, Vₜ, η]; norm_num
  refine ⟨ha01, hy, ha_ne, hxₜ_ne, hw₀_ne, hw1_ne, hV1_ne, h1_not, hc_ne, hnnz, hη,
    hstep_spec, hstep_zo, hnoncvx, sStar, ⟨hs_ioo, hs_max, hmin₂, huniq₂, hsol_ne,
    hnotmem.1, hnotmem.2.1, hsol_w1, hsol_V1, fm_phi_decomposed_sparse hM hdiag hη xₜ,
    hcompl_val⟩, fun t ⟨ht_ioo, ht_max, ht_min, ht_uniq, _⟩ ↦
      hs_uniq₁ t ⟨ht_ioo, ht_max, ht_min, ht_uniq⟩⟩

end Papers.arxiv_2205_01457

end

end
