module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.NonVacuity
public import Papers.arxiv_2203_16035.Theorem41

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Concrete Counterexamples for Source Discrepancies on the Unit Square

Counterexamples on `Ω = (0, 1)²` demonstrating the Lemma 4.2 eigenvalue square-root erratum and
the Theorem 4.1 proof projection-identity erratum under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

private abbrev W1p2 (U : Opens Domain2D) := TauCeti.W1p volume U 2
private abbrev val2 {U : Opens Domain2D} (u : W1p2 U) := TauCeti.W1p.value u
private abbrev grad2 {U : Opens Domain2D} (u : W1p2 U) := TauCeti.W1p.gradient u
private abbrev resC (i : Fin 4) :=
  TauCeti.W1p.restrictL (mu := volume) (p := 2) (coarseCell_le_unitSquare i)

section BoxAndDrift

private def e0 : Domain2D := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
private theorem norm_e0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
private theorem inner_e0 (v : Domain2D) : ⟪e0, v⟫_ℝ = v 0 := by simp [e0, PiLp.inner_apply]
private theorem dot_e0 (v : Domain2D) : e0 ⬝ᵥ v = v 0 := by simp [e0, dotProduct]

private theorem hd_sin (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x :=
  ((Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_deriv
    (by simp [mul_comm])

private theorem hd_cos (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (c * t)) (-(c * Real.sin (c * x))) x :=
  ((Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_deriv
    (by simp [mul_comm])

private theorem grad_sep {a a' b b' : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (a' t) t)
    (hb : ∀ t, HasDerivAt b (b' t) t) (hc : ContDiff ℝ 1 fun z : Domain2D ↦ a (z 0) * b (z 1))
    (x : Domain2D) : _root_.gradient (fun z : Domain2D ↦ a (z 0) * b (z 1)) x =
      WithLp.toLp 2 ![a' (x 0) * b (x 1), a (x 0) * b' (x 1)] := by
  have hx : x = pairEquiv2D (x 0, x 1) := by
    ext i; fin_cases i <;> simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  ext i; fin_cases i
  · have hd := hasDerivAt_coord0 hc (x 1) (x 0)
    simp only [pairEquiv2D_apply_zero, pairEquiv2D_apply_one] at hd
    conv_lhs => rw [hx]; exact hd.unique ((ha (x 0)).mul_const (b (x 1)))
    rfl
  · have hd := hasDerivAt_coord1 hc (x 0) (x 1)
    simp only [pairEquiv2D_apply_zero, pairEquiv2D_apply_one] at hd
    conv_lhs => rw [hx]; exact hd.unique ((hb (x 1)).const_mul (a (x 0)))
    rfl

private theorem cos_sub_cos_pi (k x : ℝ) :
    Real.cos ((k - 1) * Real.pi * x) - Real.cos ((k + 1) * Real.pi * x) =
      2 * Real.sin (k * Real.pi * x) * Real.sin (Real.pi * x) := by
  rw [show (k + 1) * Real.pi * x = k * Real.pi * x + Real.pi * x by ring, Real.cos_add]
  conv_lhs =>
    lhs; rw [show (k - 1) * Real.pi * x = k * Real.pi * x - Real.pi * x by ring, Real.cos_sub]
  ring

private theorem sin_sub_sin_pi (k x : ℝ) :
    Real.sin ((k + 1) * Real.pi * x) - Real.sin ((k - 1) * Real.pi * x) =
      2 * Real.cos (k * Real.pi * x) * Real.sin (Real.pi * x) := by
  rw [show (k + 1) * Real.pi * x = k * Real.pi * x + Real.pi * x by ring, Real.sin_add]
  conv_lhs =>
    rhs; rw [show (k - 1) * Real.pi * x = k * Real.pi * x - Real.pi * x by ring, Real.sin_sub]
  ring

private def box3 : Set Domain2D := {x : Domain2D | x 0 ∈ Ioo (-3 : ℝ) 3 ∧ x 1 ∈ Ioo (-3 : ℝ) 3}

private theorem coord_le_two {x : Domain2D} (hx : x ∈ (unitSquare : Set Domain2D)) (j : Fin 2) :
    |x j| ≤ 2 := by
  have hb := Metric.mem_closedBall.mp
    (unitSquareClosure_subset_closedBall (unitSquare_subset_unitSquareClosure hx))
  have hj := PiLp.norm_apply_le x j
  rw [dist_zero_right] at hb; rw [Real.norm_eq_abs] at hj; linarith

private theorem setIntegral_unitSquare_eq_box3 {G : Domain2D → ℝ}
    (hzero : ∀ x ∉ (unitSquare : Set Domain2D), G x = 0) :
    (∫ x in (unitSquare : Set Domain2D), G x) = ∫ x in box3, G x := by
  have hsub : (unitSquare : Set Domain2D) ⊆ box3 := fun _ hx ↦
    ⟨abs_lt.mp ((coord_le_two hx 0).trans_lt (by norm_num)),
     abs_lt.mp ((coord_le_two hx 1).trans_lt (by norm_num))⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hzero x fun h ↦ hx (hsub h))]

private theorem integrableOn_box3_continuous {g : Domain2D → ℝ} (hg : Continuous g) :
    IntegrableOn g box3 volume := by
  have hsub : box3 ⊆ Metric.closedBall (0 : Domain2D) 5 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    nlinarith [norm_nonneg x]
  exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ 5)).mono_set hsub

private theorem testFun_grad_zero {Ω : Opens Domain2D} (hΩ : (Ω : Set Domain2D) ⊆ unitSquare)
    (ψ : 𝓓(Ω, ℝ)) {x : Domain2D} (hx : x ∉ (unitSquare : Set Domain2D)) :
    _root_.gradient (ψ : Domain2D → ℝ) x = 0 := by
  have hfd : fderiv ℝ (ψ : Domain2D → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hxt ↦ hx (hΩ (ψ.tsupport_subset (tsupport_fderiv_subset ℝ hxt))))
  simp [_root_.gradient, hfd]

private theorem testFun_zero_at_3 {Ω : Opens Domain2D} (hΩ : (Ω : Set Domain2D) ⊆ unitSquare)
    (ψ : 𝓓(Ω, ℝ)) {x : Domain2D} (j : Fin 2) (hx : |x j| = 3) : (ψ : Domain2D → ℝ) x = 0 :=
  testFunction_eq_zero_of_notMem ψ fun h ↦ by have := coord_le_two (hΩ h) j; linarith

private theorem ibp_neg3_3 {u u' v v' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : Continuous u') (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v')
    (hvn : v (-3) = 0) (hvp : v 3 = 0) :
    (∫ t in Ioo (-3 : ℝ) 3, u t * v' t) = ∫ t in Ioo (-3 : ℝ) 3, -u' t * v t := by
  have huc := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hvc := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := -3) (b := 3)
    huc.continuousOn hvc.continuousOn (fun t _ ↦ hu t) (fun t _ ↦ hv t)
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  simp only [hvn, hvp, mul_zero, sub_self, zero_sub] at hibp
  rw [← intervalIntegral.integral_neg] at hibp; simpa only [neg_mul] using hibp

private theorem integral_box3_mul_grad0 {Ω : Opens Domain2D} (hΩ : (Ω : Set Domain2D) ⊆ unitSquare)
    {a a' : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (a' t) t) (ha' : Continuous a') (b : ℝ → ℝ)
    (hb : Continuous b) (ψ : 𝓓(Ω, ℝ)) :
    (∫ x in box3, a (x 0) * b (x 1) * _root_.gradient (ψ : Domain2D → ℝ) x 0) =
      ∫ x in box3, -a' (x 0) * b (x 1) * (ψ : Domain2D → ℝ) x := by
  have hac := continuous_iff_continuousAt.mpr fun t ↦ (ha t).continuousAt
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hL : IntegrableOn (fun x : Domain2D ↦
      a (x 0) * b (x 1) * _root_.gradient (ψ : Domain2D → ℝ) x 0) box3 volume :=
    integrableOn_box3_continuous
      (((hac.comp h0).mul (hb.comp h1)).mul (h0.comp (continuous_gradient_testFunction ψ)))
  have hR : IntegrableOn (fun x : Domain2D ↦ -a' (x 0) * b (x 1) * (ψ : Domain2D → ℝ) x) box3
      volume := integrableOn_box3_continuous
    (((ha'.comp h0).neg.mul (hb.comp h1)).mul ψ.contDiff.continuous)
  rw [box3, setIntegral_rect_eq_iterated_symm _ _ hL, setIntegral_rect_eq_iterated_symm _ _ hR]
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun y _ ↦ ?_
  simpa only [Function.comp_def, pairEquiv2D_apply_zero, pairEquiv2D_apply_one, neg_mul] using
    ibp_neg3_3 (fun x ↦ (ha x).mul_const (b y)) (ha'.mul_const (b y))
      (fun x ↦ hasDerivAt_coord0 (ψ.contDiff.of_le (by simp)) y x)
      (h0.comp ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord0 y)))
      (testFun_zero_at_3 hΩ ψ 0 (by simp [pairEquiv2D_apply_zero]))
      (testFun_zero_at_3 hΩ ψ 0 (by simp [pairEquiv2D_apply_zero]))

private theorem integral_box3_mul_grad1 {Ω : Opens Domain2D} (hΩ : (Ω : Set Domain2D) ⊆ unitSquare)
    (a : ℝ → ℝ) (ha : Continuous a) {b b' : ℝ → ℝ} (hb : ∀ t, HasDerivAt b (b' t) t)
    (hb' : Continuous b') (ψ : 𝓓(Ω, ℝ)) :
    (∫ x in box3, a (x 0) * b (x 1) * _root_.gradient (ψ : Domain2D → ℝ) x 1) =
      ∫ x in box3, a (x 0) * -b' (x 1) * (ψ : Domain2D → ℝ) x := by
  have hbc := continuous_iff_continuousAt.mpr fun t ↦ (hb t).continuousAt
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hL : IntegrableOn (fun x : Domain2D ↦
      a (x 0) * b (x 1) * _root_.gradient (ψ : Domain2D → ℝ) x 1) box3 volume :=
    integrableOn_box3_continuous
      (((ha.comp h0).mul (hbc.comp h1)).mul (h1.comp (continuous_gradient_testFunction ψ)))
  have hR : IntegrableOn (fun x : Domain2D ↦ a (x 0) * -b' (x 1) * (ψ : Domain2D → ℝ) x) box3
      volume := integrableOn_box3_continuous
    (((ha.comp h0).mul (hb'.comp h1).neg).mul ψ.contDiff.continuous)
  rw [box3, setIntegral_rect_eq_iterated _ _ hL, setIntegral_rect_eq_iterated _ _ hR]
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ ↦ ?_
  simpa only [Function.comp_def, pairEquiv2D_apply_zero, pairEquiv2D_apply_one, mul_neg,
    neg_mul] using ibp_neg3_3 (fun y ↦ (hb y).const_mul (a x)) (hb'.const_mul (a x))
      (fun y ↦ hasDerivAt_coord1 (ψ.contDiff.of_le (by simp)) x y)
      (h1.comp ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord1 x)))
      (testFun_zero_at_3 hΩ ψ 1 (by simp [pairEquiv2D_apply_one]))
      (testFun_zero_at_3 hΩ ψ 1 (by simp [pairEquiv2D_apply_one]))

private theorem e0_div_free (ψ : 𝓓(unitSquare, ℝ)) :
    ∫ x in (unitSquare : Set Domain2D), ⟪e0, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ = 0 := by
  simp_rw [inner_e0]
  rw [setIntegral_unitSquare_eq_box3 fun x hx ↦ by rw [testFun_grad_zero Subset.rfl ψ hx]; simp]
  simpa only [one_mul, neg_zero, zero_mul, integral_zero] using
    integral_box3_mul_grad0 Subset.rfl (a := fun _ ↦ (1 : ℝ)) (a' := fun _ ↦ 0)
      (fun _ ↦ hasDerivAt_const _ _) continuous_const (fun _ ↦ 1) continuous_const ψ

end BoxAndDrift

section SquareSystemFamily

private theorem norm_smul_e0 {b : ℝ} (hb : 1 ≤ b) : ‖b • e0‖ = b := by
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hb), norm_e0, mul_one]

private def sqPDE (b : ℝ) (hb : 1 ≤ b) : ConvectionDiffusionPDE where
  Omega := unitSquare; kappa := fun _ ↦ 1; beta := fun _ ↦ b • e0
  kappa0 := 1; kappa1 := 1; beta0 := b; beta1 := b; poincareConst := 1
  hkappa_meas := aestronglyMeasurable_const; hkappa0 := le_rfl
  hkappa_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  hbeta_meas := aestronglyMeasurable_const; hbeta0 := hb
  hbeta_bounds := fun _ _ ↦ by rw [norm_smul_e0 hb]; exact ⟨le_rfl, le_rfl⟩
  hbeta_div_free := fun ψ ↦ by
    have h : (∫ x in (unitSquare : Set Domain2D),
        ⟪b • e0, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ) =
        b * ∫ x in (unitSquare : Set Domain2D), ⟪e0, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
    rw [h, e0_div_free ψ, mul_zero]
  hpoincare_pos := zero_lt_one; hpoincare := unitSquare_poincare

private def sqMesh (b : ℝ) (hb : 1 ≤ b) : CoarseMeshHierarchy (sqPDE b hb) where
  numCoarse := 4; meshSize := 1 / 2; hmeshSize := by norm_num
  cell := coarseCell; hcell_le := coarseCell_le_unitSquare
  hcell_disjoint := coarseCell_disjoint; hcell_cover := coarseCell_cover
  oversample := fun i k ↦ if k = 0 then coarseCell i else unitSquare
  oversampleCells := fun i k ↦ if k = 0 then {i} else Finset.univ
  hoversample_zero := fun _ ↦ ⟨rfl, rfl⟩
  hoversample_mono := fun i {m M} hmm ↦ by
    cases m <;> cases M <;> first | exact ⟨le_rfl, Finset.Subset.refl _⟩ |
      exact ⟨coarseCell_le_unitSquare i, Finset.subset_univ _⟩ |
      exact absurd hmm (Nat.not_succ_le_zero _)
  hoversample_le := fun i k ↦ by cases k with | zero => exact coarseCell_le_unitSquare i | _ => rfl
  hoversample_union := fun i k ↦ by
    cases k with
    | zero =>
      refine ⟨by simp, fun m hm ↦ ?_⟩
      simp only [↓reduceIte, Finset.mem_singleton] at hm; rw [hm]; simp
    | succ _ => exact ⟨by simpa using coarseCell_cover, fun m _ ↦ coarseCell_le_unitSquare m⟩
  overlapConst := 4; hoverlap_pos := by norm_num
  hoverlap_card := fun k m ↦ by
    have hcard : ((Finset.univ.filter fun i : Fin 4 ↦
        m ∈ (if k + 1 = 0 then {i} else Finset.univ)).card : ℝ) ≤ 4 :=
      mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  cutoffGradConst := 1; hcutoffGrad_pos := zero_lt_one; cutoff := fun _ _ _ _ _ ↦ 1
  hcutoff_smooth := fun _ _ _ _ ↦ contDiff_const
  hcutoff_bounds := fun _ _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  hcutoff_one := fun _ _ _ _ _ _ ↦ rfl
  hcutoff_zero := fun _ M _ h _ hxO hxM ↦ by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h); exact absurd hxO hxM
  hcutoff_grad := fun _ _ _ _ x _ ↦ by
    have hg : _root_.gradient (fun _ : Domain2D ↦ (1 : ℝ)) x = 0 := by simp [_root_.gradient]
    rw [hg, norm_zero]; norm_num

private abbrev phiRes (i : Fin 4) : W1p2 (coarseCell i) := resC i (examplePhi : W1p2 unitSquare)
private def sqBubbleConst : ℝ :=
  max 1 (exampleBubbleBound 0 + exampleBubbleBound 1 + exampleBubbleBound 2 + exampleBubbleBound 3)
private theorem sqPDE_kappa (b : ℝ) (hb : 1 ≤ b) (x : Domain2D) : (sqPDE b hb).kappa x = 1 := rfl
private theorem sqPDE_beta (b : ℝ) (hb : 1 ≤ b) (x : Domain2D) : (sqPDE b hb).beta x = b • e0 := rfl
private theorem sqMesh_cell (b : ℝ) (hb : 1 ≤ b) (i : Fin (sqMesh b hb).numCoarse) :
    (sqMesh b hb).cell i = coarseCell i := rfl
private theorem sqMesh_meshSize (b : ℝ) (hb : 1 ≤ b) : (sqMesh b hb).meshSize = 1 / 2 := rfl
private theorem sqMesh_hcell_le (b : ℝ) (hb : 1 ≤ b) (i : Fin (sqMesh b hb).numCoarse)
    (u : W1p2 (sqPDE b hb).Omega) :
    TauCeti.W1p.restrictL ((sqMesh b hb).hcell_le i) u = resC i u := rfl

private theorem cell_eigen_eq_b (b : ℝ) (hb : 1 ≤ b) (i : Fin 4) (w : H10 unitSquare) :
    (∫ x in (coarseCell i : Set Domain2D), 1 * (grad2 (phiRes i) x ⬝ᵥ grad2 (resC i w.1) x)) =
      (Real.pi ^ 2 / (2 * b ^ 2)) * (∫ x in (coarseCell i : Set Domain2D),
        (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖b • e0‖ ^ 2 *
          val2 (phiRes i) x * val2 (resC i w.1) x) := by
  have hbne : b ≠ 0 := (lt_of_lt_of_le zero_lt_one hb).ne'
  have hrhs : (∫ x in (coarseCell i : Set Domain2D), (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖b • e0‖ ^ 2 *
      val2 (phiRes i) x * val2 (resC i w.1) x) = b ^ 2 * ∫ x in (coarseCell i : Set Domain2D),
        4 * val2 (phiRes i) x * val2 (resC i w.1) x := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [norm_smul_e0 hb, show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num]; ring
  simp only [one_mul, hrhs, h10_eigen_eq i w, ← mul_assoc]; congr 1; field_simp [hbne]

private theorem integral_cell_phiRes_mul (b : ℝ) (hb : 1 ≤ b) (i : Fin 4) (c : Fin 1 → ℝ)
    (w : Domain2D → ℝ) :
    (∫ x in (coarseCell i : Set Domain2D),
      ‖b • e0‖ ^ 2 * w x * (∑ j : Fin 1, c j * val2 (phiRes i) x) ^ 2) =
      (b ^ 2 * c 0 ^ 2) * ∫ x in (coarseCell i : Set Domain2D), w x * examplePhiFun x ^ 2 := by
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [value_examplePhi_restrict_ae i] with x hx
  rw [hx, norm_smul_e0 hb]; simp only [Fin.sum_univ_one, Fin.isValue]; ring

private theorem cell_bubble_coercive_b (b : ℝ) (hb : 1 ≤ b) (i : Fin 4) (c : Fin 1 → ℝ) :
    (∫ x in (coarseCell i : Set Domain2D),
      ‖b • e0‖ ^ 2 * (∑ j : Fin 1, c j * val2 (phiRes i) x) ^ 2) ≤ 256 *
      ∫ x in (coarseCell i : Set Domain2D),
        ‖b • e0‖ ^ 2 * exampleBubble i x * (∑ j : Fin 1, c j * val2 (phiRes i) x) ^ 2 := by
  have h1 := integral_cell_phiRes_mul b hb i c (fun _ ↦ 1)
  have h2 := integral_cell_phiRes_mul b hb i c (exampleBubble i)
  simp only [mul_one, one_mul] at h1; rw [h1, h2]
  have hbd : (∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2) ≤
      256 * ∫ x in (coarseCell i : Set Domain2D), exampleBubble i x * examplePhiFun x ^ 2 :=
    (integral_examplePhiFun_sq_le i).trans
      (by linarith [integral_exampleBubble_examplePhiFun_sq_ge i])
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)

private def sqSystem (b : ℝ) (hb : 1 ≤ b) : LocalSpectralSystem (sqPDE b hb) (sqMesh b hb) where
  numModes := fun _ ↦ 1; hnumModes_pos := fun _ ↦ zero_lt_one
  eigenval := fun _ _ ↦ Real.pi ^ 2 / (2 * b ^ 2); heigenval_nonneg := fun _ _ ↦ by positivity
  eigenfun := fun i _ ↦ phiRes i
  heigenfun_mem := fun i _ ↦
    (sqMesh b hb).restrictL_mem_localSpace i (show H10 (sqPDE b hb).Omega from examplePhi)
  heigen_eq := fun i _ v hv ↦ by
    rcases ((sqMesh b hb).mem_localSpace_iff i v).mp hv with ⟨w, hw⟩; rw [← hw, sqMesh_hcell_le]
    simpa only [sqMesh_cell, sqMesh_meshSize, sqPDE_kappa, sqPDE_beta] using
      cell_eigen_eq_b b hb i ⟨w.1, w.2⟩
  heigenfun_orth := fun _ {j j'} hne ↦ absurd (Subsingleton.elim j j') hne
  heigenfun_norm_pos := fun i _ ↦ by
    have heq : (∫ x in (coarseCell i : Set Domain2D), (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖b • e0‖ ^ 2 *
        val2 (phiRes i) x ^ 2) =
        (4 * b ^ 2) * ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [value_examplePhi_restrict_ae i] with x hx
      rw [hx, norm_smul_e0 hb, show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num]; ring
    simpa only [sqMesh_cell, sqMesh_meshSize, sqPDE_kappa, sqPDE_beta, heq] using
      mul_pos (by positivity) (by linarith [integral_examplePhiFun_sq_ge_on_cell i])
  spectralGap := 1 / b ^ 2; hspectralGap_pos := by positivity
  hspectral_bound := fun i w hw _ ↦ by
    rcases ((sqMesh b hb).mem_localSpace_iff i w).mp hw with ⟨u, hu⟩; rw [← hu, sqMesh_hcell_le]
    have hbne : b ≠ 0 := (lt_of_lt_of_le zero_lt_one hb).ne'
    have hlhs : (1 / b ^ 2) * (∫ x in (coarseCell i : Set Domain2D), (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 *
        ‖b • e0‖ ^ 2 * val2 (resC i u.1) x ^ 2) =
        4 * ∫ x in (coarseCell i : Set Domain2D), val2 (resC i u.1) x ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
      dsimp only; rw [norm_smul_e0 hb, show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num]
      field_simp [hbne]
    simpa only [sqMesh_cell, sqMesh_meshSize, sqPDE_kappa, sqPDE_beta, hlhs, one_mul] using
      h10_cell_poincare i ⟨u.1, u.2⟩
  bubble := exampleBubble; bubbleGradConst := sqBubbleConst
  hbubbleGrad_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  bubbleInfSupConst := 256; hbubbleInfSup_ge_one := by norm_num
  hbubble_smooth := fun i ↦ (exampleBubble_spec i).1
  hbubble_bounds := fun i x ↦ (exampleBubble_spec i).2.1 (mem_range_self x)
  hbubble_zero := fun i x hx ↦
    image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx ((exampleBubble_spec i).2.2.2.1 hxt))
  hbubble_tsupport := fun i ↦ ⟨(exampleBubble_spec i).2.2.1, (exampleBubble_spec i).2.2.2.1⟩
  hbubble_grad := fun i x _ ↦ by
    have hM : exampleBubbleBound i ≤ sqBubbleConst :=
      (exampleBubbleBound_le_sum i).trans (le_max_right _ _)
    have h0 : 0 ≤ sqBubbleConst := le_trans zero_le_one (le_max_left _ _)
    have hbd := (exampleBubble_spec i).2.2.2.2.2 x; rw [sqMesh_meshSize]; norm_num; linarith
  hbubble_coercive := fun i c ↦ by
    simpa only [sqMesh_cell, sqPDE_beta] using cell_bubble_coercive_b b hb i c

private theorem sqSystem_fin_eq {b : ℝ} {hb : 1 ≤ b} {i : Fin (sqMesh b hb).numCoarse}
    (j : Fin ((sqSystem b hb).numModes i)) : j = ⟨0, (sqSystem b hb).hnumModes_pos i⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (by simpa [sqSystem] using j.isLt))

end SquareSystemFamily

section Lemma42Counterexample

/-- Counterexample on `(0, 1)²` refuting the auxiliary-space eigenvalue square-root bound
`λ_max ‖v_aux‖_s ≥ ‖v_aux‖_a` when `λ_max = π² / 200 < 1`. -/
theorem erratum_lemma42_eigenval_sqrt_counterexample :
    ∃ (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) (S : LocalSpectralSystem P G)
      (i : Fin G.numCoarse) (c : Fin (S.numModes i) → ℝ),
      let v_aux := ∑ j, c j • S.eigenfun i j
      let v_auxL2 := ∑ j, c j • S.eigenfunL2 i j
      0 < S.localSBilin i v_auxL2 v_auxL2 ∧
      (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (S.hnumModes_pos i)))
        (fun j ↦ S.eigenval i j)) * Real.sqrt (S.localSBilin i v_auxL2 v_auxL2) <
        Real.sqrt (S.cellABilin i v_aux v_aux) := by
  let P := sqPDE 10 (by norm_num); let G := sqMesh 10 (by norm_num)
  let S := sqSystem 10 (by norm_num)
  let i0 : Fin G.numCoarse := ⟨0, show 0 < G.numCoarse by change 0 < 4; norm_num⟩
  let j0 : Fin (S.numModes i0) := ⟨0, S.hnumModes_pos i0⟩
  refine ⟨P, G, S, i0, fun _ ↦ 1, ?_⟩
  have hv_aux : (∑ j, (1 : ℝ) • S.eigenfun i0 j) = S.eigenfun i0 j0 := by
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (sqSystem_fin_eq j) hj)
      (fun h ↦ absurd (Finset.mem_univ j0) h), one_smul]
  have hv_auxL2 : (∑ j, (1 : ℝ) • S.eigenfunL2 i0 j) = S.eigenfunL2 i0 j0 := by
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (sqSystem_fin_eq j) hj)
      (fun h ↦ absurd (Finset.mem_univ j0) h), one_smul]
  rw [hv_aux, hv_auxL2]
  have hs_pos : 0 < S.localSBilin i0 (S.eigenfunL2 i0 j0) (S.eigenfunL2 i0 j0) := by
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i0 j0
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
      (S.hnumModes_pos i0))) (fun j ↦ S.eigenval i0 j) = S.eigenval i0 j0 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [sqSystem_fin_eq j])
      (Finset.le_sup' _ (Finset.mem_univ j0))
  have hcell : S.cellABilin i0 (S.eigenfun i0 j0) (S.eigenfun i0 j0) =
      S.eigenval i0 j0 * S.localSBilin i0 (S.eigenfunL2 i0 j0) (S.eigenfunL2 i0 j0) := by
    rw [S.cellABilin_def, S.heigen_eq i0 j0 (S.eigenfun i0 j0) (S.heigenfun_mem i0 j0),
      S.localSBilin_eigenfunL2_eigenfunL2]
  have hlam_eq : S.eigenval i0 j0 = Real.pi ^ 2 / 200 := by change Real.pi ^ 2 / _ = _; norm_num
  have hlam_lt_sqrt : S.eigenval i0 j0 < Real.sqrt (S.eigenval i0 j0) := by
    have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
    have hpos : 0 < Real.pi ^ 2 / 200 := by positivity
    have hlt1 : Real.pi ^ 2 / 200 < 1 := by linarith
    rw [hlam_eq]; conv_lhs => rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  refine ⟨hs_pos, ?_⟩
  rw [hsup, hcell, Real.sqrt_mul (S.heigenval_nonneg i0 j0)]
  exact mul_lt_mul_of_pos_right hlam_lt_sqrt (Real.sqrt_pos.mpr hs_pos)

end Lemma42Counterexample

section Theorem41Counterexample

private def P2 : ConvectionDiffusionPDE := sqPDE 1 le_rfl
private def G2 : CoarseMeshHierarchy P2 := sqMesh 1 le_rfl
private def S2 : LocalSpectralSystem P2 G2 := sqSystem 1 le_rfl
private def phi2 : H10 P2.Omega := examplePhi
private theorem P2_kappa (x : Domain2D) : P2.kappa x = 1 := rfl
private theorem P2_beta (x : Domain2D) : P2.beta x = e0 := by change (1 : ℝ) • e0 = e0; simp
private theorem G2_meshSize : G2.meshSize = 1 / 2 := rfl
private theorem S2_fin_eq {i : Fin G2.numCoarse} (j : Fin (S2.numModes i)) :
    j = ⟨0, S2.hnumModes_pos i⟩ := sqSystem_fin_eq j
private theorem integrableOn_P2_continuous {g : Domain2D → ℝ} (hg : Continuous g) :
    IntegrableOn g (P2.Omega : Set Domain2D) volume :=
  (hg.continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
    unitSquare_subset_unitSquareClosure
private theorem coarseCell_eq_rect (i : Fin 4) : (coarseCell i : Set Domain2D) =
    {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} := by
  ext x; exact coarseCell_mem_iff i x

private theorem value_phi2_ae :
    val2 (phi2 : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega] examplePhiFun := by
  have hcov : ∀ᵐ x ∂volume.restrict (P2.Omega : Set Domain2D),
      x ∈ ⋃ i : Fin 4, (coarseCell i : Set Domain2D) := by
    rw [ae_restrict_iff' P2.Omega.isOpen.measurableSet, ae_iff]
    simp only [not_imp]; exact measure_mono_null (fun _ h ↦ h) coarseCell_cover
  have hcells : ∀ᵐ x ∂volume.restrict (P2.Omega : Set Domain2D), ∀ i : Fin 4,
      x ∈ (coarseCell i : Set Domain2D) → val2 (phi2 : W1p2 P2.Omega) x = examplePhiFun x :=
    Filter.eventually_all.mpr fun i ↦ ae_restrict_of_ae ((ae_restrict_iff'
      (coarseCell i).isOpen.measurableSet).mp ((TauCeti.W1p.value_restrictL_ae
        (coarseCell_le_unitSquare i) (examplePhi : W1p2 unitSquare)).symm.trans
          (value_examplePhi_restrict_ae i)))
  filter_upwards [hcov, hcells] with x hx hc; rcases mem_iUnion.mp hx with ⟨i, hxi⟩; exact hc i hxi

private theorem gradient_phi2_ae :
    grad2 (phi2 : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega] _root_.gradient examplePhiFun := by
  obtain ⟨_, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := P2.Omega) (p := 2) isOpen_univ contDiff_examplePhiFun.contDiffOn
    isCompact_unitSquareClosure unitSquare_subset_unitSquareClosure (Set.subset_univ _)
  rw [TauCeti.W1p.ext_value (Lp.ext (value_phi2_ae.trans hval.symm))]; exact hgrad

private def eta1 (t : ℝ) : ℝ :=
  4 * Real.cos (Real.pi * t) + 20 * Real.cos (Real.pi * t) * Real.cos (2 * Real.pi * t)
private def etaDeriv (t : ℝ) : ℝ := -4 * Real.pi * Real.sin (Real.pi * t) -
  20 * Real.pi * Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * t) -
  40 * Real.pi * Real.cos (Real.pi * t) * Real.sin (2 * Real.pi * t)
private def etaFun (x : Domain2D) : ℝ := eta1 (x 0)
private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private theorem contDiff_etaFun : ContDiff ℝ (↑(⊤ : ℕ∞)) etaFun := by
  have h0 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Domain2D ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le le_top
  have hc1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Domain2D ↦ Real.cos (Real.pi * x 0)) :=
    (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul h0)
  have hc2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Domain2D ↦ Real.cos (2 * Real.pi * x 0)) :=
    (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul h0)
  exact (contDiff_const.mul hc1).add ((contDiff_const.mul hc1).mul hc2)

private theorem etaFun_bound (x : Domain2D) (_ : x ∈ P2.Omega) : |etaFun x| ≤ 300 := by
  have h1 := abs_le.mp (Real.abs_cos_le_one (Real.pi * x 0))
  have h2 := abs_le.mp (abs_mul_le_one (Real.abs_cos_le_one (Real.pi * x 0))
    (Real.abs_cos_le_one (2 * Real.pi * x 0)))
  dsimp only [etaFun, eta1]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem grad_etaFun_bound (x : Domain2D) (_ : x ∈ P2.Omega) :
    ‖_root_.gradient etaFun x‖ ≤ 300 := by
  have hd : ∀ t, HasDerivAt eta1 (etaDeriv t) t := fun t ↦ (((hd_cos Real.pi t).const_mul 4).add
    (((hd_cos Real.pi t).const_mul 20).mul (hd_cos (2 * Real.pi) t))).congr_deriv
      (by dsimp [etaDeriv]; ring)
  have hg : _root_.gradient etaFun x = etaDeriv (x 0) • e0 := by
    rw [show etaFun = fun z : Domain2D ↦ eta1 (z 0) * (fun _ : ℝ ↦ (1 : ℝ)) (z 1) from
      funext (fun z ↦ (mul_one _).symm), grad_sep hd (fun _ ↦ hasDerivAt_const _ _)
      ((contDiff_etaFun.of_le (by simp)).mul contDiff_const)]
    ext i; fin_cases i <;> simp [e0]
  rw [hg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  have hs1 := abs_le.mp (Real.abs_sin_le_one (Real.pi * x 0))
  have hm1 := abs_le.mp (abs_mul_le_one (Real.abs_sin_le_one (Real.pi * x 0))
    (Real.abs_cos_le_one (2 * Real.pi * x 0)))
  have hm2 := abs_le.mp (abs_mul_le_one (Real.abs_cos_le_one (Real.pi * x 0))
    (Real.abs_sin_le_one (2 * Real.pi * x 0)))
  dsimp only [etaDeriv]
  exact abs_le.mpr
    ⟨by nlinarith [Real.pi_pos, Real.pi_le_four], by nlinarith [Real.pi_pos, Real.pi_le_four]⟩

private def w0Fun (x : Domain2D) : ℝ :=
  (2 * Real.sin (2 * Real.pi * x 0) + 5 * Real.sin (4 * Real.pi * x 0)) * Real.sin (Real.pi * x 1)

private theorem eta_mul_phi_eq_w0Fun (x : Domain2D) : etaFun x * examplePhiFun x = w0Fun x := by
  have hs2 :
      Real.sin (2 * Real.pi * x 0) = 2 * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 0) := by
    rw [show 2 * Real.pi * x 0 = 2 * (Real.pi * x 0) by ring, Real.sin_two_mul]
  have hs4 : Real.sin (4 * Real.pi * x 0) =
      2 * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 0) := by
    rw [show 4 * Real.pi * x 0 = 2 * (2 * Real.pi * x 0) by ring, Real.sin_two_mul]
  rw [examplePhiFun_apply]; dsimp only [etaFun, eta1, w0Fun]; rw [hs4, hs2]; ring

private theorem contDiff_w0Fun : ContDiff ℝ 1 w0Fun := by
  rw [show w0Fun = fun x ↦ etaFun x * examplePhiFun x from
    funext (fun x ↦ (eta_mul_phi_eq_w0Fun x).symm)]
  exact (contDiff_etaFun.of_le (by simp)).mul contDiff_examplePhiFun

private def w0 : H10 P2.Omega :=
  ⟨TauCeti.W1p.contDiffSMul etaFun contDiff_etaFun (M := 300) (by norm_num)
    etaFun_bound grad_etaFun_bound (phi2 : W1p2 P2.Omega),
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule contDiff_etaFun (by norm_num)
      etaFun_bound grad_etaFun_bound phi2.2⟩

private theorem value_w0_ae : val2 (w0 : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega] w0Fun := by
  filter_upwards [TauCeti.W1p.value_contDiffSMul_ae contDiff_etaFun (by norm_num)
      etaFun_bound grad_etaFun_bound (phi2 : W1p2 P2.Omega), value_phi2_ae] with x h1 h2
  exact h1.trans (by rw [smul_eq_mul, h2, eta_mul_phi_eq_w0Fun])

private theorem gradient_w0_ae :
    grad2 (w0 : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega] _root_.gradient w0Fun := by
  have hprod : ∀ x : Domain2D, _root_.gradient w0Fun x =
      etaFun x • _root_.gradient examplePhiFun x +
      examplePhiFun x • _root_.gradient etaFun x := fun x ↦ by
    have h1 := ((contDiff_etaFun.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
    have h2 := (contDiff_examplePhiFun.differentiable one_ne_zero x).hasFDerivAt
    rw [show w0Fun = etaFun * examplePhiFun from funext (fun z ↦ (eta_mul_phi_eq_w0Fun z).symm),
      _root_.gradient, (h1.mul h2).fderiv, map_add, map_smul, map_smul]; rfl
  filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae contDiff_etaFun (by norm_num)
      etaFun_bound grad_etaFun_bound (phi2 : W1p2 P2.Omega), gradient_phi2_ae, value_phi2_ae] with
    x h1 h2 h3
  exact h1.trans (by rw [h2, h3, hprod])

private theorem integral_cellX_of_hasDeriv {F f : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) {v : ℝ} (h0 : F (1 / 2) - F 0 = v) (h1 : F 1 - F (1 / 2) = v) (i : Fin 4) :
    (∫ x in cellXInterval i, f x) = v := by
  rw [cellXInterval_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (cellLeftX_lt_right i).le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hf.intervalIntegrable _ _)]
  rcases cellLeftX_eq_zero_or_half i with hl | hl
  · rw [hl, show cellRightX i = 1 / 2 by linarith [cellWidthX i], h0]
  · rw [hl, show cellRightX i = 1 by linarith [cellWidthX i], h1]

private theorem intervalIntegral_w0_examplePhi_x (i : Fin 4) :
    (∫ x in cellXInterval i, (2 * Real.sin (2 * Real.pi * x) + 5 * Real.sin (4 * Real.pi * x)) *
      Real.sin (Real.pi * x)) = 0 := by
  let F : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x) / Real.pi +
    Real.sin (3 * Real.pi * x) / (2 * Real.pi) - Real.sin (5 * Real.pi * x) / (2 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ x : ℝ, HasDerivAt F ((2 * Real.sin (2 * Real.pi * x) +
      5 * Real.sin (4 * Real.pi * x)) * Real.sin (Real.pi * x)) x := fun x ↦ by
    have c2 := cos_sub_cos_pi 2 x; have c4 := cos_sub_cos_pi 4 x; norm_num at c2 c4
    refine ((((hd_sin Real.pi x).div_const Real.pi).add ((hd_sin (3 * Real.pi) x).div_const
      (2 * Real.pi))).sub ((hd_sin (5 * Real.pi) x).div_const (2 * Real.pi))).congr_deriv ?_
    have halg : Real.pi * Real.cos (Real.pi * x) / Real.pi +
        3 * Real.pi * Real.cos (3 * Real.pi * x) / (2 * Real.pi) -
        5 * Real.pi * Real.cos (5 * Real.pi * x) / (2 * Real.pi) = Real.cos (Real.pi * x) +
          (3 / 2 : ℝ) * Real.cos (3 * Real.pi * x) - (5 / 2 : ℝ) * Real.cos (5 * Real.pi * x) := by
      field_simp [hpi]
    linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by
    dsimp only [F]; rw [mul_one, mul_one, mul_one,
      show 3 * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num,
      show 5 * Real.pi = ((5 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_pi, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hFh : F (1 / 2) = 0 := by
    dsimp only [F]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      show 3 * Real.pi * (1 / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
      show 5 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_two_pi, Real.cos_two_pi,
      Real.sin_pi_div_two]; ring
  exact integral_cellX_of_hasDeriv hd (by fun_prop) (by rw [hFh, hF0, sub_zero])
    (by rw [hF1, hFh, sub_zero]) i

private theorem w0_mem_auxKernel : w0 ∈ S2.auxKernel := by
  rw [S2.mem_auxKernel_iff, S2.globalProj_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [S2.localProj_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [S2_fin_eq j]
  let j0 : Fin (S2.numModes i) := ⟨0, S2.hnumModes_pos i⟩
  have horth : S2.localSBilin i (val2 (w0 : W1p2 P2.Omega)) (S2.eigenfunL2 i j0) = 0 := by
    rw [S2.localSBilin_eigenfunL2_eq_right]
    have hw_i := ae_restrict_of_ae_restrict_of_subset (G2.hcell_le i) value_w0_ae
    have heq : (∫ x in G2.cell i, G2.meshSize ^ (-2 : ℝ) * P2.kappa x * ‖P2.beta x‖ ^ 2 *
        val2 (w0 : W1p2 P2.Omega) x * val2 (S2.eigenfun i j0) x) =
        4 * ∫ x in (coarseCell i : Set Domain2D), w0Fun x * examplePhiFun x := by
      change _ = 4 * ∫ x in (G2.cell i : Set Domain2D), w0Fun x * examplePhiFun x
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hw_i, value_examplePhi_restrict_ae i] with x hwx hφx
      change _ * val2 (phiRes i) x = _
      rw [G2_meshSize, P2_kappa, P2_beta, norm_e0, show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num,
        hwx, hφx]; ring
    have hint : IntegrableOn (fun x ↦ w0Fun x * examplePhiFun x)
        {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} volume := by
      rw [← coarseCell_eq_rect i]
      exact integrableOn_coarseCell_continuous i
        (contDiff_w0Fun.continuous.mul contDiff_examplePhiFun.continuous)
    have hcell0 : (∫ x in (coarseCell i : Set Domain2D), w0Fun x * examplePhiFun x) = 0 := by
      rw [coarseCell_eq_rect i, setIntegral_rect_eq_iterated_symm _ _ hint]
      have hinner : ∀ y : ℝ, (∫ x in cellXInterval i, w0Fun (pairEquiv2D (x, y)) *
          examplePhiFun (pairEquiv2D (x, y))) = 0 := fun y ↦ by
        have hfn : (∫ x in cellXInterval i, w0Fun (pairEquiv2D (x, y)) *
            examplePhiFun (pairEquiv2D (x, y))) = (∫ x in cellXInterval i,
            (2 * Real.sin (2 * Real.pi * x) + 5 * Real.sin (4 * Real.pi * x)) *
              Real.sin (Real.pi * x)) * Real.sin (Real.pi * y) ^ 2 := by
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [examplePhiFun_apply]
          simp only [w0Fun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]; ring
        rw [hfn, intervalIntegral_w0_examplePhi_x i, zero_mul]
      simp_rw [hinner, integral_zero]
    rw [heq, hcell0, mul_zero]
  rw [horth, zero_div, zero_smul]

private theorem coercive_diffBilin_eq_zero {P : ConvectionDiffusionPDE} {d : H10 P.Omega}
    (hd : P.diffBilin d d = 0) : d = 0 := by
  have hsq0 : ‖d‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    ((P.coercive_const_mul_norm_sq_le_diffBilin d).trans_eq hd)
    (div_pos P.kappa0_pos (by positivity))
  exact Subtype.ext (norm_eq_zero.mp (by
    have h0 : ‖d‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    simpa only [Submodule.norm_coe] using h0))

private theorem diffBilin_phi2_of_mem_auxKernel (k : H10 P2.Omega) (hk : k ∈ S2.auxKernel) :
    P2.diffBilin phi2 k = 0 := by
  rw [S2.diffBilin_eq_sum_localABilin]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  let j0 : Fin (S2.numModes i) := ⟨0, S2.hnumModes_pos i⟩
  let kr := TauCeti.W1p.restrictL (mu := volume) (p := 2) (G2.hcell_le i) (k : W1p2 P2.Omega)
  have hge : grad2 (phi2 : W1p2 P2.Omega)
      =ᵐ[volume.restrict (G2.cell i)] grad2 (S2.eigenfun i j0) :=
    (TauCeti.W1p.gradient_restrictL_ae (G2.hcell_le i) (phi2 : W1p2 P2.Omega)).symm
  have h1 : S2.localABilin i (phi2 : W1p2 P2.Omega) (k : W1p2 P2.Omega) =
      ∫ x in G2.cell i, P2.kappa x * (grad2 (S2.eigenfun i j0) x ⬝ᵥ grad2 kr x) := by
    rw [S2.localABilin_def]; refine integral_congr_ae ?_
    filter_upwards [hge, (TauCeti.W1p.gradient_restrictL_ae (G2.hcell_le i)
      (k : W1p2 P2.Omega)).symm] with x ha hb; rw [ha, hb]
  have h2 : (∫ x in G2.cell i, G2.meshSize ^ (-2 : ℝ) * P2.kappa x * ‖P2.beta x‖ ^ 2 *
      val2 (S2.eigenfun i j0) x * val2 kr x) =
      S2.localSBilin i (val2 (k : W1p2 P2.Omega)) (S2.eigenfunL2 i j0) := by
    rw [S2.localSBilin_eigenfunL2_eq_right]; refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (G2.hcell_le i) (k : W1p2 P2.Omega)] with x hkx
    rw [hkx]; ring
  rw [h1, S2.heigen_eq i j0 kr (G2.restrictL_mem_localSpace i k), h2,
    S2.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hk i j0, mul_zero]

private theorem phi2_mem_globalMultiscaleSubmodule :
    phi2 ∈ S2.globalMultiscaleSubmodule (fun i j ↦ S2.globalMultiscaleBasis i j) := by
  let g := S2.energyProjection (fun i j ↦ S2.globalMultiscaleBasis i j) phi2
  have hg := S2.energyProjection_mem (fun i j ↦ S2.globalMultiscaleBasis i j) phi2
  let k := phi2 - g
  have hk := S2.sub_energyProjection_mem_auxKernel S2.globalMultiscaleBasis_spec phi2
  have hdiff_gk := S2.diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule
    S2.globalMultiscaleBasis_spec hg hk
  have hk0 : k = 0 := coercive_diffBilin_eq_zero (by
    change P2.diffBilin (phi2 - g) k = 0
    rw [P2.diffBilin_sub_left, diffBilin_phi2_of_mem_auxKernel k hk, hdiff_gk, sub_zero])
  rwa [sub_eq_zero.mp hk0]

private def gFun (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t) + 2 * Real.sin (2 * Real.pi * t) + 5 * Real.sin (4 * Real.pi * t)
private def gDeriv (t : ℝ) : ℝ := Real.pi * Real.cos (Real.pi * t) +
  4 * Real.pi * Real.cos (2 * Real.pi * t) + 20 * Real.pi * Real.cos (4 * Real.pi * t)
private def gDeriv2 (t : ℝ) : ℝ := -(Real.pi ^ 2 * Real.sin (Real.pi * t)) -
  8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * t) - 80 * Real.pi ^ 2 * Real.sin (4 * Real.pi * t)
private theorem cont_gFun : Continuous gFun := by unfold gFun; fun_prop
private theorem cont_gDeriv : Continuous gDeriv := by unfold gDeriv; fun_prop
private theorem cont_gDeriv2 : Continuous gDeriv2 := by unfold gDeriv2; fun_prop
private theorem hasDerivAt_gFun (t : ℝ) : HasDerivAt gFun (gDeriv t) t :=
  (((hd_sin Real.pi t).add ((hd_sin (2 * Real.pi) t).const_mul 2)).add
    ((hd_sin (4 * Real.pi) t).const_mul 5)).congr_deriv (by dsimp [gDeriv]; ring)
private theorem hasDerivAt_gDeriv (t : ℝ) : HasDerivAt gDeriv (gDeriv2 t) t :=
  ((((hd_cos Real.pi t).const_mul Real.pi).add ((hd_cos (2 * Real.pi) t).const_mul
    (4 * Real.pi))).add ((hd_cos (4 * Real.pi) t).const_mul (20 * Real.pi))).congr_deriv
      (by dsimp [gDeriv2]; ring)
private def uFun (x : Domain2D) : ℝ := gFun (x 0) * Real.sin (Real.pi * x 1)
private theorem uFun_eq_add (x : Domain2D) : uFun x = examplePhiFun x + w0Fun x := by
  rw [examplePhiFun_apply]; dsimp only [uFun, gFun, w0Fun]; ring
private theorem contDiff_uFun : ContDiff ℝ 1 uFun := by
  rw [show uFun = fun x ↦ examplePhiFun x + w0Fun x from funext uFun_eq_add]
  exact contDiff_examplePhiFun.add contDiff_w0Fun
private theorem gradient_uFun (x : Domain2D) : _root_.gradient uFun x =
    WithLp.toLp 2 ![gDeriv (x 0) * Real.sin (Real.pi * x 1),
      gFun (x 0) * (Real.pi * Real.cos (Real.pi * x 1))] :=
  grad_sep hasDerivAt_gFun (hd_sin Real.pi) contDiff_uFun x
private def fFun (x : Domain2D) : ℝ :=
  (-gDeriv2 (x 0) + gDeriv (x 0) + Real.pi ^ 2 * gFun (x 0)) * Real.sin (Real.pi * x 1)
private theorem cont_fFun : Continuous fFun := by unfold fFun gDeriv2 gDeriv gFun; fun_prop
private theorem memLp_fFun : MemLp fFun 2 (volume.restrict (P2.Omega : Set Domain2D)) := by
  have hfin : IsFiniteMeasure (volume.restrict (P2.Omega : Set Domain2D)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono unitSquare_subset_unitSquareClosure).trans_lt
          isCompact_unitSquareClosure.measure_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_unitSquareClosure.exists_bound_of_continuousOn cont_fFun.continuousOn
  refine MemLp.of_bound cont_fFun.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem P2.Omega.isOpen.measurableSet] with x hx
  exact hC x (unitSquare_subset_unitSquareClosure hx)

private theorem gradient_phi2_add_w0_ae :
    grad2 ((phi2 + w0 : H10 P2.Omega) : W1p2 P2.Omega)
      =ᵐ[volume.restrict P2.Omega] _root_.gradient uFun := by
  have hgu : ∀ x : Domain2D, _root_.gradient uFun x =
      _root_.gradient examplePhiFun x + _root_.gradient w0Fun x := fun x ↦ by
    rw [show uFun = examplePhiFun + w0Fun from funext uFun_eq_add, _root_.gradient,
      ((contDiff_examplePhiFun.differentiable one_ne_zero x).hasFDerivAt.add
        (contDiff_w0Fun.differentiable one_ne_zero x).hasFDerivAt).fderiv, map_add]; rfl
  have hadd_ae : grad2 ((phi2 + w0 : H10 P2.Omega) : W1p2 P2.Omega)
      =ᵐ[volume.restrict P2.Omega] fun x ↦
        grad2 (phi2 : W1p2 P2.Omega) x + grad2 (w0 : W1p2 P2.Omega) x := by
    dsimp only [grad2]
    rw [AddMemClass.coe_add, TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
  filter_upwards [hadd_ae, gradient_phi2_ae, gradient_w0_ae] with x hax h1 h2
  rw [hax, h1, h2, ← hgu]

private theorem testFunction_u_weak_eq (ψ : 𝓓(P2.Omega, ℝ)) (u : H10 P2.Omega)
    (hu_grad : grad2 (u : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega] _root_.gradient uFun)
    (f : Lp ℝ 2 (volume.restrict (P2.Omega : Set Domain2D)))
    (hf_ae : (f : Domain2D → ℝ) =ᵐ[volume.restrict P2.Omega] fFun) :
    P2.convDiffBilin u ⟨TauCeti.W1p.ofTestFunctionₗ volume P2.Omega 2 ψ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ =
      ∫ x in (P2.Omega : Set Domain2D),
        f x * val2 (TauCeti.W1p.ofTestFunctionₗ volume P2.Omega 2 ψ) x := by
  let v : H10 P2.Omega := ⟨TauCeti.W1p.ofTestFunctionₗ volume P2.Omega 2 ψ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hv_val : val2 (v : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega] (ψ : Domain2D → ℝ) :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae ψ
  have hv_grad : grad2 (v : W1p2 P2.Omega) =ᵐ[volume.restrict P2.Omega]
      _root_.gradient (ψ : Domain2D → ℝ) := by
    dsimp only [grad2, v]
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hs1 : Continuous fun x : Domain2D ↦ Real.sin (Real.pi * x 1) :=
    Real.continuous_sin.comp (continuous_const.mul h1)
  have hc1 : Continuous fun x : Domain2D ↦ Real.pi * Real.cos (Real.pi * x 1) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul h1))
  let A : Domain2D → ℝ := fun x ↦
    gDeriv (x 0) * Real.sin (Real.pi * x 1) * _root_.gradient (ψ : Domain2D → ℝ) x 0
  let B : Domain2D → ℝ := fun x ↦
    gFun (x 0) * (Real.pi * Real.cos (Real.pi * x 1)) * _root_.gradient (ψ : Domain2D → ℝ) x 1
  let C : Domain2D → ℝ := fun x ↦ gDeriv (x 0) * Real.sin (Real.pi * x 1) * (ψ : Domain2D → ℝ) x
  have hcA : Continuous A :=
    (((cont_gDeriv.comp h0).mul hs1).mul (h0.comp (continuous_gradient_testFunction ψ)))
  have hcB : Continuous B :=
    (((cont_gFun.comp h0).mul hc1).mul (h1.comp (continuous_gradient_testFunction ψ)))
  have hcC : Continuous C := (((cont_gDeriv.comp h0).mul hs1).mul ψ.contDiff.continuous)
  have hdiff_eq : (∫ x in P2.Omega, P2.kappa x *
      (grad2 (u : W1p2 P2.Omega) x ⬝ᵥ grad2 (v : W1p2 P2.Omega) x)) =
      (∫ x in P2.Omega, A x) + ∫ x in P2.Omega, B x := by
    rw [← integral_add (integrableOn_P2_continuous hcA).integrable
      (integrableOn_P2_continuous hcB).integrable]
    refine integral_congr_ae ?_; filter_upwards [hu_grad, hv_grad] with x hgx hgv
    rw [P2_kappa, one_mul, hgx, hgv]
    simp only [A, B, dotProduct, Fin.sum_univ_two, gradient_uFun, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hconv_eq : (∫ x in P2.Omega, (P2.beta x ⬝ᵥ grad2 (u : W1p2 P2.Omega) x) *
      val2 (v : W1p2 P2.Omega) x) = ∫ x in P2.Omega, C x := by
    refine integral_congr_ae ?_; filter_upwards [hu_grad, hv_val] with x hgx hvx
    rw [P2_beta, hgx, hvx, dot_e0, gradient_uFun]; rfl
  have hibpA : (∫ x in P2.Omega, A x) =
      ∫ x in box3, (-gDeriv2 (x 0) * Real.sin (Real.pi * x 1)) * (ψ : Domain2D → ℝ) x := by
    change (∫ x in (unitSquare : Set Domain2D), A x) = _
    rw [setIntegral_unitSquare_eq_box3 fun x hx ↦ by
      simp [A, testFun_grad_zero (Ω := P2.Omega) Subset.rfl ψ hx]]
    exact integral_box3_mul_grad0 (Ω := P2.Omega) Subset.rfl hasDerivAt_gDeriv cont_gDeriv2
      (fun y ↦ Real.sin (Real.pi * y)) (by fun_prop) ψ
  have hibpB : (∫ x in P2.Omega, B x) = ∫ x in box3,
      (Real.pi ^ 2 * gFun (x 0) * Real.sin (Real.pi * x 1)) * (ψ : Domain2D → ℝ) x := by
    change (∫ x in (unitSquare : Set Domain2D), B x) = _
    rw [setIntegral_unitSquare_eq_box3 fun x hx ↦ by
      simp [B, testFun_grad_zero (Ω := P2.Omega) Subset.rfl ψ hx]]
    have hd : ∀ y, HasDerivAt (fun t ↦ Real.pi * Real.cos (Real.pi * t))
        (-(Real.pi ^ 2 * Real.sin (Real.pi * y))) y := fun y ↦
      ((hd_cos Real.pi y).const_mul Real.pi).congr_deriv (by ring)
    refine (integral_box3_mul_grad1 (Ω := P2.Omega) Subset.rfl gFun cont_gFun hd
      (by fun_prop) ψ).trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only; ring
  have hboxC : (∫ x in P2.Omega, C x) = ∫ x in box3, C x :=
    setIntegral_unitSquare_eq_box3 fun x hx ↦ by simp [C, testFunction_eq_zero_of_notMem ψ hx]
  have hc_g2 : Continuous fun x : Domain2D ↦
      (-gDeriv2 (x 0) * Real.sin (Real.pi * x 1)) * (ψ : Domain2D → ℝ) x :=
    (((cont_gDeriv2.comp h0).neg.mul hs1).mul ψ.contDiff.continuous)
  have hc_pi2 : Continuous fun x : Domain2D ↦
      (Real.pi ^ 2 * gFun (x 0) * Real.sin (Real.pi * x 1)) * (ψ : Domain2D → ℝ) x :=
    (((continuous_const.mul (cont_gFun.comp h0)).mul hs1).mul ψ.contDiff.continuous)
  have hc_sum : Continuous fun x : Domain2D ↦
      (-gDeriv2 (x 0) * Real.sin (Real.pi * x 1)) * (ψ : Domain2D → ℝ) x +
      (Real.pi ^ 2 * gFun (x 0) * Real.sin (Real.pi * x 1)) * (ψ : Domain2D → ℝ) x :=
    hc_g2.add hc_pi2
  have hlhs : P2.convDiffBilin u v = ∫ x in box3, fFun x * (ψ : Domain2D → ℝ) x := by
    rw [P2.convDiffBilin_eq_diffBilin_add, P2.diffBilin_eq_integral, hdiff_eq, hconv_eq, hibpA,
      hibpB, hboxC, ← integral_add (integrableOn_box3_continuous hc_g2).integrable
        (integrableOn_box3_continuous hc_pi2).integrable,
      ← integral_add (integrableOn_box3_continuous hc_sum).integrable
        (integrableOn_box3_continuous hcC).integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only [fFun, C]; ring
  rw [hlhs]
  change (∫ x in box3, fFun x * (ψ : Domain2D → ℝ) x) = ∫ x in (unitSquare : Set Domain2D), _
  rw [← setIntegral_unitSquare_eq_box3 (fun x hx ↦ by
    rw [testFunction_eq_zero_of_notMem ψ hx, mul_zero])]
  refine integral_congr_ae ?_; filter_upwards [hf_ae, hv_val] with x hx1 hx2; rw [hx1, hx2]

private theorem weakSolution_eq_phi2_add_w0
    (f : Lp ℝ 2 (volume.restrict (P2.Omega : Set Domain2D)))
    (hf_ae : (f : Domain2D → ℝ) =ᵐ[volume.restrict P2.Omega] fFun) :
    P2.weakSolution f = phi2 + w0 := by
  let u : H10 P2.Omega := phi2 + w0
  have hweak : ∀ v : H10 P2.Omega, P2.convDiffBilin u v =
      ∫ x in (P2.Omega : Set Domain2D), f x * val2 (v : W1p2 P2.Omega) x := by
    let Q : H10 P2.Omega → ℝ := fun v ↦ P2.convDiffBilinL u v - P2.rhsFunctional f v
    let S : Set (W1p2 P2.Omega) :=
      {w | ∃ hw : w ∈ TauCeti.w1p0Submodule volume P2.Omega 2, Q ⟨w, hw⟩ = 0}
    have hS_closed : IsClosed S := by
      have heq : S = Subtype.val '' {v : H10 P2.Omega | Q v = 0} := by
        ext w; simp only [S, Set.mem_ofPred_eq, mem_image]
        refine ⟨fun ⟨hw, hq⟩ ↦ ⟨⟨w, hw⟩, hq, rfl⟩, ?_⟩
        rintro ⟨⟨_, hv⟩, hq, rfl⟩; exact ⟨hv, hq⟩
      rw [heq]
      exact (TauCeti.w1p0Submodule volume P2.Omega 2).isClosed.isClosedMap_subtype_val _
        (isClosed_singleton.preimage
          ((P2.convDiffBilinL u).continuous.sub (P2.rhsFunctional f).continuous))
    have hS_test : ∀ ψ : 𝓓(P2.Omega, ℝ), TauCeti.W1p.ofTestFunctionₗ volume P2.Omega 2 ψ ∈ S :=
      fun ψ ↦ ⟨TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ, by
        simp only [Q, P2.convDiffBilinL_apply, P2.rhsFunctional_apply]
        exact sub_eq_zero.mpr (testFunction_u_weak_eq ψ u gradient_phi2_add_w0_ae f hf_ae)⟩
    intro v; obtain ⟨_, hq⟩ := TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hS_test v.2
    simp only [Q, P2.convDiffBilinL_apply, P2.rhsFunctional_apply] at hq; exact sub_eq_zero.mp hq
  let d : H10 P2.Omega := P2.weakSolution f - u
  exact sub_eq_zero.mp (coercive_diffBilin_eq_zero (by
    rw [← P2.convDiffBilin_self_eq_diffBilin d, P2.convDiffBilin_sub_left,
      P2.weakSolution_spec f d, hweak d, sub_self]))

private theorem integral_cellY_sin_sq (i : Fin 4) :
    (∫ y in cellYInterval i, Real.sin (Real.pi * y) ^ 2) = 1 / 4 := by
  rw [cellYInterval_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (cellLeftY_lt_right i).le]
  let H : ℝ → ℝ := fun y ↦ y / 2 - Real.sin (2 * Real.pi * y) / (4 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ y : ℝ, HasDerivAt H (Real.sin (Real.pi * y) ^ 2) y := fun y ↦ by
    have h2 : HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * y)) y :=
      ((hd_sin (2 * Real.pi) y).div_const (4 * Real.pi)).congr_deriv (by field_simp [hpi]; ring)
    refine (((hasDerivAt_id y).div_const 2).sub h2).congr_deriv ?_
    rw [show Real.cos (2 * Real.pi * y) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * y)]]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    ((by fun_prop : Continuous fun y : ℝ ↦ Real.sin (Real.pi * y) ^ 2).intervalIntegrable _ _)]
  have hH0 : H 0 = 0 := by simp [H]
  have hHh : H (1 / 2) = 1 / 4 := by
    dsimp only [H]; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]; ring
  have hH1 : H 1 = 1 / 2 := by
    dsimp only [H]
    rw [show 2 * Real.pi * 1 = ((2 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]; ring
  rcases cellLeftY_eq_zero_or_half i with hl | hl
  · rw [hl, show cellRightY i = 1 / 2 by linarith [cellWidthY i], hH0, hHh, sub_zero]
  · rw [hl, show cellRightY i = 1 by linarith [cellWidthY i], hHh, hH1]; norm_num

private theorem integral_cellX_dw0_phi (i : Fin 4) :
    (∫ x in cellXInterval i, (4 * Real.pi * Real.cos (2 * Real.pi * x) +
      20 * Real.pi * Real.cos (4 * Real.pi * x)) * Real.sin (Real.pi * x)) = -(8 / 3 : ℝ) := by
  let G : ℝ → ℝ := fun x ↦ 2 * Real.cos (Real.pi * x) +
    (8 / 3 : ℝ) * Real.cos (3 * Real.pi * x) - 2 * Real.cos (5 * Real.pi * x)
  have hd : ∀ x : ℝ, HasDerivAt G ((4 * Real.pi * Real.cos (2 * Real.pi * x) +
      20 * Real.pi * Real.cos (4 * Real.pi * x)) * Real.sin (Real.pi * x)) x := fun x ↦ by
    have s2 := sin_sub_sin_pi 2 x; have s4 := sin_sub_sin_pi 4 x; norm_num at s2 s4
    refine (((hd_cos Real.pi x).const_mul 2).add
      ((hd_cos (3 * Real.pi) x).const_mul (8 / 3 : ℝ)) |>.sub
      ((hd_cos (5 * Real.pi) x).const_mul 2)).congr_deriv ?_
    calc _ = 2 * Real.pi * (Real.sin (3 * Real.pi * x) - Real.sin (Real.pi * x)) +
          10 * Real.pi * (Real.sin (5 * Real.pi * x) - Real.sin (3 * Real.pi * x)) := by ring
      _ = _ := by rw [s2, s4]; ring
  have hG0 : G 0 = 8 / 3 := by simp only [G, mul_zero, Real.cos_zero]; ring
  have hGh : G (1 / 2) = 0 := by
    dsimp only [G]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      show 3 * Real.pi * (1 / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
      show 5 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi + Real.pi / 2 by ring, Real.cos_add,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi,
      Real.cos_pi_div_two]; ring
  have hG1 : G 1 = -(8 / 3 : ℝ) := by
    dsimp only [G]; rw [mul_one, mul_one, mul_one, show 3 * Real.pi = 2 * Real.pi + Real.pi by ring,
      show 5 * Real.pi = 2 * Real.pi + (2 * Real.pi + Real.pi) by ring, Real.cos_add, Real.cos_add,
      Real.sin_add, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi]; ring
  exact integral_cellX_of_hasDeriv hd (by fun_prop)
    (by rw [hGh, hG0]; norm_num) (by rw [hG1, hGh]; norm_num) i

private theorem integral_beta_w0_phi2 :
    (∫ x in (P2.Omega : Set Domain2D),
      (P2.beta x ⬝ᵥ grad2 (w0 : W1p2 P2.Omega) x) * val2 (phi2 : W1p2 P2.Omega) x) =
      -(8 / 3 : ℝ) := by
  have hdw0 : ∀ z : Domain2D, _root_.gradient w0Fun z 0 =
      (4 * Real.pi * Real.cos (2 * Real.pi * z 0) + 20 * Real.pi * Real.cos (4 * Real.pi * z 0)) *
        Real.sin (Real.pi * z 1) := fun z ↦ by
    have hd : ∀ t, HasDerivAt
        (fun s ↦ 2 * Real.sin (2 * Real.pi * s) + 5 * Real.sin (4 * Real.pi * s))
        (4 * Real.pi * Real.cos (2 * Real.pi * t) + 20 * Real.pi * Real.cos (4 * Real.pi * t)) t :=
      fun t ↦ (((hd_sin (2 * Real.pi) t).const_mul 2).add
        ((hd_sin (4 * Real.pi) t).const_mul 5)).congr_deriv (by ring)
    exact congrArg (fun v : Domain2D ↦ v 0) (grad_sep hd (hd_sin Real.pi) contDiff_w0Fun z)
  have heq : (∫ x in P2.Omega, (P2.beta x ⬝ᵥ grad2 (w0 : W1p2 P2.Omega) x) *
      val2 (phi2 : W1p2 P2.Omega) x) =
      ∫ x in P2.Omega, _root_.gradient w0Fun x 0 * examplePhiFun x := by
    refine integral_congr_ae ?_; filter_upwards [gradient_w0_ae, value_phi2_ae] with x hgx hvx
    rw [P2_beta, hgx, hvx, dot_e0]
  have hcont : Continuous fun x : Domain2D ↦ _root_.gradient w0Fun x 0 * examplePhiFun x :=
    ((PiLp.continuous_apply 2 _ 0).comp ((InnerProductSpace.toDual ℝ Domain2D).symm.continuous.comp
      (contDiff_w0Fun.continuous_fderiv one_ne_zero))).mul contDiff_examplePhiFun.continuous
  have hcell : ∀ i : Fin 4, (∫ x in (coarseCell i : Set Domain2D),
      _root_.gradient w0Fun x 0 * examplePhiFun x) = -(2 / 3 : ℝ) := fun i ↦ by
    have hint : IntegrableOn (fun x ↦ _root_.gradient w0Fun x 0 * examplePhiFun x)
        {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} volume := by
      rw [← coarseCell_eq_rect i]; exact integrableOn_coarseCell_continuous i hcont
    rw [coarseCell_eq_rect i, setIntegral_rect_eq_iterated (cellXInterval i) (cellYInterval i) hint]
    have hinner : ∀ x : ℝ, (∫ y in cellYInterval i,
        _root_.gradient w0Fun (pairEquiv2D (x, y)) 0 * examplePhiFun (pairEquiv2D (x, y))) =
        ((4 * Real.pi * Real.cos (2 * Real.pi * x) + 20 * Real.pi * Real.cos (4 * Real.pi * x)) *
          Real.sin (Real.pi * x)) * (1 / 4 : ℝ) := fun x ↦ by
      have hsplit : (∫ y in cellYInterval i, _root_.gradient w0Fun (pairEquiv2D (x, y)) 0 *
          examplePhiFun (pairEquiv2D (x, y))) = ((4 * Real.pi * Real.cos (2 * Real.pi * x) +
            20 * Real.pi * Real.cos (4 * Real.pi * x)) * Real.sin (Real.pi * x)) *
          ∫ y in cellYInterval i, Real.sin (Real.pi * y) ^ 2 := by
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [hdw0, examplePhiFun_apply]
        simp only [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]; ring
      rw [hsplit, integral_cellY_sin_sq i]
    simp_rw [hinner, integral_mul_const, integral_cellX_dw0_phi i]; norm_num
  rw [heq, LocalSpectralSystem.integral_eq_sum_cell (G := G2) (integrableOn_P2_continuous hcont)]
  change (∑ i : Fin 4, ∫ x in coarseCell i, _root_.gradient w0Fun x 0 * examplePhiFun x) = -(8 / 3)
  simp only [hcell, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num

/-- Counterexample on `(0, 1)²` refuting the projection energy identity
`a(ũ, ũ) = (f, ũ)` when `u = φ + w₀` has `w₀ ∈ V_aux⊥` with `⟨β · ∇w₀, φ⟩ = -8 / 3 ≠ 0`. -/
theorem erratum_theorem41_projection_identity_counterexample :
    ∃ (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) (S : LocalSpectralSystem P G)
      (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))),
      let u := P.weakSolution f
      let u_tilde := S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u
      P.energyNorm u_tilde ^ 2 ≠
        ∫ x in P.Omega,
          f x * TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x := by
  let f : Lp ℝ 2 (volume.restrict (P2.Omega : Set Domain2D)) := memLp_fFun.toLp fFun
  have hf_ae : (f : Domain2D → ℝ) =ᵐ[volume.restrict P2.Omega] fFun := memLp_fFun.coeFn_toLp
  refine ⟨P2, G2, S2, f, ?_⟩
  have hu_eq : P2.weakSolution f = phi2 + w0 := weakSolution_eq_phi2_add_w0 f hf_ae
  have hut_eq :
      S2.energyProjection (fun i j ↦ S2.globalMultiscaleBasis i j) (P2.weakSolution f) = phi2 := by
    rw [hu_eq]
    refine S2.eq_energyProjection _ (phi2 + w0) phi2_mem_globalMultiscaleSubmodule fun w hw ↦ ?_
    have hw0_orth : P2.diffBilin w0 w = 0 := by
      rw [P2.diffBilin_comm]
      exact S2.diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule S2.globalMultiscaleBasis_spec
        hw w0_mem_auxKernel
    rw [P2.diffBilin_add_left, hw0_orth, add_zero]
  dsimp only; rw [hut_eq]
  have hweak := P2.weakSolution_spec f phi2
  have hdiff_w0 : P2.diffBilin w0 phi2 = 0 := by
    rw [P2.diffBilin_comm]
    exact S2.diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule S2.globalMultiscaleBasis_spec
      phi2_mem_globalMultiscaleSubmodule w0_mem_auxKernel
  rw [hu_eq, P2.convDiffBilin_add_left, P2.convDiffBilin_self_eq_diffBilin, ← P2.energyNorm_sq,
    P2.convDiffBilin_eq_diffBilin_add, hdiff_w0, zero_add, integral_beta_w0_phi2] at hweak
  linarith [hweak]

end Theorem41Counterexample

section Remark31Counterexample

/-- Counterexample on `(0, 1)²` demonstrating that the unnormalized saddle-point constraint
`s(ψ - φ_j^{(i)}, q) = 0` written in Remark 3.1 (`paper2.tex:199`) is inconsistent with
`φ_j^{(i)}`-orthogonality `s(ψ, φ_j^{(i)}) = 1` when `s_i(φ_j^{(i)}, φ_j^{(i)}) ≠ 1`. -/
theorem erratum_remark31_unnormalized_saddlePoint_counterexample :
    ∃ (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) (S : LocalSpectralSystem P G)
      (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ),
      let ψ := S.localMultiscaleBasis i j m
      S.IsLocalMultiscaleBasis i j m ψ ∧
      ¬ (∀ q ∈ S.localAuxSubmoduleOversample i m,
        S.globalSBilin
          (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2) - S.eigenfunL2 i j) q = 0) := by
  let P := sqPDE 100 (by norm_num)
  let G := sqMesh 100 (by norm_num)
  let S := sqSystem 100 (by norm_num)
  let i0 : Fin G.numCoarse := ⟨0, show 0 < G.numCoarse by change 0 < 4; norm_num⟩
  let j0 : Fin (S.numModes i0) := ⟨0, S.hnumModes_pos i0⟩
  let ψ := S.localMultiscaleBasis i0 j0 1
  refine ⟨P, G, S, i0, j0, 1, S.localMultiscaleBasis_spec i0 j0 1, fun h_unn ↦ ?_⟩
  have hmem : S.eigenfunL2 i0 j0 ∈ S.localAuxSubmoduleOversample i0 1 :=
    S.eigenfun_mem_localAuxSubmoduleOversample
      (LocalSpectralSystem.cell_mem_oversampleCells_self (G := G) i0 1) j0
  have hzero := h_unn (S.eigenfunL2 i0 j0) hmem
  rw [S.globalSBilin_sub_left] at hzero
  simp only [S.globalSBilin_eigenfunL2_eq_localSBilin] at hzero
  have horth : S.localSBilin i0 (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 i0 j0) = 1 := by
    rw [← S.globalSBilin_eigenfunL2_eq_localSBilin]
    exact (S.isPhiOrthogonal_iff.mp
      (S.isLocalMultiscaleBasis_iff.mp (S.localMultiscaleBasis_spec i0 j0 1)).2.1).1
  have hself : S.localSBilin i0 (S.eigenfunL2 i0 j0) (S.eigenfunL2 i0 j0) =
      40000 * ∫ x in (coarseCell 0 : Set Domain2D), examplePhiFun x ^ 2 := by
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    have hval : TauCeti.W1p.value (S.eigenfun i0 j0) =ᵐ[volume.restrict (G.cell i0)]
        examplePhiFun := value_examplePhi_restrict_ae 0
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hval] with x hx
    rw [sqMesh_meshSize, sqPDE_kappa, sqPDE_beta, hx, norm_smul_e0 (by norm_num),
      show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num]
    ring
  have hlb := integral_examplePhiFun_sq_ge_on_cell 0
  linarith

end Remark31Counterexample

end Papers.arxiv_2203_16035
