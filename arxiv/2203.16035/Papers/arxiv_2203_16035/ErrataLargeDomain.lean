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

public import Papers.arxiv_2203_16035.Theorem41
public import Papers.arxiv_2203_16035.WitnessDomain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Large-Domain Counterexample to Omitted Poincaré Factor in Theorem 4.1 Proof

Counterexample on `Ω = (0, 10)²` (`H = 5`, `κ = 1`, `β = e₀`, `C_P = 10`) refuting both
Poincaré-free intermediate bounds on `‖ũ‖_s` claimed in the proof of Theorem 4.1
(`paper2.tex:699, 708`).

## Main declarations

* `Papers.arxiv_2203_16035.erratum_theorem41_poincare_omission_counterexample`: exhibits
  `(P, G, S)` and forcing `f ∈ L²(Ω)` with `u = ũ = φ ∈ V_glo` strictly violating both bounds.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_16035
open MeasureTheory Set TopologicalSpace TauCeti
open Real (sin cos)
open scoped Distributions Gradient InnerProductSpace

section TenSquareAndCells

private theorem cont_coord (k : Fin 2) : Continuous fun x : Domain2D ↦ x k :=
  PiLp.continuous_apply 2 _ k
private def tenE0 : Domain2D := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
private theorem norm_tenE0 : ‖tenE0‖ = 1 := by simp [tenE0, PiLp.norm_single]
private theorem inner_tenE0 (v : Domain2D) : ⟪tenE0, v⟫_ℝ = v 0 := by
  simp [tenE0, PiLp.inner_apply, PiLp.single_apply]
private theorem dot_tenE0 (v : Domain2D) : tenE0 ⬝ᵥ v = v 0 := by
  simp [tenE0, dotProduct, PiLp.single_apply]
private def tenSquare : Opens Domain2D where
  carrier := {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 10 ∧ x 1 ∈ Ioo (0 : ℝ) 10}
  is_open' := (isOpen_Ioo.preimage (cont_coord 0)).inter (isOpen_Ioo.preimage (cont_coord 1))
local notation "tenS" => (tenSquare : Set Domain2D)
private theorem tenSquare_subset_ball : tenS ⊆ Metric.closedBall (0 : Domain2D) 15 :=
  fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (15 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    nlinarith [norm_nonneg x]
private theorem integrableOn_tenSquare_cont {g : Domain2D → ℝ} (hg : Continuous g) :
    IntegrableOn g tenS volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 15)).mono_set tenSquare_subset_ball
private theorem memLp_tenSquare_cont {g : Domain2D → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict tenS) := by
  have : IsFiniteMeasure (volume.restrict tenS) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono tenSquare_subset_ball).trans_lt
      (isCompact_closedBall (0 : Domain2D) 15).measure_lt_top⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Domain2D) 15).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem tenSquare.isOpen.measurableSet] with x hx
        exact hC x (tenSquare_subset_ball hx))
private theorem unitE0_tenSquare_div_free (φ : 𝓓(tenSquare, ℝ)) :
    ∫ x in tenS, ⟪tenE0, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ = 0 := by
  have hi : IntegrableOn (fun x : Domain2D ↦ _root_.gradient (φ : Domain2D → ℝ) x 0)
      tenS volume :=
    integrableOn_tenSquare_cont ((cont_coord 0).comp (continuous_gradient_testFunction φ))
  rw [show (∫ x in tenS, ⟪tenE0, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ) =
      ∫ x in tenS, _root_.gradient (φ : Domain2D → ℝ) x 0 from
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ inner_tenE0 _)]
  change (∫ x in {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 10 ∧ x 1 ∈ Ioo (0 : ℝ) 10}, _) = 0
  rw [setIntegral_rect_eq_iterated_symm (Ioo 0 10) (Ioo 0 10) hi]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_); simp only [Pi.zero_apply]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_coord0 (φ.contDiff.of_le (by simp)) y t)
      (((cont_coord 0).comp ((continuous_gradient_testFunction φ).comp
        (continuous_pair_coord0 y))).intervalIntegrable 0 10),
    testFunction_eq_zero_of_notMem φ (fun h ↦ lt_irrefl (10 : ℝ)
      (by simpa [pairEquiv2D_apply_zero] using h.1.2)),
    testFunction_eq_zero_of_notMem φ (fun h ↦ lt_irrefl (0 : ℝ)
      (by simpa [pairEquiv2D_apply_zero] using h.1.1)), sub_self]
private theorem tenSquare_poincare (v : H10 tenSquare) :
    ‖W1p.value (v : W1p volume tenSquare 2)‖ ≤
      10 * ‖W1p.gradient (v : W1p volume tenSquare 2)‖ := by
  have hslab : ∀ x ∈ tenS, x (0 : Fin 2) ∈ Icc (0 : ℝ) 10 := fun _ hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩
  simpa only [sub_zero] using W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab v.2
private def tenLeftX : Fin 4 → ℝ | 0 => 0 | 1 => 5 | 2 => 0 | 3 => 5
private def tenLeftY : Fin 4 → ℝ | 0 => 0 | 1 => 0 | 2 => 5 | 3 => 5
private theorem tenLeftX_cases (i : Fin 4) : tenLeftX i = 0 ∨ tenLeftX i = 5 := by
  fin_cases i <;> simp [tenLeftX]
private theorem tenLeftY_cases (i : Fin 4) : tenLeftY i = 0 ∨ tenLeftY i = 5 := by
  fin_cases i <;> simp [tenLeftY]
private def tenCell (i : Fin 4) : Opens Domain2D where
  carrier := {x : Domain2D |
    x 0 ∈ Ioo (tenLeftX i) (tenLeftX i + 5) ∧ x 1 ∈ Ioo (tenLeftY i) (tenLeftY i + 5)}
  is_open' := (isOpen_Ioo.preimage (cont_coord 0)).inter (isOpen_Ioo.preimage (cont_coord 1))
private theorem tenCell_le_tenSquare (i : Fin 4) : tenCell i ≤ tenSquare := fun _ hx ↦ by
  fin_cases i <;> simp only [tenCell, Opens.mem_mk, Set.mem_ofPred_eq, tenLeftX, tenLeftY,
    mem_Ioo] at hx <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private theorem tenCell_disjoint :
    Pairwise fun i j : Fin 4 ↦ Disjoint (tenCell i : Set Domain2D) (tenCell j : Set Domain2D) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  fin_cases i <;> fin_cases j <;> first | exact hij rfl |
    (simp only [tenCell, SetLike.mem_coe, Opens.mem_mk, Set.mem_ofPred_eq, tenLeftX, tenLeftY,
      mem_Ioo] at hxi hxj; linarith)
private theorem tenCell_cover :
    volume (tenS \ ⋃ i : Fin 4, (tenCell i : Set Domain2D)) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (volume_coord0_eq_zero 5)
    (volume_coord1_eq_zero 5))
  intro x ⟨hxO, hxU⟩; by_contra hnot; simp only [mem_union, Set.mem_ofPred_eq, not_or] at hnot
  rcases lt_or_gt_of_ne hnot.1 with hx0 | hx0 <;> rcases lt_or_gt_of_ne hnot.2 with hx1 | hx1
  · exact hxU (mem_iUnion.mpr ⟨0, by simpa [tenCell, tenLeftX, tenLeftY] using
      ⟨⟨hxO.1.1, hx0⟩, ⟨hxO.2.1, hx1⟩⟩⟩)
  · exact hxU (mem_iUnion.mpr ⟨2, by simpa [tenCell, tenLeftX, tenLeftY] using
      ⟨⟨hxO.1.1, hx0⟩, ⟨hx1, by linarith [hxO.2.2]⟩⟩⟩)
  · exact hxU (mem_iUnion.mpr ⟨1, by simpa [tenCell, tenLeftX, tenLeftY] using
      ⟨⟨hx0, by linarith [hxO.1.2]⟩, ⟨hxO.2.1, hx1⟩⟩⟩)
  · exact hxU (mem_iUnion.mpr ⟨3, by simpa [tenCell, tenLeftX, tenLeftY] using
      ⟨⟨hx0, by linarith [hxO.1.2]⟩, ⟨hx1, by linarith [hxO.2.2]⟩⟩⟩)
private theorem integrableOn_tenCell_cont (i : Fin 4) {g : Domain2D → ℝ} (hg : Continuous g) :
    IntegrableOn g (tenCell i : Set Domain2D) volume :=
  (integrableOn_tenSquare_cont hg).mono_set (tenCell_le_tenSquare i)

end TenSquareAndCells

section TenPhiAndSpectral

local notation "tenS" => (tenSquare : Set Domain2D)
local notation "tenC(" i ")" => (tenCell i : Set Domain2D)
local notation "Wsq" => W1p volume tenSquare 2
private def tenPhiFun (x : Domain2D) : ℝ :=
  sin (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1)
private def tenPhiGrad (x : Domain2D) : Domain2D := WithLp.toLp 2
  ![Real.pi / 10 * cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1),
    Real.pi / 10 * sin (Real.pi / 10 * x 0) * cos (Real.pi / 10 * x 1)]
private theorem tenPhiGrad_zero (x : Domain2D) :
    tenPhiGrad x 0 = Real.pi / 10 * cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1) := rfl
private theorem tenPhiGrad_one (x : Domain2D) :
    tenPhiGrad x 1 = Real.pi / 10 * sin (Real.pi / 10 * x 0) * cos (Real.pi / 10 * x 1) := rfl
private theorem contDiff_tenPhiFun : ContDiff ℝ 1 tenPhiFun :=
  ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le le_top))).mul
  ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.of_le le_top)))
private theorem gradient_tenPhiFun (x : Domain2D) : _root_.gradient tenPhiFun x = tenPhiGrad x := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hk (k : Fin 2) : HasFDerivAt (fun z : Domain2D ↦ sin (Real.pi / 10 * z k))
      ((cos (Real.pi / 10 * x k) * (Real.pi / 10)) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
    have hl : HasFDerivAt (fun z : Domain2D ↦ Real.pi / 10 * z k)
        ((Real.pi / 10) • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul (Real.pi / 10)
    simpa [Function.comp_def, smul_smul, mul_comm] using
      (Real.hasDerivAt_sin (Real.pi / 10 * x k)).comp_hasFDerivAt x hl
  have hfd : HasFDerivAt tenPhiFun (sin (Real.pi / 10 * x 0) • ((cos (Real.pi / 10 * x 1) *
      (Real.pi / 10)) • p1) + sin (Real.pi / 10 * x 1) • ((cos (Real.pi / 10 * x 0) *
        (Real.pi / 10)) • p0)) x := (hk 0).mul (hk 1)
  rw [_root_.gradient, hfd.fderiv]; apply ext_inner_right ℝ; intro y
  rw [InnerProductSpace.toDual_symm_apply]; simp only [add_apply, smul_apply, smul_eq_mul, p0, p1,
    EuclideanSpace.coe_proj, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    tenPhiGrad_zero, tenPhiGrad_one]; ring
private theorem tenPhiRaw_exists : ∃ u : Wsq,
    W1p.value u =ᵐ[volume.restrict tenSquare] tenPhiFun ∧
    W1p.gradient u =ᵐ[volume.restrict tenSquare] tenPhiGrad := by
  obtain ⟨u, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := tenSquare) (p := 2) isOpen_univ contDiff_tenPhiFun.contDiffOn
    (isCompact_closedBall 0 15) tenSquare_subset_ball (Set.subset_univ _)
  exact ⟨u, hv, by filter_upwards [hg] with x hx; rw [hx, gradient_tenPhiFun]⟩
private def tenPhiRaw : Wsq := tenPhiRaw_exists.choose
private theorem value_tenPhiRaw_ae :
    W1p.value tenPhiRaw =ᵐ[volume.restrict tenSquare] tenPhiFun := tenPhiRaw_exists.choose_spec.1
private theorem gradient_tenPhiRaw_ae :
    W1p.gradient tenPhiRaw =ᵐ[volume.restrict tenSquare] tenPhiGrad :=
  tenPhiRaw_exists.choose_spec.2
private theorem tenPhiFun_frontier_zero {x : Domain2D}
    (hx : x ∈ frontier tenS) : tenPhiFun x = 0 := by
  have hC : IsClosed {z : Domain2D | 0 ≤ z 0 ∧ z 0 ≤ 10 ∧ 0 ≤ z 1 ∧ z 1 ≤ 10} :=
    (isClosed_le continuous_const (cont_coord 0)).inter ((isClosed_le (cont_coord 0)
      continuous_const).inter ((isClosed_le continuous_const (cont_coord 1)).inter
        (isClosed_le (cont_coord 1) continuous_const)))
  have hsub : tenS ⊆ {z : Domain2D | 0 ≤ z 0 ∧ z 0 ≤ 10 ∧ 0 ≤ z 1 ∧ z 1 ≤ 10} :=
    fun _ h ↦ ⟨h.1.1.le, h.1.2.le, h.2.1.le, h.2.2.le⟩
  have hcl := closure_minimal hsub hC hx.1
  have hno : x ∉ tenS := fun h ↦ hx.2 (mem_interior_iff_mem_nhds.mpr (tenSquare.isOpen.mem_nhds h))
  have hcase : x 0 = 0 ∨ x 0 = 10 ∨ x 1 = 0 ∨ x 1 = 10 := by
    by_contra hnot; push Not at hnot
    exact hno ⟨⟨lt_of_le_of_ne hcl.1 (Ne.symm hnot.1), lt_of_le_of_ne hcl.2.1 hnot.2.1⟩,
      ⟨lt_of_le_of_ne hcl.2.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hcl.2.2.2 hnot.2.2.2⟩⟩
  rcases hcase with h | h | h | h <;> simp [tenPhiFun, h, Real.sin_zero, Real.sin_pi]
private def tenPhi : H10 tenSquare :=
  ⟨tenPhiRaw, W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    ((isCompact_closedBall (0 : Domain2D) 15).isBounded.subset tenSquare_subset_ball)
    contDiff_tenPhiFun.continuous.continuousOn (fun _ hx ↦ tenPhiFun_frontier_zero hx)
    value_tenPhiRaw_ae⟩
local notation "φw" => (tenPhi : W1p volume tenSquare 2)
local notation "toW1p" => W1p.ofTestFunctionₗ volume tenSquare 2
local notation "resC(" i ")" => W1p.restrictL (mu := volume) (p := 2) (tenCell_le_tenSquare i)
private theorem value_tenPhi_restrict_ae (i : Fin 4) :
    W1p.value (resC(i) φw) =ᵐ[volume.restrict (tenCell i)] tenPhiFun :=
  (W1p.value_restrictL_ae (tenCell_le_tenSquare i) _).trans
    (ae_restrict_of_ae_restrict_of_subset (tenCell_le_tenSquare i) value_tenPhiRaw_ae)
private theorem gradient_tenPhi_restrict_ae (i : Fin 4) :
    W1p.gradient (resC(i) φw) =ᵐ[volume.restrict (tenCell i)] tenPhiGrad :=
  (W1p.gradient_restrictL_ae (tenCell_le_tenSquare i) _).trans
    (ae_restrict_of_ae_restrict_of_subset (tenCell_le_tenSquare i) gradient_tenPhiRaw_ae)
private theorem value_res_test_ae (i : Fin 4) (ψ : 𝓓(tenSquare, ℝ)) :
    W1p.value (resC(i) (toW1p ψ)) =ᵐ[volume.restrict (tenCell i)] (ψ : Domain2D → ℝ) :=
  (W1p.value_restrictL_ae (tenCell_le_tenSquare i) _).trans
    (ae_restrict_of_ae_restrict_of_subset (tenCell_le_tenSquare i) (W1p.value_ofTestFunctionₗ_ae ψ))
private theorem grad_res_test_ae (i : Fin 4) (ψ : 𝓓(tenSquare, ℝ)) :
    W1p.gradient (resC(i) (toW1p ψ)) =ᵐ[volume.restrict (tenCell i)]
      _root_.gradient (ψ : Domain2D → ℝ) := by
  refine (W1p.gradient_restrictL_ae (tenCell_le_tenSquare i) _).trans
    (ae_restrict_of_ae_restrict_of_subset (tenCell_le_tenSquare i) ?_)
  rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 ψ
private theorem cos_ten_test_zero (ψ : 𝓓(tenSquare, ℝ)) {t : ℝ} (ht : t = 0 ∨ t = 5)
    (f : ℝ → Domain2D) (hf0 : f 0 ∉ tenS) (hf10 : f 10 ∉ tenS) :
    cos (Real.pi / 10 * t) * (ψ : Domain2D → ℝ) (f t) = 0 ∧
      cos (Real.pi / 10 * (t + 5)) * (ψ : Domain2D → ℝ) (f (t + 5)) = 0 := by
  have h5 : cos (Real.pi / 10 * 5) = 0 := by
    rw [show Real.pi / 10 * 5 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rcases ht with rfl | rfl
  · exact ⟨by rw [testFunction_eq_zero_of_notMem ψ hf0, mul_zero], by rw [zero_add, h5, zero_mul]⟩
  · exact ⟨by rw [h5, zero_mul],
      by rw [show (5 : ℝ) + 5 = 10 by norm_num, testFunction_eq_zero_of_notMem ψ hf10, mul_zero]⟩
private theorem ten_ibp_1d (a c : ℝ) {v v' : ℝ → ℝ} (hv_cont : Continuous v)
    (hv'_cont : Continuous v') (hv_deriv : ∀ t, HasDerivAt v (v' t) t)
    (hba : cos (Real.pi / 10 * a) * v a = 0)
    (hbb : cos (Real.pi / 10 * (a + 5)) * v (a + 5) = 0) :
    (∫ t in Ioo a (a + 5), (Real.pi / 10 * cos (Real.pi / 10 * t) * c) * v' t) =
      (Real.pi / 10) ^ 2 * ∫ t in Ioo a (a + 5), (sin (Real.pi / 10 * t) * c) * v t := by
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 5)]
  let u : ℝ → ℝ := fun t ↦ Real.pi / 10 * cos (Real.pi / 10 * t) * c
  let u' : ℝ → ℝ := fun t ↦ -((Real.pi / 10) ^ 2 * sin (Real.pi / 10 * t) * c)
  have hu_d : ∀ t, HasDerivAt u (u' t) t := fun t ↦ ((((Real.hasDerivAt_cos (Real.pi / 10 * t)).comp
    t ((hasDerivAt_id t).const_mul (Real.pi / 10))).const_mul (Real.pi / 10)).mul_const
    c).congr_deriv (by dsimp [u']; ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := a) (b := a + 5)
    (by dsimp [u]; fun_prop) hv_cont.continuousOn (fun t _ ↦ hu_d t) (fun t _ ↦ hv_deriv t)
    ((by dsimp [u']; fun_prop : Continuous u').intervalIntegrable a (a + 5))
    (hv'_cont.intervalIntegrable a (a + 5))
  have hbd (t : ℝ) (ht : cos (Real.pi / 10 * t) * v t = 0) : u t * v t = 0 := by
    dsimp [u]; rw [mul_assoc, mul_comm c _, ← mul_assoc _ _ c, mul_assoc (Real.pi / 10), ht]; simp
  have hr : (∫ t in a..(a + 5), u' t * v t) =
      -((Real.pi / 10) ^ 2 * ∫ t in a..(a + 5), (sin (Real.pi / 10 * t) * c) * v t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [u']; ring
  change (∫ t in a..(a + 5), u t * v' t) = _
  rw [hibp, hr, hbd (a + 5) hbb, hbd a hba, sub_self, zero_sub, neg_neg]
private theorem ten_testFunction_eigen_eq (i : Fin 4) (ψ : 𝓓(tenSquare, ℝ)) :
    (∫ x in tenCell i, ⟪tenPhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ) =
      (Real.pi ^ 2 / 2) * (∫ x in tenCell i, 25⁻¹ * tenPhiFun x * (ψ : Domain2D → ℝ) x) := by
  have hi0 : IntegrableOn (fun x ↦ tenPhiGrad x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0)
      tenC(i) volume := integrableOn_tenCell_cont i
    ((by simp_rw [tenPhiGrad_zero]; fun_prop : Continuous fun x ↦ tenPhiGrad x 0).mul
      ((cont_coord 0).comp (continuous_gradient_testFunction ψ)))
  have hi1 : IntegrableOn (fun x ↦ tenPhiGrad x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1)
      tenC(i) volume := integrableOn_tenCell_cont i
    ((by simp_rw [tenPhiGrad_one]; fun_prop : Continuous fun x ↦ tenPhiGrad x 1).mul
      ((cont_coord 1).comp (continuous_gradient_testFunction ψ)))
  have hip : IntegrableOn (fun x ↦ tenPhiFun x * (ψ : Domain2D → ℝ) x) tenC(i) volume :=
    integrableOn_tenCell_cont i (contDiff_tenPhiFun.continuous.mul ψ.contDiff.continuous)
  have hcell : tenC(i) = {x : Domain2D |
      x 0 ∈ Ioo (tenLeftX i) (tenLeftX i + 5) ∧ x 1 ∈ Ioo (tenLeftY i) (tenLeftY i + 5)} := rfl
  have h0_eq : (∫ x in tenCell i, tenPhiGrad x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) =
      (Real.pi / 10) ^ 2 * ∫ x in tenCell i, tenPhiFun x * (ψ : Domain2D → ℝ) x := by
    rw [hcell]; rw [hcell] at hi0 hip; rw [setIntegral_rect_eq_iterated_symm _ _ hi0,
      setIntegral_rect_eq_iterated_symm _ _ hip, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun y _ ↦ ?_
    obtain ⟨hba, hbb⟩ := cos_ten_test_zero ψ (tenLeftX_cases i) (fun t ↦ pairEquiv2D (t, y))
      (fun h ↦ lt_irrefl 0 (by simpa [pairEquiv2D_apply_zero] using h.1.1))
      (fun h ↦ lt_irrefl 10 (by simpa [pairEquiv2D_apply_zero] using h.1.2))
    simpa only [Function.comp_apply, tenPhiGrad_zero, tenPhiFun, pairEquiv2D_apply_zero,
      pairEquiv2D_apply_one] using ten_ibp_1d (tenLeftX i) (sin (Real.pi / 10 * y))
        (ψ.contDiff.continuous.comp (continuous_pair_coord0 y)) ((cont_coord 0).comp
          ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord0 y)))
        (fun t ↦ hasDerivAt_coord0 (ψ.contDiff.of_le (by simp)) y t) hba hbb
  have h1_eq : (∫ x in tenCell i, tenPhiGrad x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) =
      (Real.pi / 10) ^ 2 * ∫ x in tenCell i, tenPhiFun x * (ψ : Domain2D → ℝ) x := by
    rw [hcell]; rw [hcell] at hi1 hip; rw [setIntegral_rect_eq_iterated _ _ hi1,
      setIntegral_rect_eq_iterated _ _ hip, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ ↦ ?_
    obtain ⟨hba, hbb⟩ := cos_ten_test_zero ψ (tenLeftY_cases i) (fun t ↦ pairEquiv2D (x, t))
      (fun h ↦ lt_irrefl 0 (by simpa [pairEquiv2D_apply_one] using h.2.1))
      (fun h ↦ lt_irrefl 10 (by simpa [pairEquiv2D_apply_one] using h.2.2))
    have hibp := ten_ibp_1d (tenLeftY i) (sin (Real.pi / 10 * x))
      (ψ.contDiff.continuous.comp (continuous_pair_coord1 x)) ((cont_coord 1).comp
        ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord1 x)))
      (fun t ↦ hasDerivAt_coord1 (ψ.contDiff.of_le (by simp)) x t) hba hbb
    simp_rw [show ∀ y, tenPhiGrad (pairEquiv2D (x, y)) 1 = Real.pi / 10 *
        cos (Real.pi / 10 * y) * sin (Real.pi / 10 * x) from fun y ↦ by
      simp only [tenPhiGrad_one, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]; ring]
    simp_rw [show ∀ y, tenPhiFun (pairEquiv2D (x, y)) = sin (Real.pi / 10 * y) *
        sin (Real.pi / 10 * x) from fun y ↦ by
      simp only [tenPhiFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]; ring]
    exact hibp
  rw [show (∫ x in tenCell i, ⟪tenPhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ) =
      (∫ x in tenCell i, tenPhiGrad x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) +
      (∫ x in tenCell i, tenPhiGrad x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) from by
    rw [← integral_add hi0 hi1]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring)]
  rw [h0_eq, h1_eq, show (∫ x in tenC(i), 25⁻¹ * tenPhiFun x * (ψ : Domain2D → ℝ) x) =
      25⁻¹ * ∫ x in tenC(i), tenPhiFun x * (ψ : Domain2D → ℝ) x from by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      ring)]; ring
private theorem ten_testFunction_h10_eigen_eq (i : Fin 4) (ψ : 𝓓(tenSquare, ℝ)) :
    (∫ x in tenCell i, W1p.gradient (resC(i) φw) x ⬝ᵥ W1p.gradient (resC(i) (toW1p ψ)) x) =
    (Real.pi ^ 2 / 2) * (∫ x in tenCell i, 25⁻¹ * W1p.value (resC(i) φw) x *
      W1p.value (resC(i) (toW1p ψ)) x) := by
  have hl : (∫ x in tenCell i, W1p.gradient (resC(i) φw) x ⬝ᵥ
        W1p.gradient (resC(i) (toW1p ψ)) x) =
      ∫ x in tenCell i, ⟪tenPhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_; filter_upwards [gradient_tenPhi_restrict_ae i,
      grad_res_test_ae i ψ] with x ha hb
    rw [ha, hb]; simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two]; ring
  have hr : (∫ x in tenCell i, 25⁻¹ * W1p.value (resC(i) φw) x *
        W1p.value (resC(i) (toW1p ψ)) x) =
      ∫ x in tenCell i, 25⁻¹ * tenPhiFun x * (ψ : Domain2D → ℝ) x := by
    refine integral_congr_ae ?_; filter_upwards [value_tenPhi_restrict_ae i,
      value_res_test_ae i ψ] with x ha hb
    exact congrArg₂ (fun a b ↦ 25⁻¹ * a * b) ha hb
  rw [hl, hr]; exact ten_testFunction_eigen_eq i ψ
private theorem ten_h10_eigen_eq (i : Fin 4) (w : H10 tenSquare) :
    (∫ x in tenCell i, W1p.gradient (resC(i) φw) x ⬝ᵥ W1p.gradient (resC(i) (w : Wsq)) x) =
    (Real.pi ^ 2 / 2) * (∫ x in tenCell i,
      25⁻¹ * W1p.value (resC(i) φw) x * W1p.value (resC(i) (w : Wsq)) x) := by
  let resL := resC(i); let φres := resL φw
  let lhs (u : Wsq) : ℝ := ⟪W1p.gradient φres, W1p.gradient (resL u)⟫_ℝ
  let rhs (u : Wsq) : ℝ := (Real.pi ^ 2 / 2) * 25⁻¹ * ⟪W1p.value φres, W1p.value (resL u)⟫_ℝ
  have hgrad_c : Continuous (fun u ↦ W1p.gradient (resL u)) := by
    have h : Continuous (fun u ↦ W1p.gradientL (resL u)) :=
      W1p.gradientL.continuous.comp resL.continuous
    simpa only [W1p.gradientL_apply] using h
  have hval_c : Continuous (fun u ↦ W1p.value (resL u)) := by
    have h : Continuous (fun u ↦ W1p.valueL (resL u)) := W1p.valueL.continuous.comp resL.continuous
    simpa only [W1p.valueL_apply] using h
  have h_closed : IsClosed {u : Wsq | lhs u = rhs u} := isClosed_eq
    (continuous_const.inner hgrad_c) (continuous_const.mul (continuous_const.inner hval_c))
  have h_lhs : ∀ u, lhs u = ∫ x in tenCell i, W1p.gradient φres x ⬝ᵥ W1p.gradient (resL u) x := by
    intro u
    dsimp only [lhs]
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have h_rhs : ∀ u, rhs u = (Real.pi ^ 2 / 2) * ∫ x in tenCell i,
      25⁻¹ * W1p.value φres x * W1p.value (resL u) x := fun u ↦ by
    dsimp [rhs]; rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  have htest : ∀ ψ : 𝓓(tenSquare, ℝ), toW1p ψ ∈ {u : Wsq | lhs u = rhs u} := fun ψ ↦ by
    rw [Set.mem_ofPred_eq, h_lhs, h_rhs]; exact ten_testFunction_h10_eigen_eq i ψ
  have hmem := w1p0Submodule_subset_of_isClosed h_closed htest w.2
  rw [Set.mem_ofPred_eq, h_lhs, h_rhs] at hmem; exact hmem
private theorem integrableOn_tenCell_iter (i : Fin 4) {g : Domain2D → ℝ} (hg : Continuous g) :
    IntegrableOn (fun y ↦ ∫ x in Ioo (tenLeftX i) (tenLeftX i + 5), g (pairEquiv2D (x, y)))
      (Ioo (tenLeftY i) (tenLeftY i + 5)) volume := by
  have hpre : pairEquiv2D ⁻¹' tenC(i) =
      Ioo (tenLeftX i) (tenLeftX i + 5) ×ˢ Ioo (tenLeftY i) (tenLeftY i + 5) := by
    ext p; simp [tenCell, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have h' : IntegrableOn (fun p : ℝ × ℝ ↦ g (pairEquiv2D p)) (Ioo (tenLeftX i) (tenLeftX i + 5) ×ˢ
      Ioo (tenLeftY i) (tenLeftY i + 5)) (volume.prod volume) := by
    rw [← hpre]; exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
      pairEquiv2D.measurableEmbedding).mpr (integrableOn_tenCell_cont i hg)
  simp only [IntegrableOn, ← Measure.prod_restrict] at h'; exact h'.swap.integral_prod_left
private theorem ten_testFunction_cell_poincare (i : Fin 4) (ψ : 𝓓(tenSquare, ℝ)) :
    (∫ x in tenCell i, (ψ : Domain2D → ℝ) x ^ 2) ≤
      25 * ∫ x in tenCell i, ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
  have hiv : IntegrableOn (fun x : Domain2D ↦ (ψ : Domain2D → ℝ) x ^ 2) tenC(i) volume :=
    integrableOn_tenCell_cont i (ψ.contDiff.continuous.pow 2)
  have hig0 : IntegrableOn (fun x : Domain2D ↦ _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2)
      tenC(i) volume :=
    integrableOn_tenCell_cont i (((cont_coord 0).comp (continuous_gradient_testFunction ψ)).pow 2)
  have hline : ∀ y : ℝ, (∫ x in Ioo (tenLeftX i) (tenLeftX i + 5),
      (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) ^ 2) ≤ 25 * ∫ x in Ioo (tenLeftX i) (tenLeftX i + 5),
        _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0 ^ 2 := fun y ↦ by
    have hzero : (ψ : Domain2D → ℝ) (pairEquiv2D (tenLeftX i, y)) = 0 ∨
        (ψ : Domain2D → ℝ) (pairEquiv2D (tenLeftX i + 5, y)) = 0 := by
      rcases tenLeftX_cases i with hX | hX <;> rw [hX]
      · exact Or.inl (testFunction_eq_zero_of_notMem ψ fun h ↦
          lt_irrefl 0 (by simpa [pairEquiv2D_apply_zero] using h.1.1))
      · rw [show (5 : ℝ) + 5 = 10 by norm_num]; exact Or.inr (testFunction_eq_zero_of_notMem ψ
          fun h ↦ lt_irrefl 10 (by simpa [pairEquiv2D_apply_zero] using h.1.2))
    have h1d := poincare1d_interval (by linarith : tenLeftX i < tenLeftX i + 5)
      (fun t ↦ hasDerivAt_coord0 (ψ.contDiff.of_le (by simp)) y t)
      ((cont_coord 0).comp ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord0 y)))
      hzero
    rwa [show tenLeftX i + 5 - tenLeftX i = 5 by ring, show (5 : ℝ) ^ 2 = 25 by norm_num] at h1d
  have hcell : tenC(i) = {x : Domain2D |
      x 0 ∈ Ioo (tenLeftX i) (tenLeftX i + 5) ∧ x 1 ∈ Ioo (tenLeftY i) (tenLeftY i + 5)} := rfl
  have h1 : (∫ x in tenCell i, (ψ : Domain2D → ℝ) x ^ 2) ≤
      25 * ∫ x in tenCell i, _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2 := by
    rw [hcell]; rw [hcell] at hiv hig0; rw [setIntegral_rect_eq_iterated_symm _ _ hiv,
      setIntegral_rect_eq_iterated_symm _ _ hig0, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_tenCell_iter i (ψ.contDiff.continuous.pow 2))
      ((integrableOn_tenCell_iter i (((cont_coord 0).comp
        (continuous_gradient_testFunction ψ)).pow 2)).const_mul 25)
      isOpen_Ioo.measurableSet fun y _ ↦ hline y
  have h2 : (∫ x in tenCell i, _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2) ≤
      ∫ x in tenCell i, ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
    refine setIntegral_mono_on hig0 (integrableOn_tenCell_cont i
      ((continuous_gradient_testFunction ψ).norm.pow 2)) (tenCell i).isOpen.measurableSet ?_
    intro x _; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖_root_.gradient (ψ : Domain2D → ℝ) x 1‖]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
private theorem ten_h10_cell_poincare (i : Fin 4) (w : H10 tenSquare) :
    (∫ x in tenCell i, 25⁻¹ * W1p.value (resC(i) (w : Wsq)) x ^ 2) ≤
      ∫ x in tenCell i, ‖W1p.gradient (resC(i) (w : Wsq)) x‖ ^ 2 := by
  let resL := resC(i); let lhs (u : Wsq) : ℝ := 5⁻¹ * ‖W1p.value (resL u)‖
  let rhs (u : Wsq) : ℝ := ‖W1p.gradient (resL u)‖
  have hlhs_c : Continuous lhs := by
    have h : Continuous (fun u ↦ (5⁻¹ : ℝ) • ‖W1p.valueL (resL u)‖) :=
      (W1p.valueL.continuous.comp resL.continuous).norm.const_smul (5⁻¹ : ℝ)
    simpa only [lhs, smul_eq_mul, W1p.valueL_apply] using h
  have hrhs_c : Continuous rhs := by
    have h : Continuous (fun u ↦ ‖W1p.gradientL (resL u)‖) :=
      (W1p.gradientL.continuous.comp resL.continuous).norm
    simpa only [rhs, W1p.gradientL_apply] using h
  have htest : ∀ ψ : 𝓓(tenSquare, ℝ), toW1p ψ ∈ {u : Wsq | lhs u ≤ rhs u} := fun ψ ↦ by
    let r := resL (toW1p ψ)
    have hv_sq : ‖W1p.value r‖ ^ 2 = ∫ x in tenCell i, (ψ : Domain2D → ℝ) x ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      exact integral_congr_ae (by filter_upwards [value_res_test_ae i ψ] with x hx; rw [hx])
    have hg_sq : ‖W1p.gradient r‖ ^ 2 =
        ∫ x in tenCell i, ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact integral_congr_ae (by filter_upwards [grad_res_test_ae i ψ] with x hx; rw [hx])
    have hsq : (5⁻¹ * ‖W1p.value r‖) ^ 2 ≤ ‖W1p.gradient r‖ ^ 2 := by
      rw [mul_pow, hv_sq, hg_sq]; linarith [ten_testFunction_cell_poincare i ψ]
    change 5⁻¹ * ‖W1p.value r‖ ≤ ‖W1p.gradient r‖
    nlinarith [norm_nonneg (W1p.value r), norm_nonneg (W1p.gradient r)]
  have hmem := w1p0Submodule_subset_of_isClosed (isClosed_le hlhs_c hrhs_c) htest w.2
  rw [Set.mem_ofPred_eq] at hmem; let wr := resL (w : Wsq)
  rw [integral_const_mul, W1p.integral_value_sq_eq_norm_value_sq wr,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq wr]
  change 5⁻¹ * ‖W1p.value wr‖ ≤ ‖W1p.gradient wr‖ at hmem
  nlinarith [norm_nonneg (W1p.value wr), norm_nonneg (W1p.gradient wr)]

end TenPhiAndSpectral

section TenBubbleAndSystem

local notation "tenS" => (tenSquare : Set Domain2D)
local notation "tenC(" i ")" => (tenCell i : Set Domain2D)
local notation "φw" => (tenPhi : W1p volume tenSquare 2)
local notation "resC(" i ")" => W1p.restrictL (tenCell_le_tenSquare i)
private def tenCellCenter (i : Fin 4) : Domain2D :=
  pairEquiv2D (tenLeftX i + 5 / 2, tenLeftY i + 5 / 2)
private theorem closedBall_tenCellCenter_subset (i : Fin 4) :
    Metric.closedBall (tenCellCenter i) 1 ⊆ tenC(i) := fun x hx ↦ by
  have h0 : |x 0 - tenCellCenter i 0| ≤ 1 :=
    (PiLp.dist_apply_le x (tenCellCenter i) 0).trans (Metric.mem_closedBall.mp hx)
  have h1 : |x 1 - tenCellCenter i 1| ≤ 1 :=
    (PiLp.dist_apply_le x (tenCellCenter i) 1).trans (Metric.mem_closedBall.mp hx)
  simp only [tenCellCenter, pairEquiv2D_apply_zero, pairEquiv2D_apply_one, abs_le] at h0 h1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private theorem tenBubble_exists (i : Fin 4) : ∃ B : Domain2D → ℝ, ∃ M : ℝ,
    ContDiff ℝ (↑(⊤ : ℕ∞)) B ∧ range B ⊆ Icc 0 1 ∧
    Metric.closedBall (tenCellCenter i) 1 ⊆ interior (B ⁻¹' {1}) ∧ HasCompactSupport B ∧
    tsupport B ⊆ tenC(i) ∧ 0 ≤ M ∧ (∀ x, |B x| ≤ M) ∧ ∀ x, ‖_root_.gradient B x‖ ≤ M :=
  (isCompact_closedBall (tenCellCenter i) 1).exists_contDiff_cutoff_with_bounds
    (tenCell i).isOpen (closedBall_tenCellCenter_subset i)
private def tenBubble (i : Fin 4) : Domain2D → ℝ := (tenBubble_exists i).choose
private def tenBubbleBound (i : Fin 4) : ℝ := (tenBubble_exists i).choose_spec.choose
private theorem tenBubbleBound_le_sum (i : Fin 4) : tenBubbleBound i ≤
    tenBubbleBound 0 + tenBubbleBound 1 + tenBubbleBound 2 + tenBubbleBound 3 := by
  have hn (j : Fin 4) : 0 ≤ tenBubbleBound j :=
    (tenBubble_exists j).choose_spec.choose_spec.2.2.2.2.2.1
  fin_cases i <;> dsimp <;> linarith [hn 0, hn 1, hn 2, hn 3]
private def tenSubBox (i : Fin 4) : Set Domain2D :=
  {x : Domain2D | x 0 ∈ Ioo (tenCellCenter i 0 - 1 / 2) (tenCellCenter i 0 + 1 / 2) ∧
    x 1 ∈ Ioo (tenCellCenter i 1 - 1 / 2) (tenCellCenter i 1 + 1 / 2)}
private theorem tenSubBox_subset_closedBall (i : Fin 4) :
    tenSubBox i ⊆ Metric.closedBall (tenCellCenter i) 1 := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h0 : (x - tenCellCenter i) 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    (⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩ : x 0 - tenCellCenter i 0 ∈ Icc _ _)
  have h1 : (x - tenCellCenter i) 1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    (⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩ : x 1 - tenCellCenter i 1 ∈ Icc _ _)
  have hsq : ‖x - tenCellCenter i‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  nlinarith [norm_nonneg (x - tenCellCenter i)]
private theorem sin_pi_div_ten_ge_half {t : ℝ} (ht1 : 2 ≤ t) (ht2 : t ≤ 8) :
    1 / 2 ≤ sin (Real.pi / 10 * t) := by
  have hp : -(Real.pi / 2) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  rcases le_or_gt t 5 with hle | hgt
  · have hsin : sin (Real.pi / 6) ≤ sin (Real.pi / 10 * t) := Real.sin_le_sin_of_le_of_le_pi_div_two
      hp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simpa only [Real.sin_pi_div_six] using hsin
  · have hsin : sin (Real.pi / 6) ≤ sin (Real.pi / 10 * (10 - t)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two hp (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    rw [Real.sin_pi_div_six] at hsin
    rwa [show Real.pi / 10 * t = Real.pi - Real.pi / 10 * (10 - t) by ring, Real.sin_pi_sub]
private theorem tenPhiFun_sq_ge_on_subBox (i : Fin 4) {x : Domain2D} (hx : x ∈ tenSubBox i) :
    (1 / 16 : ℝ) ≤ tenPhiFun x ^ 2 := by
  have hx0 : 2 ≤ x 0 ∧ x 0 ≤ 8 := by rcases tenLeftX_cases i with h | h <;>
    simp only [tenSubBox, tenCellCenter, pairEquiv2D_apply_zero, h, Set.mem_ofPred_eq,
      mem_Ioo] at hx <;> exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hx1 : 2 ≤ x 1 ∧ x 1 ≤ 8 := by rcases tenLeftY_cases i with h | h <;>
    simp only [tenSubBox, tenCellCenter, pairEquiv2D_apply_one, h, Set.mem_ofPred_eq,
      mem_Ioo] at hx <;> exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hprod : 1 / 4 ≤ tenPhiFun x := by
    dsimp only [tenPhiFun]
    nlinarith [sin_pi_div_ten_ge_half hx0.1 hx0.2, sin_pi_div_ten_ge_half hx1.1 hx1.2]
  nlinarith
private theorem volume_real_rect_Ioo {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real {x : Domain2D | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} = (b - a) * (d - c) := by
  have hmeas : MeasurableSet {x : Domain2D | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} :=
    ((isOpen_Ioo.preimage (cont_coord 0)).inter (isOpen_Ioo.preimage (cont_coord 1))).measurableSet
  have hpre : pairEquiv2D ⁻¹' {x : Domain2D | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} =
      Ioo a b ×ˢ Ioo c d := by ext p; simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  rw [Measure.real_def, ← measurePreserving_pairEquiv2D.measure_preimage hmeas.nullMeasurableSet,
    hpre, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
private theorem integral_tenBubble_tenPhiFun_sq_ge (i : Fin 4) :
    (1 / 16 : ℝ) ≤ ∫ x in tenC(i), tenBubble i x * tenPhiFun x ^ 2 := by
  have hspec := (tenBubble_exists i).choose_spec.choose_spec
  have hsub : tenSubBox i ⊆ tenC(i) :=
    (tenSubBox_subset_closedBall i).trans (closedBall_tenCellCenter_subset i)
  have hmeas : MeasurableSet (tenSubBox i) := ((isOpen_Ioo.preimage (cont_coord 0)).inter
    (isOpen_Ioo.preimage (cont_coord 1))).measurableSet
  have hvol : volume.real (tenSubBox i) = 1 := by
    rw [tenSubBox, volume_real_rect_Ioo (by linarith) (by linarith)]; ring
  have hic :=
    integrableOn_tenCell_cont i (hspec.1.continuous.mul (contDiff_tenPhiFun.continuous.pow 2))
  have h1 : (∫ _ in tenSubBox i, (1 / 16 : ℝ)) ≤
      ∫ x in tenSubBox i, tenBubble i x * tenPhiFun x ^ 2 :=
    setIntegral_mono_on (integrableOn_const (((measure_mono
        (tenSubBox_subset_closedBall i)).trans_lt
      (isCompact_closedBall (tenCellCenter i) 1).measure_lt_top).ne)) (hic.mono_set hsub) hmeas
      fun x hx ↦ by rw [show tenBubble i x = 1 from interior_subset (hspec.2.2.1
        (tenSubBox_subset_closedBall i hx)), one_mul]; exact tenPhiFun_sq_ge_on_subBox i hx
  have h2 : (∫ x in tenSubBox i, tenBubble i x * tenPhiFun x ^ 2) ≤
      ∫ x in tenC(i), tenBubble i x * tenPhiFun x ^ 2 :=
    setIntegral_mono_set hic (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (hspec.2.1 (mem_range_self x)).1 (sq_nonneg _)) (Filter.Eventually.of_forall hsub)
  rw [setIntegral_const, smul_eq_mul, hvol, one_mul] at h1; exact h1.trans h2
private theorem integral_tenPhiFun_sq_le (i : Fin 4) :
    (∫ x in tenC(i), tenPhiFun x ^ 2) ≤ 25 := by
  have hconst : IntegrableOn (fun _ : Domain2D ↦ (1 : ℝ)) tenC(i) volume :=
    integrableOn_const (((measure_mono (Set.Subset.trans (tenCell_le_tenSquare i)
      tenSquare_subset_ball)).trans_lt (isCompact_closedBall (0 : Domain2D) 15).measure_lt_top).ne)
  have hvol : volume.real tenC(i) = 25 := by
    change volume.real {x : Domain2D |
      x 0 ∈ Ioo (tenLeftX i) (tenLeftX i + 5) ∧ x 1 ∈ Ioo (tenLeftY i) (tenLeftY i + 5)} = 25
    rw [volume_real_rect_Ioo (by linarith) (by linarith)]; ring
  have hi : IntegrableOn (fun x : Domain2D ↦ tenPhiFun x ^ 2) tenC(i) volume :=
    integrableOn_tenCell_cont i (contDiff_tenPhiFun.continuous.pow 2)
  have hm := setIntegral_mono_on hi hconst (tenCell i).isOpen.measurableSet fun x _ ↦ by
    dsimp only [tenPhiFun]; rw [mul_pow]; nlinarith [Real.sin_sq_le_one (Real.pi / 10 * x 0),
      Real.sin_sq_le_one (Real.pi / 10 * x 1), sq_nonneg (sin (Real.pi / 10 * x 0)),
      sq_nonneg (sin (Real.pi / 10 * x 1))]
  exact hm.trans_eq (by rw [setIntegral_const, smul_eq_mul, hvol, mul_one])
private theorem ten_eigenfun_norm_pos (i : Fin 4) :
    0 < ∫ x in tenC(i), (5 : ℝ) ^ (-2 : ℝ) * 1 * ‖tenE0‖ ^ 2 * W1p.value (resC(i) φw) x ^ 2 := by
  have hspec := (tenBubble_exists i).choose_spec.choose_spec
  have hge : (1 / 16 : ℝ) ≤ ∫ x in tenC(i), tenPhiFun x ^ 2 :=
    (integral_tenBubble_tenPhiFun_sq_ge i).trans (setIntegral_mono_on
      (integrableOn_tenCell_cont i (hspec.1.continuous.mul (contDiff_tenPhiFun.continuous.pow 2)))
      (integrableOn_tenCell_cont i (contDiff_tenPhiFun.continuous.pow 2))
      (tenCell i).isOpen.measurableSet fun x _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (hspec.2.1 (mem_range_self x)).2)
  have h1 : (∫ x in tenC(i), (5 : ℝ) ^ (-2 : ℝ) * 1 * ‖tenE0‖ ^ 2 *
      W1p.value (resC(i) φw) x ^ 2) = 25⁻¹ * ∫ x in tenC(i), tenPhiFun x ^ 2 := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [value_tenPhi_restrict_ae i] with x hx
    rw [hx, norm_tenE0, show (5 : ℝ) ^ (-2 : ℝ) = 25⁻¹ by norm_num]; ring
  rw [h1]; linarith
private theorem ten_cell_bubble_coercive (i : Fin 4) (c : Fin 1 → ℝ) :
    (∫ x in tenC(i), ‖tenE0‖ ^ 2 * (∑ j : Fin 1, c j * W1p.value (resC(i) φw) x) ^ 2) ≤
    400 * ∫ x in tenC(i),
      ‖tenE0‖ ^ 2 * tenBubble i x * (∑ j : Fin 1, c j * W1p.value (resC(i) φw) x) ^ 2 := by
  have hsimp (g : Domain2D → ℝ) : (∫ x in tenC(i), ‖tenE0‖ ^ 2 * g x *
      (∑ j : Fin 1, c j * W1p.value (resC(i) φw) x) ^ 2) =
      c 0 ^ 2 * ∫ x in tenC(i), g x * tenPhiFun x ^ 2 := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [value_tenPhi_restrict_ae i] with x hx
    rw [hx, norm_tenE0]; simp only [one_pow, one_mul, Fin.sum_univ_one, Fin.isValue]; ring
  have h1 := hsimp (fun _ ↦ 1); simp only [mul_one, one_mul] at h1; rw [h1, hsimp (tenBubble i)]
  have hbd : (∫ x in tenC(i), tenPhiFun x ^ 2) ≤ 400 * ∫ x in tenC(i),
      tenBubble i x * tenPhiFun x ^ 2 := by
    linarith [integral_tenPhiFun_sq_le i, integral_tenBubble_tenPhiFun_sq_ge i]
  nlinarith [mul_le_mul_of_nonneg_left hbd (sq_nonneg (c 0))]

private def tenPDE : ConvectionDiffusionPDE where
  Omega := tenSquare; kappa := fun _ ↦ 1; beta := fun _ ↦ tenE0
  kappa0 := 1; kappa1 := 1; beta0 := 1; beta1 := 1; poincareConst := 10
  hkappa_meas := aestronglyMeasurable_const; hkappa0 := le_rfl
  hkappa_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩; hbeta_meas := aestronglyMeasurable_const
  hbeta0 := le_rfl; hbeta_bounds := fun _ _ ↦ ⟨norm_tenE0.ge, norm_tenE0.le⟩
  hbeta_div_free := unitE0_tenSquare_div_free; hpoincare_pos := by norm_num
  hpoincare := tenSquare_poincare
private theorem tenPDE_kappa (x : Domain2D) : tenPDE.kappa x = 1 := rfl
private theorem tenPDE_beta (x : Domain2D) : tenPDE.beta x = tenE0 := rfl
private def tenPhiP : H10 tenPDE.Omega := ⟨tenPhi.1, tenPhi.2⟩

private def tenCoarseMesh : CoarseMeshHierarchy tenPDE where
  numCoarse := 4; meshSize := 5; hmeshSize := by norm_num
  cell := tenCell; hcell_le := tenCell_le_tenSquare
  hcell_disjoint := tenCell_disjoint; hcell_cover := tenCell_cover
  oversample := fun i k ↦ match k with | 0 => tenCell i | _ + 1 => tenPDE.Omega
  oversampleCells := fun i k ↦ match k with | 0 => {i} | _ + 1 => Finset.univ
  hoversample_zero := fun _ ↦ ⟨rfl, rfl⟩
  hoversample_mono := fun i {m M} hmm ↦ by
    cases m <;> cases M <;> first | exact absurd hmm (Nat.not_succ_le_zero _) |
      exact ⟨le_rfl, Finset.Subset.refl _⟩ | exact ⟨tenCell_le_tenSquare i, Finset.subset_univ _⟩
  hoversample_le := fun i k ↦ by
    cases k with | zero => exact tenCell_le_tenSquare i | succ _ => exact le_rfl
  hoversample_union := fun i k ↦ by
    cases k with
    | zero => exact ⟨by simp, fun m hm ↦ by simp only [Finset.mem_singleton] at hm; rw [hm]⟩
    | succ _ => exact ⟨by change volume (tenS \ _) = 0; simpa using tenCell_cover,
        fun m _ ↦ tenCell_le_tenSquare m⟩
  overlapConst := 4; hoverlap_pos := by norm_num
  hoverlap_card := fun k m ↦ by
    have hc : ((Finset.univ.filter fun i : Fin 4 ↦
        m ∈ (match k + 1 with | 0 => {i} | _ + 1 => Finset.univ)).card : ℝ) ≤ 4 :=
      mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
    have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  cutoffGradConst := 1; hcutoffGrad_pos := zero_lt_one; cutoff := fun _ _ _ _ _ ↦ 1
  hcutoff_smooth := fun _ _ _ _ ↦ contDiff_const
  hcutoff_bounds := fun _ _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩; hcutoff_one := fun _ _ _ _ _ _ ↦ rfl
  hcutoff_zero := fun _ _ _ h _ hxO hxM ↦ by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h); exact absurd hxO hxM
  hcutoff_grad := fun _ _ _ _ _ _ ↦ by simp [_root_.gradient]
private theorem tenCoarseMesh_cell (i : Fin tenCoarseMesh.numCoarse) :
    tenCoarseMesh.cell i = tenCell i := rfl
private theorem tenCoarseMesh_meshSize : tenCoarseMesh.meshSize = 5 := rfl
private theorem tenCoarseMesh_hcell_le (i : Fin tenCoarseMesh.numCoarse)
    (u : W1p volume tenPDE.Omega 2) :
    W1p.restrictL (tenCoarseMesh.hcell_le i) u = resC(i) u := rfl
local notation "φp" => (tenPhiP : W1p volume tenPDE.Omega 2)
local notation "resP(" i ")" => W1p.restrictL (tenCoarseMesh.hcell_le i)
private theorem ten_h10_eigen_eq_pde (i : Fin tenCoarseMesh.numCoarse) (w : H10 tenPDE.Omega) :
    (∫ x in tenCoarseMesh.cell i, W1p.gradient (resP(i) φp) x ⬝ᵥ
      W1p.gradient (resP(i) (w : W1p volume tenPDE.Omega 2)) x) =
    (Real.pi ^ 2 / 2) * (∫ x in tenCoarseMesh.cell i, 25⁻¹ * W1p.value (resP(i) φp) x *
      W1p.value (resP(i) (w : W1p volume tenPDE.Omega 2)) x) :=
  ten_h10_eigen_eq i ⟨w.1, w.2⟩

private def tenSpectralSystem : LocalSpectralSystem tenPDE tenCoarseMesh where
  numModes := fun _ ↦ 1; hnumModes_pos := fun _ ↦ zero_lt_one
  eigenval := fun _ _ ↦ Real.pi ^ 2 / 2; heigenval_nonneg := fun _ _ ↦ by positivity
  eigenfun := fun i _ ↦ W1p.restrictL (mu := volume) (p := 2) (tenCell_le_tenSquare i) φw
  heigenfun_mem := fun i _ ↦ tenCoarseMesh.restrictL_mem_localSpace i tenPhiP
  heigen_eq := fun i _ v hv ↦ by
    rcases (tenCoarseMesh.mem_localSpace_iff i v).mp hv with ⟨w, hw⟩
    rw [← hw, tenCoarseMesh_hcell_le]
    simpa only [tenCoarseMesh_cell, tenCoarseMesh_meshSize, tenPDE_kappa, tenPDE_beta, norm_tenE0,
      one_pow, one_mul, mul_one, show (5 : ℝ) ^ (-2 : ℝ) = 25⁻¹ by norm_num] using
      ten_h10_eigen_eq i ⟨w.1, w.2⟩
  heigenfun_orth := fun _ {j j'} hne ↦ absurd (Subsingleton.elim j j') hne
  heigenfun_norm_pos := fun i _ ↦ by
    simpa only [tenCoarseMesh_cell, tenCoarseMesh_meshSize, tenPDE_kappa, tenPDE_beta]
      using ten_eigenfun_norm_pos i
  spectralGap := 1; hspectralGap_pos := zero_lt_one
  hspectral_bound := fun i w hw _ ↦ by
    rcases (tenCoarseMesh.mem_localSpace_iff i w).mp hw with ⟨u, hu⟩
    rw [← hu, tenCoarseMesh_hcell_le]
    simpa only [tenCoarseMesh_cell, tenCoarseMesh_meshSize, tenPDE_kappa, tenPDE_beta, norm_tenE0,
      one_pow, one_mul, mul_one, show (5 : ℝ) ^ (-2 : ℝ) = 25⁻¹ by norm_num] using
      ten_h10_cell_poincare i ⟨u.1, u.2⟩
  bubble := tenBubble; bubbleGradConst := max 1 (5 * (tenBubbleBound 0 + tenBubbleBound 1 +
    tenBubbleBound 2 + tenBubbleBound 3))
  hbubbleGrad_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  bubbleInfSupConst := 400; hbubbleInfSup_ge_one := by norm_num
  hbubble_smooth := fun i ↦ (tenBubble_exists i).choose_spec.choose_spec.1
  hbubble_bounds := fun i x ↦ (tenBubble_exists i).choose_spec.choose_spec.2.1 (mem_range_self x)
  hbubble_zero := fun i x hx ↦ image_eq_zero_of_notMem_tsupport
    fun hxt ↦ hx ((tenBubble_exists i).choose_spec.choose_spec.2.2.2.2.1 hxt)
  hbubble_tsupport := fun i ↦ ⟨(tenBubble_exists i).choose_spec.choose_spec.2.2.2.1,
    (tenBubble_exists i).choose_spec.choose_spec.2.2.2.2.1⟩
  hbubble_grad := fun i x _ ↦ by
    rw [tenCoarseMesh_meshSize]
    have hbd : ‖_root_.gradient (tenBubble i) x‖ ≤ tenBubbleBound i :=
      (tenBubble_exists i).choose_spec.choose_spec.2.2.2.2.2.2.2 x
    have hle : 5 * tenBubbleBound i ≤ max 1 (5 * (tenBubbleBound 0 + tenBubbleBound 1 +
        tenBubbleBound 2 + tenBubbleBound 3)) :=
      (mul_le_mul_of_nonneg_left (tenBubbleBound_le_sum i) (by norm_num)).trans (le_max_right _ _)
    linarith
  hbubble_coercive := fun i c ↦ by
    simpa only [tenCoarseMesh_cell, tenPDE_beta] using ten_cell_bubble_coercive i c

end TenBubbleAndSystem

section ForcingAndCounterexample

local notation "tenS" => (tenSquare : Set Domain2D)
local notation "Wpde" => W1p volume tenPDE.Omega 2
local notation "φp" => (tenPhiP : W1p volume tenPDE.Omega 2)
local notation "resP(" i ")" => W1p.restrictL (tenCoarseMesh.hcell_le i)
private def f10Fun (x : Domain2D) : ℝ := (Real.pi ^ 2 / 50) * tenPhiFun x +
  Real.pi / 10 * cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1)
private theorem cont_f10Fun : Continuous f10Fun :=
  (continuous_const.mul contDiff_tenPhiFun.continuous).add
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (cont_coord 0)))).mul
      (Real.continuous_sin.comp (continuous_const.mul (cont_coord 1))))
private theorem localSBilin_tenPhi_val (i : Fin tenCoarseMesh.numCoarse) (w : H10 tenPDE.Omega) :
    tenSpectralSystem.localSBilin i (W1p.value (w : Wpde))
      (tenSpectralSystem.eigenfunL2 i ⟨0, tenSpectralSystem.hnumModes_pos i⟩) =
    25⁻¹ * ∫ x in (tenCoarseMesh.cell i : Set Domain2D),
      W1p.value φp x * W1p.value (w : Wpde) x := by
  have heig : tenSpectralSystem.eigenfun i ⟨0, tenSpectralSystem.hnumModes_pos i⟩ = resP(i) φp :=
    rfl
  rw [tenSpectralSystem.localSBilin_eigenfunL2_eq_right, heig, ← integral_const_mul]
  refine integral_congr_ae ?_; filter_upwards [W1p.value_restrictL_ae (tenCoarseMesh.hcell_le i)
    φp] with x hx
  simp only [tenCoarseMesh_meshSize, tenPDE_kappa, tenPDE_beta, norm_tenE0,
    show (5 : ℝ) ^ (-2 : ℝ) = 25⁻¹ by norm_num, hx]; ring
private theorem localABilin_tenPhi (i : Fin tenCoarseMesh.numCoarse) (w : H10 tenPDE.Omega) :
    tenSpectralSystem.localABilin i φp (w : Wpde) = (Real.pi ^ 2 / 2) *
      tenSpectralSystem.localSBilin i (W1p.value (w : Wpde))
        (tenSpectralSystem.eigenfunL2 i ⟨0, tenSpectralSystem.hnumModes_pos i⟩) := by
  have ha : tenSpectralSystem.localABilin i φp (w : Wpde) = ∫ x in tenCoarseMesh.cell i,
      W1p.gradient (resP(i) φp) x ⬝ᵥ W1p.gradient (resP(i) (w : Wpde)) x := by
    rw [tenSpectralSystem.localABilin_def]; refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae (tenCoarseMesh.hcell_le i) φp,
      W1p.gradient_restrictL_ae (tenCoarseMesh.hcell_le i) (w : Wpde)] with x hx1 hx2
    rw [tenPDE_kappa, one_mul]
    exact congrArg₂ (fun a b : Domain2D ↦ a.ofLp ⬝ᵥ b.ofLp) hx1.symm hx2.symm
  have hb : (∫ x in tenCoarseMesh.cell i, 25⁻¹ * W1p.value (resP(i) φp) x *
        W1p.value (resP(i) (w : Wpde)) x) = tenSpectralSystem.localSBilin i (W1p.value (w : Wpde))
        (tenSpectralSystem.eigenfunL2 i ⟨0, tenSpectralSystem.hnumModes_pos i⟩) := by
    simp only [localSBilin_tenPhi_val, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ae (tenCoarseMesh.hcell_le i) φp,
      W1p.value_restrictL_ae (tenCoarseMesh.hcell_le i) (w : Wpde)] with x hx1 hx2
    exact (congrArg₂ (fun a b ↦ 25⁻¹ * a * b) hx1 hx2).trans (mul_assoc _ _ _)
  rw [ha, ten_h10_eigen_eq_pde i w, hb]
private theorem eq_of_diffBilin_sub_eq_zero {u v : H10 tenPDE.Omega}
    (h : tenPDE.diffBilin (u - v) (u - v) = 0) : u = v := by
  have hsq : ‖u - v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    ((tenPDE.coercive_const_mul_norm_sq_le_diffBilin _).trans_eq h)
    (div_pos tenPDE.kappa0_pos (by positivity))
  have h0 : ‖((u - v : H10 tenPDE.Omega) : Wpde)‖ = 0 := by
    simpa only [Submodule.norm_coe] using sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp h0))
private theorem weakSolution_f10_eq_tenPhi
    (f : Lp ℝ 2 (volume.restrict (tenPDE.Omega : Set Domain2D)))
    (hf_ae : (f : Domain2D → ℝ) =ᵐ[volume.restrict tenPDE.Omega] f10Fun) :
    tenPDE.weakSolution f = tenPhiP := by
  have hweak : ∀ w : H10 tenPDE.Omega, tenPDE.convDiffBilin tenPhiP w =
      ∫ x in (tenPDE.Omega : Set Domain2D), f x * W1p.value (w : Wpde) x := fun w ↦ by
    have hint_vw : Integrable (fun x ↦ W1p.value φp x * W1p.value (w : Wpde) x)
        (volume.restrict (tenPDE.Omega : Set Domain2D)) := (Lp.memLp _).integrable_mul (Lp.memLp _)
    have hdiff : tenPDE.diffBilin tenPhiP w = ∫ x in (tenPDE.Omega : Set Domain2D),
        (Real.pi ^ 2 / 50) * W1p.value φp x * W1p.value (w : Wpde) x := by
      rw [tenSpectralSystem.diffBilin_eq_sum_localABilin]
      simp_rw [localABilin_tenPhi, localSBilin_tenPhi_val, ← mul_assoc, ← Finset.mul_sum]
      rw [← LocalSpectralSystem.integral_eq_sum_cell (G := tenCoarseMesh) hint_vw,
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hdrift : (∫ x in (tenPDE.Omega : Set Domain2D),
          (tenPDE.beta x ⬝ᵥ W1p.gradient φp x) * W1p.value (w : Wpde) x) =
        ∫ x in (tenPDE.Omega : Set Domain2D), (Real.pi / 10 * cos (Real.pi / 10 * x 0) *
          sin (Real.pi / 10 * x 1)) * W1p.value (w : Wpde) x := by
      refine integral_congr_ae ?_; filter_upwards [gradient_tenPhiRaw_ae] with x hgx
      have hgv : W1p.gradient φp x = W1p.gradient tenPhiRaw x := rfl
      simp only [tenPDE_beta, hgv, hgx, dot_tenE0, tenPhiGrad_zero]
    have h0 := cont_coord 0; have h1 := cont_coord 1
    have hint_d : Integrable (fun x ↦ (Real.pi / 10 * cos (Real.pi / 10 * x 0) *
          sin (Real.pi / 10 * x 1)) * W1p.value (w : Wpde) x)
        (volume.restrict (tenPDE.Omega : Set Domain2D)) :=
      (memLp_tenSquare_cont (by fun_prop)).integrable_mul (Lp.memLp _)
    rw [tenPDE.convDiffBilin_eq_diffBilin_add, hdiff, hdrift, ← integral_add ((hint_vw.const_mul
      (Real.pi ^ 2 / 50)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)) hint_d]
    refine integral_congr_ae ?_; filter_upwards [hf_ae, value_tenPhiRaw_ae] with x hfx hφx
    have hvv : W1p.value φp x = W1p.value tenPhiRaw x := rfl
    simp only [hfx, hvv, hφx]; dsimp only [f10Fun]; ring
  exact eq_of_diffBilin_sub_eq_zero (by
    simp only [← tenPDE.convDiffBilin_self_eq_diffBilin, tenPDE.convDiffBilin_sub_left,
      tenPDE.weakSolution_spec, hweak, sub_self])
private theorem energyProjection_tenPhi_eq_tenPhi :
    tenSpectralSystem.energyProjection
      (fun i j ↦ tenSpectralSystem.globalMultiscaleBasis i j) tenPhiP = tenPhiP := by
  let ut := tenSpectralSystem.energyProjection
    (fun i j ↦ tenSpectralSystem.globalMultiscaleBasis i j) tenPhiP
  have hk : tenPhiP - ut ∈ tenSpectralSystem.auxKernel :=
    tenSpectralSystem.sub_energyProjection_mem_auxKernel
      tenSpectralSystem.globalMultiscaleBasis_spec tenPhiP
  have h1 : tenPDE.diffBilin tenPhiP (tenPhiP - ut) = 0 := by
    rw [tenSpectralSystem.diffBilin_eq_sum_localABilin]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [localABilin_tenPhi i (tenPhiP - ut),
      tenSpectralSystem.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hk i
        ⟨0, tenSpectralSystem.hnumModes_pos i⟩, mul_zero]
  have h2 : tenPDE.diffBilin ut (tenPhiP - ut) = 0 := by
    rw [tenPDE.diffBilin_comm]; exact tenSpectralSystem.diffBilin_sub_energyProjection_eq_zero
      (fun i j ↦ tenSpectralSystem.globalMultiscaleBasis i j) tenPhiP
      (tenSpectralSystem.energyProjection_mem _ tenPhiP)
  exact (eq_of_diffBilin_sub_eq_zero (by rw [tenPDE.diffBilin_sub_left, h1, h2, sub_zero])).symm
private theorem integral_sin_cos_sq_ten :
    (∫ t in Ioo (0 : ℝ) 10, sin (Real.pi / 10 * t) ^ 2) = 5 ∧
      (∫ t in Ioo (0 : ℝ) 10, cos (Real.pi / 10 * t) ^ 2) = 5 := by
  have hi_s : IntegrableOn (fun t : ℝ ↦ sin (Real.pi / 10 * t) ^ 2) (Ioo (0 : ℝ) 10) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      sin (Real.pi / 10 * t) ^ 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi_c : IntegrableOn (fun t : ℝ ↦ cos (Real.pi / 10 * t) ^ 2) (Ioo (0 : ℝ) 10) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      cos (Real.pi / 10 * t) ^ 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hadd : (∫ t in Ioo (0 : ℝ) 10, cos (Real.pi / 10 * t) ^ 2) +
      (∫ t in Ioo (0 : ℝ) 10, sin (Real.pi / 10 * t) ^ 2) = 10 := by
    rw [← integral_add hi_c hi_s, integral_congr_ae (Filter.Eventually.of_forall fun t ↦
      Real.cos_sq_add_sin_sq _), setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hcos : (∫ t in Ioo (0 : ℝ) 10, cos (Real.pi / 5 * t)) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ (5 / Real.pi) * sin (Real.pi / 5 * s))
        (cos (Real.pi / 5 * t)) t := fun t ↦ (((Real.hasDerivAt_sin (Real.pi / 5 * t)).comp t
          ((hasDerivAt_id t).const_mul (Real.pi / 5))).const_mul (5 / Real.pi)).congr_deriv
          (by field_simp [Real.pi_ne_zero])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      show Real.pi / 5 * 10 = 2 * Real.pi by ring, Real.sin_two_pi]; simp
  have hsub : (∫ t in Ioo (0 : ℝ) 10, cos (Real.pi / 10 * t) ^ 2) -
      (∫ t in Ioo (0 : ℝ) 10, sin (Real.pi / 10 * t) ^ 2) = 0 := by
    rw [← integral_sub hi_c hi_s]; simpa only [show ∀ t : ℝ, cos (Real.pi / 10 * t) ^ 2 -
        sin (Real.pi / 10 * t) ^ 2 = cos (Real.pi / 5 * t) from fun t ↦ by
      rw [show Real.pi / 5 * t = 2 * (Real.pi / 10 * t) by ring, Real.cos_two_mul']] using hcos
  exact ⟨by linarith, by linarith⟩
private theorem integral_tenSquare_trig (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hif : (∫ t in Ioo (0 : ℝ) 10, f t ^ 2) = 5)
    (hig : (∫ t in Ioo (0 : ℝ) 10, g t ^ 2) = 5) :
    (∫ x in tenS, f (x 0) ^ 2 * g (x 1) ^ 2) = 25 := by
  have hi : IntegrableOn (fun x : Domain2D ↦ f (x 0) ^ 2 * g (x 1) ^ 2) tenS volume :=
    integrableOn_tenSquare_cont (((hf.pow 2).comp (cont_coord 0)).mul
      ((hg.pow 2).comp (cont_coord 1)))
  change (∫ x in {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 10 ∧ x 1 ∈ Ioo (0 : ℝ) 10}, _) = _
  rw [setIntegral_rect_eq_iterated (Ioo 0 10) (Ioo 0 10) hi]
  simp only [pairEquiv2D_apply_zero, pairEquiv2D_apply_one, integral_const_mul, integral_mul_const,
    hif, hig]; norm_num

/-- **Erratum counterexample for the proof of Theorem 4.1** (`paper2.tex:699, 708`):
on `Ω = (0, 10)²` (`H = 5`, `κ = 1`, `β = e₀`, `C_P = 10`) with forcing
`f = (π² / 50) φ + (π / 10) cos(π x₀ / 10) sin(π x₁ / 10)` whose weak solution is `u = φ ∈ V_glo`,
both Poincaré-free intermediate bounds claimed in the proof of Theorem 4.1 fail strictly. -/
theorem erratum_theorem41_poincare_omission_counterexample :
    ∃ (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) (S : LocalSpectralSystem P G)
      (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))),
      let u := P.weakSolution f
      let u_tilde := S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u
      G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 * P.energyNorm u_tilde ^ 2 <
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 ∧
      G.meshSize⁻¹ * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 * P.weightedSourceNorm f <
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
  let f : Lp ℝ 2 (volume.restrict (tenPDE.Omega : Set Domain2D)) :=
    (memLp_tenSquare_cont cont_f10Fun).toLp f10Fun
  have hf_ae : (f : Domain2D → ℝ) =ᵐ[volume.restrict tenPDE.Omega] f10Fun :=
    (memLp_tenSquare_cont cont_f10Fun).coeFn_toLp
  refine ⟨tenPDE, tenCoarseMesh, tenSpectralSystem, f, ?_⟩; dsimp only
  rw [weakSolution_f10_eq_tenPhi f hf_ae, energyProjection_tenPhi_eq_tenPhi]
  obtain ⟨hsin, hcos⟩ := integral_sin_cos_sq_ten
  have hphi_sq : (∫ x in tenS, tenPhiFun x ^ 2) = 25 :=
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [tenPhiFun]; ring)).trans
      (integral_tenSquare_trig _ _ (by fun_prop) (by fun_prop) hsin hsin)
  have hs_sq : tenSpectralSystem.sNorm (TauCeti.W1p.value φp) ^ 2 = 1 := by
    rw [tenSpectralSystem.sNorm_sq, tenSpectralSystem.globalSBilin_eq_integral]
    have h1 : (∫ x in tenPDE.Omega, tenCoarseMesh.meshSize ^ (-2 : ℝ) * tenPDE.kappa x *
        ‖tenPDE.beta x‖ ^ 2 * W1p.value φp x * W1p.value φp x) =
        25⁻¹ * ∫ x in tenS, tenPhiFun x ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [value_tenPhiRaw_ae] with x hx
      rw [show W1p.value φp x = W1p.value tenPhiRaw x from rfl, hx, tenCoarseMesh_meshSize,
        tenPDE_kappa, tenPDE_beta, norm_tenE0, show (5 : ℝ) ^ (-2 : ℝ) = 25⁻¹ by norm_num]; ring
    rw [h1, hphi_sq]; norm_num
  have hs_one : tenSpectralSystem.sNorm (TauCeti.W1p.value φp) = 1 := by
    nlinarith [tenSpectralSystem.sNorm_nonneg (W1p.value φp), hs_sq]
  have he_sq : tenPDE.energyNorm tenPhiP ^ 2 = Real.pi ^ 2 / 2 := by
    rw [tenPDE.energyNorm_sq, tenPDE.diffBilin_eq_integral]
    have h1 : (∫ x in tenPDE.Omega, tenPDE.kappa x * (W1p.gradient φp x ⬝ᵥ W1p.gradient φp x)) =
        (∫ x in tenS, tenPhiGrad x 0 ^ 2) + (∫ x in tenS, tenPhiGrad x 1 ^ 2) := by
      rw [← integral_add (integrableOn_tenSquare_cont (by simp_rw [tenPhiGrad_zero]; fun_prop))
        (integrableOn_tenSquare_cont (by simp_rw [tenPhiGrad_one]; fun_prop))]
      refine integral_congr_ae ?_; filter_upwards [gradient_tenPhiRaw_ae] with x hgx
      rw [tenPDE_kappa, one_mul, show W1p.gradient φp x = W1p.gradient tenPhiRaw x from rfl, hgx]
      simp only [dotProduct, Fin.sum_univ_two]; ring
    have hg0 : (∫ x in tenS, tenPhiGrad x 0 ^ 2) = Real.pi ^ 2 / 4 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ show tenPhiGrad x 0 ^ 2 =
            (Real.pi / 10) ^ 2 * (cos (Real.pi / 10 * x 0) ^ 2 * sin (Real.pi / 10 * x 1) ^ 2) by
            simp [tenPhiGrad_zero]; ring),
        integral_const_mul, integral_tenSquare_trig _ _ (by fun_prop) (by fun_prop) hcos hsin]
      ring
    have hg1 : (∫ x in tenS, tenPhiGrad x 1 ^ 2) = Real.pi ^ 2 / 4 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ show tenPhiGrad x 1 ^ 2 =
            (Real.pi / 10) ^ 2 * (sin (Real.pi / 10 * x 0) ^ 2 * cos (Real.pi / 10 * x 1) ^ 2) by
            simp [tenPhiGrad_one]; ring),
        integral_const_mul, integral_tenSquare_trig _ _ (by fun_prop) (by fun_prop) hsin hcos]
      ring
    rw [h1, hg0, hg1]; ring
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hpi4 : Real.pi ^ 4 ≤ 256 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hs_sq, he_sq, tenCoarseMesh_meshSize, show (5 : ℝ) ^ (-2 : ℝ) = 25⁻¹ by norm_num]
    change 25⁻¹ * 1 * 1⁻¹ * 1 ^ 2 * (Real.pi ^ 2 / 2) < 1; linarith
  · have hcs_int : (∫ x in tenS, (cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1)) ^ 2) =
        25 := (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)).trans
      (integral_tenSquare_trig _ _ (by fun_prop) (by fun_prop) hcos hsin)
    have hf_le : tenPDE.weightedSourceNorm f ^ 2 ≤ Real.pi ^ 4 / 50 + Real.pi ^ 2 / 2 := by
      rw [tenPDE.weightedSourceNorm_sq]
      have h1 : (∫ x in tenPDE.Omega, (tenPDE.kappa x)⁻¹ * (‖tenPDE.beta x‖ ^ 2)⁻¹ * f x ^ 2) =
          ∫ x in tenS, f10Fun x ^ 2 := by
        refine integral_congr_ae ?_; filter_upwards [hf_ae] with x hx
        rw [hx, tenPDE_kappa, tenPDE_beta, norm_tenE0]; norm_num
      have h0 := cont_coord 0; have h1c := cont_coord 1; have hpc := contDiff_tenPhiFun.continuous
      have hi_a := integrableOn_tenSquare_cont
        (by fun_prop : Continuous fun x : Domain2D ↦ 2 * (Real.pi ^ 2 / 50) ^ 2 * tenPhiFun x ^ 2)
      have hi_b := integrableOn_tenSquare_cont (by fun_prop : Continuous fun x : Domain2D ↦
        2 * (Real.pi / 10) ^ 2 * (cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1)) ^ 2)
      have hm : (∫ x in tenS, f10Fun x ^ 2) ≤ ∫ x in tenS, 2 * (Real.pi ^ 2 / 50) ^ 2 *
          tenPhiFun x ^ 2 + 2 * (Real.pi / 10) ^ 2 *
            (cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1)) ^ 2 :=
        setIntegral_mono_on (integrableOn_tenSquare_cont (cont_f10Fun.pow 2)) (hi_a.add hi_b)
          tenSquare.isOpen.measurableSet fun x _ ↦ by
            dsimp only [f10Fun]; nlinarith [sq_nonneg ((Real.pi ^ 2 / 50) * tenPhiFun x -
              Real.pi / 10 * cos (Real.pi / 10 * x 0) * sin (Real.pi / 10 * x 1))]
      exact h1 ▸ hm.trans_eq (by
        rw [integral_add hi_a hi_b, integral_const_mul, integral_const_mul, hphi_sq, hcs_int]; ring)
    rw [hs_one, tenCoarseMesh_meshSize]
    change 5⁻¹ * 1 * 1⁻¹ * 1 ^ 2 * tenPDE.weightedSourceNorm f < 1
    have halg : (5⁻¹ * 1 * 1⁻¹ * 1 ^ 2 * tenPDE.weightedSourceNorm f) ^ 2 =
        25⁻¹ * tenPDE.weightedSourceNorm f ^ 2 := by ring
    nlinarith [tenPDE.weightedSourceNorm_nonneg f]

end ForcingAndCounterexample

end Papers.arxiv_2203_16035
