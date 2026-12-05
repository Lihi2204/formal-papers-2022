module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ErrorEstimate
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `P₁` Inverse Inequality and Porosity-Rate Blowup Counterexample

Establishes the sharp 1D `P₁` inverse inequality and the analytical `s = 2` counterexample showing
`O(1 / Δt²)` initial-layer blowup of `‖φ̂_h^1 - φ_t(Δt)‖²` under raw Ritz initialization for
Theorem 4 (`main.tex:549, 634-639`) of `arXiv:2205.04337v1`.

## Main declarations

- `Papers.«arxiv-2205.04337».norm_h10Grad_le_inv_mul_val`: sharp `P₁` inverse inequality
  `‖u_x‖ ≤ (2√3 / h) ‖u‖` on `femSubspace P hs`.
- `Papers.«arxiv-2205.04337».blowupCoeffs`,
  `Papers.«arxiv-2205.04337».blowup_isRegularExactSolution`:
  closed-form two-mode regular exact solution on `(0, π)`.
- `Papers.«arxiv-2205.04337».counterexample_porosityRate_ritzInit_blowup`: refutes the uniform
  `O(h² + Δt²)` bound for `‖φ̂_h^n - φ_t(t_n)‖²` under raw Ritz initialization (`ritzInitialState`).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

private lemma isFiniteMeasure_beam_er (l : ℝ) :
    IsFiniteMeasure (volume.restrict (beamInterval l : Set ℝ)) :=
  ⟨by simp [beamInterval, Real.volume_Ioo]⟩

/-! ### Section 1: `P₁` inverse inequality on `femSubspace P hs` -/

private lemma norm_beamL2_sq_eq_sum_mesh_er (P : PorousCoefficients) {s : ℕ} (hs : 1 ≤ s)
    (f : BeamL2 P.l) :
    ‖f‖ ^ 2 = ∑ j : Fin s, ∫ x in meshNode P s j.1..meshNode P s (j.1 + 1), (f x) ^ 2 := by
  have := isFiniteMeasure_beam_er P.l
  have hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 P.l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2 (Lp.memLp f).integrable_sq
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ x in meshNode P s j..meshNode P s (j + 1), (f x) ^ 2),
    intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      hf.mono_set (uIcc_subset_uIcc (uIcc_of_le P.l_pos.le ▸ meshNode_mem_Icc P hs (by omega))
        (uIcc_of_le P.l_pos.le ▸ meshNode_mem_Icc P hs (by omega))),
    meshNode_zero, meshNode_self P (by omega), intervalIntegral.integral_of_le P.l_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma integral_affine_sq_eq {a b y₀ y₁ : ℝ} (hab : a < b) :
    ∫ x in a..b, (y₀ + ((y₁ - y₀) / (b - a)) * (x - a)) ^ 2 =
      ((b - a) / 3) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by
  have hh : b - a ≠ 0 := (sub_pos.mpr hab).ne'; set m := (y₁ - y₀) / (b - a)
  have hd : ∀ x ∈ uIcc a b, HasDerivAt
      (fun t ↦ y₀ ^ 2 * (t - a) + y₀ * m * (t - a) ^ 2 + m ^ 2 * (t - a) ^ 3 / 3)
      ((y₀ + m * (x - a)) ^ 2) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_id' x).sub_const a).const_mul (y₀ ^ 2)
    have h2 := (((hasDerivAt_id' x).sub_const a).pow 2).const_mul (y₀ * m)
    have h3 := ((((hasDerivAt_id' x).sub_const a).pow 3).const_mul (m ^ 2)).div_const 3
    convert (h1.add h2).add h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ (y₀ + m * (x - a)) ^ 2).intervalIntegrable a b)]
  dsimp only [m]; field_simp [hh]; ring

private lemma cell_inverse_ineq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {u : BeamH10 P.l} (hu : u ∈ femSubspace P hs) (j : Fin s) :
    ∫ x in meshNode P s j.1..meshNode P s (j.1 + 1), (h10GradL P.l u x) ^ 2 ≤
      (12 / meshStep P s ^ 2) *
        ∫ x in meshNode P s j.1..meshNode P s (j.1 + 1), (h10ValL P.l u x) ^ 2 := by
  have hs1 : 1 ≤ s := by omega
  set a := meshNode P s j.1; set b := meshNode P s (j.1 + 1); set h := meshStep P s
  have hh_pos := meshStep_pos P hs1; have hab := meshNode_strictMono P hs1 (Nat.lt_succ_self j.1)
  have hba : b - a = h := meshNode_succ_sub P s j.1
  have ha0 := (meshNode_mem_Icc P hs1 (by omega : j.1 ≤ s)).1
  have hbl := (meshNode_mem_Icc P hs1 (by omega : j.1 + 1 ≤ s)).2
  have hu_eq : femInterpH10 P hs u = u := by
    rw [← ritzProjL_eq_femInterpH10, ritzProjL_of_mem P hs hu]
  set y₀ := h10RepFun P.l_pos u a; set y₁ := h10RepFun P.l_pos u b
  have hval : ∫ x in a..b, (h10ValL P.l u x) ^ 2 = (h / 3) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by
    have h1 : ∫ x in a..b, (h10ValL P.l u x) ^ 2 = ∫ x in a..b, (h10RepFun P.l_pos u x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (h10ValL_ae_eq_h10RepFun P.l_pos u),
        volume.ae_ne b] with x hx hne hxI
      rw [uIoc_of_le hab.le] at hxI
      rw [hx ⟨ha0.trans_lt hxI.1, (lt_of_le_of_ne hxI.2 hne).trans_le hbl⟩]
    have h2 : ∫ x in a..b, (h10RepFun P.l_pos u x) ^ 2 =
        ∫ x in a..b, (y₀ + ((y₁ - y₀) / (b - a)) * (x - a)) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hab.le] at hx
        have hr := h10RepFun_femInterpH10 P hs u x; rw [hu_eq] at hr; rw [hr]
        have he := Real.globalP1Interp_eq_endpointLinearInterp P.l_pos hs1
          (h10RepFun_left P.l_pos u) (h10RepFun_right P.l_pos u) (by omega : 1 ≤ j.1 + 1)
          (by omega) (by simpa [a, b, meshNode_def] using hx)
        rw [Nat.add_sub_cancel] at he; rw [he, Real.endpointLinearInterp_def]; rfl
    rw [h1, h2, integral_affine_sq_eq hab, hba]
  have hgrad : ∫ x in a..b, (h10GradL P.l u x) ^ 2 = (y₁ - y₀) ^ 2 / h := by
    have hp_ae : ∀ᵐ x ∂volume, x ∈ Ioo 0 P.l → h10GradL P.l u x =
        deriv (Real.globalP1Interp 0 P.l s (h10RepFun P.l_pos u)) x := by
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL P.l_pos (u : BeamH1 P.l)]
        with x hx hxI
      rw [h10GradL_apply]
      have hd := hx (by rw [uIoc_of_le P.l_pos.le]; exact ⟨hxI.1, hxI.2.le⟩)
      rw [show (fun t ↦ TauCeti.W1p.intervalRepresentativeL P.l_pos (u : BeamH1 P.l)
            (projIcc 0 P.l P.l_pos.le t)) = Real.globalP1Interp 0 P.l s (h10RepFun P.l_pos u) from
        funext fun t ↦ by have := h10RepFun_femInterpH10 P hs u t; rwa [hu_eq] at this] at hd
      exact hd.deriv.symm
    have hc : ∫ x in a..b, (h10GradL P.l u x) ^ 2 = ∫ _ in a..b, ((y₁ - y₀) / h) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hp_ae, volume.ae_ne b] with x hx hne hxI
      rw [uIoc_of_le hab.le] at hxI; have hxc : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩
      have hd := Real.deriv_globalP1Interp_of_mem_Ioo P.l_pos hs1 (h10RepFun_left P.l_pos u)
        (h10RepFun_right P.l_pos u) (by omega : 1 ≤ j.1 + 1) (by omega)
        (by simpa [a, b, meshNode_def] using hxc)
      rw [Nat.add_sub_cancel] at hd
      rw [hx ⟨ha0.trans_lt hxc.1, hxc.2.trans_le hbl⟩, hd]; rfl
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, hba]; field_simp [hh_pos.ne']
  rw [hval, hgrad]
  have halg : (12 / h ^ 2) * ((h / 3) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2)) - (y₁ - y₀) ^ 2 / h =
      3 * (y₀ + y₁) ^ 2 / h := by field_simp [hh_pos.ne']; ring
  linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (y₀ + y₁))) hh_pos.le]

/-- **Sharp one-dimensional `P₁` inverse inequality** on `femSubspace P hs`:
`‖u_x‖_{L²(0, l)} ≤ (2 * √3 / h) * ‖u‖_{L²(0, l)}` for every `u ∈ femSubspace P hs`. -/
theorem norm_h10Grad_le_inv_mul_val (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {u : BeamH10 P.l} (hu : u ∈ femSubspace P hs) :
    ‖h10GradL P.l u‖ ≤ (2 * Real.sqrt 3 / meshStep P s) * ‖h10ValL P.l u‖ := by
  have hs1 : 1 ≤ s := by omega
  have hnn : 0 ≤ (2 * Real.sqrt 3 / meshStep P s) * ‖h10ValL P.l u‖ :=
    mul_nonneg (div_nonneg (by positivity) (meshStep_nonneg P s)) (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hnn).mp ?_
  rw [mul_pow, show (2 * Real.sqrt 3 / meshStep P s) ^ 2 = 12 / meshStep P s ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
    norm_beamL2_sq_eq_sum_mesh_er P hs1 (h10GradL P.l u),
    norm_beamL2_sq_eq_sum_mesh_er P hs1 (h10ValL P.l u), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ cell_inverse_ineq P hs hu j

/-! ### Section 2: `s = 2` `O(1 / Δt²)` porosity-rate blowup under `ritzInitialState` -/

/-- Admissible porous-elastic parameters (`l = π`, `μ * ξ - b² = 8 > 0`) supporting a closed-form
two-mode analytical solution with `u(π/2, t) = w(π/2, t) = 0` and `φ(π/2, 0) = 16 ≠ 0`. -/
@[expose] def blowupCoeffs : PorousCoefficients :=
  ⟨1, 6, 1, 1, 1, 9, 5, 1, 1, 2, Real.pi, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Real.pi_pos,
   by norm_num⟩

private lemma memLp_cont_pi {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (beamInterval Real.pi : Set ℝ)) := by
  have := isFiniteMeasure_beam_er Real.pi
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hC x (Ioo_subset_Icc_self hx))

private lemma mkBeamH1_pi {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0) :
    ∃ u : BeamH1 Real.pi,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] f ∧
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] f' := by
  have := isFiniteMeasure_beam_er Real.pi
  have mf := memLp_cont_pi hf; have mf' := memLp_cont_pi hf'
  refine ⟨TauCeti.W1p.mk (mf.toLp f) (mf'.toLp f') ?_,
    by rw [TauCeti.W1p.value_mk]; exact mf.coeFn_toLp,
    by rw [TauCeti.W1p.gradient_mk]; exact mf'.coeFn_toLp⟩
  have hline : TauCeti.HasWeakLineDerivOn volume (beamInterval Real.pi) f f' 1 :=
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (mf'.integrable (by norm_num))).congr_ae <|
      (ae_restrict_mem measurableSet_Ioo).mono fun t _ ↦ by
        dsimp only
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
          (hf'.intervalIntegrable 0 t), h0, sub_zero]
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  have hv := hline.smul_direction v; simp only [smul_eq_mul, mul_one] at hv
  exact (hv.congr_ae mf.coeFn_toLp.symm).congr_ae_deriv (mf'.coeFn_toLp.mono fun x hx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial])

private lemma mkBeamH20_pi {f f' f'' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hf'' : Continuous f'') (hd1 : ∀ x, HasDerivAt f (f' x) x)
    (hd2 : ∀ x, HasDerivAt f' (f'' x) x) (h0 : f 0 = 0) (hpi : f Real.pi = 0) :
    ∃ U : BeamH20 Real.pi,
      (h20ValL Real.pi U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] f ∧
      (h20GradL Real.pi U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] f' ∧
      (h20LaplacianL Real.pi U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] f'' ∧
      ∀ x ∈ Icc 0 Real.pi, h10RepFun Real.pi_pos (h20ToH10L Real.pi U) x = f x := by
  obtain ⟨u1, hu1_v, hu1_g⟩ := mkBeamH1_pi hf hf' hd1 h0
  obtain ⟨w1, hw1_v, hw1_g⟩ := mkBeamH1_pi (f := fun x ↦ f' x - f' 0) (f' := f'')
    (hf'.sub continuous_const) hf'' (fun x ↦ (hd2 x).sub_const (f' 0)) (sub_self _)
  have hu1_mem : u1 ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 Real.pi, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_Ioo_iff (by norm_num) Real.pi_pos]
    have hg_un := (ae_restrict_iff' measurableSet_Ioo).mp hu1_g
    refine ⟨?_, ?_⟩
    · filter_upwards [hu1_v, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, ← (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd1 x)
        (hf'.intervalIntegrable 0 t), h0, sub_zero] : ∫ r in (0 : ℝ)..t, f' r = f t)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hg_un] with r hr hrI
      rw [uIoc_of_le htI.1.le] at hrI; exact (hr ⟨hrI.1, hrI.2.trans_lt htI.2⟩).symm
    · have hcg : ∫ r in (0 : ℝ)..Real.pi, TauCeti.W1p.gradient u1 r =
          ∫ r in (0 : ℝ)..Real.pi, f' r :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hg_un, volume.ae_ne Real.pi] with r hr hne hrI
          rw [uIoc_of_le Real.pi_pos.le] at hrI; exact hr ⟨hrI.1, lt_of_le_of_ne hrI.2 hne⟩)
      rw [hcg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd1 x)
        (hf'.intervalIntegrable 0 Real.pi), hpi, h0, sub_self]
  let u10 : BeamH10 Real.pi := ⟨u1, hu1_mem⟩
  have mf'' := memLp_cont_pi hf''; have mc := memLp_cont_pi (continuous_const (y := f' 0))
  have hweak : ∀ v : BeamH10 Real.pi,
      ⟪h10GradL Real.pi u10, h10GradL Real.pi v⟫_ℝ = -⟪mf''.toLp f'', h10ValL Real.pi v⟫_ℝ := by
    intro v; have hibp := inner_h10Val_h1Grad_eq_neg Real.pi_pos v w1
    rw [show TauCeti.W1p.gradient w1 = mf''.toLp f'' from Lp.ext (hw1_g.trans mf''.coeFn_toLp.symm),
      real_inner_comm _ (h10ValL Real.pi v)] at hibp
    have hconst : ⟪h10GradL Real.pi v, mc.toLp (fun _ ↦ f' 0)⟫_ℝ = 0 := by
      rw [L2.inner_def]
      have hcongr : (∫ a in (beamInterval Real.pi : Set ℝ),
          ⟪(h10GradL Real.pi v : ℝ → ℝ) a, (mc.toLp (fun _ ↦ f' 0) : ℝ → ℝ) a⟫_ℝ) =
          ∫ x in (0 : ℝ)..Real.pi, f' 0 * h10GradL Real.pi v x := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp mc.coeFn_toLp] with x hx hxI
        rw [RCLike.inner_apply, conj_trivial, hx hxI]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_h10GradL_eq_sub_h10RepFun Real.pi_pos v
          (left_mem_Icc.mpr Real.pi_pos.le) (right_mem_Icc.mpr Real.pi_pos.le),
        h10RepFun_right, h10RepFun_left, sub_self, mul_zero]
    have hdiff : TauCeti.W1p.value w1 = h10GradL Real.pi u10 - mc.toLp (fun _ ↦ f' 0) := by
      apply Lp.ext; filter_upwards [hw1_v, hu1_g,
        Lp.coeFn_sub (h10GradL Real.pi u10) (mc.toLp (fun _ ↦ f' 0)), mc.coeFn_toLp]
        with x hx1 hx2 hx3 hx4; rw [hx1, hx3, Pi.sub_apply, h10GradL_apply, hx2, hx4]
    rw [hdiff, inner_sub_right, hconst, sub_zero, real_inner_comm _ (h10GradL Real.pi v)] at hibp
    linarith
  obtain ⟨U, ⟨hU_to, hU_lap⟩, _⟩ := exists_h20_of_weakLaplacian u10 (mf''.toLp f'') hweak
  refine ⟨U, by rw [h20ValL_apply, hU_to, h10ValL_apply]; exact hu1_v,
    by rw [h20GradL_apply, hU_to, h10GradL_apply]; exact hu1_g,
    by rw [hU_lap]; exact mf''.coeFn_toLp, fun x hx ↦ ?_⟩
  let wC : C(Icc 0 Real.pi, ℝ) := ⟨fun r ↦ f r.1, hf.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL Real.pi_pos (u10 : BeamH1 Real.pi) = wC :=
    (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.pi_pos _ wC).2 (by
      filter_upwards [hu1_v, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht]; simp [wC, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self htI)])
  rw [hU_to, h10RepFun_of_mem_Icc Real.pi_pos u10 hx]
  exact congrArg (fun g : C(Icc 0 Real.pi, ℝ) ↦ g ⟨x, hx⟩) hrep

private abbrev uStarFun (x : ℝ) : ℝ := 3 * (Real.cos x - Real.cos (3 * x))
private abbrev uStarFun' (x : ℝ) : ℝ := -3 * Real.sin x + 9 * Real.sin (3 * x)
private abbrev uStarFun'' (x : ℝ) : ℝ := -3 * Real.cos x + 27 * Real.cos (3 * x)
private abbrev φStarFun (x : ℝ) : ℝ := 6 * Real.sin x - 10 * Real.sin (3 * x)
private abbrev φStarFun' (x : ℝ) : ℝ := 6 * Real.cos x - 30 * Real.cos (3 * x)
private abbrev φStarFun'' (x : ℝ) : ℝ := -6 * Real.sin x + 90 * Real.sin (3 * x)

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id' x).const_mul c)

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x := by
  simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using
    (Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id' x).const_mul c)

private lemma exists_blowup_uStar :
    ∃ U : BeamH20 blowupCoeffs.l,
      (h20ValL blowupCoeffs.l U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] uStarFun ∧
      (h20GradL blowupCoeffs.l U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] uStarFun' ∧
      (h20LaplacianL blowupCoeffs.l U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] uStarFun'' ∧
      ∀ x ∈ Icc 0 Real.pi,
        h10RepFun blowupCoeffs.l_pos (h20ToH10L blowupCoeffs.l U) x = uStarFun x :=
  mkBeamH20_pi (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x ↦ by
      convert (((Real.hasDerivAt_cos x).sub (hasDerivAt_cos_mul 3 x)).const_mul 3) using 1
      ring)
    (fun x ↦ by
      convert (((Real.hasDerivAt_sin x).const_mul (-3 : ℝ)).add
        ((hasDerivAt_sin_mul 3 x).const_mul 9)) using 1
      ring)
    (by simp [uStarFun]) (by
      simp [uStarFun, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi])

private lemma exists_blowup_φStar :
    ∃ Φ : BeamH20 blowupCoeffs.l,
      (h20ValL blowupCoeffs.l Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] φStarFun ∧
      (h20GradL blowupCoeffs.l Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] φStarFun' ∧
      (h20LaplacianL blowupCoeffs.l Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] φStarFun'' ∧
      ∀ x ∈ Icc 0 Real.pi,
        h10RepFun blowupCoeffs.l_pos (h20ToH10L blowupCoeffs.l Φ) x = φStarFun x :=
  mkBeamH20_pi (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x ↦ by
      convert (((Real.hasDerivAt_sin x).const_mul 6).sub
        ((hasDerivAt_sin_mul 3 x).const_mul 10)) using 1
      ring)
    (fun x ↦ by
      convert (((Real.hasDerivAt_cos x).const_mul 6).sub
        ((hasDerivAt_cos_mul 3 x).const_mul 30)) using 1
      ring)
    (by simp [φStarFun]) (by
      simp [φStarFun, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi])

/-- Spatial displacement mode `u*(x) = 3 (cos x - cos (3 x)) ∈ H²(0, π) ∩ H₀¹(0, π)`. -/
def blowupUStar : BeamH20 blowupCoeffs.l := exists_blowup_uStar.choose
/-- Spatial porosity mode `φ*(x) = 6 sin x - 10 sin (3 x) ∈ H²(0, π) ∩ H₀¹(0, π)`. -/
def blowupPhiStar : BeamH20 blowupCoeffs.l := exists_blowup_φStar.choose
/-- Spatial microtemperature mode `w*(x) = 5 u*(x) = 15 (cos x - cos (3 x)) ∈ H² ∩ H₀¹`. -/
@[expose] def blowupWStar : BeamH20 blowupCoeffs.l := (5 : ℝ) • blowupUStar

private lemma blowupPhiStar_mid :
    h10RepFun blowupCoeffs.l_pos (h20ToH10L blowupCoeffs.l blowupPhiStar) (Real.pi / 2) = 16 := by
  dsimp only [blowupPhiStar]
  rw [exists_blowup_φStar.choose_spec.2.2.2 (Real.pi / 2) ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩]
  dsimp only [φStarFun]
  rw [Real.sin_pi_div_two, show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  ring

private lemma blowup_static_weakEqs :
    WeakEq1 blowupCoeffs (h20ToH10L blowupCoeffs.l blowupUStar) (h20ValL blowupCoeffs.l blowupUStar)
      (h20ToH10L blowupCoeffs.l blowupPhiStar) ∧
    WeakEq2 blowupCoeffs (h20ToH10L blowupCoeffs.l blowupUStar) (h20ValL blowupCoeffs.l blowupUStar)
      (h20ToH10L blowupCoeffs.l blowupPhiStar) (h20ToH10L blowupCoeffs.l blowupWStar) ∧
    WeakEq3 blowupCoeffs (-h20ValL blowupCoeffs.l blowupWStar)
      (h20ToH10L blowupCoeffs.l blowupWStar) (-h20ToH10L blowupCoeffs.l blowupPhiStar) := by
  have heq1 : WeakEq1 blowupCoeffs (h20ToH10L blowupCoeffs.l blowupUStar)
      (h20ValL blowupCoeffs.l blowupUStar) (h20ToH10L blowupCoeffs.l blowupPhiStar) := by
    intro v
    have hcomb : h20ValL blowupCoeffs.l blowupUStar - h20LaplacianL blowupCoeffs.l blowupUStar -
        h20GradL blowupCoeffs.l blowupPhiStar = 0 := by
      apply Lp.ext; dsimp only [blowupUStar, blowupPhiStar]
      filter_upwards [Lp.coeFn_sub (h20ValL blowupCoeffs.l exists_blowup_uStar.choose -
          h20LaplacianL blowupCoeffs.l exists_blowup_uStar.choose)
          (h20GradL blowupCoeffs.l exists_blowup_φStar.choose),
        Lp.coeFn_sub (h20ValL blowupCoeffs.l exists_blowup_uStar.choose)
          (h20LaplacianL blowupCoeffs.l exists_blowup_uStar.choose),
        exists_blowup_uStar.choose_spec.1, exists_blowup_uStar.choose_spec.2.2.1,
        exists_blowup_φStar.choose_spec.2.1,
        Lp.coeFn_zero ℝ 2 (volume.restrict (beamInterval blowupCoeffs.l : Set ℝ))]
        with x hs1 hs2 hv hl hg hz
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hv, hl, hg, hz, Pi.zero_apply]; ring
    change (1 : ℝ) * _ + (1 : ℝ) * _ + (1 : ℝ) * _ = 0
    rw [← h20GradL_apply, ← neg_neg ⟪h20GradL _ _, _⟫_ℝ,
      ← inner_h20Laplacian_h10Val_eq_neg blowupCoeffs.l_pos,
      inner_h10Val_h10Grad_eq_neg blowupCoeffs.l_pos, ← h20GradL_apply]
    have hi := congrArg (fun y ↦ ⟪y, h10ValL blowupCoeffs.l v⟫_ℝ) hcomb
    simp only [inner_sub_left, inner_zero_left] at hi; linarith
  refine ⟨heq1, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hcomb : (20 : ℝ) • h20GradL blowupCoeffs.l blowupUStar -
        h20LaplacianL blowupCoeffs.l blowupPhiStar +
        (9 : ℝ) • h20ValL blowupCoeffs.l blowupPhiStar = 0 := by
      apply Lp.ext; dsimp only [blowupUStar, blowupPhiStar]
      filter_upwards [Lp.coeFn_add ((20 : ℝ) • h20GradL blowupCoeffs.l exists_blowup_uStar.choose -
          h20LaplacianL blowupCoeffs.l exists_blowup_φStar.choose)
          ((9 : ℝ) • h20ValL blowupCoeffs.l exists_blowup_φStar.choose),
        Lp.coeFn_sub ((20 : ℝ) • h20GradL blowupCoeffs.l exists_blowup_uStar.choose)
          (h20LaplacianL blowupCoeffs.l exists_blowup_φStar.choose),
        Lp.coeFn_smul (20 : ℝ) (h20GradL blowupCoeffs.l exists_blowup_uStar.choose),
        Lp.coeFn_smul (9 : ℝ) (h20ValL blowupCoeffs.l exists_blowup_φStar.choose),
        exists_blowup_uStar.choose_spec.2.1, exists_blowup_φStar.choose_spec.2.2.1,
        exists_blowup_φStar.choose_spec.1,
        Lp.coeFn_zero ℝ 2 (volume.restrict (beamInterval blowupCoeffs.l : Set ℝ))]
        with x ha hs hm1 hm2 hg hl hv hz
      rw [ha, Pi.add_apply, hs, Pi.sub_apply, hm1, hm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, hg, hl, hv, hz, Pi.zero_apply]; ring
    change (6 : ℝ) * _ + (1 : ℝ) * _ + (1 : ℝ) * _ + (9 : ℝ) * _ + (5 : ℝ) * _ = 0
    rw [h20ValL_apply, inner_h10Val_h10Grad_eq_neg blowupCoeffs.l_pos, ← h20GradL_apply,
      ← h20GradL_apply, ← neg_neg ⟪h20GradL _ blowupPhiStar, _⟫_ℝ,
      ← inner_h20Laplacian_h10Val_eq_neg blowupCoeffs.l_pos, blowupWStar, map_smul, map_smul,
      inner_smul_left, conj_trivial, ← h20ValL_apply, ← h20GradL_apply]
    have hi := congrArg (fun y ↦ ⟪y, h10ValL blowupCoeffs.l v⟫_ℝ) hcomb
    simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, inner_zero_left] at hi
    linarith
  · have h1 : (1 : ℝ) * ⟪h20ValL blowupCoeffs.l blowupUStar, h10ValL blowupCoeffs.l v⟫_ℝ +
        (1 : ℝ) * ⟪h20GradL blowupCoeffs.l blowupUStar, h10GradL blowupCoeffs.l v⟫_ℝ +
        (1 : ℝ) * ⟪h10ValL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupPhiStar),
          h10GradL blowupCoeffs.l v⟫_ℝ = 0 := by
      have h0 := heq1 v
      change (1 : ℝ) * ⟪h20ValL blowupCoeffs.l blowupUStar, h10ValL blowupCoeffs.l v⟫_ℝ +
        (1 : ℝ) * ⟪h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupUStar),
          h10GradL blowupCoeffs.l v⟫_ℝ +
        (1 : ℝ) * ⟪h10ValL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupPhiStar),
          h10GradL blowupCoeffs.l v⟫_ℝ = 0 at h0
      exact (congrArg (fun x ↦ (1 : ℝ) * ⟪h20ValL blowupCoeffs.l blowupUStar,
          h10ValL blowupCoeffs.l v⟫_ℝ +
        (1 : ℝ) * ⟪x, h10GradL blowupCoeffs.l v⟫_ℝ +
        (1 : ℝ) * ⟪h10ValL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupPhiStar),
          h10GradL blowupCoeffs.l v⟫_ℝ) (h20GradL_apply blowupUStar)).trans h0
    change (1 : ℝ) * ⟪-h20ValL blowupCoeffs.l blowupWStar, h10ValL blowupCoeffs.l v⟫_ℝ +
      (1 : ℝ) * ⟪h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupWStar),
        h10GradL blowupCoeffs.l v⟫_ℝ +
      (5 : ℝ) * ⟪h10GradL blowupCoeffs.l (-h20ToH10L blowupCoeffs.l blowupPhiStar),
        h10ValL blowupCoeffs.l v⟫_ℝ +
      (2 : ℝ) * ⟪h10ValL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupWStar),
        h10ValL blowupCoeffs.l v⟫_ℝ = 0
    have hw_v : h20ValL blowupCoeffs.l blowupWStar =
        (5 : ℝ) • h20ValL blowupCoeffs.l blowupUStar :=
      (h20ValL blowupCoeffs.l).map_smul 5 blowupUStar
    have hw_h : h20ToH10L blowupCoeffs.l blowupWStar =
        (5 : ℝ) • h20ToH10L blowupCoeffs.l blowupUStar :=
      (h20ToH10L blowupCoeffs.l).map_smul 5 blowupUStar
    have hw_g : h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupWStar) =
        (5 : ℝ) • h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupUStar) :=
      (congrArg (h10GradL blowupCoeffs.l) hw_h).trans
        ((h10GradL blowupCoeffs.l).map_smul 5 _)
    have hw_v2 : h10ValL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupWStar) =
        (5 : ℝ) • h20ValL blowupCoeffs.l blowupUStar :=
      (congrArg (h10ValL blowupCoeffs.l) hw_h).trans
        (((h10ValL blowupCoeffs.l).map_smul 5 _).trans
          (congrArg ((5 : ℝ) • ·) (h20ValL_apply blowupUStar).symm))
    have hφ_g : h10GradL blowupCoeffs.l (-h20ToH10L blowupCoeffs.l blowupPhiStar) =
        -h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupPhiStar) :=
      (h10GradL blowupCoeffs.l).map_neg _
    have hi1 : ⟪-h20ValL blowupCoeffs.l blowupWStar, h10ValL blowupCoeffs.l v⟫_ℝ =
        -(5 : ℝ) * ⟪h20ValL blowupCoeffs.l blowupUStar, h10ValL blowupCoeffs.l v⟫_ℝ :=
      (inner_neg_left (h20ValL blowupCoeffs.l blowupWStar) (h10ValL blowupCoeffs.l v)).trans
        ((congrArg (fun x ↦ -⟪x, h10ValL blowupCoeffs.l v⟫_ℝ) hw_v).trans
          ((congrArg Neg.neg (real_inner_smul_left (h20ValL blowupCoeffs.l blowupUStar)
            (h10ValL blowupCoeffs.l v) 5)).trans (neg_mul (5 : ℝ) _).symm))
    have hi2 : ⟪h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupWStar),
          h10GradL blowupCoeffs.l v⟫_ℝ =
        (5 : ℝ) * ⟪h20GradL blowupCoeffs.l blowupUStar, h10GradL blowupCoeffs.l v⟫_ℝ :=
      (congrArg (fun x ↦ ⟪x, h10GradL blowupCoeffs.l v⟫_ℝ) hw_g).trans
        ((real_inner_smul_left
          (h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupUStar))
          (h10GradL blowupCoeffs.l v) 5).trans
          (congrArg (fun x ↦ (5 : ℝ) * ⟪x, h10GradL blowupCoeffs.l v⟫_ℝ)
            (h20GradL_apply blowupUStar).symm))
    have hi3 : ⟪h10GradL blowupCoeffs.l (-h20ToH10L blowupCoeffs.l blowupPhiStar),
          h10ValL blowupCoeffs.l v⟫_ℝ =
        -⟪h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupPhiStar),
          h10ValL blowupCoeffs.l v⟫_ℝ :=
      (congrArg (fun x ↦ ⟪x, h10ValL blowupCoeffs.l v⟫_ℝ) hφ_g).trans
        (inner_neg_left (h10GradL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupPhiStar))
          (h10ValL blowupCoeffs.l v))
    have hi4 : ⟪h10ValL blowupCoeffs.l (h20ToH10L blowupCoeffs.l blowupWStar),
          h10ValL blowupCoeffs.l v⟫_ℝ =
        (5 : ℝ) * ⟪h20ValL blowupCoeffs.l blowupUStar, h10ValL blowupCoeffs.l v⟫_ℝ :=
      (congrArg (fun x ↦ ⟪x, h10ValL blowupCoeffs.l v⟫_ℝ) hw_v2).trans
        (real_inner_smul_left (h20ValL blowupCoeffs.l blowupUStar)
          (h10ValL blowupCoeffs.l v) 5)
    have hibp := inner_h10Val_h10Grad_eq_neg blowupCoeffs.l_pos
      (h20ToH10L blowupCoeffs.l blowupPhiStar) v
    linear_combination 5 * h1 - 5 * hibp + hi1 + hi2 + 5 * hi3 + 2 * hi4

private lemma hasTimeDerivOn_c_exp_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T a : ℝ) (c : E) :
    HasTimeDerivOn T (fun t ↦ (a * Real.exp (-t)) • c) (fun t ↦ ((-a) * Real.exp (-t)) • c) :=
  fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ a * Real.exp (-s)) ((-a) * Real.exp (-t)) t := by
      convert h1.const_mul a using 1; ring
    exact (h2.smul_const c).hasDerivWithinAt

/-- Closed-form two-mode exact solution on `[0, T]` for `blowupCoeffs`. -/
theorem blowup_isRegularExactSolution (T : ℝ) :
    IsRegularExactSolution blowupCoeffs T
      (fun t ↦ Real.exp (-t) • blowupUStar) (fun t ↦ (-Real.exp (-t)) • blowupUStar)
      (fun t ↦ Real.exp (-t) • blowupUStar) (fun t ↦ (-Real.exp (-t)) • blowupUStar)
      (fun t ↦ Real.exp (-t) • h20ToH10L blowupCoeffs.l blowupUStar)
      (fun t ↦ Real.exp (-t) • blowupPhiStar) (fun t ↦ (-Real.exp (-t)) • blowupPhiStar)
      (fun t ↦ Real.exp (-t) • blowupPhiStar)
      (fun t ↦ (-Real.exp (-t)) • h20ToH10L blowupCoeffs.l blowupPhiStar)
      (fun t ↦ Real.exp (-t) • blowupWStar) (fun t ↦ (-Real.exp (-t)) • blowupWStar)
      (fun t ↦ Real.exp (-t) • h20ToH10L blowupCoeffs.l blowupWStar)
      (fun t ↦ (-Real.exp (-t)) • h20ToH10L blowupCoeffs.l blowupWStar) := by
  have hc1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
      ContinuousOn (fun t : ℝ ↦ Real.exp (-t) • c) (Icc 0 T) :=
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn
  have hcm1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
      ContinuousOn (fun t : ℝ ↦ (-Real.exp (-t)) • c) (Icc 0 T) :=
    ((Real.continuous_exp.comp continuous_neg).neg.smul continuous_const).continuousOn
  have hp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) := by
    simpa only [one_mul, neg_one_mul] using hasTimeDerivOn_c_exp_smul T 1 c
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) := by
    simpa only [neg_one_mul, neg_neg, one_mul] using hasTimeDerivOn_c_exp_smul T (-1) c
  refine ⟨hc1 blowupUStar, hcm1 blowupUStar, hc1 blowupUStar, hcm1 blowupUStar,
    hc1 (h20ToH10L _ blowupUStar), hc1 blowupPhiStar, hcm1 blowupPhiStar, hc1 blowupPhiStar,
    hcm1 (h20ToH10L _ blowupPhiStar), hc1 blowupWStar, hcm1 blowupWStar,
    hc1 (h20ToH10L _ blowupWStar), hcm1 (h20ToH10L _ blowupWStar),
    by simpa only [map_smul] using hp (h20ToH10L _ blowupUStar),
    by simpa only [map_smul] using hn (h20ToH10L _ blowupUStar),
    by simpa only [map_smul] using hp (h20ToH10L _ blowupUStar),
    by simpa only [map_smul] using hn (h20ToH10L _ blowupUStar),
    by simpa only [map_smul] using hp (h20ToH10L _ blowupPhiStar),
    by simpa only [map_smul] using hn (h20ToH10L _ blowupPhiStar),
    by simpa only [map_smul] using hp (h20ToH10L _ blowupPhiStar),
    by simpa only [map_smul] using hp (h20ToH10L _ blowupWStar),
    by simpa only [map_smul] using hn (h20ToH10L _ blowupWStar),
    hp (h20ToH10L _ blowupWStar), ?_, ?_, ?_⟩
  · intro t _ v; have h0 := blowup_static_weakEqs.1 v
    simp only [map_smul, inner_smul_left, conj_trivial]; linear_combination Real.exp (-t) * h0
  · intro t _ v; have h0 := blowup_static_weakEqs.2.1 v
    simp only [map_smul, inner_smul_left, conj_trivial]; linear_combination Real.exp (-t) * h0
  · intro t _ v; have h0 := blowup_static_weakEqs.2.2 v
    simp only [neg_smul, map_neg, map_smul, inner_neg_left, inner_smul_left, conj_trivial]
    simp only [map_neg, inner_neg_left] at h0; linear_combination Real.exp (-t) * h0

private lemma inner_val_grad_eq_zero_two (P : PorousCoefficients) {u v : BeamH10 P.l}
    (hu : u ∈ femSubspace P (le_rfl : 2 ≤ 2)) (hv : v ∈ femSubspace P (le_rfl : 2 ≤ 2)) :
    ⟪h10ValL P.l u, h10GradL P.l v⟫_ℝ = 0 := by
  have hmem (w : BeamH10 P.l) (hw : w ∈ femSubspace P (le_rfl : 2 ≤ 2)) :
      ∃ c : ℝ, w = c • hatBasisH10 P (le_rfl : 2 ≤ 2) ⟨0, by omega⟩ := by
    have hsp : femSubspace P (le_rfl : 2 ≤ 2) =
        Submodule.span ℝ {hatBasisH10 P (le_rfl : 2 ≤ 2) ⟨0, by omega⟩} := by
      rw [femSubspace_def]; congr 1; ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by
          rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)] at hi; exact hi.symm,
        fun hx ↦ ⟨⟨0, by omega⟩, hx.symm⟩⟩
    rw [hsp, Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  rcases hmem u hu with ⟨a, rfl⟩; rcases hmem v hv with ⟨c, rfl⟩
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    inner_h10Val_h10Grad_self P.l_pos, mul_zero, mul_zero]

private lemma norm_sq_blowupPhiStar_eq :
    ‖h20ValL blowupCoeffs.l blowupPhiStar‖ ^ 2 = 68 * Real.pi := by
  have hL2 : ‖h20ValL blowupCoeffs.l blowupPhiStar‖ ^ 2 =
      ∫ x in (0 : ℝ)..Real.pi, (φStarFun x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (exists_blowup_φStar.choose_spec.1.mono fun x hx ↦ by
      dsimp only [blowupPhiStar]; rw [hx, Real.norm_eq_abs, sq_abs])
  rw [hL2]
  have htrig : ∀ x, (φStarFun x) ^ 2 = 68 - 78 * Real.cos (2 * x) - 50 * Real.cos (6 * x) +
      60 * Real.cos (4 * x) := fun x ↦ by
    have h6 : Real.cos (6 * x) = 1 - 2 * Real.sin (3 * x) ^ 2 := by
      have hc := Real.cos_two_mul' (3 * x); rw [show 2 * (3 * x) = 6 * x by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (3 * x)]
    have hprod : 2 * Real.sin x * Real.sin (3 * x) = Real.cos (2 * x) - Real.cos (4 * x) := by
      have ha := Real.cos_sub (3 * x) x; have hb := Real.cos_add (3 * x) x
      rw [show 3 * x - x = 2 * x by ring] at ha; rw [show 3 * x + x = 4 * x by ring] at hb; linarith
    have hs1 : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
      linarith [Real.sin_sq_add_cos_sq x, Real.cos_two_mul x]
    linarith [hprod, hs1, h6]
  have hd : ∀ x ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt
      (fun t ↦ 68 * t - 39 * Real.sin (2 * t) - (25 / 3 : ℝ) * Real.sin (6 * t) +
        15 * Real.sin (4 * t)) ((φStarFun x) ^ 2) x := fun x _ ↦ by
    have h := ((((hasDerivAt_id' x).const_mul 68).sub ((hasDerivAt_sin_mul 2 x).const_mul 39)).sub
      ((hasDerivAt_sin_mul 6 x).const_mul (25 / 3 : ℝ))).add ((hasDerivAt_sin_mul 4 x).const_mul 15)
    convert h using 1; rw [htrig x]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ (φStarFun x) ^ 2).intervalIntegrable 0 Real.pi)]
  simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, sub_zero, add_zero,
    show (6 : ℝ) * Real.pi = ((6 : ℕ) : ℝ) * Real.pi by norm_num,
    show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]

private lemma blowup_step1_phi_eq {Δt : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {seq : ℕ → DiscreteState blowupCoeffs (le_rfl : 2 ≤ 2)}
    (htraj : DiscreteTrajectoryNP blowupCoeffs (le_rfl : 2 ≤ 2) Δt N
      (ritzInitialState blowupCoeffs (le_rfl : 2 ≤ 2) blowupUStar (-blowupUStar) blowupUStar
        blowupPhiStar blowupWStar) seq) :
    ((seq 0).2.2.2.1 : BeamH10 blowupCoeffs.l) =
        (16 : ℝ) • hatBasisH10 blowupCoeffs (le_rfl : 2 ≤ 2) ⟨0, by omega⟩ ∧
      ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l) = 0 := by
  have hs2 : 2 ≤ 2 := le_rfl
  refine ⟨?_, ?_⟩
  · rw [htraj.1, ritzInitialState_def]; dsimp only
    rw [coe_ritzProjOntoL_apply, ritzProjL_eq_femInterpH10, femInterpH10_apply, Fin.sum_univ_one]
    have hnode : meshNode blowupCoeffs 2 (0 + 1) = Real.pi / 2 := by
      rw [meshNode_eq, meshStep_eq]; change ((1 : ℕ) : ℝ) * (Real.pi / (2 : ℕ)) = _; simp
    change h10RepFun blowupCoeffs.l_pos (h20ToH10L blowupCoeffs.l blowupPhiStar)
        (meshNode blowupCoeffs 2 (0 + 1)) •
      hatBasisH10 blowupCoeffs hs2 ⟨0, by omega⟩ = _
    rw [hnode, blowupPhiStar_mid]
  · have he2 := (htraj.2 0 (by omega)).eq2 ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)
      (seq 1).2.2.2.1.2
    have hJ0 : ⟪h10ValL blowupCoeffs.l
        (backwardDiff Δt ((seq (0 + 1)).2.1 : BeamH10 blowupCoeffs.l)
          ((seq 0).2.1 : BeamH10 blowupCoeffs.l)),
        h10GradL blowupCoeffs.l ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)⟫_ℝ = 0 := by
      rw [backwardDiff_def]
      exact inner_val_grad_eq_zero_two blowupCoeffs
        (Submodule.smul_mem _ Δt⁻¹
          (Submodule.sub_mem _ (seq (0 + 1)).2.1.2 (seq 0).2.1.2))
        (seq 1).2.2.2.1.2
    have hb0 : ⟪h10GradL blowupCoeffs.l ((seq (0 + 1)).1 : BeamH10 blowupCoeffs.l),
        h10ValL blowupCoeffs.l ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_val_grad_eq_zero_two blowupCoeffs (seq 1).2.2.2.1.2 (seq (0 + 1)).1.2
    have hd0 : ⟪h10GradL blowupCoeffs.l ((seq (0 + 1)).2.2.2.2 : BeamH10 blowupCoeffs.l),
        h10ValL blowupCoeffs.l ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_val_grad_eq_zero_two blowupCoeffs (seq 1).2.2.2.1.2 (seq (0 + 1)).2.2.2.2.2
    rw [hJ0, hb0, hd0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he2
    have hv0 : ‖h10ValL blowupCoeffs.l ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)‖ ^ 2 = 0 := by
      change (6 : ℝ) * 0 + (1 : ℝ) * _ + (1 : ℝ) * 0 + (9 : ℝ) * _ + (5 : ℝ) * 0 = 0 at he2
      nlinarith [sq_nonneg ‖h10GradL blowupCoeffs.l ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)‖,
        sq_nonneg ‖h10ValL blowupCoeffs.l ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)‖]
    exact h10ValL_injective blowupCoeffs.l
      ((norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)).trans (map_zero _).symm)

private lemma blowup_step1_lower {Δt : ℝ} (hΔt : Δt ∈ Ioc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {seq : ℕ → DiscreteState blowupCoeffs (le_rfl : 2 ≤ 2)}
    (htraj : DiscreteTrajectoryNP blowupCoeffs (le_rfl : 2 ≤ 2) Δt N
      (ritzInitialState blowupCoeffs (le_rfl : 2 ≤ 2) blowupUStar (-blowupUStar) blowupUStar
        blowupPhiStar blowupWStar) seq) :
    (Real.pi / 3) / Δt ^ 2 ≤
      ‖h10ValL blowupCoeffs.l (backwardDiff Δt ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)
        ((seq 0).2.2.2.1 : BeamH10 blowupCoeffs.l)) -
        h20ValL blowupCoeffs.l ((-Real.exp (-timeGrid Δt 1)) • blowupPhiStar)‖ ^ 2 := by
  obtain ⟨hφ0, hφ1⟩ := blowup_step1_phi_eq hN htraj
  have hψ : ‖h10ValL blowupCoeffs.l (hatBasisH10 blowupCoeffs (le_rfl : 2 ≤ 2) ⟨0, by omega⟩)‖ ^ 2 =
      Real.pi / 3 := by
    have h := norm_h10Val_hatBasisH10_sq blowupCoeffs (le_rfl : 2 ≤ 2) ⟨0, by omega⟩
    rw [meshStep_eq] at h; change _ = (2 / 3 : ℝ) * (Real.pi / (2 : ℕ)) at h; rw [h]; norm_num
  have hna : ‖h10ValL blowupCoeffs.l (backwardDiff Δt ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)
      ((seq 0).2.2.2.1 : BeamH10 blowupCoeffs.l))‖ = (16 / Δt) * Real.sqrt (Real.pi / 3) := by
    rw [hφ1, hφ0, backwardDiff_def, zero_sub, smul_neg, smul_smul, map_neg, map_smul, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hΔt.1) (by norm_num)),
      ← Real.sqrt_sq (norm_nonneg _), hψ]; ring
  have hnb : ‖h20ValL blowupCoeffs.l ((-Real.exp (-timeGrid Δt 1)) • blowupPhiStar)‖ ≤
      15 * Real.sqrt (Real.pi / 3) := by
    have hexp : Real.exp (-timeGrid Δt 1) ≤ 1 := by
      rw [Real.exp_le_one_iff, timeGrid_def]; push_cast; linarith [hΔt.1]
    have hle : ‖h20ValL blowupCoeffs.l blowupPhiStar‖ ≤ 15 * Real.sqrt (Real.pi / 3) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_sq_blowupPhiStar_eq, mul_pow, Real.sq_sqrt (by positivity)]; linarith [Real.pi_pos]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (by simpa using hle)
  have htri := norm_sub_norm_le
    (h10ValL blowupCoeffs.l (backwardDiff Δt ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)
      ((seq 0).2.2.2.1 : BeamH10 blowupCoeffs.l)))
    (h20ValL blowupCoeffs.l ((-Real.exp (-timeGrid Δt 1)) • blowupPhiStar))
  have h15 : 15 * Real.sqrt (Real.pi / 3) ≤ (15 / Δt) * Real.sqrt (Real.pi / 3) := by
    have hm := mul_le_mul_of_nonneg_right ((one_le_div hΔt.1).mpr hΔt.2)
      (Real.sqrt_nonneg (Real.pi / 3))
    nlinarith [show 15 * ((1 / Δt) * Real.sqrt (Real.pi / 3)) =
      (15 / Δt) * Real.sqrt (Real.pi / 3) by ring]
  have hge : (1 / Δt) * Real.sqrt (Real.pi / 3) ≤
      ‖h10ValL blowupCoeffs.l (backwardDiff Δt ((seq 1).2.2.2.1 : BeamH10 blowupCoeffs.l)
        ((seq 0).2.2.2.1 : BeamH10 blowupCoeffs.l)) -
        h20ValL blowupCoeffs.l ((-Real.exp (-timeGrid Δt 1)) • blowupPhiStar)‖ := by
    linarith [show (16 / Δt) * Real.sqrt (Real.pi / 3) - (15 / Δt) * Real.sqrt (Real.pi / 3) =
      (1 / Δt) * Real.sqrt (Real.pi / 3) by ring]
  have hΔt_pos : 0 < Δt := hΔt.1
  have hsq := pow_le_pow_left₀ (by positivity) hge 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; exact hsq.trans_eq' (by ring)

/-- **Porosity-rate `O(1 / Δt²)` initial-layer blowup under raw Ritz initialization** (`s = 2`):
starting `blowup_isRegularExactSolution` from `ritzInitialState` gives `φ_h^0 = 16 • ψ₁` and
`φ_h^1 = 0`, yielding `‖φ̂_h^1 - φ_t(Δt)‖² ≥ (π / 3) / Δt²` on `(0, 1]` and refuting the uniform
`O(h² + Δt²)` bound for `φ̂_h^n - φ_t(t_n)` under raw Ritz initialization (`main.tex:549, 638`). -/
theorem counterexample_porosityRate_ritzInit_blowup :
    let P := blowupCoeffs; let hs2 : 2 ≤ 2 := le_rfl
    let φ_t := fun t ↦ (-Real.exp (-t)) • blowupPhiStar
    let init := ritzInitialState P hs2 blowupUStar (-blowupUStar) blowupUStar
      blowupPhiStar blowupWStar
    (∃ c : ℝ, 0 < c ∧ ∀ Δt ∈ Ioc (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ∀ seq : ℕ → DiscreteState P hs2, DiscreteTrajectoryNP P hs2 Δt N init seq →
        c / Δt ^ 2 ≤ ‖h10ValL P.l (backwardDiff Δt ((seq 1).2.2.2.1 : BeamH10 P.l)
          ((seq 0).2.2.2.1 : BeamH10 P.l)) - h20ValL P.l (φ_t (timeGrid Δt 1))‖ ^ 2) ∧
    ¬ ∃ (C Δt₀ : ℝ), 0 < C ∧ 0 < Δt₀ ∧ ∀ Δt ∈ Ioc (0 : ℝ) Δt₀, ∀ N : ℕ, 1 ≤ N →
      ∀ seq : ℕ → DiscreteState P hs2, DiscreteTrajectoryNP P hs2 Δt N init seq →
        ‖h10ValL P.l (backwardDiff Δt ((seq 1).2.2.2.1 : BeamH10 P.l)
          ((seq 0).2.2.2.1 : BeamH10 P.l)) - h20ValL P.l (φ_t (timeGrid Δt 1))‖ ^ 2 ≤
          C * (meshStep P 2 ^ 2 + Δt ^ 2) := by
  refine ⟨⟨Real.pi / 3, by positivity, fun _ hΔt _ hN _ ht ↦ blowup_step1_lower hΔt hN ht⟩, ?_⟩
  rintro ⟨C, Δt₀, hC, hΔt₀, hbd⟩
  let B : ℝ := C * (meshStep blowupCoeffs 2 ^ 2 + 1); have hB_pos : 0 < B := by positivity
  let Δt : ℝ := min 1 (min Δt₀ (Real.sqrt (Real.pi / (6 * B))))
  have hΔt_pos : 0 < Δt := by positivity
  have hle1 : Δt ≤ 1 := min_le_left _ _
  have hle0 : Δt ≤ Δt₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hleS : Δt ≤ Real.sqrt (Real.pi / (6 * B)) := (min_le_right _ _).trans (min_le_right _ _)
  let init := ritzInitialState blowupCoeffs (le_rfl : 2 ≤ 2) blowupUStar (-blowupUStar)
    blowupUStar blowupPhiStar blowupWStar
  obtain ⟨seq, htraj, _⟩ := exists_discreteTrajectoryNP blowupCoeffs (le_rfl : 2 ≤ 2) hΔt_pos 1 init
  have hlo := blowup_step1_lower ⟨hΔt_pos, hle1⟩ le_rfl htraj
  have hhi := hbd Δt ⟨hΔt_pos, hle0⟩ 1 le_rfl seq htraj
  have hB_ge : C * (meshStep blowupCoeffs 2 ^ 2 + Δt ^ 2) ≤ B := by
    have : Δt ^ 2 ≤ 1 := by nlinarith
    dsimp only [B]; nlinarith
  have hΔt_sq : Δt ^ 2 ≤ Real.pi / (6 * B) := by
    have := pow_le_pow_left₀ hΔt_pos.le hleS 2; rwa [Real.sq_sqrt (by positivity)] at this
  have hcontra : Real.pi / 3 ≤ B * Δt ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hΔt_pos)).mp (hlo.trans (hhi.trans hB_ge)); linarith
  have hupper : B * Δt ^ 2 ≤ Real.pi / 6 :=
    (mul_le_mul_of_nonneg_left hΔt_sq hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  linarith [Real.pi_pos]


end Papers.arxiv_2205_04337
