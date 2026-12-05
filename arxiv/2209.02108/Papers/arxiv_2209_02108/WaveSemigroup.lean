module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02108.DualSpaces
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Similarity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Degenerate Elliptic Operator, Wave Semigroup, and Duhamel Formula

This module develops the functional-analytic semigroup framework for the 1D degenerate wave equation
`u_{tt} - (x^\alpha u_x)_x = f` on `(0, 1)` for `α ∈ (0, 2)` (`arXiv:2209.02108`, Section 1):

- Density and injectivity of `H^1_\alpha ↪ L^2(0, 1)`.
- The degenerate elliptic operator `A u = -(x^\alpha u_x)_x`, its domain `opDomain α`, its inverse
  `opInv`, the explicit absolutely continuous flux representation `fluxRep` of `x^\alpha u_x`,
  and the boundary normal derivative `boundaryDeriv` at `x = 1`.
- The wave phase space `WaveState`, the skew-adjoint generator `waveGenerator`, m-dissipativity,
  the Lumer-Phillips contraction semigroup `waveSemigroup`, the velocity-reversal isometry
  `flipState` and backward semigroup `backwardWaveSemigroup`, and the `L^1`-Duhamel map
  `waveDuhamel` with energy bound and continuity on `[0, T]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Private `WeightedH1.rep` Regularity Helpers -/

private lemma integrableOn_unitIoo_of_L2 (f : L2Unit) :
    IntegrableOn (f : ℝ → ℝ) unitIoo volume := by
  have _ : IsFiniteMeasure (volume.restrict unitIoo) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact (Lp.memLp f).integrable one_le_two

private lemma rpow_neg_half_mul_intervalIntegrable_pos (α : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (g : L2Unit) : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume a 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha1]
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-(α / 2))) (Set.Icc a 1) := fun s hs =>
    (Real.continuousAt_rpow_const s (-(α / 2))
      (Or.inl (lt_of_lt_of_le ha0 hs.1).ne')).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo a 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have h1 : MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict (Set.Ioo a 1)) :=
    MemLp.of_bound ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hC s ⟨hs.1.le, hs.2.le⟩)
  have h2 : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Ioo a 1)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0.le) le_rfl)
  exact h1.integrable_mul h2

private lemma rep_ac_on_pos {α : ℝ} (u : WeightedH1 α) {a : ℝ} (ha : a ∈ unitIoo) :
    AbsolutelyContinuousOnInterval u.rep a 1 := by
  have hint := rpow_neg_half_mul_intervalIntegrable_pos α ha.1 ha.2.le u.wDeriv
  have hac : AbsolutelyContinuousOnInterval
      (fun x => ∫ s in (1 : ℝ)..x, s ^ (-(α / 2)) * u.wDeriv s) a 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨ha.2.le, le_rfl⟩)
  refine hac.congr ?_
  rw [Set.uIcc_of_le ha.2.le]
  intro x hx
  rw [u.rep_eq_neg_integral (lt_of_lt_of_le ha.1 hx.1) hx.2, intervalIntegral.integral_symm,
    neg_neg]

private lemma deriv_rep_ae_pos {α : ℝ} (u : WeightedH1 α) {a : ℝ} (ha : a ∈ unitIoo) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), deriv u.rep x = x ^ (-(α / 2)) * u.wDeriv x := by
  have hint := rpow_neg_half_mul_intervalIntegrable_pos α ha.1 ha.2.le u.wDeriv
  have hftc := ae_restrict_of_ae (μ := volume) (s := Set.Ioo a 1) hint.ae_hasDerivAt_integral
  filter_upwards [hftc, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hd1 := hx (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩) 1
    (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨ha.2.le, le_rfl⟩)
  have hEq : u.rep =ᶠ[𝓝 x] (fun y => ∫ s in (1 : ℝ)..y, s ^ (-(α / 2)) * u.wDeriv s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
    rw [u.rep_eq_neg_integral (lt_trans ha.1 hy.1) hy.2.le, intervalIntegral.integral_symm, neg_neg]
  exact (hd1.congr_of_eventuallyEq hEq).deriv

private lemma rep_continuousOn_zero_one {α : ℝ} (hα1 : α < 1) (u : WeightedH1 α) :
    ContinuousOn u.rep (Set.Icc 0 1) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ => s ^ (-(α / 2))) (volume.restrict unitIoo) :=
    ContinuousOn.aestronglyMeasurable
      (fun s hs => (Real.continuousAt_rpow_const s (-(α / 2)) (Or.inl hs.1.ne')).continuousWithinAt)
      measurableSet_Ioo
  have h1 : MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict unitIoo) := by
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
    have hsq : ∀ᵐ s ∂volume.restrict unitIoo, ‖s ^ (-(α / 2))‖ ^ 2 = s ^ (-α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hs.1.le, show -(α / 2) * (2 : ℕ) = -α by push_cast; ring]
    rw [integrable_congr hsq]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * u.wDeriv s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (h1.integrable_mul (Lp.memLp u.wDeriv))
  have hc := (hint.absolutelyContinuousOnInterval_intervalIntegral
    (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)).continuousOn
  rw [Set.uIcc_of_le zero_le_one] at hc
  refine hc.congr fun x hx => ?_
  by_cases hx0 : x = 0
  · subst hx0; simp [u.rep_zero_pt]
  · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have h0x : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * u.wDeriv s) volume 0 x :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right hx.2)
    have hx1 : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * u.wDeriv s) volume x 1 :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hx.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0x hx1
    rw [u.rep_eq_neg_integral hpos hx.2]
    linarith [u.wdc_orthog_condition hα1]

/-! ### Injectivity and Density of `H^1_\alpha` in `L^2(0, 1)` -/

/-- The canonical inclusion `WeightedH1.val : H^1_\alpha → L^2(0, 1)` is injective. -/
theorem weightedH1_val_injective {α : ℝ} :
    Function.Injective (WeightedH1.val (α := α)) := by
  intro u₁ u₂ h
  suffices hsub : u₁ - u₂ = 0 from sub_eq_zero.mp hsub
  set u := u₁ - u₂
  have hval : u.val = 0 := by rw [WeightedH1.val_sub, h, sub_self]
  have hae0 : u.rep =ᵐ[volume.restrict unitIoo] (0 : ℝ → ℝ) := by
    filter_upwards [u.rep_ae_eq_val,
      hval ▸ Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)] with x hx1 hx2
    exact hx1.trans hx2
  have hcont : ContinuousOn u.rep unitIoo := fun x hx => by
    have ha : x / 2 ∈ unitIoo := ⟨half_pos hx.1, by linarith [hx.2]⟩
    exact ((rep_ac_on_pos u ha).continuousOn.continuousAt
      (by
        rw [Set.uIcc_of_le ha.2.le]
        exact Icc_mem_nhds (by linarith [hx.1]) hx.2)).continuousWithinAt
  have hrep0 : ∀ x ∈ unitIoo, u.rep x = 0 := by
    intro x hx
    by_contra hne
    have hopen : IsOpen { y ∈ unitIoo | u.rep y ≠ 0 } :=
      hcont.isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hpos : 0 < volume { y ∈ unitIoo | u.rep y ≠ 0 } := hopen.measure_pos volume ⟨x, hx, hne⟩
    have hzero : volume { y | y ∈ unitIoo ∧ u.rep y ≠ (0 : ℝ → ℝ) y } = 0 := by
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1 hae0
      rw [ae_iff] at h1
      convert h1 using 2; ext y; simp only [Set.mem_ofPred_eq, Pi.zero_apply]; tauto
    exact hpos.ne' (measure_mono_null (fun _ hy => hy) hzero)
  have hw0 : u.wDeriv = 0 := by
    refine Lp.ext ?_
    let wd : ℝ → ℝ := u.wDeriv
    have hunit : ∀ᵐ x ∂volume.restrict unitIoo, wd x = 0 := by
      have hunion : unitIoo = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
        ext x; simp only [Set.mem_Ioo, Set.mem_iUnion]
        constructor
        · rintro ⟨hx0, hx1⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
          refine ⟨n, ?_, hx1⟩
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          have : 1 < x * (n : ℝ) := by rw [div_lt_iff₀ hx0] at hn; linarith
          nlinarith
        · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
      rw [hunion, MeasureTheory.ae_restrict_iUnion_iff]
      intro n
      have ha : 1 / ((n : ℝ) + 2) ∈ unitIoo :=
        ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
      filter_upwards [deriv_rep_ae_pos u ha, ae_restrict_mem measurableSet_Ioo] with x hdx hxIoo
      have hx0 : 0 < x := lt_trans ha.1 hxIoo.1
      have hEq : u.rep =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hxIoo.2⟩] with y hy; exact hrep0 y hy
      have hd0 : deriv u.rep x = 0 := by rw [hEq.deriv_eq, deriv_const']
      rw [hd0] at hdx
      have hne : x ^ (-(α / 2)) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      exact (mul_eq_zero.mp hdx.symm).resolve_left hne
    filter_upwards [hunit, Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)] with x hx hz
    exact hx.trans hz.symm
  exact WeightedH1.ext (hval.trans WeightedH1.val_zero.symm) (hw0.trans WeightedH1.wDeriv_zero.symm)

/-- Any `f ∈ L^2(0, 1)` orthogonal to all of `H^1_\alpha` vanishes. -/
theorem l2Unit_eq_zero_of_inner_weightedH1 {α : ℝ} (hα0 : 0 < α) {f : L2Unit}
    (h : ∀ v : WeightedH1 α, ⟪f, v.val⟫_ℝ = 0) : f = 0 := by
  have hloc : LocallyIntegrableOn (f : ℝ → ℝ) unitIoo volume :=
    (integrableOn_unitIoo_of_L2 f).locallyIntegrableOn
  have hae : ∀ᵐ x ∂volume, x ∈ unitIoo → f x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg _ hsupp => ?_
    have hg1 : ContDiffOn ℝ 1 g (Set.Icc 0 1) :=
      (hg.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffOn
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 => (hsupp h0).1.ne rfl
    have hg1' : g 1 = 0 := image_eq_zero_of_notMem_tsupport fun h1 => (hsupp h1).2.ne rfl
    let v : WeightedH1 α := WeightedH1.ofContDiff hα0 hg1 hg0 hg1'
    have hv0 : ⟪f, v.val⟫_ℝ = 0 := h v
    have hint_unit : ∫ x in unitIoo, g x * f x = 0 := by
      rw [L2.inner_def] at hv0
      rw [← hv0]
      refine integral_congr_ae ?_
      filter_upwards [WeightedH1.val_ofContDiff_ae hα0 hg1 hg0 hg1'] with x hx
      change g x * f x = ⟪f x, v.val x⟫_ℝ
      rw [RCLike.inner_apply, conj_trivial, hx]
    have heq_int : ∫ x, g x • f x = ∫ x in unitIoo, g x * f x := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext x
      by_cases hx : x ∈ unitIoo
      · simp [hx]
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp hmem)
        simp [hx, hgx]
    rw [heq_int, hint_unit]
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hae,
    Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)] with x hx hz
  exact hx.trans hz.symm

/-- `H^1_\alpha` is dense in `L^2(0, 1)` for every `α > 0`. -/
theorem weightedH1_val_dense {α : ℝ} (hα0 : 0 < α) :
    Dense (Set.range (WeightedH1.val (α := α))) := by
  let K : Submodule ℝ L2Unit := LinearMap.range (WeightedH1.valL (α := α)).toLinearMap
  have hcarrier : (K : Set L2Unit) = Set.range (WeightedH1.val (α := α)) := by
    ext y; simp [K]
  rw [← hcarrier, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf
  refine l2Unit_eq_zero_of_inner_weightedH1 hα0 fun v => ?_
  rw [real_inner_comm]
  exact hf v.val (K.le_topologicalClosure ⟨v, WeightedH1.valL_apply v⟩)

/-! ### The Degenerate Elliptic Operator `A u = -(x^\alpha u_x)_x` and its Domain `D(A)` -/

/-- The domain `D(A)` of `A u = -(x^\alpha u_x)_x` inside `H^1_\alpha`. -/
def opDomain (α : ℝ) : Submodule ℝ (WeightedH1 α) where
  carrier := { u | ∃ f : L2Unit, ∀ v : WeightedH1 α, energyBilin α u v = ⟪f, v.val⟫_ℝ }
  zero_mem' := ⟨0, fun v => by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    exact ⟨f₁ + f₂, fun v => by rw [map_add, add_apply, hf₁ v, hf₂ v, inner_add_left]⟩
  smul_mem' := by
    rintro c u ⟨f, hf⟩
    exact ⟨c • f, fun v => by rw [map_smul, smul_apply, hf v, inner_smul_left]; simp⟩

theorem mem_opDomain_iff {α : ℝ} {u : WeightedH1 α} :
    u ∈ opDomain α ↔ ∃ f : L2Unit, ∀ v : WeightedH1 α, energyBilin α u v = ⟪f, v.val⟫_ℝ :=
  Iff.rfl

private lemma existsUnique_opApply {α : ℝ} (hα0 : 0 < α) (u : opDomain α) :
    ∃! f : L2Unit, ∀ v : WeightedH1 α, energyBilin α u.1 v = ⟪f, v.val⟫_ℝ := by
  obtain ⟨f, hf⟩ := u.2
  refine ⟨f, hf, fun g hg => sub_eq_zero.mp ?_⟩
  exact l2Unit_eq_zero_of_inner_weightedH1 hα0 fun v => by
    rw [inner_sub_left, ← hg v, ← hf v, sub_self]

/-- Apply the degenerate elliptic operator `A u = -(x^\alpha u_x)_x` to `u ∈ D(A)`. -/
def opApply {α : ℝ} (hα0 : 0 < α) (u : opDomain α) : L2Unit :=
  (existsUnique_opApply hα0 u).choose

theorem opApply_spec {α : ℝ} (hα0 : 0 < α) (u : opDomain α) (v : WeightedH1 α) :
    energyBilin α u.1 v = ⟪opApply hα0 u, v.val⟫_ℝ :=
  (existsUnique_opApply hα0 u).choose_spec.1 v

theorem eq_opApply {α : ℝ} (hα0 : 0 < α) {u : opDomain α} {f : L2Unit}
    (hf : ∀ v : WeightedH1 α, energyBilin α u.1 v = ⟪f, v.val⟫_ℝ) :
    f = opApply hα0 u :=
  (existsUnique_opApply hα0 u).choose_spec.2 f hf

@[simp]
theorem opApply_zero {α : ℝ} (hα0 : 0 < α) : opApply hα0 (0 : opDomain α) = 0 :=
  (eq_opApply hα0 fun v => by simp).symm

@[simp]
theorem opApply_add {α : ℝ} (hα0 : 0 < α) (u₁ u₂ : opDomain α) :
    opApply hα0 (u₁ + u₂) = opApply hα0 u₁ + opApply hα0 u₂ := by
  symm
  refine eq_opApply hα0 fun v => ?_
  change energyBilin α (u₁.1 + u₂.1) v = _
  rw [map_add, add_apply, opApply_spec hα0, opApply_spec hα0, inner_add_left]

@[simp]
theorem opApply_smul {α : ℝ} (hα0 : 0 < α) (c : ℝ) (u : opDomain α) :
    opApply hα0 (c • u) = c • opApply hα0 u := by
  symm
  refine eq_opApply hα0 fun v => ?_
  change energyBilin α (c • u.1) v = _
  rw [map_smul, smul_apply, opApply_spec hα0, inner_smul_left]; simp

@[simp]
theorem opApply_neg {α : ℝ} (hα0 : 0 < α) (u : opDomain α) :
    opApply hα0 (-u) = -opApply hα0 u := by
  rw [← neg_one_smul ℝ u, opApply_smul, neg_one_smul]

@[simp]
theorem opApply_sub {α : ℝ} (hα0 : 0 < α) (u₁ u₂ : opDomain α) :
    opApply hα0 (u₁ - u₂) = opApply hα0 u₁ - opApply hα0 u₂ := by
  rw [sub_eq_add_neg, opApply_add, opApply_neg, ← sub_eq_add_neg]

/-- The bounded inverse `A⁻¹ : L^2(0, 1) →L[ℝ] H^1_\alpha` obtained from Lax-Milgram. -/
def opInv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) : L2Unit →L[ℝ] WeightedH1 α :=
  (rieszLaxMilgram hα0 hα2).comp
    ((WeightedHNeg1.toStrongDualCLE (α := α) (hα0 := hα0) (hα2 := hα2)).toContinuousLinearMap.comp
      (WeightedHNeg1.ofL2L (α := α) (hα0 := hα0) (hα2 := hα2)))

theorem opInv_spec {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (f : L2Unit) (v : WeightedH1 α) :
    energyBilin α (opInv hα0 hα2 f) v = ⟪f, v.val⟫_ℝ := by
  simp only [opInv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WeightedHNeg1.toStrongDualCLE_apply]
  rw [rieszLaxMilgram_spec, ← WeightedHNeg1.pair_apply]
  exact WeightedHNeg1.pair_ofL2L f v

theorem opInv_mem_opDomain {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (f : L2Unit) :
    opInv hα0 hα2 f ∈ opDomain α :=
  ⟨f, opInv_spec hα0 hα2 f⟩

@[simp]
theorem opApply_opInv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (f : L2Unit) :
    opApply hα0 ⟨opInv hα0 hα2 f, opInv_mem_opDomain hα0 hα2 f⟩ = f :=
  (eq_opApply hα0 (opInv_spec hα0 hα2 f)).symm

@[simp]
theorem opInv_opApply {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : opDomain α) :
    opInv hα0 hα2 (opApply hα0 u) = u.1 := by
  symm
  simp only [opInv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WeightedHNeg1.toStrongDualCLE_apply]
  refine eq_rieszLaxMilgram hα0 hα2 fun v => ?_
  rw [opApply_spec hα0 u v, ← WeightedHNeg1.pair_apply]
  exact (WeightedHNeg1.pair_ofL2L (opApply hα0 u) v).symm

/-! ### Explicit Flux Representation of `x^\alpha u_x` and Boundary Trace `u_x(1)` -/

/-- Explicit absolutely continuous flux representative of `x^\alpha u_x` for `A u = f`:
- For `α < 1` (WDC): `((1 - α) * ∫_0^1 s^{-\alpha} (∫_0^s f) ds) - ∫_0^x f`.
- For `1 ≤ α` (SDC): `-∫_0^x f`. -/
def fluxRep (α : ℝ) (f : L2Unit) (x : ℝ) : ℝ :=
  if α < 1 then
    ((1 - α) * ∫ s in (0 : ℝ)..1, s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ) - ∫ s in (0 : ℝ)..x, f s
  else
    -(∫ s in (0 : ℝ)..x, f s)

private lemma l2Unit_intervalIntegrable (f : L2Unit) :
    IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrableOn_unitIoo_of_L2 f)

private lemma integral_sq_Ioo_le (g : L2Unit) {s : Set ℝ} (hs : s ⊆ unitIoo) :
    ∫ x in s, (g x) ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : ∀ᵐ x ∂volume.restrict unitIoo, ⟪g x, g x⟫_ℝ = (g x) ^ 2 :=
    ae_of_all _ fun x => by rw [RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae]
  exact setIntegral_mono_set (Lp.memLp g).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall hs)

private lemma abs_integral_l2Unit_le (f : L2Unit) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |∫ s in (0 : ℝ)..x, f s| ≤ Real.sqrt x * ‖f‖ := by
  rw [intervalIntegral.integral_of_le hx0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo 0 x)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ioo 0 x)) := memLp_const 1
  have h2 : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 x)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx1) le_rfl)
  have hcs := abs_real_inner_le_norm (h1.toLp (fun _ => (1 : ℝ))) (h2.toLp (f : ℝ → ℝ))
  have hinner : ⟪h1.toLp (fun _ => (1 : ℝ)), h2.toLp (f : ℝ → ℝ)⟫_ℝ =
      ∫ s in Set.Ioo 0 x, f s := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with s hs1 hs2
    change ⟪(h1.toLp (fun _ => (1 : ℝ))) s, (h2.toLp (f : ℝ → ℝ)) s⟫_ℝ = f s
    rw [RCLike.inner_apply, conj_trivial, hs1, hs2, mul_one]
  have hn1 : ‖h1.toLp (fun _ => (1 : ℝ))‖ = Real.sqrt x := by
    have hsq : ‖h1.toLp (fun _ => (1 : ℝ))‖ ^ 2 = x := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 x),
          ⟪(h1.toLp (fun _ => (1 : ℝ))) s, (h1.toLp (fun _ => (1 : ℝ))) s⟫_ℝ = (1 : ℝ) := by
        filter_upwards [h1.coeFn_toLp] with s hs; rw [RCLike.inner_apply, conj_trivial, hs, one_mul]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx0]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hn2 : ‖h2.toLp (f : ℝ → ℝ)‖ ≤ ‖f‖ := by
    have hsq : ‖h2.toLp (f : ℝ → ℝ)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 x),
          ⟪(h2.toLp (f : ℝ → ℝ)) s, (h2.toLp (f : ℝ → ℝ)) s⟫_ℝ = (f s) ^ 2 := by
        filter_upwards [h2.coeFn_toLp] with s hs; rw [RCLike.inner_apply, conj_trivial, hs, sq]
      rw [integral_congr_ae hae]
      exact integral_sq_Ioo_le f (Set.Ioo_subset_Ioo_right hx1)
    nlinarith [norm_nonneg (h2.toLp (f : ℝ → ℝ)), norm_nonneg f]
  rw [hinner, hn1] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg x))

private lemma fluxRep_wdc_integrable {α : ℝ} (hα1 : α < 1) (f : L2Unit) :
    IntervalIntegrable (fun s : ℝ => s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hint_rpow : IntegrableOn (fun s : ℝ => s ^ (-α) * ‖f‖) unitIoo volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α))).mul_const ‖f‖
  have hmeas_rpow : AEStronglyMeasurable (fun s : ℝ => s ^ (-α)) (volume.restrict unitIoo) :=
    ContinuousOn.aestronglyMeasurable
      (fun s hs => (Real.continuousAt_rpow_const s (-α) (Or.inl hs.1.ne')).continuousWithinAt)
      measurableSet_Ioo
  have hcont_int : ContinuousOn (fun s : ℝ => ∫ τ in (0 : ℝ)..s, f τ) (Set.Icc 0 1) := by
    have hc := ((l2Unit_intervalIntegrable f).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)).continuousOn
    rwa [Set.uIcc_of_le zero_le_one] at hc
  refine hint_rpow.mono'
    (hmeas_rpow.mul
      ((hcont_int.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  have h1 : |∫ τ in (0 : ℝ)..s, f τ| ≤ ‖f‖ :=
    le_trans (abs_integral_l2Unit_le f hs.1.le hs.2.le)
      (by
        have hsq : Real.sqrt s ≤ 1 := (Real.sqrt_le_sqrt hs.2.le).trans_eq Real.sqrt_one
        simpa using mul_le_mul_of_nonneg_right hsq (norm_nonneg f))
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs.1.le _)

/-- `fluxRep α f` is absolutely continuous on `[0, 1]`. -/
theorem fluxRep_absolutelyContinuous (α : ℝ) (f : L2Unit) :
    AbsolutelyContinuousOnInterval (fluxRep α f) 0 1 := by
  have hint := (l2Unit_intervalIntegrable f).absolutelyContinuousOnInterval_intervalIntegral
    (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  unfold fluxRep
  split_ifs
  · exact (contDiffOn_const (c := _)).absolutelyContinuousOnInterval.sub hint
  · exact hint.neg

/-- `fluxRep α f` is continuous on `[0, 1]`. -/
theorem fluxRep_continuousOn (α : ℝ) (f : L2Unit) :
    ContinuousOn (fluxRep α f) (Set.Icc 0 1) := by
  have h := (fluxRep_absolutelyContinuous α f).continuousOn
  rwa [Set.uIcc_of_le zero_le_one] at h

/-- Almost everywhere on `(0, 1)`, the derivative of `fluxRep α f` is `-f`. -/
theorem deriv_fluxRep_ae (α : ℝ) (f : L2Unit) :
    deriv (fluxRep α f) =ᵐ[volume.restrict unitIoo] fun x => -(f x) := by
  have hftc : ∀ᵐ x ∂volume.restrict unitIoo,
      HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, f s) (f x) x := by
    have h := ae_restrict_of_ae (μ := volume) (s := unitIoo)
      (l2Unit_intervalIntegrable f).ae_hasDerivAt_integral
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    exact hx (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩) 0
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  filter_upwards [hftc] with x hx
  unfold fluxRep
  split_ifs
  · exact ((hasDerivAt_const x _).sub hx).deriv |>.trans (zero_sub _)
  · exact hx.neg.deriv

private lemma fluxRep_rpow_memLp {α : ℝ} (hα2 : α < 2) (f : L2Unit) :
    MemLp (fun x : ℝ => x ^ (-(α / 2)) * fluxRep α f x) 2 (volume.restrict unitIoo) := by
  have hcont_rpow : ContinuousOn (fun x : ℝ => x ^ (-(α / 2))) unitIoo := fun x hx =>
    (Real.continuousAt_rpow_const x (-(α / 2)) (Or.inl hx.1.ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => x ^ (-(α / 2)) * fluxRep α f x) (volume.restrict unitIoo) :=
    (hcont_rpow.mul ((fluxRep_continuousOn α f).mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioo
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  by_cases hα1 : α < 1
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (fluxRep_continuousOn α f)
    have hdom : IntegrableOn (fun x : ℝ => M ^ 2 * x ^ (-α)) unitIoo volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α))).const_mul (M ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hx.1.le, show -(α / 2) * (2 : ℕ) = -α by push_cast; ring]
    have hsq : ‖fluxRep α f x‖ ^ 2 ≤ M ^ 2 := by
      have := hM x (Set.Ioo_subset_Icc_self hx); nlinarith [norm_nonneg (fluxRep α f x)]
    calc x ^ (-α) * ‖fluxRep α f x‖ ^ 2 ≤ x ^ (-α) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx.1.le _)
      _ = M ^ 2 * x ^ (-α) := mul_comm _ _
  · have hdom : IntegrableOn (fun x : ℝ => ‖f‖ ^ 2 * x ^ (1 - α)) unitIoo volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α))).const_mul (‖f‖ ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hx.1.le, show -(α / 2) * (2 : ℕ) = -α by push_cast; ring]
    have hsq : ‖fluxRep α f x‖ ^ 2 ≤ x * ‖f‖ ^ 2 := by
      have hfx : ‖fluxRep α f x‖ ≤ Real.sqrt x * ‖f‖ := by
        simp only [fluxRep, hα1, ↓reduceIte, norm_neg, Real.norm_eq_abs]
        exact abs_integral_l2Unit_le f hx.1.le hx.2.le
      calc ‖fluxRep α f x‖ ^ 2 ≤ (Real.sqrt x * ‖f‖) ^ 2 := by
            nlinarith [norm_nonneg (fluxRep α f x), Real.sqrt_nonneg x, norm_nonneg f]
        _ = x * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hx.1.le]
    calc x ^ (-α) * ‖fluxRep α f x‖ ^ 2
        ≤ x ^ (-α) * (x * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx.1.le _)
      _ = ‖f‖ ^ 2 * (x ^ (1 : ℝ) * x ^ (-α)) := by rw [Real.rpow_one]; ring
      _ = ‖f‖ ^ 2 * x ^ (1 - α) := by rw [← Real.rpow_add hx.1, sub_eq_add_neg]

private lemma tendsto_fluxRep_mul_rep_zero {α : ℝ} (hα2 : α < 2) (f : L2Unit) (v : WeightedH1 α) :
    Tendsto (fun a => fluxRep α f a * v.rep a) (𝓝[>] 0) (𝓝 0) := by
  by_cases hα1 : α < 1
  · have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ hx => ⟨hx.1.le, hx.2.le⟩
    have hcf := (fluxRep_continuousOn α f 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hmem
    have hcv :=
      (rep_continuousOn_zero_one hα1 v 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hmem
    simpa [v.rep_zero_pt] using hcf.tendsto.mul hcv.tendsto
  · have hge1 : 1 ≤ α := not_lt.mp hα1
    have hf_sq : ∀ a ∈ unitIoo, (fluxRep α f a) ^ 2 ≤ a * ‖f‖ ^ 2 := fun a ha => by
      simp only [fluxRep, hα1, ↓reduceIte, neg_sq]
      have h1 := abs_integral_l2Unit_le f ha.1.le ha.2.le
      calc (∫ s in (0 : ℝ)..a, f s) ^ 2 = |∫ s in (0 : ℝ)..a, f s| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt a * ‖f‖) ^ 2 := by gcongr
        _ = a * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.1.le]
    have hsq_tendsto : Tendsto (fun a => (fluxRep α f a * v.rep a) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      by_cases heq1 : α = 1
      · subst heq1
        have hdom : Tendsto (fun a : ℝ => (2 * Real.sqrt a) * (‖f‖ ^ 2 * ‖v.wDeriv‖ ^ 2))
            (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun a : ℝ => Real.sqrt a) (𝓝[>] 0) (𝓝 0) := by
            have h0 := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto
            simpa using h0.mono_left nhdsWithin_le_nhds
          simpa using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hdom
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
        rw [mul_pow]
        have hv_sq : (v.rep a) ^ 2 ≤ (-Real.log a) * ‖v.wDeriv‖ ^ 2 := by
          have h1 := v.rep_sq_le_rpow_integral ha.1 ha.2.le
          have hint_eq : ∫ s in Set.Ioo a 1, s ^ (-(1 : ℝ)) = -Real.log a := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.2.le]
            have hEq : Set.EqOn (fun s : ℝ => s ^ (-(1 : ℝ))) (fun s => s⁻¹) (Set.uIcc a 1) :=
              fun s _ => Real.rpow_neg_one s
            rw [intervalIntegral.integral_congr hEq, integral_inv_of_pos ha.1 zero_lt_one,
              one_div, Real.log_inv]
          rw [hint_eq] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_left
            (integral_sq_Ioo_le v.wDeriv (Set.Ioo_subset_Ioo_left ha.1.le))
            (neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2.le)))
        have halog : a * (-Real.log a) ≤ 2 * Real.sqrt a := by
          have hpos_inv : 0 < (Real.sqrt a)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ha.1)
          have hlog_eq : -Real.log a = 2 * Real.log (Real.sqrt a)⁻¹ := by
            rw [Real.log_inv, Real.log_sqrt ha.1.le]; ring
          have hle_log : Real.log (Real.sqrt a)⁻¹ ≤ (Real.sqrt a)⁻¹ := by
            linarith [Real.log_le_sub_one_of_pos hpos_inv]
          calc a * (-Real.log a) = 2 * (a * Real.log (Real.sqrt a)⁻¹) := by rw [hlog_eq]; ring
            _ ≤ 2 * (a * (Real.sqrt a)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_log ha.1.le) zero_le_two
            _ = 2 * Real.sqrt a := by
                have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.1.le
                have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha.1).ne'
                field_simp [hne]; linarith
        calc (fluxRep 1 f a) ^ 2 * (v.rep a) ^ 2
            ≤ (a * ‖f‖ ^ 2) * ((-Real.log a) * ‖v.wDeriv‖ ^ 2) :=
              mul_le_mul (hf_sq a ha) hv_sq (sq_nonneg _) (mul_nonneg ha.1.le (sq_nonneg _))
          _ = (a * (-Real.log a)) * (‖f‖ ^ 2 * ‖v.wDeriv‖ ^ 2) := by ring
          _ ≤ (2 * Real.sqrt a) * (‖f‖ ^ 2 * ‖v.wDeriv‖ ^ 2) :=
              mul_le_mul_of_nonneg_right halog (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · have hgt1 : 1 < α := lt_of_le_of_ne hge1 (Ne.symm heq1)
        have hdom : Tendsto (fun a : ℝ => (a ^ (2 - α) / (α - 1)) * (‖f‖ ^ 2 * ‖v.wDeriv‖ ^ 2))
            (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun a : ℝ => a ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).continuousAt (x := 0)
            have ht := hc.tendsto
            rw [Real.zero_rpow (by linarith)] at ht
            exact ht.mono_left nhdsWithin_le_nhds
          simpa using (h1.div_const (α - 1)).mul tendsto_const_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hdom
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
        rw [mul_pow]
        have hv_sq : (v.rep a) ^ 2 ≤ (a ^ (1 - α) / (α - 1)) * ‖v.wDeriv‖ ^ 2 := by
          have h1 := v.rep_sq_le_rpow_integral ha.1 ha.2.le
          have hint_le : ∫ s in Set.Ioo a 1, s ^ (-α) ≤ a ^ (1 - α) / (α - 1) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.2.le]
            have h0 : (0 : ℝ) ∉ Set.uIcc a 1 := by
              rw [Set.uIcc_of_le ha.2.le]; intro h; linarith [h.1, ha.1]
            rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow,
              show -α + 1 = 1 - α by ring]
            have heq : (1 - a ^ (1 - α)) / (1 - α) = (a ^ (1 - α) - 1) / (α - 1) := by
              rw [div_eq_div_iff (by linarith) (by linarith)]; ring
            rw [heq]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          exact le_trans h1 (mul_le_mul hint_le
            (integral_sq_Ioo_le v.wDeriv (Set.Ioo_subset_Ioo_left ha.1.le))
            (integral_nonneg fun _ => sq_nonneg _)
            (div_nonneg (Real.rpow_nonneg ha.1.le _) (by linarith)))
        calc (fluxRep α f a) ^ 2 * (v.rep a) ^ 2
            ≤ (a * ‖f‖ ^ 2) * ((a ^ (1 - α) / (α - 1)) * ‖v.wDeriv‖ ^ 2) :=
              mul_le_mul (hf_sq a ha) hv_sq (sq_nonneg _) (mul_nonneg ha.1.le (sq_nonneg _))
          _ = ((a ^ (1 : ℝ) * a ^ (1 - α)) / (α - 1)) * (‖f‖ ^ 2 * ‖v.wDeriv‖ ^ 2) := by
              rw [Real.rpow_one]; ring
          _ = (a ^ (2 - α) / (α - 1)) * (‖f‖ ^ 2 * ‖v.wDeriv‖ ^ 2) := by
              rw [← Real.rpow_add ha.1, show (1 : ℝ) + (1 - α) = 2 - α by ring]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto)
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt

private lemma tendsto_integral_left_zero {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) :
    Tendsto (fun a => ∫ x in a..1, h x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, h x)) := by
  have hc := (hh.absolutelyContinuousOnInterval_intervalIntegral
    (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)).neg.continuousOn
  rw [Set.uIcc_of_le zero_le_one] at hc
  have h' : ContinuousOn (fun a => ∫ x in a..1, h x) (Set.Icc 0 1) :=
    hc.congr fun a _ => by simp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
  exact (h' 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ hx => ⟨hx.1.le, hx.2.le⟩)

/-- For `u ∈ D(A)` with `A u = f`, `x^{\alpha/2} (x^{\alpha/2} u_x) = fluxRep α f`
a.e. on `(0, 1)`. -/
theorem wDeriv_eq_fluxRep_ae {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : opDomain α) :
    ∀ᵐ x ∂volume.restrict unitIoo,
      x ^ (α / 2) * u.1.wDeriv x = fluxRep α (opApply hα0 u) x := by
  set f := opApply hα0 u
  let gMem := fluxRep_rpow_memLp hα2 f
  let gLp : L2Unit := gMem.toLp (fun x : ℝ => x ^ (-(α / 2)) * fluxRep α f x)
  have hwdc : α < 1 → ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * gLp s = 0 := by
    intro hα1
    have hae : ∀ᵐ s ∂volume.restrict unitIoo,
        s ^ (-(α / 2)) * gLp s = s ^ (-α) * fluxRep α f s := by
      filter_upwards [gMem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      rw [hs, ← mul_assoc, ← Real.rpow_add hsIoo.1, show -(α / 2) + -(α / 2) = -α by ring]
    rw [intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, integral_congr_ae hae,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hEq : Set.EqOn (fun s => s ^ (-α) * fluxRep α f s)
        (fun s => ((1 - α) * ∫ r in (0 : ℝ)..1, r ^ (-α) * ∫ τ in (0 : ℝ)..r, f τ) * s ^ (-α) -
          s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ) (Set.uIcc 0 1) := by
      intro s _; simp only [fluxRep, hα1, ↓reduceIte]; ring
    have hrpow_int : IntervalIntegrable (fun s : ℝ => s ^ (-α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegral.integral_congr hEq,
      intervalIntegral.integral_sub (hrpow_int.const_mul _) (fluxRep_wdc_integrable hα1 f),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, show -α + 1 = 1 - α by ring]
    field_simp [(by linarith : 1 - α ≠ 0)]; ring
  let w : WeightedH1 α := WeightedH1.ofWDeriv hα0 hα2 gLp hwdc
  have hw_eq : w = u.1 := by
    have hw_spec : ∀ v : WeightedH1 α, energyBilin α w v = ⟪f, v.val⟫_ℝ := by
      intro v
      have hint_wv : IntervalIntegrable (fun x => w.wDeriv x * v.wDeriv x) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          ((Lp.memLp w.wDeriv).integrable_mul (Lp.memLp v.wDeriv))
      have hint_fv : IntervalIntegrable (fun x => f x * v.rep x) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          ((Lp.memLp f).integrable_mul ((Lp.memLp v.val).ae_eq v.rep_ae_eq_val.symm))
      have h_ibp : ∀ a ∈ unitIoo,
          (∫ x in a..1, w.wDeriv x * v.wDeriv x) - (∫ x in a..1, f x * v.rep x) =
            -(fluxRep α f a * v.rep a) := by
        intro a ha
        have hac_f : AbsolutelyContinuousOnInterval (fluxRep α f) a 1 := by
          have hint_sub : IntervalIntegrable (f : ℝ → ℝ) volume a 1 :=
            (l2Unit_intervalIntegrable f).mono_set
              (by rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le zero_le_one]
                  exact Set.Icc_subset_Icc_left ha.1.le)
          have hsub_ac := (hint_sub.absolutelyContinuousOnInterval_intervalIntegral
            (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨le_rfl, ha.2.le⟩)).neg
          refine ((contDiffOn_const (c := fluxRep α f a)).absolutelyContinuousOnInterval.add
            hsub_ac).congr ?_
          rw [Set.uIcc_of_le ha.2.le]
          intro x hx
          have h0a : IntervalIntegrable (f : ℝ → ℝ) volume 0 a :=
            (l2Unit_intervalIntegrable f).mono_set
              (by rw [Set.uIcc_of_le ha.1.le, Set.uIcc_of_le zero_le_one]
                  exact Set.Icc_subset_Icc_right ha.2.le)
          have hax : IntervalIntegrable (f : ℝ → ℝ) volume a x :=
            hint_sub.mono_set (by rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le hx.1]
                                  exact Set.Icc_subset_Icc_right hx.2)
          have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hax
          simp only [Pi.add_apply, Pi.neg_apply, fluxRep]
          split_ifs <;> linarith
        have hibp := hac_f.integral_deriv_mul_eq_sub (rep_ac_on_pos v ha)
        rw [v.rep_one, mul_zero, zero_sub] at hibp
        have hae_sum : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1),
            deriv (fluxRep α f) x * v.rep x + fluxRep α f x * deriv v.rep x =
              w.wDeriv x * v.wDeriv x - f x * v.rep x := by
          have hd := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha.1.le)
            (deriv_fluxRep_ae α f)
          have hg := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha.1.le)
            gMem.coeFn_toLp
          filter_upwards [hd, deriv_rep_ae_pos v ha, hg] with x hdx hvx hgx
          rw [WeightedH1.wDeriv_ofWDeriv, hdx, hvx, hgx]; ring
        rw [← hibp, intervalIntegral.integral_of_le ha.2.le,
          intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le ha.2.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, integral_congr_ae hae_sum]
        exact (integral_sub
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hint_wv).mono_set
            (Set.Ioo_subset_Ioo_left ha.1.le))
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hint_fv).mono_set
            (Set.Ioo_subset_Ioo_left ha.1.le))).symm
      have heq_e : ∫ x in (0 : ℝ)..1, w.wDeriv x * v.wDeriv x = energyBilin α w v := by
        rw [energyBilin_apply, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change w.wDeriv x * v.wDeriv x = ⟪w.wDeriv x, v.wDeriv x⟫_ℝ
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      have heq_f : ∫ x in (0 : ℝ)..1, f x * v.rep x = ⟪f, v.val⟫_ℝ := by
        rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine integral_congr_ae ?_
        filter_upwards [v.rep_ae_eq_val] with x hx
        change f x * v.rep x = ⟪f x, v.val x⟫_ℝ
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      have hlhs : Tendsto
          (fun a => (∫ x in a..1, w.wDeriv x * v.wDeriv x) - ∫ x in a..1, f x * v.rep x)
          (𝓝[>] 0) (𝓝 (energyBilin α w v - ⟪f, v.val⟫_ℝ)) := by
        rw [← heq_e, ← heq_f]
        exact (tendsto_integral_left_zero hint_wv).sub (tendsto_integral_left_zero hint_fv)
      have hrhs0 : Tendsto (fun a => -(fluxRep α f a * v.rep a)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_fluxRep_mul_rep_zero hα2 f v).neg
      have hrhs : Tendsto
          (fun a => (∫ x in a..1, w.wDeriv x * v.wDeriv x) - ∫ x in a..1, f x * v.rep x)
          (𝓝[>] 0) (𝓝 0) :=
        hrhs0.congr'
          (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha; exact (h_ibp a ha).symm)
      exact sub_eq_zero.mp (tendsto_nhds_unique hlhs hrhs)
    have h1 := eq_rieszLaxMilgram hα0 hα2
      (ℓ := (WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) f).toDual)
      (fun v => by
        rw [hw_spec v, ← WeightedHNeg1.pair_apply]
        exact (WeightedHNeg1.pair_ofL2L f v).symm)
    rw [h1]
    have hop := opInv_opApply hα0 hα2 u
    simpa only [opInv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WeightedHNeg1.toStrongDualCLE_apply] using hop
  have hwDeriv : u.1.wDeriv = gLp := by
    rw [← hw_eq]; exact WeightedH1.wDeriv_ofWDeriv hα0 hα2 gLp hwdc
  have hcoe : (u.1.wDeriv : ℝ → ℝ) =ᵐ[volume.restrict unitIoo]
      fun x => x ^ (-(α / 2)) * fluxRep α f x := by
    rw [hwDeriv]; exact gMem.coeFn_toLp
  filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [hx, ← mul_assoc, ← Real.rpow_add hxIoo.1, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Equivalent form of `wDeriv_eq_fluxRep_ae`:
`u.wDeriv x = x^{-\alpha/2} * fluxRep α (opApply hα0 u) x` a.e. on `(0, 1)`. -/
theorem wDeriv_eq_rpow_fluxRep_ae {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : opDomain α) :
    ∀ᵐ x ∂volume.restrict unitIoo,
      u.1.wDeriv x = x ^ (-(α / 2)) * fluxRep α (opApply hα0 u) x := by
  filter_upwards [wDeriv_eq_fluxRep_ae hα0 hα2 u, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [← hx, ← mul_assoc, ← Real.rpow_add hxIoo.1, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The continuous linear map `f ↦ fluxRep α f 1` from `L^2(0, 1)` to `ℝ`. -/
def boundaryDerivOfL2 (α : ℝ) : L2Unit →L[ℝ] ℝ := by
  let L : L2Unit →ₗ[ℝ] ℝ :=
    { toFun := fun f => fluxRep α f 1
      map_add' := fun f g => by
        have hfg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ∫ τ in (0 : ℝ)..s, (f + g : L2Unit) τ =
              (∫ τ in (0 : ℝ)..s, f τ) + ∫ τ in (0 : ℝ)..s, g τ := fun s hs => by
          have hsub : Set.Ioo (0 : ℝ) s ⊆ unitIoo := Set.Ioo_subset_Ioo_right hs.2
          rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
            intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
            integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add f g))]
          exact integral_add ((integrableOn_unitIoo_of_L2 f).mono_set hsub)
            ((integrableOn_unitIoo_of_L2 g).mono_set hsub)
        unfold fluxRep
        split_ifs with hα1
        · have hEq : Set.EqOn
              (fun s => s ^ (-α) * ∫ τ in (0 : ℝ)..s, (f + g : L2Unit) τ)
              (fun s => s ^ (-α) * (∫ τ in (0 : ℝ)..s, f τ) +
                s ^ (-α) * (∫ τ in (0 : ℝ)..s, g τ)) (Set.uIcc 0 1) := by
            rw [Set.uIcc_of_le zero_le_one]
            intro s hs; dsimp only; rw [hfg s hs, mul_add]
          rw [intervalIntegral.integral_congr hEq,
            intervalIntegral.integral_add (fluxRep_wdc_integrable hα1 f)
              (fluxRep_wdc_integrable hα1 g),
            hfg 1 ⟨zero_le_one, le_rfl⟩]; ring
        · rw [hfg 1 ⟨zero_le_one, le_rfl⟩]; ring
      map_smul' := fun c f => by
        have hcf : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ∫ τ in (0 : ℝ)..s, (c • f : L2Unit) τ = c * ∫ τ in (0 : ℝ)..s, f τ := fun s hs => by
          have hsub : Set.Ioo (0 : ℝ) s ⊆ unitIoo := Set.Ioo_subset_Ioo_right hs.2
          rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
            integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c f))]
          simp only [Pi.smul_apply, smul_eq_mul]
          exact integral_const_mul c _
        simp only [RingHom.id_apply, smul_eq_mul]
        unfold fluxRep
        split_ifs with hα1
        · have hEq : Set.EqOn
              (fun s => s ^ (-α) * ∫ τ in (0 : ℝ)..s, (c • f : L2Unit) τ)
              (fun s => c * (s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ)) (Set.uIcc 0 1) := by
            rw [Set.uIcc_of_le zero_le_one]
            intro s hs; dsimp only; rw [hcf s hs]; ring
          rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul,
            hcf 1 ⟨zero_le_one, le_rfl⟩]; ring
        · rw [hcf 1 ⟨zero_le_one, le_rfl⟩]; ring }
  refine L.mkContinuous 2 fun f => ?_
  change |fluxRep α f 1| ≤ 2 * ‖f‖
  have hf1 : |∫ s in (0 : ℝ)..1, f s| ≤ ‖f‖ := by
    simpa using abs_integral_l2Unit_le f zero_le_one le_rfl
  unfold fluxRep
  split_ifs with hα1
  · have hterm1 : |(1 - α) * ∫ s in (0 : ℝ)..1, s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ| ≤ ‖f‖ := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - α)]
      have hint_abs : |∫ s in (0 : ℝ)..1, s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ| ≤
          ∫ s in (0 : ℝ)..1, s ^ (-α) * ‖f‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine le_trans abs_integral_le_integral_abs (integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
            (fluxRep_wdc_integrable hα1 f)).abs
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
            (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α))).mul_const ‖f‖) ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        have h1 : |∫ τ in (0 : ℝ)..s, f τ| ≤ ‖f‖ :=
          le_trans (abs_integral_l2Unit_le f hs.1.le hs.2.le)
            (by
              have hsq : Real.sqrt s ≤ 1 := (Real.sqrt_le_sqrt hs.2.le).trans_eq Real.sqrt_one
              simpa using mul_le_mul_of_nonneg_right hsq (norm_nonneg f))
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs.1.le _)
      have hint_val : ∫ s in (0 : ℝ)..1, s ^ (-α) * ‖f‖ = (1 - α)⁻¹ * ‖f‖ := by
        rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
          Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div,
          show -α + 1 = 1 - α by ring]
      calc (1 - α) * |∫ s in (0 : ℝ)..1, s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ|
          ≤ (1 - α) * ((1 - α)⁻¹ * ‖f‖) := by
            rw [← hint_val]; exact mul_le_mul_of_nonneg_left hint_abs (by linarith)
        _ = ‖f‖ := by field_simp [(by linarith : 1 - α ≠ 0)]
    linarith [abs_sub ((1 - α) * ∫ s in (0 : ℝ)..1, s ^ (-α) * ∫ τ in (0 : ℝ)..s, f τ)
      (∫ s in (0 : ℝ)..1, f s)]
  · rw [abs_neg]; linarith [norm_nonneg f]

@[simp]
theorem boundaryDerivOfL2_apply (α : ℝ) (f : L2Unit) :
    boundaryDerivOfL2 α f = fluxRep α f 1 := by rfl

/-- The boundary normal derivative `u_x(1) = lim_{x → 1⁻} (x^\alpha u_x)(x)` for `u ∈ D(A)`. -/
def boundaryDeriv {α : ℝ} (hα0 : 0 < α) (u : opDomain α) : ℝ :=
  fluxRep α (opApply hα0 u) 1

theorem boundaryDeriv_eq_ofL2 {α : ℝ} (hα0 : 0 < α) (u : opDomain α) :
    boundaryDeriv hα0 u = boundaryDerivOfL2 α (opApply hα0 u) := by rfl

@[simp]
theorem boundaryDeriv_zero {α : ℝ} (hα0 : 0 < α) :
    boundaryDeriv hα0 (0 : opDomain α) = 0 := by
  rw [boundaryDeriv_eq_ofL2, opApply_zero, map_zero]

@[simp]
theorem boundaryDeriv_add {α : ℝ} (hα0 : 0 < α) (u₁ u₂ : opDomain α) :
    boundaryDeriv hα0 (u₁ + u₂) = boundaryDeriv hα0 u₁ + boundaryDeriv hα0 u₂ := by
  rw [boundaryDeriv_eq_ofL2, opApply_add, map_add]; rfl

@[simp]
theorem boundaryDeriv_smul {α : ℝ} (hα0 : 0 < α) (c : ℝ) (u : opDomain α) :
    boundaryDeriv hα0 (c • u) = c * boundaryDeriv hα0 u := by
  rw [boundaryDeriv_eq_ofL2, opApply_smul, map_smul, smul_eq_mul]; rfl

theorem abs_boundaryDeriv_le {α : ℝ} (hα0 : 0 < α) (u : opDomain α) :
    |boundaryDeriv hα0 u| ≤ ‖boundaryDerivOfL2 α‖ * ‖opApply hα0 u‖ := by
  rw [boundaryDeriv_eq_ofL2]
  exact (boundaryDerivOfL2 α).le_opNorm (opApply hα0 u)

/-- For every `u ∈ D(A)`, the canonical representative `u.1.rep` is left-differentiable at `x = 1`
with classical derivative equal to `boundaryDeriv hα0 u`. -/
theorem hasDerivWithinAt_rep_one {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : opDomain α) :
    HasDerivWithinAt u.1.rep (boundaryDeriv hα0 u) (Set.Icc (1 / 2 : ℝ) 1) 1 := by
  let g : ℝ → ℝ := fun s => s ^ (-α) * fluxRep α (opApply hα0 u) s
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.mul (fun s hs => ?_)
      ((fluxRep_continuousOn α (opApply hα0 u)).mono (Set.Icc_subset_Icc_left (by norm_num)))
    exact (Real.continuousAt_rpow_const s (-α) (Or.inl (by linarith [hs.1]))).continuousWithinAt
  have hg1 : g 1 = boundaryDeriv hα0 u := by
    simp [g, boundaryDeriv]
  have hrep_eq : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1,
      u.1.rep y = (∫ s in (1 / 2 : ℝ)..y, g s) - ∫ s in (1 / 2 : ℝ)..1, g s := fun y hy => by
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    rw [WeightedH1.rep_eq_neg_integral u.1 hy0 hy.2]
    have hint_eq : ∫ s in y..1, s ^ (-(α / 2)) * u.1.wDeriv s = ∫ s in y..1, g s := by
      rw [intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hy0.le)
        (wDeriv_eq_rpow_fluxRep_ae hα0 hα2 u), ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      have hs0 : 0 < s := lt_trans hy0 hsIoo.1
      rw [hs, ← mul_assoc, ← Real.rpow_add hs0, show -(α / 2) + -(α / 2) = -α by ring]
    have h1 : IntervalIntegrable g volume (1 / 2) y :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1
    have h2 : IntervalIntegrable g volume y 1 :=
      (hg_cont.mono (Set.Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2
    rw [hint_eq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  have hint_full : IntervalIntegrable g volume (1 / 2) 1 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have hmem_nhds : Set.Icc (1 / 2 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) :=
    Icc_mem_nhdsLE (by norm_num : (1 / 2 : ℝ) < 1)
  have hsm : StronglyMeasurableAtFilter g (𝓝[≤] (1 : ℝ)) volume :=
    ⟨Set.Icc (1 / 2 : ℝ) 1, hmem_nhds, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
  have hc_le : ContinuousWithinAt g (Set.Iic 1) 1 :=
    (hg_cont 1 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin hmem_nhds
  have hhd : HasDerivWithinAt (fun y => ∫ s in (1 / 2 : ℝ)..y, g s) (g 1)
      (Set.Icc (1 / 2 : ℝ) 1) 1 :=
    (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic (1 : ℝ))
      hint_full hsm hc_le).mono Set.Icc_subset_Iic_self
  have hhd' : HasDerivWithinAt (fun y => (∫ s in (1 / 2 : ℝ)..y, g s) - ∫ s in (1 / 2 : ℝ)..1, g s)
      (g 1) (Set.Icc (1 / 2 : ℝ) 1) 1 := by
    simpa using hhd.sub_const (∫ s in (1 / 2 : ℝ)..1, g s)
  rw [hg1] at hhd'
  exact hhd'.congr hrep_eq (hrep_eq 1 ⟨by norm_num, le_rfl⟩)

/-- Exact identification of `boundaryDeriv hα0 u` with the left-hand spatial derivative of `u.1.rep`
at `x = 1`. -/
theorem derivWithin_rep_one {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : opDomain α) :
    derivWithin u.1.rep (Set.Icc (1 / 2 : ℝ) 1) 1 = boundaryDeriv hα0 u :=
  (hasDerivWithinAt_rep_one hα0 hα2 u).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)

/-! ### Density of `D(A)` in `EnergyH1` -/

/-- `D(A)` is dense in `EnergyH1` for every `α ∈ (0, 2)`. -/
theorem opDomain_dense_energyH1 {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Dense { u : EnergyH1 α hα0 hα2 | u.toH1 ∈ opDomain α } := by
  let S : Submodule ℝ (EnergyH1 α hα0 hα2) :=
    { carrier := { u | u.toH1 ∈ opDomain α }
      zero_mem' := (opDomain α).zero_mem
      add_mem' := fun hu hv => (opDomain α).add_mem hu hv
      smul_mem' := fun c _ hu => (opDomain α).smul_mem c hu }
  change Dense (S : Set (EnergyH1 α hα0 hα2))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro v hv
  let u : EnergyH1 α hα0 hα2 := ⟨opInv hα0 hα2 v.toH1.val⟩
  have hinner : ⟪u, v⟫_ℝ = 0 :=
    hv u (S.le_topologicalClosure (opInv_mem_opDomain hα0 hα2 v.toH1.val))
  rw [EnergyH1.inner_eq] at hinner
  have hnorm : ‖v.toH1.val‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← opInv_spec hα0 hα2 v.toH1.val v.toH1, energyBilin_apply]
    exact hinner
  have hval0 : v.toH1.val = 0 := by rw [← norm_eq_zero]; nlinarith [norm_nonneg v.toH1.val]
  exact EnergyH1.ext (weightedH1_val_injective (hval0.trans WeightedH1.val_zero.symm))

/-! ### Wave Phase Space, Generator, and Contraction Semigroups -/

/-- The wave phase space `H^1_\alpha × L^2(0, 1)` with energy norm
`‖(u, v)‖ = (‖x^{\alpha/2} u_x‖_{L^2}^2 + ‖v‖_{L^2}^2)^{1/2}`. -/
abbrev WaveState (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) : Type :=
  WithLp 2 (EnergyH1 α hα0 hα2 × L2Unit)

/-- The domain `D(𝒜) = D(A) × H^1_\alpha` of the wave generator inside `WaveState`. -/
def waveDomain (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) : Submodule ℝ (WaveState α hα0 hα2) where
  carrier := { U | (WithLp.fst U).toH1 ∈ opDomain α ∧ ∃ v : WeightedH1 α, v.val = WithLp.snd U }
  zero_mem' := ⟨(opDomain α).zero_mem, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro U₁ U₂ ⟨hu₁, v₁, hv₁⟩ ⟨hu₂, v₂, hv₂⟩
    exact ⟨(opDomain α).add_mem hu₁ hu₂, ⟨v₁ + v₂, by simp [hv₁, hv₂]⟩⟩
  smul_mem' := by
    rintro c U ⟨hu, v, hv⟩
    exact ⟨(opDomain α).smul_mem c hu, ⟨c • v, by simp [hv]⟩⟩

theorem mem_waveDomain_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {U : WaveState α hα0 hα2} :
    U ∈ waveDomain α hα0 hα2 ↔
      (WithLp.fst U).toH1 ∈ opDomain α ∧ ∃ v : WeightedH1 α, v.val = WithLp.snd U :=
  Iff.rfl

private def waveDomFst {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : waveDomain α hα0 hα2) : opDomain α :=
  ⟨(WithLp.fst U.1).toH1, (mem_waveDomain_iff.mp U.2).1⟩

private def waveDomSnd {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : waveDomain α hα0 hα2) : WeightedH1 α :=
  Classical.choose (mem_waveDomain_iff.mp U.2).2

private lemma waveDomSnd_val {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : waveDomain α hα0 hα2) : (waveDomSnd U).val = WithLp.snd U.1 :=
  Classical.choose_spec (mem_waveDomain_iff.mp U.2).2

private lemma waveDomFst_add {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U₁ U₂ : waveDomain α hα0 hα2) : waveDomFst (U₁ + U₂) = waveDomFst U₁ + waveDomFst U₂ := by
  apply Subtype.ext
  exact EnergyH1.toH1_add (WithLp.fst U₁.1) (WithLp.fst U₂.1)

private lemma waveDomFst_smul {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (c : ℝ) (U : waveDomain α hα0 hα2) : waveDomFst (c • U) = c • waveDomFst U := by
  apply Subtype.ext
  exact EnergyH1.toH1_smul c (WithLp.fst U.1)

private lemma waveDomSnd_add {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U₁ U₂ : waveDomain α hα0 hα2) : waveDomSnd (U₁ + U₂) = waveDomSnd U₁ + waveDomSnd U₂ :=
  weightedH1_val_injective (by
    rw [WeightedH1.val_add, waveDomSnd_val, waveDomSnd_val, waveDomSnd_val]; rfl)

private lemma waveDomSnd_smul {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (c : ℝ) (U : waveDomain α hα0 hα2) : waveDomSnd (c • U) = c • waveDomSnd U :=
  weightedH1_val_injective (by rw [WeightedH1.val_smul, waveDomSnd_val, waveDomSnd_val]; rfl)

/-- The wave operator `𝒜(u, v) = (v, -A u)` on `WaveState α hα0 hα2` with domain
`D(𝒜) = D(A) × H^1_\alpha`. -/
def waveGenerator (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    WaveState α hα0 hα2 →ₗ.[ℝ] WaveState α hα0 hα2 where
  domain := waveDomain α hα0 hα2
  toFun :=
    { toFun := fun U => WithLp.toLp 2 (⟨waveDomSnd U⟩, -opApply hα0 (waveDomFst U))
      map_add' := fun U₁ U₂ => (WithLp.ofLp_injective 2) (Prod.ext
        (EnergyH1.ext (waveDomSnd_add U₁ U₂))
        (by
          change -opApply hα0 (waveDomFst (U₁ + U₂)) =
            -opApply hα0 (waveDomFst U₁) + -opApply hα0 (waveDomFst U₂)
          rw [waveDomFst_add, opApply_add, neg_add]))
      map_smul' := fun c U => (WithLp.ofLp_injective 2) (Prod.ext
        (EnergyH1.ext (waveDomSnd_smul c U))
        (by
          change -opApply hα0 (waveDomFst (c • U)) = c • (-opApply hα0 (waveDomFst U))
          rw [waveDomFst_smul, opApply_smul, smul_neg])) }

theorem mem_waveGenerator_domain_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : WaveState α hα0 hα2} :
    U ∈ (waveGenerator α hα0 hα2).domain ↔
      (WithLp.fst U).toH1 ∈ opDomain α ∧ ∃ v : WeightedH1 α, v.val = WithLp.snd U :=
  Iff.rfl

theorem waveGenerator_apply {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : (waveGenerator α hα0 hα2).domain) {v : WeightedH1 α}
    (hv : v.val = WithLp.snd (U : WaveState α hα0 hα2)) :
    waveGenerator α hα0 hα2 U =
      WithLp.toLp 2 (⟨v⟩, -opApply hα0
        ⟨(WithLp.fst (U : WaveState α hα0 hα2)).toH1,
          (mem_waveGenerator_domain_iff.mp U.2).1⟩) := by
  apply (WithLp.ofLp_injective 2)
  refine Prod.ext (EnergyH1.ext ?_) rfl
  exact weightedH1_val_injective ((waveDomSnd_val U).trans hv.symm)

/-- The wave generator is skew-symmetric: `⟪𝒜 U, U⟫ = 0` for all `U ∈ D(𝒜)`. -/
theorem inner_waveGenerator_self {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (U : (waveGenerator α hα0 hα2).domain) :
    ⟪waveGenerator α hα0 hα2 U, (U : WaveState α hα0 hα2)⟫_ℝ = 0 := by
  obtain ⟨hu, v, hv⟩ := mem_waveGenerator_domain_iff.mp U.2
  rw [waveGenerator_apply U hv, WithLp.prod_inner_apply]
  change ⟪(⟨v⟩ : EnergyH1 α hα0 hα2), WithLp.fst (U : WaveState α hα0 hα2)⟫_ℝ +
    ⟪-opApply hα0 ⟨(WithLp.fst (U : WaveState α hα0 hα2)).toH1, hu⟩,
      WithLp.snd (U : WaveState α hα0 hα2)⟫_ℝ = 0
  rw [← hv, EnergyH1.inner_eq, ← energyBilin_apply, energyBilin_symm,
    opApply_spec hα0 ⟨(WithLp.fst (U : WaveState α hα0 hα2)).toH1, hu⟩ v,
    inner_neg_left, add_neg_cancel]

/-- The wave generator is dissipative on `WaveState`. -/
theorem isDissipative_waveGenerator (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    TauCeti.Semigroups.IsDissipative (waveGenerator α hα0 hα2) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro U; rw [inner_waveGenerator_self hα0 hα2 U]

/-- The wave generator is m-dissipative on `WaveState`. -/
theorem isMDissipative_waveGenerator (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    TauCeti.Semigroups.IsMDissipative (waveGenerator α hα0 hα2) := by
  refine (isDissipative_waveGenerator α hα0 hα2).isMDissipative zero_lt_one fun Y => ?_
  let p : EnergyH1 α hα0 hα2 := WithLp.fst Y
  let q : L2Unit := WithLp.snd Y
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  let ℓ : StrongDual ℝ (WeightedH1 α) := (innerSL ℝ (p.toH1.val + q)).comp WeightedH1.valL
  let u : WeightedH1 α := (InnerProductSpace.toDual ℝ (WeightedH1 α)).symm ℓ
  have hu_spec : ∀ w : WeightedH1 α,
      energyBilin α u w = ⟪p.toH1.val + q - u.val, w.val⟫_ℝ := by
    intro w
    have hriesz : ⟪u, w⟫_ℝ = ⟪p.toH1.val + q, w.val⟫_ℝ := by
      rw [show u = (InnerProductSpace.toDual ℝ (WeightedH1 α)).symm ℓ from rfl,
        InnerProductSpace.toDual_symm_apply]
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, WeightedH1.valL_apply]
    rw [WeightedH1.inner_eq] at hriesz
    rw [energyBilin_apply, inner_sub_left]; linarith
  have hu_dom : u ∈ opDomain α := ⟨p.toH1.val + q - u.val, hu_spec⟩
  have hop : opApply hα0 ⟨u, hu_dom⟩ = p.toH1.val + q - u.val := (eq_opApply hα0 hu_spec).symm
  let v : WeightedH1 α := u - p.toH1
  let U : WaveState α hα0 hα2 := WithLp.toLp 2 (⟨u⟩, v.val)
  have hU_dom : U ∈ (waveGenerator α hα0 hα2).domain :=
    mem_waveGenerator_domain_iff.mpr ⟨hu_dom, ⟨v, rfl⟩⟩
  refine ⟨⟨U, hU_dom⟩, ?_⟩
  dsimp only
  rw [one_smul, waveGenerator_apply ⟨U, hU_dom⟩ (v := v) rfl]
  apply (WithLp.ofLp_injective 2)
  refine Prod.ext (EnergyH1.ext (by change u - v = p.toH1; simp [v])) ?_
  change v.val - -opApply hα0 ⟨u, hu_dom⟩ = q
  rw [hop, sub_neg_eq_add]; simp only [v, WeightedH1.val_sub]; abel

/-- The domain `D(𝒜)` is dense in `WaveState`. -/
theorem dense_domain_waveGenerator (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    Dense ((waveGenerator α hα0 hα2).domain : Set (WaveState α hα0 hα2)) := by
  have hprod : Dense ({ u : EnergyH1 α hα0 hα2 | u.toH1 ∈ opDomain α } ×ˢ
      Set.range (WeightedH1.val (α := α))) :=
    (opDomain_dense_energyH1 hα0 hα2).prod (weightedH1_val_dense hα0)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).symm
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨y, hy1, hu, v, hv⟩ := mem_closure_iff.1 (hprod (e.symm x)) (e ⁻¹' U)
    (hU.preimage e.continuous) (by simpa using hxU)
  exact ⟨e y, hy1, mem_waveGenerator_domain_iff.mpr ⟨hu, v, hv⟩⟩

/-- The Lumer-Phillips `C_0`-contraction semigroup on `WaveState` generated by `waveGenerator`. -/
def waveSemigroup (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    TauCeti.Semigroups.ContractionSemigroup (WaveState α hα0 hα2) :=
  Classical.choose
    ((isMDissipative_waveGenerator α hα0 hα2).exists_contractionSemigroup_generator_eq
      (dense_domain_waveGenerator α hα0 hα2))

/-- The infinitesimal generator of `waveSemigroup` is `waveGenerator`. -/
theorem waveSemigroup_generator (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.generator =
      waveGenerator α hα0 hα2 :=
  Classical.choose_spec
    ((isMDissipative_waveGenerator α hα0 hα2).exists_contractionSemigroup_generator_eq
      (dense_domain_waveGenerator α hα0 hα2))

/-! ### Velocity-Reversal Isometry and Backward Wave Semigroup -/

/-- The velocity-reversal linear isometry `(u, v) ↦ (u, -v)` on `WaveState`. -/
def flipState (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    WaveState α hα0 hα2 ≃ₗᵢ[ℝ] WaveState α hα0 hα2 where
  toFun U := WithLp.toLp 2 (WithLp.fst U, -WithLp.snd U)
  invFun U := WithLp.toLp 2 (WithLp.fst U, -WithLp.snd U)
  map_add' U₁ U₂ := (WithLp.ofLp_injective 2) (Prod.ext rfl (neg_add _ _))
  map_smul' c U := (WithLp.ofLp_injective 2) (Prod.ext rfl (smul_neg c _).symm)
  left_inv U := (WithLp.ofLp_injective 2) (Prod.ext rfl (neg_neg _))
  right_inv U := (WithLp.ofLp_injective 2) (Prod.ext rfl (neg_neg _))
  norm_map' U := by
    change ‖WithLp.toLp 2 (WithLp.fst U, -WithLp.snd U)‖ = ‖U‖
    have hsq : ‖WithLp.toLp 2 (WithLp.fst U, -WithLp.snd U)‖ ^ 2 = ‖U‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.fst U, -WithLp.snd U)), norm_nonneg U]

@[simp]
theorem flipState_fst {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (U : WaveState α hα0 hα2) :
    WithLp.fst (flipState α hα0 hα2 U) = WithLp.fst U := by rfl

@[simp]
theorem flipState_snd {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (U : WaveState α hα0 hα2) :
    WithLp.snd (flipState α hα0 hα2 U) = -WithLp.snd U := by rfl

@[simp]
theorem flipState_symm (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    (flipState α hα0 hα2).symm = flipState α hα0 hα2 := by rfl

@[simp]
theorem flipState_apply_flipState {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : WaveState α hα0 hα2) :
    flipState α hα0 hα2 (flipState α hα0 hα2 U) = U :=
  (flipState α hα0 hα2).left_inv U

theorem flipState_mem_waveGenerator_domain_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : WaveState α hα0 hα2} :
    flipState α hα0 hα2 U ∈ (waveGenerator α hα0 hα2).domain ↔
      U ∈ (waveGenerator α hα0 hα2).domain := by
  rw [mem_waveGenerator_domain_iff, mem_waveGenerator_domain_iff]
  constructor <;> rintro ⟨hu, v, hv⟩ <;> refine ⟨hu, -v, ?_⟩
  · rw [WeightedH1.val_neg, hv, flipState_snd, neg_neg]
  · rw [WeightedH1.val_neg, hv, flipState_snd]

theorem waveGenerator_flipState {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (U : (waveGenerator α hα0 hα2).domain) :
    waveGenerator α hα0 hα2
        ⟨flipState α hα0 hα2 U, flipState_mem_waveGenerator_domain_iff.mpr U.2⟩ =
      -(flipState α hα0 hα2 (waveGenerator α hα0 hα2 U)) := by
  obtain ⟨v, hv⟩ := (mem_waveGenerator_domain_iff.mp U.2).2
  have hv' : (-v).val = WithLp.snd (flipState α hα0 hα2 U) := by
    rw [WeightedH1.val_neg, hv, flipState_snd]
  rw [waveGenerator_apply _ hv', waveGenerator_apply U hv]
  apply (WithLp.ofLp_injective 2)
  refine Prod.ext (EnergyH1.ext rfl) ?_
  change -opApply hα0 ⟨(WithLp.fst U.1).toH1, (mem_waveGenerator_domain_iff.mp U.2).1⟩ =
    -(-(-opApply hα0 ⟨(WithLp.fst U.1).toH1, (mem_waveGenerator_domain_iff.mp U.2).1⟩))
  simp

/-- The backward contraction semigroup `t ↦ flipState ∘ S(t) ∘ flipState`, generated by
`-waveGenerator`. -/
def backwardWaveSemigroup (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    TauCeti.Semigroups.ContractionSemigroup (WaveState α hα0 hα2) where
  toStronglyContinuousSemigroup :=
    (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.similar
      (flipState α hα0 hα2).toContinuousLinearEquiv
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun U => ?_
    rw [one_mul]
    change ‖((waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.similar
      (flipState α hα0 hα2).toContinuousLinearEquiv) t U‖ ≤ ‖U‖
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply]
    change ‖flipState α hα0 hα2 ((waveSemigroup α hα0 hα2) t (flipState α hα0 hα2 U))‖ ≤ ‖U‖
    rw [(flipState α hα0 hα2).norm_map]
    calc ‖(waveSemigroup α hα0 hα2) t (flipState α hα0 hα2 U)‖
        ≤ ‖(waveSemigroup α hα0 hα2) t‖ * ‖flipState α hα0 hα2 U‖ :=
          ((waveSemigroup α hα0 hα2) t).le_opNorm _
      _ ≤ 1 * ‖flipState α hα0 hα2 U‖ :=
          mul_le_mul_of_nonneg_right ((waveSemigroup α hα0 hα2).contracting t) (norm_nonneg _)
      _ = ‖U‖ := by rw [one_mul, (flipState α hα0 hα2).norm_map]

theorem backwardWaveSemigroup_realOperator_apply {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (t : ℝ) (U : WaveState α hα0 hα2) :
    (backwardWaveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator t U =
      flipState α hα0 hα2 ((waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator t
        (flipState α hα0 hα2 U)) :=
  (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.similar_realOperator_apply
    (flipState α hα0 hα2).toContinuousLinearEquiv t U

/-- The infinitesimal generator of `backwardWaveSemigroup` is `-waveGenerator`. -/
theorem backwardWaveSemigroup_generator (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    (backwardWaveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.generator =
      -(waveGenerator α hα0 hα2) := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  let e := (flipState α hα0 hα2).toContinuousLinearEquiv
  have hgenS : S.generator = waveGenerator α hα0 hα2 := waveSemigroup_generator α hα0 hα2
  have hdomS : S.domain = (waveGenerator α hα0 hα2).domain := by
    rw [← S.generator_domain, hgenS]
  refine LinearPMap.ext ?_ ?_
  · ext U
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
    change U ∈ (S.similar e).domain ↔ U ∈ (-(waveGenerator α hα0 hα2)).domain
    rw [S.mem_similar_domain_iff e U, hdomS]
    exact flipState_mem_waveGenerator_domain_iff
  · intro U hU₁ hU₂
    have h1 := S.similar_generator_apply e
      (by rwa [← (S.similar e).generator_domain] : U ∈ (S.similar e).domain)
    change (S.similar e).generator ⟨U, hU₁⟩ = -(waveGenerator α hα0 hα2 ⟨U, hU₂⟩)
    rw [h1]
    have h2 : S.generator ⟨e.symm U, by rw [S.generator_domain, hdomS]; exact
        flipState_mem_waveGenerator_domain_iff.mpr hU₂⟩ =
      waveGenerator α hα0 hα2 ⟨flipState α hα0 hα2 U,
        flipState_mem_waveGenerator_domain_iff.mpr hU₂⟩ :=
      LinearPMap.congr_fun hgenS _ _
    rw [h2, waveGenerator_flipState ⟨U, hU₂⟩]
    change flipState α hα0 hα2 (-(flipState α hα0 hα2 (waveGenerator α hα0 hα2 ⟨U, hU₂⟩))) = _
    rw [map_neg, flipState_apply_flipState]

/-- Energy conservation: `waveSemigroup` acts by linear isometries on `WaveState`. -/
theorem waveSemigroup_norm_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ)
    (U : WaveState α hα0 hα2) :
    ‖(waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator t U‖ = ‖U‖ := by
  let S := waveSemigroup α hα0 hα2
  let T := backwardWaveSemigroup α hα0 hα2
  have hgen : T.toStronglyContinuousSemigroup.generator =
      -S.toStronglyContinuousSemigroup.generator := by
    rw [backwardWaveSemigroup_generator, waveSemigroup_generator]
  have hle : ‖S.toStronglyContinuousSemigroup.realOperator t U‖ ≤ ‖U‖ := by
    calc ‖S.toStronglyContinuousSemigroup.realOperator t U‖
        ≤ ‖S.toStronglyContinuousSemigroup.realOperator t‖ * ‖U‖ :=
          (S.toStronglyContinuousSemigroup.realOperator t).le_opNorm U
      _ ≤ 1 * ‖U‖ := mul_le_mul_of_nonneg_right (S.contracting_real t) (norm_nonneg U)
      _ = ‖U‖ := one_mul _
  have hge : ‖U‖ ≤ ‖S.toStronglyContinuousSemigroup.realOperator t U‖ := by
    have hinv :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.apply_apply_eq_self_of_generator_eq_neg'
        hgen t.toNNReal U
    rw [S.toStronglyContinuousSemigroup.realOperator_def]
    calc ‖U‖ = ‖T.toStronglyContinuousSemigroup t.toNNReal
            (S.toStronglyContinuousSemigroup t.toNNReal U)‖ := by rw [hinv]
      _ ≤ ‖T.toStronglyContinuousSemigroup t.toNNReal‖ *
            ‖S.toStronglyContinuousSemigroup t.toNNReal U‖ :=
          (T.toStronglyContinuousSemigroup t.toNNReal).le_opNorm _
      _ ≤ 1 * ‖S.toStronglyContinuousSemigroup t.toNNReal U‖ :=
          mul_le_mul_of_nonneg_right (T.contracting t.toNNReal) (norm_nonneg _)
      _ = ‖S.toStronglyContinuousSemigroup t.toNNReal U‖ := one_mul _
  exact le_antisymm hle hge

/-! ### `L^1`-Duhamel Formula on `[0, T]` -/

/-- The `L^1`-Duhamel solution map for the inhomogeneous degenerate wave equation on `[0, T]`. -/
def waveDuhamel {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (f : L1L2Space T)
    (u₀ : WeightedH1 α) (u₁ : L2Unit) (t : ℝ) : WaveState α hα0 hα2 :=
  (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator t
      (WithLp.toLp 2 (⟨u₀⟩, u₁)) +
    ∫ s in Set.Ioc 0 t,
      (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
        (WithLp.toLp 2 (0, f s))

theorem waveDuhamel_apply {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (f : L1L2Space T)
    (u₀ : WeightedH1 α) (u₁ : L2Unit) (t : ℝ) :
    waveDuhamel hα0 hα2 f u₀ u₁ t =
      (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator t
          (WithLp.toLp 2 (⟨u₀⟩, u₁)) +
        ∫ s in Set.Ioc 0 t,
          (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
            (WithLp.toLp 2 (0, f s)) := by
  rfl

@[simp]
theorem waveDuhamel_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (f : L1L2Space T)
    (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    waveDuhamel hα0 hα2 f u₀ u₁ 0 = WithLp.toLp 2 (⟨u₀⟩, u₁) := by
  simp [waveDuhamel]

private lemma waveDuhamel_integrand_aestronglyMeasurable {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (f : L1L2Space T) (t : ℝ) :
    AEStronglyMeasurable
      (fun s => (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
        (WithLp.toLp 2 (0, f s)))
      (volume.restrict (timeIoo T)) := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  have hf_meas : AEStronglyMeasurable (f : ℝ → L2Unit) (volume.restrict (timeIoo T)) :=
    Lp.aestronglyMeasurable f
  let g := hf_meas.mk (f : ℝ → L2Unit)
  have hg_sm : StronglyMeasurable g := hf_meas.stronglyMeasurable_mk
  let φ : ℕ → SimpleFunc ℝ L2Unit := hg_sm.approx
  have hφ_sm : ∀ n, StronglyMeasurable
      (fun s => S.realOperator (t - s) (WithLp.toLp 2 (0, φ n s))) := fun n => by
    have hcont : ∀ c : L2Unit, StronglyMeasurable
        (fun s : ℝ => S.realOperator (t - s) (WithLp.toLp 2 (0, c))) := fun c =>
      ((S.continuous_realOperator_apply (WithLp.toLp 2 (0, c))).comp
        (continuous_const.sub continuous_id)).stronglyMeasurable
    have heq : (fun s => S.realOperator (t - s) (WithLp.toLp 2 (0, φ n s))) =
        fun s => ∑ c ∈ (φ n).range, (φ n ⁻¹' {c}).indicator
          (fun r => S.realOperator (t - r) (WithLp.toLp 2 (0, c))) s := by
      ext s
      rw [Finset.sum_eq_single (φ n s)]
      · simp
      · intro c _ hne; rw [Set.indicator_of_notMem]; simp [Ne.symm hne]
      · intro hnot; exact absurd ((φ n).mem_range_self s) hnot
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum _ fun c _ =>
      (hcont c).indicator ((φ n).measurableSet_fiber c)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hφ_sm n).aestronglyMeasurable) ?_
  filter_upwards [hf_meas.ae_eq_mk] with s hs
  rw [hs]
  have h2 : Continuous (fun y : L2Unit => S.realOperator (t - s) (WithLp.toLp 2 (0, y))) :=
    (S.realOperator (t - s)).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  exact h2.continuousAt.tendsto.comp (hg_sm.tendsto_approx s)

private lemma norm_waveDuhamel_integrand_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (t s : ℝ) (y : L2Unit) :
    ‖(waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
        (WithLp.toLp 2 (0, y))‖ ≤ ‖y‖ := by
  rw [waveSemigroup_norm_eq hα0 hα2 (t - s)]
  have hsq : ‖(WithLp.toLp 2 (0, y) : WaveState α hα0 hα2)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (0, y) : WaveState α hα0 hα2), norm_nonneg y]

/-- Energy bound for the `L^1`-Duhamel solution on `[0, T]`. -/
theorem norm_waveDuhamel_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (f : L1L2Space T)
    (u₀ : WeightedH1 α) (u₁ : L2Unit) {t : ℝ} (_ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖waveDuhamel hα0 hα2 f u₀ u₁ t‖ ≤
      ‖(WithLp.toLp 2 (⟨u₀⟩, u₁) : WaveState α hα0 hα2)‖ + ‖f‖ := by
  unfold waveDuhamel
  refine le_trans (norm_add_le _ _) (add_le_add (le_of_eq (waveSemigroup_norm_eq hα0 hα2 t _)) ?_)
  have hnorm_f : ∫ s in timeIoo T, ‖f s‖ = ‖f‖ := (L1.norm_eq_integral_norm f).symm
  have hint_f : IntegrableOn (fun s => ‖f s‖) (timeIoo T) volume :=
    (Lp.memLp f).integrable le_rfl |>.norm
  have hsub : Set.Ioo 0 t ⊆ timeIoo T := Set.Ioo_subset_Ioo_right htT
  have hint_sub : IntegrableOn (fun s => ‖f s‖) (Set.Ioo 0 t) volume := hint_f.mono_set hsub
  calc ‖∫ s in Set.Ioc 0 t,
          (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
            (WithLp.toLp 2 (0, f s))‖
      ≤ ∫ s in Set.Ioc 0 t,
          ‖(waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
            (WithLp.toLp 2 (0, f s))‖ := norm_integral_le_integral_norm _
    _ = ∫ s in Set.Ioo 0 t,
          ‖(waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
            (WithLp.toLp 2 (0, f s))‖ := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    _ ≤ ∫ s in Set.Ioo 0 t, ‖f s‖ := by
        have hmeas := (waveDuhamel_integrand_aestronglyMeasurable hα0 hα2 f t).mono_measure
          (Measure.restrict_mono hsub le_rfl)
        have hint_lhs : IntegrableOn
            (fun s => ‖(waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator
              (t - s) (WithLp.toLp 2 (0, f s))‖) (Set.Ioo 0 t) volume :=
          hint_sub.mono' hmeas.norm (ae_of_all _ fun s => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact norm_waveDuhamel_integrand_le hα0 hα2 t s (f s))
        exact integral_mono hint_lhs hint_sub fun s =>
          norm_waveDuhamel_integrand_le hα0 hα2 t s (f s)
    _ ≤ ∫ s in timeIoo T, ‖f s‖ :=
        setIntegral_mono_set hint_f (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall hsub)
    _ = ‖f‖ := hnorm_f

/-- The `L^1`-Duhamel solution is continuous on `[0, T]` for `T > 0`. -/
theorem continuousOn_waveDuhamel {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (_hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    ContinuousOn (waveDuhamel hα0 hα2 f u₀ u₁) (Set.Icc 0 T) := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  have h1 : ContinuousOn (fun t => S.realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁))) (Set.Icc 0 T) :=
    (S.continuous_realOperator_apply _).continuousOn
  let F : ℝ → ℝ → WaveState α hα0 hα2 := fun t s =>
    (Set.Ioc 0 t).indicator (fun r => S.realOperator (t - r) (WithLp.toLp 2 (0, f r))) s
  have h2 : ContinuousOn (fun t => ∫ s in timeIoo T, F t s) (Set.Icc 0 T) := by
    intro t₀ _
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun s => ‖f s‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t =>
        (waveDuhamel_integrand_aestronglyMeasurable hα0 hα2 f t).indicator measurableSet_Ioc
    · exact Eventually.of_forall fun t => ae_of_all _ fun s => by
        by_cases hs : s ∈ Set.Ioc 0 t
        · simp only [F, Set.indicator_of_mem hs]
          exact norm_waveDuhamel_integrand_le hα0 hα2 t s (f s)
        · simp [F, Set.indicator_of_notMem hs]
    · exact (Lp.memLp f).integrable le_rfl |>.norm
    · have hae_ne : ∀ᵐ s ∂volume.restrict (timeIoo T), s ≠ t₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioo] with s hne hsIoo
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hEq : (fun t => F t s) =ᶠ[𝓝[Set.Icc 0 T] t₀]
            (fun t => S.realOperator (t - s) (WithLp.toLp 2 (0, f s))) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
          have hmem : s ∈ Set.Ioc 0 t := ⟨hsIoo.1, ht.le⟩
          simp [F, Set.indicator_of_mem hmem]
        have hcont : ContinuousWithinAt
            (fun t => S.realOperator (t - s) (WithLp.toLp 2 (0, f s))) (Set.Icc 0 T) t₀ :=
          ((S.continuous_realOperator_apply _).comp
            (continuous_id.sub continuous_const)).continuousWithinAt
        have hmem0 : s ∈ Set.Ioc 0 t₀ := ⟨hsIoo.1, hlt.le⟩
        exact hcont.congr_of_eventuallyEq hEq (by simp [F, Set.indicator_of_mem hmem0])
      · have hEq : (fun t => F t s) =ᶠ[𝓝[Set.Icc 0 T] t₀] (fun _ => (0 : WaveState α hα0 hα2)) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
          have hnot : s ∉ Set.Ioc 0 t := fun h => not_le.mpr ht h.2
          simp [F, Set.indicator_of_notMem hnot]
        have hnot0 : s ∉ Set.Ioc 0 t₀ := fun h => not_le.mpr hgt h.2
        exact continuousWithinAt_const.congr_of_eventuallyEq hEq
          (by simp [F, Set.indicator_of_notMem hnot0])
  have heq : Set.EqOn (fun t => ∫ s in Set.Ioc 0 t,
      S.realOperator (t - s) (WithLp.toLp 2 (0, f s)))
      (fun t => ∫ s in timeIoo T, F t s) (Set.Icc 0 T) := by
    intro t ht
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (t := ({t} : Set ℝ)) (fun x hx => ?_) (by simp)
      rcases hx with ⟨⟨hx0, hxt⟩, hnot⟩
      by_contra hne
      exact hnot ⟨⟨hx0, lt_of_lt_of_le (lt_of_le_of_ne hxt hne) ht.2⟩, ⟨hx0, hxt⟩⟩
    · have hempty : (timeIoo T ∩ Set.Ioc 0 t) \ Set.Ioc 0 t = ∅ := by ext x; simp
      rw [hempty, measure_empty]
  exact h1.add (h2.congr heq)

/-- The Duhamel integrand is Bochner integrable on `(0, t]` for every `0 ≤ t ≤ T`. -/
theorem waveDuhamel_integrand_integrableOn {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) {t : ℝ} (htT : t ≤ T) :
    IntegrableOn
      (fun s => (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.realOperator (t - s)
        (WithLp.toLp 2 (0, f s)))
      (Set.Ioc 0 t) volume := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub : Set.Ioo 0 t ⊆ timeIoo T := Set.Ioo_subset_Ioo_right htT
  have hint_f0 : IntegrableOn (fun s => ‖f s‖) (timeIoo T) volume :=
    (Lp.memLp f).integrable le_rfl |>.norm
  have hint_f : IntegrableOn (fun s => ‖f s‖) (Set.Ioo 0 t) volume := hint_f0.mono_set hsub
  have hmeas := (waveDuhamel_integrand_aestronglyMeasurable hα0 hα2 f t).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  exact hint_f.mono' hmeas (ae_of_all _ fun s => norm_waveDuhamel_integrand_le hα0 hα2 t s (f s))

end Papers.arxiv_2209_02108
