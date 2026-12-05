module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03585.LinearOperator

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Density of the Operator Domain `D(𝒜)` in the Energy Space `ℋ`

This module proves that `H²(0, 1) ∩ H¹₀(0, 1)` is dense in `H¹₀(0, 1)`, that
`L²(0, 1; H¹(0, 1))` is dense in `L²((0, 1)²)`, and consequently that the operator domain
`D(𝒜)` (`\eqref{3:2}`) is dense in the energy Hilbert space `ℋ` (`\eqref{3:3}`), as required in
the proof of Lemma 3.1 (`\label{L:3:1}`).

## Main declarations

* `dense_isH2Dirichlet`: density of `H²(0, 1) ∩ H¹₀(0, 1)` in `H¹₀(0, 1)`.
* `dense_isH1Delay`: density of `L²(0, 1; H¹(0, 1))` in `L²((0, 1)²)`.
* `dense_operatorDomain`: density of `D(𝒜)` in `ℋ`.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2: `\eqref{3:2}` (`operatorDomain`), `\eqref{3:3}` (`EnergySpace`).
  - Section 3: Lemma 3.1 `\label{L:3:1}` (`dense_operatorDomain`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalDD : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareDD : IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

private lemma ae_prod_of_ae_fst_IooDD {Q : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂unitIntervalMeasure, ∀ y ∈ Ioo (0 : ℝ) 1, Q (x, y)) :
    ∀ᵐ p ∂unitSquareMeasure, Q p := by
  let S := toMeasurable unitIntervalMeasure {x | ¬ ∀ y ∈ Ioo (0 : ℝ) 1, Q (x, y)}
  have hS_null : unitIntervalMeasure S = 0 := by
    rw [measure_toMeasurable, ae_iff] at *
    exact h
  have hprod_null : unitSquareMeasure (S ×ˢ univ ∪ univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [unitSquareMeasure_def, Measure.prod_prod, hS_null, zero_mul]
    · rw [unitSquareMeasure_def, Measure.prod_prod]
      have h2 : unitIntervalMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl,
          compl_inter_self, measure_empty]
      rw [h2, mul_zero]
  rw [Filter.Eventually, mem_ae_iff]
  refine measure_mono_null (fun p hp => ?_) hprod_null
  simp only [mem_compl_iff, mem_ofPred_eq, mem_union, mem_prod, mem_univ,
    and_true, true_and] at hp ⊢
  by_cases hy : p.2 ∈ Ioo (0 : ℝ) 1
  · exact Or.inl (subset_toMeasurable _ _ fun hall => hp (hall p.2 hy))
  · exact Or.inr hy

private lemma ae_prod_of_ae_ae_smeasDD {f : L2SquareSpace} {g : ℝ × ℝ → ℝ}
    (hg : StronglyMeasurable g)
    (h : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, f (x, y) = g (x, y)) :
    f =ᵐ[unitSquareMeasure] g := by
  have hmf := Lp.aestronglyMeasurable f
  let mf := hmf.mk f
  have hmeas : MeasurableSet {p : ℝ × ℝ | mf p = g p} :=
    measurableSet_eq_fun hmf.stronglyMeasurable_mk.measurable hg.measurable
  have hae_m : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, mf (x, y) = g (x, y) := by
    have h1 : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, f (x, y) = mf (x, y) := by
      have hae := hmf.ae_eq_mk
      exact Measure.ae_ae_of_ae_prod hae
    filter_upwards [h, h1] with x hx h1x
    filter_upwards [hx, h1x] with y hy h1y
    rw [← h1y, hy]
  have hm_prod : mf =ᵐ[unitSquareMeasure] g := by
    rw [unitSquareMeasure_def]
    exact (Measure.ae_prod_iff_ae_ae hmeas).mpr hae_m
  exact hmf.ae_eq_mk.trans hm_prod

private lemma ae_uIoc_of_ae_unitIntervalDD {P : ℝ → Prop}
    (h : ∀ᵐ s ∂unitIntervalMeasure, P s) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ᵐ s, s ∈ uIoc 0 y → P s := by
  rw [uIoc_of_le hy0]
  have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), P s := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact h
  exact (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy1) h_ioc)

/-! ### Section 1: Density of `H²(0, 1) ∩ H¹₀(0, 1)` in `H¹₀(0, 1)` -/

private def h10LaplacianBilin : H10Space →L[ℝ] H10Space →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => ⟪u, v⟫_ℝ
          map_add' := fun v₁ v₂ => inner_add_right u v₁ v₂
          map_smul' := fun c v => inner_smul_right u v c }
      map_add' := fun u₁ u₂ => by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun c u => by ext v; exact inner_smul_left u v c }
    1 fun u v => by rw [one_mul]; exact abs_real_inner_le_norm u v

private lemma h10LaplacianBilin_coercive : IsCoercive h10LaplacianBilin := by
  refine ⟨1, zero_lt_one, fun u => ?_⟩
  change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  nlinarith

/-- `H²(0, 1) ∩ H¹₀(0, 1)` is dense in `H¹₀(0, 1)`. -/
theorem dense_isH2Dirichlet : Dense {u : H10Space | IsH2Dirichlet u} := by
  let S : Submodule ℝ H10Space :=
    { carrier := {u : H10Space | IsH2Dirichlet u}
      zero_mem' := isH2Dirichlet_zero
      add_mem' := fun hu hv => isH2Dirichlet_add hu hv
      smul_mem' := fun c _ hu => isH2Dirichlet_smul c hu }
  change Dense (S : Set H10Space)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have horth_bot : Sᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    rw [Submodule.mem_orthogonal] at hu
    let ℓ : StrongDual ℝ H10Space :=
      LinearMap.mkContinuous
        { toFun := fun φ => ⟪h10Val u, h10Val φ⟫_ℝ
          map_add' := fun φ₁ φ₂ => by rw [h10Val_add, inner_add_right]
          map_smul' := fun c φ => by simp [h10Val_smul, inner_smul_right] }
        ‖h10Val u‖ fun φ => by
          calc |⟪h10Val u, h10Val φ⟫_ℝ|
              ≤ ‖h10Val u‖ * ‖h10Val φ‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖h10Val u‖ * ‖φ‖ := by
                gcongr
                have h := h10_norm_sq_eq φ
                nlinarith [sq_nonneg ‖h10Deriv φ‖, norm_nonneg (h10Val φ), norm_nonneg φ]
    obtain ⟨w, hw, _⟩ := h10LaplacianBilin_coercive.existsUnique_forall_eq ℓ
    have hwH2 : IsH2Dirichlet w := by
      rw [isH2Dirichlet_iff]
      refine ⟨h10Val w - h10Val u, fun φ => ?_⟩
      have hbil : ⟪w, φ⟫_ℝ = ⟪h10Val u, h10Val φ⟫_ℝ := hw φ
      have hinner : ⟪w, φ⟫_ℝ = ⟪h10Val w, h10Val φ⟫_ℝ + ⟪h10Deriv w, h10Deriv φ⟫_ℝ := by
        have h1 := h10_norm_sq_eq (w + φ)
        have h2 := h10_norm_sq_eq (w - φ)
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq] at h1 h2
        rw [h10Val_add, h10Deriv_add, real_inner_add_add_self, real_inner_add_add_self,
          real_inner_add_add_self] at h1
        rw [h10Val_sub, h10Deriv_sub, real_inner_sub_sub_self, real_inner_sub_sub_self,
          real_inner_sub_sub_self] at h2
        linarith
      have hsub : ⟪h10Deriv w, h10Deriv φ⟫_ℝ = -⟪h10Val w - h10Val u, h10Val φ⟫_ℝ := by
        rw [inner_sub_left]; linarith
      have hl2_a : ⟪h10Val w - h10Val u, h10Val φ⟫_ℝ =
          ∫ x in Ioo (0 : ℝ) 1, (h10Val w - h10Val u) x * h10Val φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [mul_comm]
      have hl2_b : ⟪h10Deriv w, h10Deriv φ⟫_ℝ =
          ∫ x in Ioo (0 : ℝ) 1, h10Deriv w x * h10Deriv φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [mul_comm]
      rw [← hl2_a, ← hl2_b, hsub, neg_neg]
    have horth : ⟪w, u⟫_ℝ = 0 := hu w hwH2
    have hwu : ⟪w, u⟫_ℝ = ⟪h10Val u, h10Val u⟫_ℝ := hw u
    have hu0_norm : ⟪h10Val u, h10Val u⟫_ℝ = 0 := by rw [← hwu, horth]
    exact h10Val_injective ((inner_self_eq_zero.mp hu0_norm).trans h10Val_zero.symm)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, horth_bot]
  ext x
  simp

/-! ### Section 2: Density of `L²(0, 1; H¹(0, 1))` in `L²((0, 1)²)` and `D(𝒜)` in `ℋ` -/

private lemma steklov_y_isH1Delay {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : L2SquareSpace,
      IsH1Delay z ∧
      ∀ᵐ p ∂unitSquareMeasure, z p = δ⁻¹ * ∫ s in p.2..(p.2 + δ), g (p.1, s) := by
  obtain ⟨p₀, hp₀⟩ := hg.norm.exists_forall_ge_of_hasCompactSupport hsupp.norm
  set M : ℝ := ‖g p₀‖
  have hM : 0 ≤ M := norm_nonneg _
  have hg_bnd : ∀ q : ℝ × ℝ, |g q| ≤ M := fun q => by simpa [Real.norm_eq_abs, M] using hp₀ q
  let gδ : ℝ × ℝ → ℝ := fun p => δ⁻¹ * ∫ s in p.2..(p.2 + δ), g (p.1, s)
  let gyδ : ℝ × ℝ → ℝ := fun p => δ⁻¹ * (g (p.1, p.2 + δ) - g (p.1, p.2))
  have hgδ_deriv : ∀ x y : ℝ, HasDerivAt (fun r => gδ (x, r)) (gyδ (x, y)) y := by
    intro x y
    have hcontx : Continuous (fun s : ℝ => g (x, s)) :=
      hg.comp (continuous_const.prodMk continuous_id)
    have hintx : ∀ a b : ℝ, IntervalIntegrable (fun s => g (x, s)) volume a b :=
      fun a b => hcontx.intervalIntegrable a b
    have hd1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..(r + δ), g (x, s)) (g (x, y + δ)) y := by
      have h0 := intervalIntegral.integral_hasDerivAt_right (hintx 0 (y + δ))
        (hcontx.stronglyMeasurableAtFilter volume (𝓝 (y + δ))) (hcontx.continuousAt)
      simpa [Function.comp_def, mul_one] using h0.comp y ((hasDerivAt_id y).add_const δ)
    have hd2 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g (x, s)) (g (x, y)) y :=
      intervalIntegral.integral_hasDerivAt_right (hintx 0 y)
        (hcontx.stronglyMeasurableAtFilter volume (𝓝 y)) (hcontx.continuousAt)
    have hdiff : HasDerivAt (fun r => ∫ s in r..(r + δ), g (x, s))
        (g (x, y + δ) - g (x, y)) y := by
      have heq : (fun r => ∫ s in r..(r + δ), g (x, s)) =
          fun r => (∫ s in (0 : ℝ)..(r + δ), g (x, s)) - ∫ s in (0 : ℝ)..r, g (x, s) := by
        ext r
        linarith [intervalIntegral.integral_add_adjacent_intervals (hintx 0 r) (hintx r (r + δ))]
      rw [heq]
      exact hd1.sub hd2
    simpa [gδ, gyδ] using hdiff.const_mul δ⁻¹
  have hgδ_ftc : ∀ x y : ℝ, gδ (x, y) = gδ (x, 0) + ∫ s in (0 : ℝ)..y, gyδ (x, s) := by
    intro x y
    have hconty : Continuous (fun s : ℝ => gyδ (x, s)) := by
      dsimp only [gyδ]
      exact continuous_const.mul
        ((hg.comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
          (hg.comp (continuous_const.prodMk continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hgδ_deriv x r) (hconty.intervalIntegrable 0 y)
    linarith
  have hgδ_bnd : ∀ q : ℝ × ℝ, |gδ q| ≤ M := by
    intro q
    dsimp only [gδ]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    have habs : |∫ s in q.2..(q.2 + δ), g (q.1, s)| ≤ M * δ := by
      calc |∫ s in q.2..(q.2 + δ), g (q.1, s)|
          = ‖∫ s in q.2..(q.2 + δ), g (q.1, s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ M * |(q.2 + δ) - q.2| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
              simpa [Real.norm_eq_abs] using hg_bnd (q.1, s)
        _ = M * δ := by rw [add_sub_cancel_left, abs_of_pos hδ]
    calc δ⁻¹ * |∫ s in q.2..(q.2 + δ), g (q.1, s)|
        ≤ δ⁻¹ * (M * δ) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = M := by field_simp [hδ.ne']
  have hgyδ_bnd : ∀ q : ℝ × ℝ, |gyδ q| ≤ δ⁻¹ * (2 * M) := by
    intro q
    dsimp only [gyδ]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |g (q.1, q.2 + δ) - g (q.1, q.2)|
        ≤ |g (q.1, q.2 + δ)| + |g (q.1, q.2)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hg_bnd _) (hg_bnd _)
      _ = 2 * M := by ring
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) δ)
  have hν_fin : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 δ
  have hgδ_smeas : StronglyMeasurable gδ := by
    have hshift_meas : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => g (q.1.1, q.1.2 + q.2)) :=
      hg.stronglyMeasurable.comp_measurable
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).add measurable_snd))
    have hint_meas := hshift_meas.integral_prod_right' (ν := ν)
    have heq : gδ = fun p => δ⁻¹ * ∫ s, g (p.1, p.2 + s) ∂ν := by
      ext p
      dsimp only [gδ, ν]
      congr 1
      have hcomp : ∫ s in p.2..(p.2 + δ), g (p.1, s) =
          ∫ x in (0 : ℝ)..δ, g (p.1, x + p.2) := by
        have h1 := intervalIntegral.integral_comp_add_right (fun s => g (p.1, s)) p.2
          (a := 0) (b := δ)
        simpa [zero_add, add_comm δ p.2] using h1.symm
      rw [hcomp, ← intervalIntegral.integral_of_le hδ.le]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [add_comm]
    rw [heq]
    exact stronglyMeasurable_const.mul hint_meas
  have hgyδ_cont : Continuous gyδ := by
    dsimp only [gyδ]
    exact continuous_const.mul
      ((hg.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hg)
  have hgδ0_smeas : StronglyMeasurable (fun x : ℝ => gδ (x, 0)) :=
    hgδ_smeas.comp_measurable (measurable_id.prodMk measurable_const)
  have hgyδ_memLp : MemLp gyδ 2 unitSquareMeasure :=
    MemLp.of_bound hgyδ_cont.aestronglyMeasurable (δ⁻¹ * (2 * M))
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hgyδ_bnd p)
  have hgδ0_memLp : MemLp (fun x => gδ (x, 0)) 2 unitIntervalMeasure :=
    MemLp.of_bound hgδ0_smeas.aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgδ_bnd (x, 0))
  let z0 : L2Space := hgδ0_memLp.toLp (fun x => gδ (x, 0))
  let zy : L2SquareSpace := hgyδ_memLp.toLp gyδ
  obtain ⟨z, hzH1, _, _, hz_ae, _⟩ := exists_delay_primitive_of_l2 z0 zy
  have hae_zy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, zy (x, y) = gyδ (x, y) := by
    have hprod := hgyδ_memLp.coeFn_toLp
    exact Measure.ae_ae_of_ae_prod hprod
  have hz_xy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      z (x, y) = z0 x + ∫ s in (0 : ℝ)..y, zy (x, s) := Measure.ae_ae_of_ae_prod hz_ae
  have hz_eq : ∀ᵐ p ∂unitSquareMeasure, z p = gδ p := by
    refine ae_prod_of_ae_ae_smeasDD hgδ_smeas ?_
    filter_upwards [hz_xy, hgδ0_memLp.coeFn_toLp, hae_zy] with x hzx hz0x hzyx
    filter_upwards [hzx, ae_restrict_mem measurableSet_Ioo] with y hzy hyIoo
    have hint_eq : ∫ s in (0 : ℝ)..y, zy (x, s) = ∫ s in (0 : ℝ)..y, gyδ (x, s) :=
      intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalDD hzyx hyIoo.1.le hyIoo.2.le)
    rw [hzy, hz0x, hint_eq, hgδ_ftc x y]
  exact ⟨z, hzH1, hz_eq⟩

/-- `L²(0, 1; H¹(0, 1))` is dense in `L²((0, 1)²)`. -/
theorem dense_isH1Delay : Dense {z : L2SquareSpace | IsH1Delay z} := by
  rw [Metric.dense_iff]
  intro z ε hε
  have hε3 : (ENNReal.ofReal (ε / 3)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g, hsupp, hdist1, hg_cont, hg_memLp⟩ :=
    (Lp.memLp z).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε3
  have hunif : UniformContinuous g := hsupp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ', hδ', hδ_unif⟩ := hunif (ε / 3) (by positivity)
  set δ : ℝ := δ' / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨zδ, hzδH1, hzδ_ae⟩ := steklov_y_isH1Delay hg_cont hsupp hδ
  have hdiff1 : ‖z - hg_memLp.toLp g‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hae : (⇑(z - hg_memLp.toLp g) : ℝ × ℝ → ℝ) =ᵐ[unitSquareMeasure] (⇑z : ℝ × ℝ → ℝ) - g := by
      filter_upwards [Lp.coeFn_sub z (hg_memLp.toLp g), hg_memLp.coeFn_toLp] with p h1 h2
      rw [h1]
      simp only [Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hdist1
  have hdiff2 : ‖hg_memLp.toLp g - zδ‖ ≤ ε / 3 := by
    have hbnd : ∀ᵐ p ∂unitSquareMeasure, ‖(hg_memLp.toLp g - zδ) p‖ ≤ ε / 3 := by
      filter_upwards [Lp.coeFn_sub (hg_memLp.toLp g) zδ, hg_memLp.coeFn_toLp, hzδ_ae] with
        p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs]
      have hg_eq : g p = δ⁻¹ * ∫ _ in p.2..(p.2 + δ), g p := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
        field_simp [hδ.ne']
      rw [hg_eq, ← mul_sub]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      have hsub_int : (∫ _ in p.2..(p.2 + δ), g p) - ∫ s in p.2..(p.2 + δ), g (p.1, s) =
          ∫ s in p.2..(p.2 + δ), (g p - g (p.1, s)) :=
        (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
      rw [hsub_int]
      have hint_le : |∫ s in p.2..(p.2 + δ), (g p - g (p.1, s))| ≤ (ε / 3) * δ := by
        calc |∫ s in p.2..(p.2 + δ), (g p - g (p.1, s))|
            = ‖∫ s in p.2..(p.2 + δ), (g p - g (p.1, s))‖ := (Real.norm_eq_abs _).symm
          _ ≤ (ε / 3) * |(p.2 + δ) - p.2| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
              rw [uIoc_of_le (by linarith)] at hs
              have hdist_pt : dist p (p.1, s) < δ' := by
                rw [Prod.dist_eq, max_lt_iff]
                refine ⟨by simpa using hδ', ?_⟩
                rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
                dsimp only [δ] at hs
                linarith [hs.2]
              exact (hδ_unif hdist_pt).le
          _ = (ε / 3) * δ := by rw [add_sub_cancel_left, abs_of_pos hδ]
      calc δ⁻¹ * |∫ s in p.2..(p.2 + δ), (g p - g (p.1, s))|
          ≤ δ⁻¹ * ((ε / 3) * δ) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = ε / 3 := by field_simp [hδ.ne']
    have hle := Lp.norm_le_of_ae_bound (by positivity) hbnd
    have hmu : (measureUnivNNReal unitSquareMeasure : ℝ) = 1 := by
      rw [measureUnivNNReal, unitSquareMeasure_def, unitIntervalMeasure_def, ← univ_prod_univ,
        Measure.prod_prod]
      simp
    rwa [hmu, Real.one_rpow, one_mul] at hle
  refine ⟨zδ, ?_, hzδH1⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  calc ‖z - zδ‖ ≤ ‖z - hg_memLp.toLp g‖ + ‖hg_memLp.toLp g - zδ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hdiff1 hdiff2
    _ < ε := by linarith

/-- **Density of `D(𝒜)` in `ℋ` (Lemma 3.1 `\label{L:3:1}`)**: the domain `operatorDomain` is
dense in `EnergySpace`. -/
theorem dense_operatorDomain {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    Dense (operatorDomain ρ μ J δ ξ b η : Set (EnergySpace ρ μ J δ ξ b η)) := by
  have hρ : 0 < ρ := Fact.out
  have hμ : 0 < μ := Fact.out
  have hJ : 0 < J := Fact.out
  have hδ : 0 < δ := Fact.out
  have hξ : 0 < ξ := Fact.out
  have hη : 0 < η := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  obtain ⟨_, c₂, _, hc₂, hbnd⟩ := exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound
  rw [Metric.dense_iff]
  intro U r hr
  set C : ℝ := Real.sqrt (5 * c₂)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  set η₀ : ℝ := r / (6 * C)
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨u', hu'_dist, hu'H2⟩ := Metric.dense_iff.mp dense_isH2Dirichlet U.toState.1 η₀ hη₀
  obtain ⟨v'L, hv'_dist, v', rfl⟩ := Metric.dense_iff.mp denseRange_h10Val U.toState.2.1 η₀ hη₀
  obtain ⟨φ', hφ'_dist, hφ'H2⟩ := Metric.dense_iff.mp dense_isH2Dirichlet U.toState.2.2.1 η₀ hη₀
  obtain ⟨ψ'L, hψ'_dist, ψ', rfl⟩ := Metric.dense_iff.mp denseRange_h10Val U.toState.2.2.2.1 η₀ hη₀
  obtain ⟨z₁, hz₁_dist, hz₁H1⟩ :=
    Metric.dense_iff.mp dense_isH1Delay U.toState.2.2.2.2 (η₀ / 2) (by positivity)
  let diff0 : L2Space := h10Val ψ' - delayTraceZero z₁
  have hε_small : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ Real.sqrt ε * ‖diff0‖ < η₀ / 2 := by
    by_cases h0 : ‖diff0‖ = 0
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      simp [h0, hη₀]
    · have hpos : 0 < ‖diff0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      set ε : ℝ := min (1 / 2) ((η₀ / (4 * ‖diff0‖)) ^ 2)
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨ε, hε0, hε1, ?_⟩
      have hsq : Real.sqrt ε ≤ η₀ / (4 * ‖diff0‖) := by
        calc Real.sqrt ε ≤ Real.sqrt ((η₀ / (4 * ‖diff0‖)) ^ 2) :=
              Real.sqrt_le_sqrt (min_le_right _ _)
          _ = η₀ / (4 * ‖diff0‖) := Real.sqrt_sq (by positivity)
      calc Real.sqrt ε * ‖diff0‖ ≤ (η₀ / (4 * ‖diff0‖)) * ‖diff0‖ :=
            mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ = η₀ / 4 := by field_simp [h0]
        _ < η₀ / 2 := by linarith
  obtain ⟨ε, hε0, hε1, hz_corr_bnd⟩ := hε_small
  obtain ⟨z_corr, hz_corrH1, hz_corr0, hz_corr_norm⟩ :=
    exists_delay_cutoff_boundary diff0 hε0 hε1
  let W : EnergySpace ρ μ J δ ξ b η :=
    ⟨(u', h10Val v', φ', h10Val ψ', z₁ + z_corr)⟩
  have hW_dom : W ∈ operatorDomain ρ μ J δ ξ b η := by
    refine ⟨hu'H2, ⟨v', rfl⟩, hφ'H2, ⟨ψ', rfl⟩, isH1Delay_add hz₁H1 hz_corrH1, ?_⟩
    change h10Val ψ' = delayTraceZero (z₁ + z_corr)
    rw [delayTraceZero_add hz₁H1 hz_corrH1, hz_corr0]
    dsimp only [diff0]
    abel
  refine ⟨W, ?_, hW_dom⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖(W - U).toState.1‖ < η₀ := by
    rw [EnergySpace.toState_sub, Prod.fst_sub, ← dist_eq_norm]; exact Metric.mem_ball.mp hu'_dist
  have h2 : ‖(W - U).toState.2.1‖ < η₀ := by
    rw [EnergySpace.toState_sub, Prod.snd_sub, Prod.fst_sub, ← dist_eq_norm]
    exact Metric.mem_ball.mp hv'_dist
  have h3 : ‖(W - U).toState.2.2.1‖ < η₀ := by
    rw [EnergySpace.toState_sub, Prod.snd_sub, Prod.snd_sub, Prod.fst_sub, ← dist_eq_norm]
    exact Metric.mem_ball.mp hφ'_dist
  have h4 : ‖(W - U).toState.2.2.2.1‖ < η₀ := by
    rw [EnergySpace.toState_sub, Prod.snd_sub, Prod.snd_sub, Prod.snd_sub, Prod.fst_sub,
      ← dist_eq_norm]
    exact Metric.mem_ball.mp hψ'_dist
  have h5 : ‖(W - U).toState.2.2.2.2‖ < η₀ := by
    rw [EnergySpace.toState_sub]
    change ‖(z₁ + z_corr) - U.toState.2.2.2.2‖ < η₀
    have hz1_norm : ‖z₁ - U.toState.2.2.2.2‖ < η₀ / 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz₁_dist
    calc ‖(z₁ + z_corr) - U.toState.2.2.2.2‖
        = ‖(z₁ - U.toState.2.2.2.2) + z_corr‖ := by congr 1; abel
      _ ≤ ‖z₁ - U.toState.2.2.2.2‖ + ‖z_corr‖ := norm_add_le _ _
      _ < η₀ / 2 + η₀ / 2 := add_lt_add hz1_norm (hz_corr_norm.trans_lt hz_corr_bnd)
      _ = η₀ := add_halves η₀
  have hW_norm_sq : ‖W - U‖ ^ 2 ≤ (5 * c₂) * η₀ ^ 2 := by
    rw [EnergySpace.norm_sq_eq]
    refine (hbnd (W - U).toState).2.trans ?_
    have hs1 : ‖(W - U).toState.1‖ ^ 2 ≤ η₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    have hs2 : ‖(W - U).toState.2.1‖ ^ 2 ≤ η₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    have hs3 : ‖(W - U).toState.2.2.1‖ ^ 2 ≤ η₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3.le 2
    have hs4 : ‖(W - U).toState.2.2.2.1‖ ^ 2 ≤ η₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h4.le 2
    have hs5 : ‖(W - U).toState.2.2.2.2‖ ^ 2 ≤ η₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h5.le 2
    nlinarith
  have hW_norm : ‖W - U‖ ≤ C * η₀ := by
    have hsq : ‖W - U‖ ^ 2 ≤ (C * η₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hW_norm_sq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc ‖W - U‖ ≤ C * η₀ := hW_norm
    _ = r / 6 := by dsimp only [C, η₀]; field_simp [hC.ne']
    _ < r := by linarith

end Papers.arxiv_2212_03585

end
