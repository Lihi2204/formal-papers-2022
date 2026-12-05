module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.Semigroups.Duhamel
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Block-Triangular Strongly Continuous Semigroups and Exponential Stability

This module constructs strongly continuous one-parameter semigroups (`StronglyContinuousSemigroup`)
via Duhamel's variation-of-constants formula for lower and upper $2 \times 2$ block-triangular
operator matrices with one bounded off-diagonal coupling and a scalar-damped second component,
together with their infinitesimal generators and exponential growth bounds:

1. **Scalar exponential semigroup (`scalarDecaySemigroup`)**: `t ↦ Real.exp (-α * t) • id` on any
   real normed space $Y$, with generator `-α • id` defined on all of $Y$ and growth bound `(-α, 1)`.
2. **Lower block-triangular semigroup (`lowerBlockSemigroup`)**: for a $C_0$-semigroup $T_1$ on $X$,
   a bounded coupling $C : X \to_L Y$, and $\alpha \in \mathbb{R}$,
   `T_low(t)(x, y) = (T_1(t) x, e^{-α t} y + ∫_0^t e^{-α(t-s)} C(T_1(s) x) ds)`
   is a $C_0$-semigroup on $X \times Y$ whose generator extends
   `(x, y) ↦ (A_1 x, C x - α y)` on $D(A_1) \times Y$ and satisfies an exponential decay bound when
   $T_1$ is exponentially stable and $\alpha > 0$.
3. **Upper block-triangular semigroup (`upperBlockSemigroup`)**: for a $C_0$-semigroup $T_1$ on $X$,
   a bounded coupling $D : Y \to_L X$, and $\alpha \in \mathbb{R}$,
   `T_up(t)(x, y) = (T_1(t) x + ∫_0^t T_1(t-s)(D(e^{-α s} y)) ds, e^{-α t} y)`
   is a $C_0$-semigroup on $X \times Y$ whose generator extends
   `(x, y) ↦ (A_1 x + D y, -α y)` on $D(A_1) \times Y$ and satisfies an exponential decay bound when
   $T_1$ is exponentially stable and $\alpha > 0$.
4. **Exponential convergence of Cauchy problem solutions**: any semigroup with growth bound
   `(-ω₀, M)` (`ω₀ > 0`) yields unique mild and classical solutions decaying faster than
   `e^{-ω t}` for every `0 < ω < ω₀`.

## Main declarations

- `scalarDecaySemigroup`, `scalarDecaySemigroup_hasGrowthBound`,
  `mem_scalarDecaySemigroup_domain`, `scalarDecaySemigroup_generator_apply`.
- `lowerBlockSemigroup`, `mem_lowerBlockSemigroup_domain`, `lowerBlockSemigroup_generator_apply`,
  `lowerBlockSemigroup_exists_hasGrowthBound`.
- `upperBlockSemigroup`, `mem_upperBlockSemigroup_domain`, `upperBlockSemigroup_generator_apply`,
  `upperBlockSemigroup_exists_hasGrowthBound`.
- `tendsto_exp_smul_norm_zero_of_hasGrowthBound`, `existsUnique_isMildSolution_and_exp_decay`,
  `existsUnique_isClassicalSolution_and_exp_decay`.

## Source correspondence

Corresponds to `unstable_heat.tex` (`arXiv:2203.12847`):
- **Section 2 (, lines 438–452)**: modal-tail block-triangular semigroup
  exponential stability via `lowerBlockSemigroup_exists_hasGrowthBound`.
- **Section 3 (, lines 720–776)**: closed-loop lower block-triangular operator
  $\mathcal{A}_{\mathbb{S}}$ via `lowerBlockSemigroup` and Cauchy problem
  well-posedness and exponential decay via `existsUnique_isMildSolution_and_exp_decay`.
- **Section 4 (, lines 863–905)** & **Section 5 (lines 1011–1056)**: dual upper
  block-triangular operator $\mathcal{A}^*_{\mathbb{T}}$ via
  `upperBlockSemigroup` and observer error exponential convergence.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2203_12847

/-! ### 1. Scalar Exponential Semigroup -/

section ScalarSemigroup

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The scalar exponential $C_0$-semigroup `t ↦ Real.exp (-α * t) • id` on `Y`. -/
def scalarDecaySemigroup (α : ℝ) : StronglyContinuousSemigroup Y where
  toFun t := Real.exp (-α * (t : ℝ)) • ContinuousLinearMap.id ℝ Y
  map_zero' := by simp
  map_add' s t := by
    ext y
    simp only [NNReal.coe_add, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, smul_smul, ← Real.exp_add]
    congr 2
    ring
  continuousAt_zero' y := by
    have hcont : Continuous fun t : ℝ≥0 ↦ Real.exp (-α * (t : ℝ)) • y :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul continuous_const
    simpa using hcont.continuousAt

private lemma realOperator_apply_of_nonneg {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : StronglyContinuousSemigroup Z) {t : ℝ} (_ht : 0 ≤ t) (z : Z) :
    S.realOperator t z = S t.toNNReal z := by
  rw [StronglyContinuousSemigroup.realOperator_def]

@[simp, grind =]
lemma scalarDecaySemigroup_apply (α : ℝ) (t : ℝ≥0) (y : Y) :
    scalarDecaySemigroup α t y = Real.exp (-α * (t : ℝ)) • y := rfl

@[simp, grind =]
lemma scalarDecaySemigroup_realOperator_apply (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    (scalarDecaySemigroup α).realOperator t y = Real.exp (-α * t) • y := by
  rw [realOperator_apply_of_nonneg _ ht]
  simp [Real.coe_toNNReal t ht]

/-- `scalarDecaySemigroup α` has exponential growth bound `(-α, 1)` for every `α : ℝ`. -/
theorem scalarDecaySemigroup_hasGrowthBound (α : ℝ) :
    (scalarDecaySemigroup (Y := Y) α).HasGrowthBound (-α) 1 := by
  refine (scalarDecaySemigroup (Y := Y) α).hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [one_mul (Real.exp _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun y ↦ ?_
  rw [scalarDecaySemigroup_realOperator_apply α ht, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Every vector in `Y` lies in the generator domain of `scalarDecaySemigroup α`. -/
theorem mem_scalarDecaySemigroup_domain (α : ℝ) (y : Y) :
    y ∈ (scalarDecaySemigroup α).domain := by
  rw [StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  refine ⟨(-α) • y, ?_⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t) • y) ((-α) • y) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-α)).exp
    simpa using hd.smul_const y
  have hslope' : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.exp (-α * t) • y - y))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-α) • y)) := by
    refine hderiv.tendsto_slope.mono_left ?_ |>.congr' ?_
    · exact nhdsWithin_mono 0 (fun t ht ↦ ne_of_gt ht)
    · filter_upwards [self_mem_nhdsWithin] with t _
      simp only [slope_def_module, sub_zero, mul_zero, Real.exp_zero, one_smul]
  refine hslope'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scalarDecaySemigroup_realOperator_apply α ht.le, show (1 / t : ℝ) = t⁻¹ from one_div t]

/-- The generator of `scalarDecaySemigroup α` acts by `y ↦ (-α) • y`. -/
theorem scalarDecaySemigroup_generator_apply (α : ℝ) (y : Y)
    (hy : y ∈ (scalarDecaySemigroup α).generator.domain) :
    (scalarDecaySemigroup α).generator ⟨y, hy⟩ = (-α) • y := by
  have hy' : y ∈ (scalarDecaySemigroup α).domain :=
    (scalarDecaySemigroup (Y := Y) α).generator_domain ▸ hy
  apply (scalarDecaySemigroup α).generator_eq_of_tendsto hy'
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t) • y) ((-α) • y) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-α)).exp
    simpa using hd.smul_const y
  have hslope' : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.exp (-α * t) • y - y))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-α) • y)) := by
    refine hderiv.tendsto_slope.mono_left ?_ |>.congr' ?_
    · exact nhdsWithin_mono 0 (fun t ht ↦ ne_of_gt ht)
    · filter_upwards [self_mem_nhdsWithin] with t _
      simp only [slope_def_module, sub_zero, mul_zero, Real.exp_zero, one_smul]
  refine hslope'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scalarDecaySemigroup_realOperator_apply α ht.le, show (1 / t : ℝ) = t⁻¹ from one_div t]

end ScalarSemigroup

/-! ### 2. Exponential Growth & Elementary Time-Factor Helpers -/

section ExpHelpers

private lemma mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : x ≤ Real.exp x := by linarith
  calc x * Real.exp (-x) = x * (Real.exp x)⁻¹ := by rw [Real.exp_neg]
    _ ≤ Real.exp x * (Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.exp_nonneg x))
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'

/-- Elementary exponential absorption bound: `t * exp (-δ * t) ≤ (2 / δ) * exp (-(δ / 2) * t)`
for `δ > 0` and `t ≥ 0`. -/
lemma time_mul_exp_neg_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    t * Real.exp (-δ * t) ≤ (2 / δ) * Real.exp (-(δ / 2) * t) := by
  have hx : 0 ≤ (δ / 2) * t := by positivity
  have h1 := mul_exp_neg_le_one hx
  have hexp : Real.exp (-δ * t) = Real.exp (-((δ / 2) * t)) * Real.exp (-(δ / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t * Real.exp (-δ * t)
      = (2 / δ) * (((δ / 2) * t) * Real.exp (-((δ / 2) * t))) * Real.exp (-(δ / 2) * t) := by
          rw [hexp]; field_simp [hδ.ne']
    _ ≤ (2 / δ) * 1 * Real.exp (-(δ / 2) * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 / δ) * Real.exp (-(δ / 2) * t) := by ring

private lemma setIntegral_Ioc_const_le {t c : ℝ} (ht : 0 ≤ t) (_hc : 0 ≤ c) :
    (∫ _ in Ioc (0 : ℝ) t, c) ≤ c * t := by
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  simp [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]

/-- Pointwise upper bound on `(0, t]` implies `∫ s in Ioc 0 t, f s ≤ c * t`. -/
lemma setIntegral_Ioc_mono_bound {f : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) t) volume)
    (hf_le : ∀ s ∈ Ioc (0 : ℝ) t, f s ≤ c) :
    (∫ s in Ioc (0 : ℝ) t, f s) ≤ c * t := by
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Ioc (0 : ℝ) t) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  exact (setIntegral_mono_on hf_int hc_int measurableSet_Ioc hf_le).trans
    (setIntegral_Ioc_const_le ht hc)

/-- Any function continuous on `[0, t]` is integrable on `(0, t]`. -/
lemma integrableOn_Ioc_real_of_continuousOn {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) : IntegrableOn f (Ioc 0 t) volume :=
  (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

end ExpHelpers

/-! ### 3. Lower Block-Triangular Semigroup -/

section LowerBlockSemigroup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Underlying bounded linear operator of `lowerBlockSemigroup T₁ C α t`. -/
def lowerBlockOp (T₁ : StronglyContinuousSemigroup X) (C : X →L[ℝ] Y) (α : ℝ)
    (t : ℝ≥0) : (X × Y) →L[ℝ] (X × Y) where
  toFun p := (T₁ t p.1,
    (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ))
  map_add' p q := by
    have hp : ContinuousOn (fun s ↦ C (T₁.realOperator s p.1)) (Ici 0) :=
      C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici p.1)
    have hq : ContinuousOn (fun s ↦ C (T₁.realOperator s q.1)) (Ici 0) :=
      C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici q.1)
    have hsum : (fun s ↦ C (T₁.realOperator s (p.1 + q.1))) =
        (fun s ↦ C (T₁.realOperator s p.1)) + (fun s ↦ C (T₁.realOperator s q.1)) := by
      ext s; simp
    ext
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, hsum]
      exact (scalarDecaySemigroup α).duhamel_add hp hq p.2 q.2 (t : ℝ)
  map_smul' c p := by
    have hsmul : (fun s ↦ C (T₁.realOperator s (c • p.1))) =
        c • (fun s ↦ C (T₁.realOperator s p.1)) := by
      ext s; simp
    ext
    · simp
    · change (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s (c • p.1)))
          (c • p.2) (t : ℝ) =
        c • (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ)
      rw [hsmul]
      exact (scalarDecaySemigroup α).duhamel_smul c (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ)
  cont := by
    refine Continuous.prodMk ((T₁ t).continuous.comp continuous_fst) ?_
    obtain ⟨ω₁, M₁, hb₁⟩ := T₁.existsGrowthBound
    let ea : ℝ := Real.exp (max (-α) 0 * (t : ℝ))
    let eb : ℝ := Real.exp (max ω₁ 0 * (t : ℝ))
    let Bconst : ℝ := 1 + ea * (1 + ‖C‖ * M₁ * eb * (t : ℝ))
    have hB_pos : 0 < Bconst := by have := hb₁.one_le; positivity
    have hlin : IsBoundedLinearMap ℝ fun p : X × Y ↦
        (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ) := by
      refine ⟨⟨fun p q ↦ ?_, fun c p ↦ ?_⟩, Bconst, hB_pos, fun p ↦ ?_⟩
      · have hp : ContinuousOn (fun s ↦ C (T₁.realOperator s p.1)) (Ici 0) :=
          C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici p.1)
        have hq : ContinuousOn (fun s ↦ C (T₁.realOperator s q.1)) (Ici 0) :=
          C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici q.1)
        have hsum : (fun s ↦ C (T₁.realOperator s (p.1 + q.1))) =
            (fun s ↦ C (T₁.realOperator s p.1)) + (fun s ↦ C (T₁.realOperator s q.1)) := by
          ext s; simp
        simp only [Prod.fst_add, Prod.snd_add, hsum]
        exact (scalarDecaySemigroup α).duhamel_add hp hq p.2 q.2 (t : ℝ)
      · have hsmul : (fun s ↦ C (T₁.realOperator s (c • p.1))) =
            c • (fun s ↦ C (T₁.realOperator s p.1)) := by
          ext s; simp
        change (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s (c • p.1)))
            (c • p.2) (t : ℝ) =
          c • (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ)
        rw [hsmul]
        exact (scalarDecaySemigroup α).duhamel_smul c
          (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ)
      · have hcont : ContinuousOn (fun s ↦ C (T₁.realOperator s p.1)) (Ici 0) :=
          C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici p.1)
        have hdu := (scalarDecaySemigroup α).norm_duhamel_le
          (scalarDecaySemigroup_hasGrowthBound α) hcont p.2 (t.2)
        have hea_t : Real.exp (-α * (t : ℝ)) ≤ ea :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left (-α) 0) t.2)
        have hint_cont : ContinuousOn
            (fun s ↦ Real.exp (-α * ((t : ℝ) - s)) * ‖C (T₁.realOperator s p.1)‖) (Icc 0 (t : ℝ)) :=
          ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
            (hcont.mono Icc_subset_Ici_self).norm
        have hint_bnd : (∫ s in Ioc (0 : ℝ) (t : ℝ),
            Real.exp (-α * ((t : ℝ) - s)) * ‖C (T₁.realOperator s p.1)‖) ≤
            (ea * (‖C‖ * M₁ * eb * ‖p‖)) * (t : ℝ) := by
          refine setIntegral_Ioc_mono_bound t.2 (by have := hb₁.one_le; positivity)
            (integrableOn_Ioc_real_of_continuousOn hint_cont) fun s hs ↦ ?_
          have hts_nn : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
          have hts_le : (t : ℝ) - s ≤ (t : ℝ) := sub_le_self _ hs.1.le
          have hea_ts : Real.exp (-α * ((t : ℝ) - s)) ≤ ea := by
            calc Real.exp (-α * ((t : ℝ) - s))
                ≤ Real.exp (max (-α) 0 * ((t : ℝ) - s)) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left (-α) 0) hts_nn)
              _ ≤ ea := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts_le (le_max_right (-α) 0))
          have hCs : ‖C (T₁.realOperator s p.1)‖ ≤ ‖C‖ * M₁ * eb * ‖p‖ := by
            calc ‖C (T₁.realOperator s p.1)‖
                ≤ ‖C‖ * ‖T₁.realOperator s p.1‖ := C.le_opNorm _
              _ ≤ ‖C‖ * (‖T₁.realOperator s‖ * ‖p.1‖) :=
                  mul_le_mul_of_nonneg_left ((T₁.realOperator s).le_opNorm _) (norm_nonneg _)
              _ ≤ ‖C‖ * (M₁ * eb * ‖p‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  exact mul_le_mul (hb₁.norm_le_mul_exp_max_zero_mul_of_le hs.1.le hs.2)
                    (norm_fst_le p) (norm_nonneg _)
                    (mul_nonneg (zero_le_one.trans hb₁.one_le) (Real.exp_nonneg _))
              _ = ‖C‖ * M₁ * eb * ‖p‖ := by ring
          exact mul_le_mul hea_ts hCs (norm_nonneg _) (Real.exp_nonneg _)
        calc ‖(scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ)‖
            ≤ 1 * Real.exp (-α * (t : ℝ)) * ‖p.2‖ +
              1 * ∫ s in Ioc (0 : ℝ) (t : ℝ),
                Real.exp (-α * ((t : ℝ) - s)) * ‖C (T₁.realOperator s p.1)‖ := hdu
          _ ≤ ea * ‖p‖ + (ea * (‖C‖ * M₁ * eb * ‖p‖)) * (t : ℝ) := by
              rw [one_mul, one_mul]
              exact add_le_add
                (mul_le_mul hea_t (norm_snd_le p) (norm_nonneg _) (Real.exp_nonneg _))
                hint_bnd
          _ ≤ Bconst * ‖p‖ := by dsimp [Bconst]; nlinarith [norm_nonneg p]
    exact hlin.continuous

/-- The lower block-triangular $C_0$-semigroup on `X × Y` generated by
`[[A₁, 0], [C, -α I]]` via Duhamel's variation-of-constants formula. -/
def lowerBlockSemigroup (T₁ : StronglyContinuousSemigroup X) (C : X →L[ℝ] Y) (α : ℝ) :
    StronglyContinuousSemigroup (X × Y) where
  toFun t := lowerBlockOp T₁ C α t
  map_zero' := ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp [lowerBlockOp])
    (by simp [lowerBlockOp])
  map_add' s t := ContinuousLinearMap.ext fun p ↦ by
    refine Prod.ext (by simp [lowerBlockOp]) ?_
    change (scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r p.1)) p.2
        ((s : ℝ) + (t : ℝ)) =
      (scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r (T₁ t p.1)))
        ((scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r p.1)) p.2 (t : ℝ)) (s : ℝ)
    have hf : ContinuousOn (fun r ↦ C (T₁.realOperator r p.1)) (Ici 0) :=
      C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici p.1)
    have hdu := (scalarDecaySemigroup α).duhamel_add_right hf p.2 t.2 s.2
    rw [add_comm (s : ℝ) (t : ℝ)]
    refine hdu.trans ?_
    calc ((scalarDecaySemigroup α).realOperator (s : ℝ))
            ((scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r p.1)) p.2 (t : ℝ)) +
          ∫ s_1 : ℝ in Ioc 0 (s : ℝ),
            (scalarDecaySemigroup α).realOperator ((s : ℝ) - s_1)
              (C (T₁.realOperator ((t : ℝ) + s_1) p.1))
        = ((scalarDecaySemigroup α).realOperator (s : ℝ))
            ((scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r p.1)) p.2 (t : ℝ)) +
          ∫ r : ℝ in Ioc 0 (s : ℝ),
            (scalarDecaySemigroup α).realOperator ((s : ℝ) - r)
              (C (T₁.realOperator r (T₁ t p.1))) := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [add_comm (t : ℝ) r, T₁.realOperator_add_apply r (t : ℝ) hr.1.le t.2,
              StronglyContinuousSemigroup.realOperator_coe]
      _ = (scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r (T₁ t p.1)))
            ((scalarDecaySemigroup α).duhamel (fun r ↦ C (T₁.realOperator r p.1)) p.2 (t : ℝ))
            (s : ℝ) := (StronglyContinuousSemigroup.duhamel_apply _ _ _ _).symm
  continuousAt_zero' p := by
    refine ContinuousAt.prodMk (T₁.continuousAt_zero p.1) ?_
    have hf : ContinuousOn (fun s ↦ C (T₁.realOperator s p.1)) (Ici 0) :=
      C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici p.1)
    have h0 : ContinuousWithinAt
        ((scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2) (Ici 0) 0 :=
      (scalarDecaySemigroup α).continuousOn_duhamel hf p.2 0 (le_refl 0)
    have ht0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 0) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        NNReal.continuous_coe.continuousAt (Eventually.of_forall fun t ↦ t.2)
    exact h0.tendsto.comp ht0

@[simp, grind =]
lemma lowerBlockSemigroup_apply (T₁ : StronglyContinuousSemigroup X) (C : X →L[ℝ] Y) (α : ℝ)
    (t : ℝ≥0) (p : X × Y) :
    lowerBlockSemigroup T₁ C α t p = (T₁ t p.1,
      (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 (t : ℝ)) := rfl

lemma lowerBlockSemigroup_realOperator_apply (T₁ : StronglyContinuousSemigroup X) (C : X →L[ℝ] Y)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (p : X × Y) :
    (lowerBlockSemigroup T₁ C α).realOperator t p = (T₁.realOperator t p.1,
      (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 t) := by
  rw [realOperator_apply_of_nonneg _ ht, realOperator_apply_of_nonneg _ ht,
    lowerBlockSemigroup_apply, Real.coe_toNNReal t ht]

/-- Every pair `(x, y)` with `x ∈ T₁.domain` lies in the generator domain of
`lowerBlockSemigroup T₁ C α`, and its generator acts by `(x, y) ↦ (A₁ x, C x + (-α) • y)`. -/
theorem lowerBlockSemigroup_mem_domain_and_generator
    (T₁ : StronglyContinuousSemigroup X) (C : X →L[ℝ] Y) (α : ℝ)
    {x : X} (hx : x ∈ T₁.domain) (y : Y) :
    ∃ hdom : (x, y) ∈ (lowerBlockSemigroup T₁ C α).generator.domain,
      (lowerBlockSemigroup T₁ C α).generator ⟨(x, y), hdom⟩ =
        (T₁.generator ⟨x, by rw [T₁.generator_domain]; exact hx⟩, C x + (-α) • y) := by
  have hx' : x ∈ T₁.generator.domain := by rw [T₁.generator_domain]; exact hx
  have hcl1 := T₁.isClassicalSolution_realOperator ⟨x, hx⟩
  have hf_cont : ContinuousOn (fun s ↦ C (T₁.realOperator s x)) (Ici 0) :=
    C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici x)
  have hcl2 := (scalarDecaySemigroup α).isInhomogeneousClassicalSolution_duhamel
    (mem_scalarDecaySemigroup_domain α y) hf_cont
    ⟨fun s ↦ (-α) • C (T₁.realOperator s x), hf_cont.const_smul (-α),
      fun s _ ↦ ⟨mem_scalarDecaySemigroup_domain α _,
        scalarDecaySemigroup_generator_apply α _ _⟩⟩
  have hd1 : HasDerivWithinAt (fun t : ℝ ↦ T₁.realOperator t x)
      (T₁.generator ⟨x, hx'⟩) (Ici 0) 0 := by
    simpa [T₁.realOperator_zero_apply] using hcl1.hasDerivWithinAt le_rfl
  have hd2_raw := hcl2.hasDerivWithinAt le_rfl
  have hsub0 : (⟨(scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s x)) y 0,
      hcl2.mem_domain le_rfl⟩ : (scalarDecaySemigroup α).generator.domain) =
      ⟨y, by
        rw [(scalarDecaySemigroup α).generator_domain]
        exact mem_scalarDecaySemigroup_domain α y⟩ :=
    Subtype.ext ((scalarDecaySemigroup α).duhamel_zero_right _ y)
  have hd2 : HasDerivWithinAt
      (fun t : ℝ ↦ (scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s x)) y t)
      (C x + (-α) • y) (Ici 0) 0 := by
    rw [hsub0, scalarDecaySemigroup_generator_apply, T₁.realOperator_zero_apply, add_comm]
      at hd2_raw
    exact hd2_raw
  have hd_prod : HasDerivWithinAt (fun t : ℝ ↦ (lowerBlockSemigroup T₁ C α).realOperator t (x, y))
      (T₁.generator ⟨x, hx'⟩, C x + (-α) • y) (Ici 0) 0 :=
    HasDerivWithinAt.congr (hd1.prodMk hd2)
      (fun t ht ↦ lowerBlockSemigroup_realOperator_apply T₁ C α ht (x, y))
      (by rw [lowerBlockSemigroup_realOperator_apply T₁ C α le_rfl (x, y),
        T₁.realOperator_zero_apply, (scalarDecaySemigroup α).duhamel_zero_right])
  have hslope : Tendsto
      (fun t : ℝ ↦ (1 / t) • ((lowerBlockSemigroup T₁ C α).realOperator t (x, y) - (x, y)))
      (𝓝[>] (0 : ℝ)) (𝓝 (T₁.generator ⟨x, hx'⟩, C x + (-α) • y)) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd_prod).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩)
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [slope_def_module, one_div, (lowerBlockSemigroup T₁ C α).realOperator_zero_apply,
      sub_zero]
  have hdom : (x, y) ∈ (lowerBlockSemigroup T₁ C α).domain :=
    ((lowerBlockSemigroup T₁ C α).mem_domain_iff_tendsto (x, y)).mpr ⟨_, hslope⟩
  have hdom_gen : (x, y) ∈ (lowerBlockSemigroup T₁ C α).generator.domain := by
    rw [(lowerBlockSemigroup T₁ C α).generator_domain]; exact hdom
  exact ⟨hdom_gen, (lowerBlockSemigroup T₁ C α).generator_eq_of_tendsto hdom hslope⟩

/-- Exponential stability of `lowerBlockSemigroup T₁ C α` whenever `T₁` has a strictly negative
exponential growth rate `-ω₁` (`0 < ω₁`) and `0 < α`. -/
theorem lowerBlockSemigroup_exists_hasGrowthBound
    (T₁ : StronglyContinuousSemigroup X) (C : X →L[ℝ] Y) {ω₁ M₁ α : ℝ}
    (hb₁ : T₁.HasGrowthBound (-ω₁) M₁) (hω₁ : 0 < ω₁) (hα : 0 < α) :
    ∃ ω M : ℝ, 0 < ω ∧ 1 ≤ M ∧ (lowerBlockSemigroup T₁ C α).HasGrowthBound (-ω) M := by
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hb₁.one_le
  let δ : ℝ := min ω₁ α
  have hδ : 0 < δ := lt_min hω₁ hα
  let ω : ℝ := δ / 2
  have hω : 0 < ω := half_pos hδ
  let M : ℝ := 1 + M₁ + ‖C‖ * M₁ * (2 / δ)
  have hM : 1 ≤ M := by
    have hnn : 0 ≤ ‖C‖ * M₁ * (2 / δ) :=
      mul_nonneg (mul_nonneg (norm_nonneg C) hM₁) (div_nonneg zero_le_two hδ.le)
    dsimp [M]
    linarith
  refine ⟨ω, M, hω, hM, StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _)) fun p ↦ ?_
  rw [lowerBlockSemigroup_realOperator_apply T₁ C α ht p, Prod.norm_def]
  have h1 : ‖T₁.realOperator t p.1‖ ≤ M₁ * Real.exp (-ω * t) * ‖p‖ := by
    calc ‖T₁.realOperator t p.1‖
        ≤ ‖T₁.realOperator t‖ * ‖p.1‖ := (T₁.realOperator t).le_opNorm p.1
      _ ≤ (M₁ * Real.exp (-ω₁ * t)) * ‖p‖ :=
          mul_le_mul (hb₁.bound t ht) (norm_fst_le p) (norm_nonneg _)
            (mul_nonneg hM₁ (Real.exp_nonneg _))
      _ ≤ (M₁ * Real.exp (-ω * t)) * ‖p‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM₁) (norm_nonneg _)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg (le_trans (half_le_self hδ.le) (min_le_left ω₁ α))) ht)
  have hf_cont : ContinuousOn (fun s ↦ C (T₁.realOperator s p.1)) (Ici 0) :=
    C.continuous.comp_continuousOn (T₁.realOperator_continuousOn_Ici p.1)
  have hdu := (scalarDecaySemigroup α).norm_duhamel_le
    (scalarDecaySemigroup_hasGrowthBound α) hf_cont p.2 ht
  have hint_cont : ContinuousOn
      (fun s ↦ Real.exp (-α * (t - s)) * ‖C (T₁.realOperator s p.1)‖) (Icc 0 t) :=
    ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
      (hf_cont.mono Icc_subset_Ici_self).norm
  have hint_le : (∫ s in Ioc (0 : ℝ) t,
      Real.exp (-α * (t - s)) * ‖C (T₁.realOperator s p.1)‖) ≤
      (‖C‖ * M₁ * ‖p‖ * Real.exp (-δ * t)) * t := by
    refine setIntegral_Ioc_mono_bound ht
      (by have := hb₁.one_le; positivity)
      (integrableOn_Ioc_real_of_continuousOn hint_cont) fun s hs ↦ ?_
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hea : Real.exp (-α * (t - s)) ≤ Real.exp (-δ * (t - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ω₁ α)) hts_nn)
    have hCs : ‖C (T₁.realOperator s p.1)‖ ≤ ‖C‖ * M₁ * Real.exp (-δ * s) * ‖p‖ := by
      calc ‖C (T₁.realOperator s p.1)‖
          ≤ ‖C‖ * ‖T₁.realOperator s p.1‖ := C.le_opNorm _
        _ ≤ ‖C‖ * (‖T₁.realOperator s‖ * ‖p.1‖) :=
            mul_le_mul_of_nonneg_left ((T₁.realOperator s).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖C‖ * (M₁ * Real.exp (-ω₁ * s) * ‖p‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_mul (hb₁.bound s hs.1.le) (norm_fst_le p) (norm_nonneg _)
              (mul_nonneg (zero_le_one.trans hb₁.one_le) (Real.exp_nonneg _))
        _ ≤ ‖C‖ * (M₁ * Real.exp (-δ * s) * ‖p‖) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hb₁.one_le)) (norm_nonneg _))
              (norm_nonneg _)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (neg_le_neg (min_le_left ω₁ α)) hs.1.le)
        _ = ‖C‖ * M₁ * Real.exp (-δ * s) * ‖p‖ := by ring
    calc Real.exp (-α * (t - s)) * ‖C (T₁.realOperator s p.1)‖
        ≤ Real.exp (-δ * (t - s)) * (‖C‖ * M₁ * Real.exp (-δ * s) * ‖p‖) :=
          mul_le_mul hea hCs (norm_nonneg _) (Real.exp_nonneg _)
      _ = ‖C‖ * M₁ * ‖p‖ * (Real.exp (-δ * (t - s)) * Real.exp (-δ * s)) := by ring
      _ = ‖C‖ * M₁ * ‖p‖ * Real.exp (-δ * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have h2 : ‖(scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 t‖ ≤
      (1 + ‖C‖ * M₁ * (2 / δ)) * Real.exp (-ω * t) * ‖p‖ := by
    have hea_t : Real.exp (-α * t) ≤ Real.exp (-ω * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (le_trans (half_le_self hδ.le) (min_le_right ω₁ α))) ht)
    have htime := time_mul_exp_neg_le hδ ht
    calc ‖(scalarDecaySemigroup α).duhamel (fun s ↦ C (T₁.realOperator s p.1)) p.2 t‖
        ≤ 1 * Real.exp (-α * t) * ‖p.2‖ +
          1 * ∫ s in Ioc (0 : ℝ) t, Real.exp (-α * (t - s)) * ‖C (T₁.realOperator s p.1)‖ := hdu
      _ ≤ Real.exp (-ω * t) * ‖p‖ + (‖C‖ * M₁ * ‖p‖ * Real.exp (-δ * t)) * t := by
          rw [one_mul, one_mul]
          exact add_le_add
            (mul_le_mul hea_t (norm_snd_le p) (norm_nonneg _) (Real.exp_nonneg _))
            hint_le
      _ = Real.exp (-ω * t) * ‖p‖ + ‖C‖ * M₁ * ‖p‖ * (t * Real.exp (-δ * t)) := by ring
      _ ≤ Real.exp (-ω * t) * ‖p‖ +
          ‖C‖ * M₁ * ‖p‖ * ((2 / δ) * Real.exp (-ω * t)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left htime (by have := hb₁.one_le; positivity))
      _ = (1 + ‖C‖ * M₁ * (2 / δ)) * Real.exp (-ω * t) * ‖p‖ := by ring
  refine max_le ?_ ?_
  · refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      (norm_nonneg _))
    have hnn' : 0 ≤ ‖C‖ * M₁ * (2 / δ) := by positivity
    dsimp [M]; linarith
  · refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      (norm_nonneg _))
    have := hb₁.one_le; dsimp [M]; linarith

end LowerBlockSemigroup

/-! ### 4. Upper Block-Triangular Semigroup -/

section UpperBlockSemigroup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Underlying bounded linear operator of `upperBlockSemigroup T₁ D α t`. -/
def upperBlockOp (T₁ : StronglyContinuousSemigroup X) (D : Y →L[ℝ] X) (α : ℝ)
    (t : ℝ≥0) : (X × Y) →L[ℝ] (X × Y) where
  toFun p := (T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ),
    scalarDecaySemigroup α t p.2)
  map_add' p q := by
    have hp : ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) (Ici 0) :=
      D.continuous.comp_continuousOn ((scalarDecaySemigroup α).realOperator_continuousOn_Ici p.2)
    have hq : ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s q.2)) (Ici 0) :=
      D.continuous.comp_continuousOn ((scalarDecaySemigroup α).realOperator_continuousOn_Ici q.2)
    have hsum : (fun s ↦ D ((scalarDecaySemigroup α).realOperator s (p.2 + q.2))) =
        (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) +
          (fun s ↦ D ((scalarDecaySemigroup α).realOperator s q.2)) := by
      ext s; simp
    ext
    · simp only [Prod.fst_add, Prod.snd_add, hsum]
      exact T₁.duhamel_add hp hq p.1 q.1 (t : ℝ)
    · simp
  map_smul' c p := by
    have hsmul : (fun s ↦ D ((scalarDecaySemigroup α).realOperator s (c • p.2))) =
        c • (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) := by
      ext s; simp
    ext
    · change T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s (c • p.2)))
          (c • p.1) (t : ℝ) =
        c • T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ)
      rw [hsmul]
      exact T₁.duhamel_smul c (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ)
    · simp
  cont := by
    refine Continuous.prodMk ?_ ((scalarDecaySemigroup α t).continuous.comp continuous_snd)
    obtain ⟨ω₁, M₁, hb₁⟩ := T₁.existsGrowthBound
    let ea : ℝ := Real.exp (max (-α) 0 * (t : ℝ))
    let eb : ℝ := Real.exp (max ω₁ 0 * (t : ℝ))
    let Bconst : ℝ := 1 + M₁ * eb * (1 + ‖D‖ * ea * (t : ℝ))
    have hB_pos : 0 < Bconst := by have := hb₁.one_le; positivity
    have hlin : IsBoundedLinearMap ℝ fun p : X × Y ↦
        T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ) := by
      refine ⟨⟨fun p q ↦ ?_, fun c p ↦ ?_⟩, Bconst, hB_pos, fun p ↦ ?_⟩
      · have hp :
            ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) (Ici 0) :=
          D.continuous.comp_continuousOn
            ((scalarDecaySemigroup α).realOperator_continuousOn_Ici p.2)
        have hq :
            ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s q.2)) (Ici 0) :=
          D.continuous.comp_continuousOn
            ((scalarDecaySemigroup α).realOperator_continuousOn_Ici q.2)
        have hsum : (fun s ↦ D ((scalarDecaySemigroup α).realOperator s (p.2 + q.2))) =
            (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) +
              (fun s ↦ D ((scalarDecaySemigroup α).realOperator s q.2)) := by
          ext s; simp
        simp only [Prod.fst_add, Prod.snd_add, hsum]
        exact T₁.duhamel_add hp hq p.1 q.1 (t : ℝ)
      · have hsmul : (fun s ↦ D ((scalarDecaySemigroup α).realOperator s (c • p.2))) =
            c • (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) := by
          ext s; simp
        change T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s (c • p.2)))
            (c • p.1) (t : ℝ) =
          c • T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ)
        rw [hsmul]
        exact T₁.duhamel_smul c
          (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ)
      · have hcont :
            ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) (Ici 0) :=
          D.continuous.comp_continuousOn
            ((scalarDecaySemigroup α).realOperator_continuousOn_Ici p.2)
        have hdu := T₁.norm_duhamel_le hb₁ hcont p.1 t.2
        have heb_t : Real.exp (ω₁ * (t : ℝ)) ≤ eb :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ω₁ 0) t.2)
        have hint_cont : ContinuousOn
            (fun s ↦ Real.exp (ω₁ * ((t : ℝ) - s)) *
              ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖) (Icc 0 (t : ℝ)) :=
          ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
            (hcont.mono Icc_subset_Ici_self).norm
        have hint_bnd : (∫ s in Ioc (0 : ℝ) (t : ℝ),
            Real.exp (ω₁ * ((t : ℝ) - s)) *
              ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖) ≤
            (eb * (‖D‖ * ea * ‖p‖)) * (t : ℝ) := by
          refine setIntegral_Ioc_mono_bound t.2 (by positivity)
            (integrableOn_Ioc_real_of_continuousOn hint_cont) fun s hs ↦ ?_
          have hts_nn : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
          have hts_le : (t : ℝ) - s ≤ (t : ℝ) := sub_le_self _ hs.1.le
          have heb_ts : Real.exp (ω₁ * ((t : ℝ) - s)) ≤ eb := by
            calc Real.exp (ω₁ * ((t : ℝ) - s))
                ≤ Real.exp (max ω₁ 0 * ((t : ℝ) - s)) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ω₁ 0) hts_nn)
              _ ≤ eb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts_le (le_max_right ω₁ 0))
          have hDs : ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖ ≤ ‖D‖ * ea * ‖p‖ := by
            calc ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖
                ≤ ‖D‖ * ‖(scalarDecaySemigroup α).realOperator s p.2‖ := D.le_opNorm _
              _ ≤ ‖D‖ * (‖(scalarDecaySemigroup α).realOperator s‖ * ‖p.2‖) :=
                  mul_le_mul_of_nonneg_left
                    (((scalarDecaySemigroup α).realOperator s).le_opNorm _) (norm_nonneg _)
              _ ≤ ‖D‖ * (1 * ea * ‖p‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  exact mul_le_mul
                    ((scalarDecaySemigroup_hasGrowthBound α).norm_le_mul_exp_max_zero_mul_of_le
                      hs.1.le hs.2)
                    (norm_snd_le p) (norm_nonneg _) (mul_nonneg zero_le_one (Real.exp_nonneg _))
              _ = ‖D‖ * ea * ‖p‖ := by ring
          exact mul_le_mul heb_ts hDs (norm_nonneg _) (Real.exp_nonneg _)
        calc ‖T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ)‖
            ≤ M₁ * Real.exp (ω₁ * (t : ℝ)) * ‖p.1‖ +
              M₁ * ∫ s in Ioc (0 : ℝ) (t : ℝ),
                Real.exp (ω₁ * ((t : ℝ) - s)) *
                  ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖ := hdu
          _ ≤ M₁ * eb * ‖p‖ + M₁ * ((eb * (‖D‖ * ea * ‖p‖)) * (t : ℝ)) := by
              refine add_le_add ?_
                (mul_le_mul_of_nonneg_left hint_bnd (zero_le_one.trans hb₁.one_le))
              exact mul_le_mul (mul_le_mul_of_nonneg_left heb_t (zero_le_one.trans hb₁.one_le))
                (norm_fst_le p) (norm_nonneg _)
                (mul_nonneg (zero_le_one.trans hb₁.one_le) (Real.exp_nonneg _))
          _ ≤ Bconst * ‖p‖ := by dsimp [Bconst]; nlinarith [norm_nonneg p]
    exact hlin.continuous

/-- The upper block-triangular $C_0$-semigroup on `X × Y` generated by
`[[A₁, D], [0, -α I]]` via Duhamel's variation-of-constants formula. -/
def upperBlockSemigroup (T₁ : StronglyContinuousSemigroup X) (D : Y →L[ℝ] X) (α : ℝ) :
    StronglyContinuousSemigroup (X × Y) where
  toFun t := upperBlockOp T₁ D α t
  map_zero' := ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp [upperBlockOp])
    (by simp [upperBlockOp])
  map_add' s t := ContinuousLinearMap.ext fun p ↦ by
    refine Prod.ext ?_ ?_
    · change T₁.duhamel (fun r ↦ D ((scalarDecaySemigroup α).realOperator r p.2)) p.1
          ((s : ℝ) + (t : ℝ)) =
        T₁.duhamel
          (fun r ↦ D ((scalarDecaySemigroup α).realOperator r (scalarDecaySemigroup α t p.2)))
          (T₁.duhamel (fun r ↦ D ((scalarDecaySemigroup α).realOperator r p.2)) p.1 (t : ℝ)) (s : ℝ)
      have hf : ContinuousOn (fun r ↦ D ((scalarDecaySemigroup α).realOperator r p.2)) (Ici 0) :=
        D.continuous.comp_continuousOn ((scalarDecaySemigroup α).realOperator_continuousOn_Ici p.2)
      have hdu := T₁.duhamel_add_right hf p.1 t.2 s.2
      rw [add_comm (s : ℝ) (t : ℝ)]
      refine hdu.trans ?_
      calc T₁.realOperator (s : ℝ)
              (T₁.duhamel (fun r ↦ D ((scalarDecaySemigroup α).realOperator r p.2)) p.1 (t : ℝ)) +
            ∫ s_1 : ℝ in Ioc 0 (s : ℝ),
              T₁.realOperator ((s : ℝ) - s_1)
                (D ((scalarDecaySemigroup α).realOperator ((t : ℝ) + s_1) p.2))
          = T₁.realOperator (s : ℝ)
              (T₁.duhamel (fun r ↦ D ((scalarDecaySemigroup α).realOperator r p.2)) p.1 (t : ℝ)) +
            ∫ r : ℝ in Ioc 0 (s : ℝ),
              T₁.realOperator ((s : ℝ) - r)
                (D ((scalarDecaySemigroup α).realOperator r (scalarDecaySemigroup α t p.2))) := by
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
              rw [add_comm (t : ℝ) r,
                (scalarDecaySemigroup α).realOperator_add_apply r (t : ℝ) hr.1.le t.2,
                StronglyContinuousSemigroup.realOperator_coe]
        _ = T₁.duhamel
              (fun r ↦ D ((scalarDecaySemigroup α).realOperator r (scalarDecaySemigroup α t p.2)))
              (T₁.duhamel (fun r ↦ D ((scalarDecaySemigroup α).realOperator r p.2)) p.1 (t : ℝ))
              (s : ℝ) := (StronglyContinuousSemigroup.duhamel_apply _ _ _ _).symm
    · simp only [upperBlockOp, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply, NNReal.coe_add, scalarDecaySemigroup_apply, smul_smul,
        ← Real.exp_add]
      congr 2
      ring
  continuousAt_zero' p := by
    have hf : ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) (Ici 0) :=
      D.continuous.comp_continuousOn ((scalarDecaySemigroup α).realOperator_continuousOn_Ici p.2)
    have h0 : ContinuousWithinAt
        (T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1) (Ici 0) 0 :=
      T₁.continuousOn_duhamel hf p.1 0 (le_refl 0)
    have ht0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 0) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        NNReal.continuous_coe.continuousAt (Eventually.of_forall fun t ↦ t.2)
    exact ContinuousAt.prodMk (h0.tendsto.comp ht0) ((scalarDecaySemigroup α).continuousAt_zero p.2)

@[simp, grind =]
lemma upperBlockSemigroup_apply (T₁ : StronglyContinuousSemigroup X) (D : Y →L[ℝ] X) (α : ℝ)
    (t : ℝ≥0) (p : X × Y) :
    upperBlockSemigroup T₁ D α t p =
      (T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 (t : ℝ),
        scalarDecaySemigroup α t p.2) := rfl

lemma upperBlockSemigroup_realOperator_apply (T₁ : StronglyContinuousSemigroup X) (D : Y →L[ℝ] X)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (p : X × Y) :
    (upperBlockSemigroup T₁ D α).realOperator t p =
      (T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 t,
        (scalarDecaySemigroup α).realOperator t p.2) := by
  rw [realOperator_apply_of_nonneg _ ht, realOperator_apply_of_nonneg _ ht,
    upperBlockSemigroup_apply, Real.coe_toNNReal t ht]

/-- Every pair `(x, y)` with `x ∈ T₁.domain` and `D y ∈ T₁.domain` lies in the generator domain
of `upperBlockSemigroup T₁ D α`, and its generator acts by `(x, y) ↦ (A₁ x + D y, (-α) • y)`. -/
theorem upperBlockSemigroup_mem_domain_and_generator
    (T₁ : StronglyContinuousSemigroup X) (D : Y →L[ℝ] X) (α : ℝ)
    {x : X} (hx : x ∈ T₁.domain) {y : Y} (hDy : D y ∈ T₁.domain) :
    ∃ hdom : (x, y) ∈ (upperBlockSemigroup T₁ D α).generator.domain,
      (upperBlockSemigroup T₁ D α).generator ⟨(x, y), hdom⟩ =
        (T₁.generator ⟨x, by rw [T₁.generator_domain]; exact hx⟩ + D y, (-α) • y) := by
  have hx' : x ∈ T₁.generator.domain := by rw [T₁.generator_domain]; exact hx
  have hDy' : D y ∈ T₁.generator.domain := by rw [T₁.generator_domain]; exact hDy
  have hcl2 := (scalarDecaySemigroup α).isClassicalSolution_realOperator
    ⟨y, mem_scalarDecaySemigroup_domain α y⟩
  have hf_cont : ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s y)) (Ici 0) :=
    D.continuous.comp_continuousOn ((scalarDecaySemigroup α).realOperator_continuousOn_Ici y)
  have hAf : ∃ g : ℝ → X, ContinuousOn g (Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ hs : D ((scalarDecaySemigroup α).realOperator s y) ∈ T₁.domain,
        T₁.generator ⟨D ((scalarDecaySemigroup α).realOperator s y),
          by rw [T₁.generator_domain]; exact hs⟩ = g s := by
    refine ⟨fun s ↦ Real.exp (-α * s) • T₁.generator ⟨D y, hDy'⟩,
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
        continuousOn_const, fun s hs ↦ ?_⟩
    have hfeq : D ((scalarDecaySemigroup α).realOperator s y) = Real.exp (-α * s) • D y := by
      rw [scalarDecaySemigroup_realOperator_apply α hs, map_smul]
    have hmem : D ((scalarDecaySemigroup α).realOperator s y) ∈ T₁.domain := by
      rw [hfeq]
      exact T₁.domain.smul_mem _ hDy
    refine ⟨hmem, ?_⟩
    have hsub : (⟨D ((scalarDecaySemigroup α).realOperator s y),
        by rw [T₁.generator_domain]; exact hmem⟩ : T₁.generator.domain) =
        Real.exp (-α * s) • ⟨D y, hDy'⟩ := Subtype.ext hfeq
    rw [hsub, T₁.generator.map_smul]
  have hcl1 := T₁.isInhomogeneousClassicalSolution_duhamel hx hf_cont hAf
  have hd1_raw := hcl1.hasDerivWithinAt le_rfl
  have hsub0 : (⟨T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s y)) x 0,
      hcl1.mem_domain le_rfl⟩ : T₁.generator.domain) = ⟨x, hx'⟩ :=
    Subtype.ext (T₁.duhamel_zero_right _ x)
  have hd1 : HasDerivWithinAt
      (fun t : ℝ ↦ T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s y)) x t)
      (T₁.generator ⟨x, hx'⟩ + D y) (Ici 0) 0 := by
    rw [hsub0, (scalarDecaySemigroup α).realOperator_zero_apply] at hd1_raw
    exact hd1_raw
  have hd2 : HasDerivWithinAt (fun t : ℝ ↦ (scalarDecaySemigroup α).realOperator t y)
      ((-α) • y) (Ici 0) 0 := by
    have h2 := hcl2.hasDerivWithinAt le_rfl
    have hy_gen : y ∈ (scalarDecaySemigroup α).generator.domain := by
      rw [(scalarDecaySemigroup α).generator_domain]
      exact mem_scalarDecaySemigroup_domain α y
    have hsub2 : (⟨(scalarDecaySemigroup α).realOperator 0 y,
        hcl2.mem_domain le_rfl⟩ : (scalarDecaySemigroup α).generator.domain) = ⟨y, hy_gen⟩ :=
      Subtype.ext ((scalarDecaySemigroup α).realOperator_zero_apply y)
    rw [hsub2, scalarDecaySemigroup_generator_apply] at h2
    exact h2
  have hd_prod : HasDerivWithinAt (fun t : ℝ ↦ (upperBlockSemigroup T₁ D α).realOperator t (x, y))
      (T₁.generator ⟨x, hx'⟩ + D y, (-α) • y) (Ici 0) 0 :=
    HasDerivWithinAt.congr (hd1.prodMk hd2)
      (fun t ht ↦ upperBlockSemigroup_realOperator_apply T₁ D α ht (x, y))
      (by rw [upperBlockSemigroup_realOperator_apply T₁ D α le_rfl (x, y),
        T₁.duhamel_zero_right, (scalarDecaySemigroup α).realOperator_zero_apply])
  have hslope : Tendsto
      (fun t : ℝ ↦ (1 / t) • ((upperBlockSemigroup T₁ D α).realOperator t (x, y) - (x, y)))
      (𝓝[>] (0 : ℝ)) (𝓝 (T₁.generator ⟨x, hx'⟩ + D y, (-α) • y)) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd_prod).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩)
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [slope_def_module, one_div, (upperBlockSemigroup T₁ D α).realOperator_zero_apply,
      sub_zero]
  have hdom : (x, y) ∈ (upperBlockSemigroup T₁ D α).domain :=
    ((upperBlockSemigroup T₁ D α).mem_domain_iff_tendsto (x, y)).mpr ⟨_, hslope⟩
  have hdom_gen : (x, y) ∈ (upperBlockSemigroup T₁ D α).generator.domain := by
    rw [(upperBlockSemigroup T₁ D α).generator_domain]; exact hdom
  exact ⟨hdom_gen, (upperBlockSemigroup T₁ D α).generator_eq_of_tendsto hdom hslope⟩

/-- Exponential stability of `upperBlockSemigroup T₁ D α` whenever `T₁` has a strictly negative
exponential growth rate `-ω₁` (`0 < ω₁`) and `0 < α`. -/
theorem upperBlockSemigroup_exists_hasGrowthBound
    (T₁ : StronglyContinuousSemigroup X) (D : Y →L[ℝ] X) {ω₁ M₁ α : ℝ}
    (hb₁ : T₁.HasGrowthBound (-ω₁) M₁) (hω₁ : 0 < ω₁) (hα : 0 < α) :
    ∃ ω M : ℝ, 0 < ω ∧ 1 ≤ M ∧ (upperBlockSemigroup T₁ D α).HasGrowthBound (-ω) M := by
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hb₁.one_le
  let δ : ℝ := min ω₁ α
  have hδ : 0 < δ := lt_min hω₁ hα
  let ω : ℝ := δ / 2
  have hω : 0 < ω := half_pos hδ
  let M : ℝ := 1 + M₁ + M₁ * ‖D‖ * (2 / δ)
  have hnn : 0 ≤ M₁ * ‖D‖ * (2 / δ) :=
    mul_nonneg (mul_nonneg hM₁ (norm_nonneg D)) (div_nonneg zero_le_two hδ.le)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨ω, M, hω, hM, StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _)) fun p ↦ ?_
  rw [upperBlockSemigroup_realOperator_apply T₁ D α ht p, Prod.norm_def]
  have hf_cont : ContinuousOn (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) (Ici 0) :=
    D.continuous.comp_continuousOn ((scalarDecaySemigroup α).realOperator_continuousOn_Ici p.2)
  have hdu := T₁.norm_duhamel_le hb₁ hf_cont p.1 ht
  have hint_cont : ContinuousOn
      (fun s ↦ Real.exp (-ω₁ * (t - s)) *
        ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖) (Icc 0 t) :=
    ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
      (hf_cont.mono Icc_subset_Ici_self).norm
  have hint_le : (∫ s in Ioc (0 : ℝ) t,
      Real.exp (-ω₁ * (t - s)) * ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖) ≤
      (‖D‖ * ‖p‖ * Real.exp (-δ * t)) * t := by
    refine setIntegral_Ioc_mono_bound ht (by positivity)
      (integrableOn_Ioc_real_of_continuousOn hint_cont) fun s hs ↦ ?_
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have heb : Real.exp (-ω₁ * (t - s)) ≤ Real.exp (-δ * (t - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ω₁ α)) hts_nn)
    have hDs : ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖ ≤
        ‖D‖ * Real.exp (-δ * s) * ‖p‖ := by
      calc ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖
          ≤ ‖D‖ * ‖(scalarDecaySemigroup α).realOperator s p.2‖ := D.le_opNorm _
        _ ≤ ‖D‖ * (Real.exp (-α * s) * ‖p.2‖) := by
            rw [scalarDecaySemigroup_realOperator_apply α hs.1.le, norm_smul,
              Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ ≤ ‖D‖ * (Real.exp (-δ * s) * ‖p‖) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (norm_snd_le p) (norm_nonneg _)
              (Real.exp_nonneg _)) (norm_nonneg _)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (neg_le_neg (min_le_right ω₁ α)) hs.1.le)
        _ = ‖D‖ * Real.exp (-δ * s) * ‖p‖ := by ring
    calc Real.exp (-ω₁ * (t - s)) * ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖
        ≤ Real.exp (-δ * (t - s)) * (‖D‖ * Real.exp (-δ * s) * ‖p‖) :=
          mul_le_mul heb hDs (norm_nonneg _) (Real.exp_nonneg _)
      _ = ‖D‖ * ‖p‖ * (Real.exp (-δ * (t - s)) * Real.exp (-δ * s)) := by ring
      _ = ‖D‖ * ‖p‖ * Real.exp (-δ * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have h1 : ‖T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 t‖ ≤
      (M₁ + M₁ * ‖D‖ * (2 / δ)) * Real.exp (-ω * t) * ‖p‖ := by
    have heb_t : Real.exp (-ω₁ * t) ≤ Real.exp (-ω * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (le_trans (half_le_self hδ.le) (min_le_left ω₁ α))) ht)
    have htime := time_mul_exp_neg_le hδ ht
    calc ‖T₁.duhamel (fun s ↦ D ((scalarDecaySemigroup α).realOperator s p.2)) p.1 t‖
        ≤ M₁ * Real.exp (-ω₁ * t) * ‖p.1‖ +
          M₁ * ∫ s in Ioc (0 : ℝ) t,
            Real.exp (-ω₁ * (t - s)) * ‖D ((scalarDecaySemigroup α).realOperator s p.2)‖ := hdu
      _ ≤ M₁ * Real.exp (-ω * t) * ‖p‖ + M₁ * ((‖D‖ * ‖p‖ * Real.exp (-δ * t)) * t) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hint_le hM₁)
          exact mul_le_mul (mul_le_mul_of_nonneg_left heb_t hM₁)
            (norm_fst_le p) (norm_nonneg _) (mul_nonneg hM₁ (Real.exp_nonneg _))
      _ = M₁ * Real.exp (-ω * t) * ‖p‖ + M₁ * ‖D‖ * ‖p‖ * (t * Real.exp (-δ * t)) := by ring
      _ ≤ M₁ * Real.exp (-ω * t) * ‖p‖ +
          M₁ * ‖D‖ * ‖p‖ * ((2 / δ) * Real.exp (-ω * t)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left htime (by positivity))
      _ = (M₁ + M₁ * ‖D‖ * (2 / δ)) * Real.exp (-ω * t) * ‖p‖ := by ring
  have h2 : ‖(scalarDecaySemigroup α).realOperator t p.2‖ ≤
      1 * Real.exp (-ω * t) * ‖p‖ := by
    rw [scalarDecaySemigroup_realOperator_apply α ht, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_trans (half_le_self hδ.le) (min_le_right ω₁ α))) ht))
      (norm_snd_le p) (norm_nonneg _) (Real.exp_nonneg _)
  refine max_le ?_ ?_
  · refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      (norm_nonneg _))
    dsimp [M]; linarith
  · refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      (norm_nonneg _))
    dsimp [M]; linarith

end UpperBlockSemigroup

/-! ### 5. Exponential Decay of Cauchy Problem Solutions -/

section ExponentialDecay

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If a strongly continuous semigroup `S` has exponential growth bound `(-ω₀, M)` with `0 < ω₀`,
then for every `0 < ω < ω₀` and every `z : X`, `lim_{t → ∞} e^{ω t} ‖S.realOperator t z‖ = 0`. -/
theorem tendsto_exp_smul_norm_zero_of_hasGrowthBound
    {S : StronglyContinuousSemigroup X} {ω₀ M : ℝ} (hb : S.HasGrowthBound (-ω₀) M)
    {ω : ℝ} (hω : ω < ω₀) (z : X) :
    Tendsto (fun t : ℝ ↦ Real.exp (ω * t) * ‖S.realOperator t z‖) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ (M * ‖z‖) * Real.exp ((ω - ω₀) * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    calc Real.exp (ω * t) * ‖S.realOperator t z‖
        ≤ Real.exp (ω * t) * (‖S.realOperator t‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left ((S.realOperator t).le_opNorm z) (Real.exp_nonneg _)
      _ ≤ Real.exp (ω * t) * ((M * Real.exp (-ω₀ * t)) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg z))
            (Real.exp_nonneg _)
      _ = (M * ‖z‖) * (Real.exp (ω * t) * Real.exp (-ω₀ * t)) := by ring
      _ = (M * ‖z‖) * Real.exp ((ω - ω₀) * t) := by rw [← Real.exp_add]; congr 2; ring
  · have harg : Tendsto (fun t : ℝ ↦ (ω - ω₀) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hω)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (M * ‖z‖)

/-- On a Banach space `X`, if `S` has exponential growth bound `(-ω₀, M)` with `0 < ω₀`, then for
every initial value `z₀ : X`, there exists a unique mild solution `u` of `u' = S.generator u`,
`u(0) = z₀` on `[0, ∞)` (up to agreement on `[0, ∞)`), and it satisfies
`lim_{t → ∞} e^{ω t} ‖u t‖ = 0` for every `ω < ω₀`. -/
theorem existsUnique_isMildSolution_and_exp_decay [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {ω₀ M : ℝ} (hb : S.HasGrowthBound (-ω₀) M)
    (z₀ : X) :
    ∃ u : ℝ → X,
      IsMildSolution S.generator z₀ u ∧
      (∀ v : ℝ → X, IsMildSolution S.generator z₀ v → Set.EqOn v u (Set.Ici 0)) ∧
      (∀ ω : ℝ, ω < ω₀ → Tendsto (fun t : ℝ ↦ Real.exp (ω * t) * ‖u t‖) atTop (𝓝 0)) :=
  ⟨fun t ↦ S.realOperator t z₀,
    S.isMildSolution_realOperator z₀,
    fun _ hv ↦ hv.unique (S.isMildSolution_realOperator z₀),
    fun _ hω ↦ tendsto_exp_smul_norm_zero_of_hasGrowthBound hb hω z₀⟩

/-- On a Banach space `X`, if `S` has exponential growth bound `(-ω₀, M)` with `0 < ω₀`, then for
every initial value `z₀ ∈ S.generator.domain`, there exists a unique classical solution `u` of
`u' = S.generator u`, `u(0) = z₀` on `[0, ∞)`, satisfying `lim_{t → ∞} e^{ω t} ‖u t‖ = 0` for
every `ω < ω₀`. -/
theorem existsUnique_isClassicalSolution_and_exp_decay [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {ω₀ M : ℝ} (hb : S.HasGrowthBound (-ω₀) M)
    (z₀ : S.generator.domain) :
    ∃ u : ℝ → X,
      IsClassicalSolution S.generator (z₀ : X) u ∧
      (∀ v : ℝ → X, IsClassicalSolution S.generator (z₀ : X) v → Set.EqOn v u (Set.Ici 0)) ∧
      (∀ ω : ℝ, ω < ω₀ → Tendsto (fun t : ℝ ↦ Real.exp (ω * t) * ‖u t‖) atTop (𝓝 0)) := by
  let z₀' : S.domain := ⟨z₀.1, by rw [← S.generator_domain]; exact z₀.2⟩
  exact ⟨fun t ↦ S.realOperator t z₀,
    S.isClassicalSolution_realOperator z₀',
    fun _ hv ↦ hv.unique (S.isClassicalSolution_realOperator z₀'),
    fun _ hω ↦ tendsto_exp_smul_norm_zero_of_hasGrowthBound hb hω z₀⟩

end ExponentialDecay

end Papers.arxiv_2203_12847
