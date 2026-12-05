module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.PiecewiseConvergence

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Piecewise-Constant RSG Counterexample and Joint Continuous-Domain Witness

Stochastic counterexample `not_pc_overall_conv_stoch` and continuous-domain `[0, 1]` joint
deterministic witness `exists_joint_piecewiseConst_rsg_witness` for the piecewise-constant
Restarted Subgradient (RSG) method of McMeel and Parpas (`arXiv:2207.02078v1`, Section 5.3).

## Main declarations

- `Papers.arxiv_2207_02078.not_pc_overall_conv_stoch`
- `Papers.arxiv_2207_02078.exists_joint_piecewiseConst_rsg_witness`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 5.3 (`\label{lem::PC_OverallConv}`, lines 567–571): `not_pc_overall_conv_stoch`,
  `exists_joint_piecewiseConst_rsg_witness`.

## Formalization Notes

- Section 5.3 (`\label{lem::PC_Fixed}`, lines 521–523; `\label{lem::PC_OverallConv}`,
  lines 567–571): in the multi-stage stochastic regime (`V > 0`), the un-enlarged inner
  iteration budget `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2` fails `3 * ε` overall expected error
  even when the piecewise-constant truncation gap is zero (`not_pc_overall_conv_stoch`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_02078

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

private lemma isProbabilityMeasure_volume_Icc_unit :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma ae_Ioo_unit_compl_zero :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := fun θ ⟨hno, h0, h1⟩ ↦
    by rcases eq_or_lt_of_le h0 with rfl | h0'
       · simp
       · rcases eq_or_lt_of_le h1 with rfl | h1'
         · simp
         · exact absurd ⟨h0', h1'⟩ hno
  rw [Measure.restrict_apply measurableSet_Ioo.compl]
  exact measure_mono_null hsub (measure_union_null Real.volume_singleton Real.volume_singleton)

private noncomputable def unitConstIso (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ℝ →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := Lp.const 2 μ
  map_add' a b := Lp.ext (by
    filter_upwards [Lp.coeFn_const 2 μ (a + b), Lp.coeFn_add (Lp.const 2 μ a) (Lp.const 2 μ b),
      Lp.coeFn_const 2 μ a, Lp.coeFn_const 2 μ b] with θ hab hadd ha hb
    simp only [Function.const_apply] at hab ha hb
    rw [hab, hadd, Pi.add_apply, ha, hb])
  map_smul' r a := Lp.ext (by
    filter_upwards [Lp.coeFn_const 2 μ (r • a), Lp.coeFn_smul r (Lp.const 2 μ a),
      Lp.coeFn_const 2 μ a] with θ hra hsm ha
    simp only [RingHom.id_apply, Function.const_apply] at hra ha ⊢
    rw [hra, hsm, Pi.smul_apply, ha])
  norm_map' r := by
    change ‖Lp.const 2 μ r‖ = ‖r‖
    rw [Lp.norm_const 2 μ r (by norm_num), probReal_univ, Real.one_rpow, mul_one]

private lemma trivialPartition_mem_iff_unitConstIso {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hIoo : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) (P₀ : IntervalPartition 0 1 0) (x : Lp ℝ 2 μ) :
    x ∈ piecewiseConstSubspace μ P₀ ℝ ↔ ∃ c : ℝ, unitConstIso μ c = x := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hx 0
    rw [show (0 : Fin 1).castSucc = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      boundaryPt_zero P₀, boundaryPt_last P₀] at hc
    have h_ae : ∀ᵐ θ ∂μ, x θ = c := by
      rw [ae_iff] at hc ⊢
      have hsub : {θ | ¬x θ = c} ⊆
          ({θ | ¬x θ = c} ∩ Set.Ioo (0 : ℝ) 1) ∪ (Set.Ioo (0 : ℝ) 1)ᶜ := fun θ hθ ↦ by
        by_cases hmem : θ ∈ Set.Ioo (0 : ℝ) 1
        · exact Or.inl ⟨hθ, hmem⟩
        · exact Or.inr hmem
      have hl : μ ({θ | ¬x θ = c} ∩ Set.Ioo (0 : ℝ) 1) = 0 := by
        rwa [Measure.restrict_apply' measurableSet_Ioo] at hc
      exact measure_mono_null hsub (measure_union_null hl hIoo)
    refine ⟨c, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_const 2 μ c, h_ae] with θ hcθ hxθ
    have hcθ' : (unitConstIso μ c : Lp ℝ 2 μ) θ = c := hcθ
    rw [hcθ', hxθ]
  · rintro ⟨c, rfl⟩ i
    refine ⟨c, ae_restrict_of_ae ?_⟩
    filter_upwards [Lp.coeFn_const 2 μ c] with θ hcθ
    exact hcθ

private lemma unitConstIso_mem_aeIcc_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b r : ℝ} :
    unitConstIso μ r ∈ ({x : Lp ℝ 2 μ | ∀ᵐ θ ∂μ, x θ ∈ Set.Icc a b} : Set (Lp ℝ 2 μ)) ↔
      r ∈ Set.Icc a b := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨θ, hmem, hc⟩ := (hr.and (Lp.coeFn_const 2 μ r)).exists
    have hc' : (unitConstIso μ r : Lp ℝ 2 μ) θ = r := hc
    exact hc' ▸ hmem
  · filter_upwards [Lp.coeFn_const 2 μ r] with θ hc
    have hc' : (unitConstIso μ r : Lp ℝ 2 μ) θ = r := hc
    exact hc'.symm ▸ hr

private lemma optVal_id_Icc_zero {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    optVal (id : ℝ → ℝ) (Set.Icc 0 ε₀) = 0 :=
  le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hs ↦ hs.1⟩ ⟨0, ⟨le_rfl, hε₀⟩, rfl⟩)
    (le_csInf ⟨0, 0, ⟨le_rfl, hε₀⟩, rfl⟩ (forall_mem_image.mpr fun _ hs ↦ hs.1))

private lemma firstOrderResidual_id_lift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hIoo : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) (P₀ : IntervalPartition 0 1 0)
    {K_dom : Set ℝ} {ε₀ : ℝ} (hK : K_dom = Set.Icc 0 ε₀) (r : ℝ) (hr : r ∈ K_dom) :
    let cIso := unitConstIso μ
    let f : ℝ → ℝ → ℝ := fun u _ ↦ u
    let Ω : Set (Lp ℝ 2 μ) := {x | ∀ᵐ θ ∂μ, x θ ∈ Set.Icc 0 ε₀}
    let K₀ := truncConstraint Ω (piecewiseConstSubspace μ P₀ ℝ)
    firstOrderResidual (expectedObj μ f) K₀ (cIso r) = firstOrderResidual id K_dom r := by
  intro cIso f Ω K₀
  have hK₀_eq : K₀ = cIso '' K_dom := by
    ext x
    simp only [K₀, mem_truncConstraint_iff, mem_image,
      trivialPartition_mem_iff_unitConstIso hIoo P₀]
    exact ⟨fun ⟨hxΩ, c, hc⟩ ↦ ⟨c, hK ▸ unitConstIso_mem_aeIcc_iff.mp (hc ▸ hxΩ), hc⟩,
      fun ⟨c, hc, hc_eq⟩ ↦ ⟨hc_eq ▸ unitConstIso_mem_aeIcc_iff.mpr (hK ▸ hc), c, hc_eq⟩⟩
  have hcIso_mem : ∀ s, cIso s ∈ K₀ ↔ s ∈ K_dom := fun s ↦ by
    rw [hK₀_eq]; exact ⟨fun ⟨u, hu, h⟩ ↦ cIso.injective h ▸ hu, fun hs ↦ ⟨s, hs, rfl⟩⟩
  have hf_inner : ∀ y : Lp ℝ 2 μ, expectedObj μ f y = ⟪cIso 1, y⟫_ℝ := fun y ↦ by
    rw [expectedObj_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with θ h1
    have h1' : (cIso 1 : Lp ℝ 2 μ) θ = 1 := h1
    dsimp only [f]; rw [RCLike.inner_apply, conj_trivial, h1', mul_one]
  have hsub_f : ∀ z, subdiff (expectedObj μ f) z = {cIso 1} := fun z ↦ by
    ext g; simp only [mem_subdiff_iff, mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, fun h y ↦ ?_⟩
    · have h1 := hg (z + (g - cIso 1))
      rw [add_sub_cancel_left, hf_inner (z + (g - cIso 1)), hf_inner z, inner_add_right] at h1
      have hle : ‖g - cIso 1‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]; linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
    · subst h; rw [hf_inner y, hf_inner z, ← inner_add_right, add_sub_cancel]
  have hsub_id : ∀ s : ℝ, subdiff (id : ℝ → ℝ) s = {1} := fun s ↦ by
    ext g; simp only [mem_subdiff_iff, mem_singleton_iff, id_eq, RCLike.inner_apply, conj_trivial]
    exact ⟨fun hg ↦ by nlinarith [hg (s + (g - 1)), sq_nonneg (g - 1)],
      fun h y ↦ by subst h; linarith⟩
  rw [firstOrderResidual_def, firstOrderResidual_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨1, 1, by rw [hsub_id r]; rfl, 0, Optimization.zero_mem_normalCone hr, by simp⟩
      ?_
    rintro _ ⟨g₀, hg₀, v₀, hv₀, rfl⟩
    rw [hsub_id r, mem_singleton_iff] at hg₀; subst hg₀
    have hv_cone : cIso v₀ ∈ Optimization.normalCone K₀ (cIso r) := by
      refine Optimization.mem_normalCone_iff.mpr ⟨(hcIso_mem r).mpr hr, fun y hy ↦ ?_⟩
      obtain ⟨s, hs, rfl⟩ := hK₀_eq ▸ hy
      rw [← map_sub, cIso.inner_map_map]
      exact (Optimization.mem_normalCone_iff.mp hv₀).2 s hs
    have hle := firstOrderResidual_le_norm_add (by rw [hsub_f (cIso r)]; rfl) hv_cone
    rw [firstOrderResidual_def] at hle
    simpa only [← map_add, cIso.norm_map] using hle
  · refine le_csInf ⟨‖cIso 1‖, cIso 1, by rw [hsub_f]; rfl, 0,
      Optimization.zero_mem_normalCone ((hcIso_mem r).mpr hr), by simp⟩ ?_
    rintro _ ⟨g, hg, v, hv, rfl⟩
    rw [hsub_f (cIso r), mem_singleton_iff] at hg; subst hg
    let v₀ : ℝ := ⟪v, cIso 1⟫_ℝ
    have hv₀_cone : v₀ ∈ Optimization.normalCone K_dom r := by
      refine Optimization.mem_normalCone_iff.mpr ⟨hr, fun s hs ↦ ?_⟩
      have hy := (Optimization.mem_normalCone_iff.mp hv).2 (cIso s) ((hcIso_mem s).mpr hs)
      rw [show cIso s - cIso r = (s - r) • cIso 1 by
        rw [← map_sub, ← map_smul, smul_eq_mul, mul_one], real_inner_smul_right] at hy
      simpa [v₀, RCLike.inner_apply, conj_trivial, mul_comm] using hy
    have horth : ⟪cIso (1 + v₀), v - cIso v₀⟫_ℝ = 0 := by
      rw [show cIso (1 + v₀) = (1 + v₀) • cIso 1 by rw [← map_smul, smul_eq_mul, mul_one],
        show cIso v₀ = v₀ • cIso 1 by rw [← map_smul, smul_eq_mul, mul_one],
        real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, cIso.norm_map, norm_one, one_pow, mul_one]
      simp [v₀, real_inner_comm]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (cIso (1 + v₀)) (v - cIso v₀) horth
    simp only [← sq] at hpyth
    have hsum : cIso (1 + v₀) + (v - cIso v₀) = cIso 1 + v := by rw [map_add]; abel
    have hnorm_le : ‖(1 : ℝ) + v₀‖ ≤ ‖cIso 1 + v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← cIso.norm_map (1 + v₀), ← hsum, hpyth]
      linarith [sq_nonneg ‖v - cIso v₀‖]
    have hle := firstOrderResidual_le_norm_add (by rw [hsub_id r]; rfl) hv₀_cone
    rw [firstOrderResidual_def] at hle
    exact hle.trans hnorm_le

section PiecewiseCounterexample

/-- **Stochastic piecewise-constant overall RSG counterexample**: on `[0, 1]` with
`μ = volume.restrict [0, 1]`, the constant 0-breakpoint partition chain,
`Ω = {x | ∀ᵐ θ ∂μ, x θ ∈ [0, 8192]}`, and `f(u, θ) = u`, all standing assumptions hold with zero
truncation gap (`optVal_trunc - optVal = 0 ≤ ε`), yet with `t 0 = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`,
outer loop `1` has expected optimality gap `> 3 * ε`. -/
theorem not_pc_overall_conv_stoch :
    ∃ (ΩProb : Type) (mΩ : MeasurableSpace ΩProb) (PProb : Measure ΩProb)
      (_ : IsProbabilityMeasure PProb) (ℱ : ℕ → ℕ → Filtration ℕ mΩ)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (P : ∀ _ : ℕ, IntervalPartition 0 1 0)
      (Ω : Set (Lp ℝ 2 μ)) (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
      (hneV : ∀ i, (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)).Nonempty)
      (f : ℝ → ℝ → ℝ) (α ε₀ G Vnoise ε ρ : ℝ)
      (gEst : ℕ → ℕ → ℕ → Lp ℝ 2 μ → ΩProb → Lp ℝ 2 μ) (x₀ : ΩProb → Lp ℝ 2 μ) (t : ℕ → ℕ),
      μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ (∀ i, IsFiner (P (i + 1)) (P i)) ∧
      IsL2Lipschitz μ f 1 ∧ (∀ θ : ℝ, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      (∀ x : Lp ℝ 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ) ∧
      BddBelow (expectedObj μ f '' Ω) ∧
      (optSet (expectedObj μ f) Ω).Nonempty ∧
      BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj μ f) Ω)) ''
        levelSet (expectedObj μ f) Ω ε) ∧
      (∀ i, (optSet (expectedObj μ f) (truncConstraint Ω
        (piecewiseConstSubspace μ (P i) ℝ))).Nonempty) ∧
      (∀ i, BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj μ f)
        (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)))) ''
        levelSet (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) ε)) ∧
      1 < α ∧ 0 < ε₀ ∧ 0 < G ∧ 0 < Vnoise ∧ 0 < ε ∧
      ρ = rhoEps (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) ε ∧
      0 < ρ ∧ (∀ x ∈ Ω, expectedObj μ f x - optVal (expectedObj μ f) Ω ≤ ε₀) ∧
      (∀ ω, x₀ ω ∈ truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) ∧
      (∀ k, StronglyMeasurable[ℱ 0 k 0] x₀) ∧
      (∀ i, ∀ k < rsgStages ε₀ α ε, ℱ i k (t i) ≤ ℱ i (k + 1) 0) ∧
      (∀ i, ℱ i (rsgStages ε₀ α ε) 0 ≤ ℱ (i + 1) 0 0) ∧
      (t 0 : ℝ) = α ^ 2 * (G ^ 2 + Vnoise ^ 2) / ρ ^ 2 ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t 0, StronglyMeasurable[ℱ 0 k (s + 1)]
        (fun ω ↦ gEst 0 k s (sgTrajectory
          (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
          (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
          (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst 0) x₀ (t 0) k) s ω) ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t 0, MemLp
        (fun ω ↦ gEst 0 k s (sgTrajectory
          (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
          (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
          (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst 0) x₀ (t 0) k) s ω) ω) 2 PProb) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t 0, ∀ᵐ ω ∂PProb,
        PProb[fun ω' ↦ gEst 0 k s (sgTrajectory
          (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
          (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
          (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst 0) x₀ (t 0) k) s ω') ω' | ℱ 0 k s] ω ∈
          subdiffOn (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ))
            (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
              (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
              (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
              (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
                (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
                (gEst 0) x₀ (t 0) k) s ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t 0,
        PProb[fun ω' ↦ ‖gEst 0 k s (sgTrajectory
          (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
          (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
          (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) (hneV 0)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst 0) x₀ (t 0) k) s ω') ω'‖ ^ 2 | ℱ 0 k s] ≤ᵐ[PProb]
          fun _ ↦ G ^ 2 + Vnoise ^ 2) ∧
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)) -
        optVal (expectedObj μ f) Ω ≤ ε ∧
      3 * ε < ∫ ω, (expectedObj μ f (outerRsgLoop (fun i xPrev ↦ rsgFixedLoop
        (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) (hneV i)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
        (gEst i) xPrev (t i) (rsgStages ε₀ α ε)) x₀ 1 ω) - optVal (expectedObj μ f) Ω) ∂PProb := by
  obtain ⟨ΩProb, mΩ, PProb, hPProb, ℱ₀, K_dom, hneK, hcompK, hconvK, α, ε₀, G, Vnoise, ε, ρ,
    gEst0, x₀0, t0, hK_eq, _, _, _, hα, hε₀, hG, hVnoise, hε, hρ_eq, hρ, hbound0, hx₀K,
    hx₀_meas0, hℱ_link0, ht_eq, hg_meas0, hg_L20, hg_sub0, hg_mom0, hgt⟩ :=
    not_theorem_subgradientfixed_zero_idx_id
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_volume_Icc_unit
  have hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hIoo : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := ae_Ioo_unit_compl_zero
  let P₀ : IntervalPartition 0 1 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let P : ∀ _ : ℕ, IntervalPartition 0 1 0 := fun _ ↦ P₀
  have hfiner : ∀ i, IsFiner (P (i + 1)) (P i) := fun _ ↦ isFiner_refl _
  let Ω : Set (Lp ℝ 2 μ) := {x | ∀ᵐ θ ∂μ, x θ ∈ Set.Icc (0 : ℝ) ε₀}
  have hclosed : IsClosed Ω := isClosed_aeMem_lp μ isClosed_Icc
  have hconvΩ : Convex ℝ Ω := convex_aeMem_lp μ (convex_Icc 0 ε₀)
  let cIso := unitConstIso μ
  have hcIso_trunc : ∀ i, truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ) = cIso '' K_dom :=
    fun i ↦ by
      ext x
      simp only [P, mem_truncConstraint_iff, mem_image,
        trivialPartition_mem_iff_unitConstIso hIoo P₀]
      exact ⟨fun ⟨hxΩ, c, hc⟩ ↦ ⟨c, hK_eq ▸ unitConstIso_mem_aeIcc_iff.mp (hc ▸ hxΩ), hc⟩,
        fun ⟨c, hcK, hc⟩ ↦ ⟨hc ▸ unitConstIso_mem_aeIcc_iff.mpr (hK_eq ▸ hcK), c, hc⟩⟩
  have hneV : ∀ i, (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)).Nonempty :=
    fun i ↦ (hcIso_trunc i).symm ▸ hneK.image cIso
  let K₀ := truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ)
  have hK₀_eq : K₀ = cIso '' K_dom := hcIso_trunc 0
  have hcIso_mem : ∀ r, cIso r ∈ K₀ ↔ r ∈ K_dom := fun r ↦ by
    rw [hK₀_eq]; exact ⟨fun ⟨u, hu, h⟩ ↦ cIso.injective h ▸ hu, fun hr ↦ ⟨r, hr, rfl⟩⟩
  let hcomp0 := isComplete_truncConstraint (V := piecewiseConstSubspace μ (P 0) ℝ) hclosed
  let hconv0 := convex_truncConstraint (V := piecewiseConstSubspace μ (P 0) ℝ) hconvΩ
  let f : ℝ → ℝ → ℝ := fun u _ ↦ u
  have hlip : IsL2Lipschitz μ f 1 :=
    isL2Lipschitz_of_lipOn_Icc μ hsupp zero_le_one (fun _ _ u v ↦ by simp [f])
      (fun x ↦ (Lp.memLp x).integrable one_le_two)
  have hint_f : ∀ x : Lp ℝ 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ :=
    fun x ↦ (Lp.memLp x).integrable one_le_two
  have hf_exp_cIso : ∀ r, expectedObj μ f (cIso r) = r := fun r ↦ by
    rw [expectedObj_def]
    calc ∫ θ, (cIso r : Lp ℝ 2 μ) θ ∂μ = ∫ _ : ℝ, r ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_const 2 μ r] with θ hc; exact hc
      _ = r := by simp [integral_const]
  have h0_exp : expectedObj μ f 0 = 0 := by simpa using hf_exp_cIso 0
  have hbdd_Ω : BddBelow (expectedObj μ f '' Ω) :=
    ⟨0, forall_mem_image.mpr fun _ hx ↦ integral_nonneg_of_ae (hx.mono fun _ hθ ↦ hθ.1)⟩
  have h0_Ω : (0 : Lp ℝ 2 μ) ∈ Ω :=
    (Lp.coeFn_zero ℝ 2 μ).mono fun _ h0 ↦ h0 ▸ ⟨le_rfl, hε₀.le⟩
  have hopt_Ω : optVal (expectedObj μ f) Ω = 0 := by
    refine le_antisymm ((optVal_le_of_mem hbdd_Ω h0_Ω).trans_eq h0_exp) ?_
    exact le_csInf ⟨_, mem_image_of_mem _ h0_Ω⟩
      (forall_mem_image.mpr fun _ hx ↦ integral_nonneg_of_ae (hx.mono fun _ hθ ↦ hθ.1))
  have h0_opt_Ω : (0 : Lp ℝ 2 μ) ∈ optSet (expectedObj μ f) Ω := ⟨h0_Ω, h0_exp.trans hopt_Ω.symm⟩
  have hnorm_le : ∀ x ∈ Ω, ‖x‖ ≤ ε₀ := fun x hx ↦ by
    refine (sq_le_sq₀ (norm_nonneg x) hε₀.le).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun θ ↦ ⟪x θ, x θ⟫_ℝ) ≤ᵐ[μ] fun _ ↦ ε₀ ^ 2 := hx.mono fun θ hθ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; nlinarith [hθ.1, hθ.2]
    simpa [integral_const] using
      integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) x x) (integrable_const (ε₀ ^ 2)) hae
  have hbddB_Ω : BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj μ f) Ω)) ''
      levelSet (expectedObj μ f) Ω ε) := ⟨ε₀, forall_mem_image.mpr fun x hx ↦
    (Metric.infDist_le_dist_of_mem h0_opt_Ω).trans (by rw [dist_zero_right]; exact hnorm_le x hx.1)⟩
  have hopt_trunc : ∀ i,
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) = 0 := by
    intro i
    have h0_mem : (0 : Lp ℝ 2 μ) ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ) := by
      rw [hcIso_trunc i]; exact ⟨0, hK_eq ▸ ⟨le_rfl, hε₀.le⟩, map_zero cIso⟩
    have hge : 0 ≤ optVal (expectedObj μ f)
        (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) :=
      calc (0 : ℝ) = optVal (expectedObj μ f) Ω := hopt_Ω.symm
        _ ≤ _ := le_csInf ⟨_, mem_image_of_mem _ h0_mem⟩
            (forall_mem_image.mpr fun _ hz ↦
              optVal_le_of_mem hbdd_Ω (mem_truncConstraint_iff.mp hz).1)
    exact le_antisymm ((optVal_le_of_mem (hbdd_Ω.mono (image_mono fun _ hz ↦
      (mem_truncConstraint_iff.mp hz).1)) h0_mem).trans_eq h0_exp) hge
  have hoptV : ∀ i,
      (optSet (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ))).Nonempty :=
    fun i ↦ ⟨0, (hcIso_trunc i).symm ▸ ⟨0, hK_eq ▸ ⟨le_rfl, hε₀.le⟩, map_zero cIso⟩,
      by rw [hopt_trunc i, h0_exp]⟩
  have hbddB_V : ∀ i, BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj μ f)
      (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)))) ''
      levelSet (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) ε) :=
    fun i ↦ ⟨ε₀, forall_mem_image.mpr fun x hx ↦
      (Metric.infDist_le_dist_of_mem (⟨mem_truncConstraint_iff.mpr
        ⟨h0_Ω, (piecewiseConstSubspace μ (P i) ℝ).zero_mem⟩, h0_exp.trans (hopt_trunc i).symm⟩ :
        (0 : Lp ℝ 2 μ) ∈ optSet (expectedObj μ f)
          (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)))).trans
        (by rw [dist_zero_right]; exact hnorm_le x (mem_truncConstraint_iff.mp hx.1).1)⟩
  have hbound : ∀ x ∈ Ω, expectedObj μ f x - optVal (expectedObj μ f) Ω ≤ ε₀ := fun x hx ↦ by
    rw [hopt_Ω, sub_zero, expectedObj_def]
    simpa [integral_const] using integral_mono_ae (hint_f x) (integrable_const ε₀)
      (hx.mono fun _ hθ ↦ hθ.2)
  have hcIso_proj : ∀ z : ℝ, GameTheory.hilbertProjection K₀ (hneV 0) hcomp0 hconv0 (cIso z) =
      cIso (GameTheory.hilbertProjection K_dom hneK hcompK hconvK z) := fun z ↦ by
    symm
    refine (GameTheory.eq_hilbertProjection_iff (hneV 0) hcomp0 hconv0).mpr ⟨?_, fun y hy ↦ ?_⟩
    · exact (hcIso_mem _).mpr (GameTheory.hilbertProjection_mem K_dom hneK hcompK hconvK z)
    · have hy' : y ∈ cIso '' K_dom := hK₀_eq ▸ (hy : y ∈ K₀)
      obtain ⟨r, hr, rfl⟩ := hy'
      rw [← map_sub, ← map_sub, cIso.inner_map_map]
      exact GameTheory.inner_hilbertProjection_le_zero hneK hcompK hconvK z hr
  have hcIso_subdiff : ∀ x g : ℝ,
      cIso g ∈ subdiffOn (expectedObj μ f) K₀ (cIso x) ↔ g ∈ subdiffOn id K_dom x := by
    intro x g; simp only [mem_subdiffOn_iff, hcIso_mem]
    refine and_congr_right fun _ ↦ ⟨fun h r hr ↦ ?_, fun h y hy ↦ ?_⟩
    · have h1 := h (cIso r) ((hcIso_mem r).mpr hr)
      rwa [← map_sub, cIso.inner_map_map, hf_exp_cIso, hf_exp_cIso] at h1
    · obtain ⟨r, hr, rfl⟩ := hK₀_eq ▸ hy
      rw [← map_sub, cIso.inner_map_map, hf_exp_cIso, hf_exp_cIso]; exact h r hr
  have hopt_id : optVal (id : ℝ → ℝ) K_dom = 0 := hK_eq ▸ optVal_id_Icc_zero hε₀.le
  have hopt_K₀ : optVal (expectedObj μ f) K₀ = 0 := hopt_trunc 0
  have hlvl_eq : levelSet (expectedObj μ f) K₀ ε = cIso '' levelSet (id : ℝ → ℝ) K_dom ε := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := hK₀_eq ▸ hx.1
      refine ⟨r, ⟨hr, ?_⟩, rfl⟩
      simpa [hf_exp_cIso, hopt_K₀, hopt_id] using hx.2
    · rintro ⟨r, ⟨hr, hreq⟩, rfl⟩
      refine ⟨(hcIso_mem r).mpr hr, ?_⟩
      simpa [hf_exp_cIso, hopt_K₀, hopt_id] using hreq
  have hρ_eq_pc : ρ = rhoEps (expectedObj μ f) K₀ ε := by
    rw [hρ_eq, rhoEps_def, rhoEps_def, hlvl_eq, image_image]
    congr 1; ext v; simp only [mem_image]
    exact ⟨fun ⟨r, hr, heq⟩ ↦ ⟨r, hr, (firstOrderResidual_id_lift hIoo P₀ hK_eq r hr.1).symm ▸ heq⟩,
      fun ⟨r, hr, heq⟩ ↦ ⟨r, hr, (firstOrderResidual_id_lift hIoo P₀ hK_eq r hr.1) ▸ heq⟩⟩
  let ℱ : ℕ → ℕ → Filtration ℕ mΩ := fun i ↦ match i with
    | 0 => ℱ₀
    | _ + 1 => fun _ ↦ { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let gEst : ℕ → ℕ → ℕ → Lp ℝ 2 μ → ΩProb → Lp ℝ 2 μ :=
    fun _ k s x ω ↦ cIso (gEst0 k s ⟪x, cIso 1⟫_ℝ ω)
  let x₀ : ΩProb → Lp ℝ 2 μ := fun ω ↦ cIso (x₀0 ω)
  let t : ℕ → ℕ := fun _ ↦ t0
  have hcIso_proj_coord : ∀ r : ℝ, ⟪cIso r, cIso 1⟫_ℝ = r := fun r ↦ by
    rw [cIso.inner_map_map, RCLike.inner_apply, conj_trivial, one_mul]
  have htraj_comm : ∀ k η xStart s ω,
      sgTrajectory K₀ (hneV 0) hcomp0 hconv0 η (gEst 0 k) (fun ω' ↦ cIso (xStart ω')) s ω =
        cIso (sgTrajectory K_dom hneK hcompK hconvK η (gEst0 k) xStart s ω) := by
    intro k η xStart s ω; induction s with
    | zero => rfl
    | succ s ih =>
      simp only [sgTrajectory_succ, sgStep_def, ih, gEst, hcIso_proj_coord, ← map_smul,
        ← map_sub, hcIso_proj]
  have havg_comm : ∀ k η xStart s ω,
      sgAvg K₀ (hneV 0) hcomp0 hconv0 η (gEst 0 k) (fun ω' ↦ cIso (xStart ω')) s ω =
        cIso (sgAvg K_dom hneK hcompK hconvK η (gEst0 k) xStart s ω) := by
    intro k η xStart s ω; rw [sgAvg_def, sgAvg_def]; split_ifs
    · rfl
    · simp only [htraj_comm, ← map_sum, ← map_smul]
  have hloop_comm : ∀ k ω, rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k ω =
      cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k ω) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro ω; simp only [rsgFixedLoop_succ]
      rw [show rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k =
          fun ω' ↦ cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k ω')
        from funext ih, havg_comm]
  have hgEst_eq : ∀ k s ω, gEst 0 k s (sgTrajectory K₀ (hneV 0) hcomp0 hconv0
        (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
        (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k) s ω) ω =
      cIso (gEst0 k s (sgTrajectory K_dom hneK hcompK hconvK (rsgStepSize ε₀ α G Vnoise k)
        (gEst0 k) (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k) s ω) ω) :=
    fun k s ω ↦ by
      rw [show rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k =
        fun ω' ↦ cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k ω') from
        funext (hloop_comm k), htraj_comm]
      dsimp [gEst]; rw [hcIso_proj_coord]
  refine ⟨ΩProb, mΩ, PProb, hPProb, ℱ, μ, hμ_prob, P, Ω, hclosed, hconvΩ, hneV,
    f, α, ε₀, G, Vnoise, ε, ρ, gEst, x₀, t, hsupp, hfiner, hlip,
    fun _ ↦ convexOn_id convex_univ, hint_f, hbdd_Ω, ⟨0, h0_opt_Ω⟩, hbddB_Ω, hoptV, hbddB_V,
    hα, hε₀, hG, hVnoise, hε, hρ_eq_pc, hρ, hbound, fun ω ↦ (hcIso_mem _).mpr (hx₀K ω),
    fun k ↦ cIso.continuous.comp_stronglyMeasurable (hx₀_meas0 k),
    fun i k _ ↦ by cases i with | zero => exact hℱ_link0 k | succ _ => exact le_rfl,
    fun i ↦ (ℱ i (rsgStages ε₀ α ε)).le 0, ht_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk s hs
    change StronglyMeasurable[ℱ 0 k (s + 1)] (fun ω ↦ gEst 0 k s (sgTrajectory K₀ (hneV 0) hcomp0
      hconv0 (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
      (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k) s ω) ω)
    simp_rw [hgEst_eq k s]; exact cIso.continuous.comp_stronglyMeasurable (hg_meas0 k hk s hs)
  · intro k hk s hs
    change MemLp (fun ω ↦ gEst 0 k s (sgTrajectory K₀ (hneV 0) hcomp0 hconv0
      (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
      (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k) s ω) ω) 2 PProb
    simp_rw [hgEst_eq k s]; exact cIso.toContinuousLinearMap.comp_memLp' (hg_L20 k hk s hs)
  · intro k hk s hs
    have hce : PProb[fun ω' ↦ cIso (gEst0 k s (sgTrajectory K_dom hneK hcompK hconvK
        (rsgStepSize ε₀ α G Vnoise k) (gEst0 k)
        (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k) s ω') ω') | ℱ 0 k s]
        =ᵐ[PProb] fun ω' ↦ cIso (PProb[fun ω'' ↦ gEst0 k s (sgTrajectory K_dom hneK hcompK hconvK
          (rsgStepSize ε₀ α G Vnoise k) (gEst0 k)
          (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k) s ω'') ω'' |
          ℱ 0 k s] ω') :=
      (cIso.toContinuousLinearMap.comp_condExp_comm
        ((hg_L20 k hk s hs).integrable one_le_two) (m := ℱ 0 k s)).symm
    change ∀ᵐ ω ∂PProb, PProb[fun ω' ↦ gEst 0 k s (sgTrajectory K₀ (hneV 0) hcomp0 hconv0
      (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
      (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k) s ω') ω' |
      ℱ 0 k s] ω ∈ subdiffOn (expectedObj μ f) K₀ (sgTrajectory K₀ (hneV 0) hcomp0 hconv0
      (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
      (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k) s ω)
    simp_rw [hgEst_eq k s]
    filter_upwards [hce, hg_sub0 k hk s hs] with ω hceω hsubω
    rw [hceω, show rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k =
      fun ω' ↦ cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0 k ω') from
      funext (hloop_comm k), htraj_comm, hcIso_subdiff]
    exact hsubω
  · intro k hk s hs
    change PProb[fun ω' ↦ ‖gEst 0 k s (sgTrajectory K₀ (hneV 0) hcomp0 hconv0
      (rsgStepSize ε₀ α G Vnoise k) (gEst 0 k)
      (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise (gEst 0) x₀ t0 k) s ω') ω'‖ ^ 2 |
      ℱ 0 k s] ≤ᵐ[PProb] fun _ ↦ G ^ 2 + Vnoise ^ 2
    simp_rw [hgEst_eq k s, cIso.norm_map]; exact hg_mom0 k hk s hs
  · rw [hopt_trunc 0, hopt_Ω, sub_zero]; exact hε.le
  · rw [outerRsgLoop_succ, outerRsgLoop_zero]
    change 3 * ε < ∫ ω, (expectedObj μ f (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise
      (gEst 0) x₀ t0 (rsgStages ε₀ α ε) ω) - optVal (expectedObj μ f) Ω) ∂PProb
    have hfun : (fun ω ↦ expectedObj μ f (rsgFixedLoop K₀ (hneV 0) hcomp0 hconv0 α ε₀ G Vnoise
        (gEst 0) x₀ t0 (rsgStages ε₀ α ε) ω) - optVal (expectedObj μ f) Ω) =
        fun ω ↦ (id : ℝ → ℝ) (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G Vnoise gEst0 x₀0 t0
          (rsgStages ε₀ α ε) ω) - optVal (id : ℝ → ℝ) K_dom := by
      ext ω; rw [hloop_comm, hf_exp_cIso, hopt_Ω, hopt_id]; rfl
    rw [hfun]; exact hgt

end PiecewiseCounterexample

section JointPiecewiseWitness

private lemma half_mem_Icc_unit : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private def unitHalfPartition : ∀ i : ℕ, IntervalPartition 0 1 i
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | i + 1 => insertBreakpoint (unitHalfPartition i) (1 / 2) half_mem_Icc_unit

private lemma pts_zero_insert_half (P₀ : IntervalPartition 0 1 0) :
    (insertBreakpoint P₀ (1 / 2) half_mem_Icc_unit).pts 0 = 1 / 2 := by
  have hmem : (insertBreakpoint P₀ (1 / 2) half_mem_Icc_unit).pts 0 ∈
      Set.range (insertBreakpoint P₀ (1 / 2) half_mem_Icc_unit).pts := mem_range_self 0
  rw [range_insertBreakpoint_pts P₀ (1 / 2) half_mem_Icc_unit] at hmem
  rcases hmem with h | ⟨k, _⟩
  · exact h
  · exact Fin.elim0 k

private lemma volume_Icc_restrict_singleton (r : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) {r} = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le

private lemma unit_restrict_Ico_eq :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Ico (0 : ℝ) (1 / 2)) =
      volume.restrict (Set.Ico (0 : ℝ) (1 / 2)) := by
  rw [Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))]

private lemma unit_restrict_Icc_eq :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Icc (1 / 2 : ℝ) 1) =
      volume.restrict (Set.Icc (1 / 2 : ℝ) 1) := by
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) le_rfl)]

private lemma ae_neBot_unit_Ico :
    (ae ((volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Ico (0 : ℝ) (1 / 2)))).NeBot :=
  MeasureTheory.ae_neBot.mpr fun h0 ↦ by
    have hval : (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) Set.univ = 0 := by
      rw [← unit_restrict_Ico_eq, h0]; simp
    rw [Measure.restrict_apply_univ, Real.volume_Ico] at hval; norm_num at hval

private lemma ae_neBot_unit_Icc :
    (ae ((volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Icc (1 / 2 : ℝ) 1))).NeBot :=
  MeasureTheory.ae_neBot.mpr fun h0 ↦ by
    have hval : (volume.restrict (Set.Icc (1 / 2 : ℝ) 1)) Set.univ = 0 := by
      rw [← unit_restrict_Icc_eq, h0]; simp
    rw [Measure.restrict_apply_univ, Real.volume_Icc] at hval; norm_num at hval

private lemma integral_unit_piecewise_const {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1))) {c₁ c₂ : ℝ}
    (h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (1 / 2))), g θ = c₁)
    (h2 : ∀ᵐ θ ∂(volume.restrict (Set.Icc (1 / 2 : ℝ) 1)), g θ = c₂) :
    ∫ θ, g θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = (c₁ + c₂) / 2 := by
  have hunion : Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext θ; simp only [mem_union, mem_Ico, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun a ↦ ⟨a.1, by linarith [a.2]⟩) (fun a ↦ ⟨by linarith [a.1], a.2⟩),
      fun h ↦ (lt_or_ge θ (1 / 2)).imp (fun hlt ↦ ⟨h.1, hlt⟩) (fun hge ↦ ⟨hge, h.2⟩)⟩
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Icc (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ a b ↦ not_le.mpr a.2 b.1
  have hg_on : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := hg
  change ∫ θ in Set.Icc (0 : ℝ) 1, g θ ∂volume = (c₁ + c₂) / 2
  rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Icc
    (hg_on.mono_set (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num))))
    (hg_on.mono_set (Set.Icc_subset_Icc (by norm_num) le_rfl))]
  rw [setIntegral_congr_ae measurableSet_Ico ((ae_restrict_iff' measurableSet_Ico).mp h1),
    setIntegral_congr_ae measurableSet_Icc ((ae_restrict_iff' measurableSet_Icc).mp h2),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
    Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  ring

private lemma ae_piecewise_of_insert_half
    {μ : Measure ℝ} (hzero : μ {0} = 0) (hhalf : μ {1 / 2} = 0) (hone : μ {1} = 0)
    (P₀ : IntervalPartition 0 1 0) (x : Lp ℝ 2 μ)
    (hx : x ∈ piecewiseConstSubspace μ (insertBreakpoint P₀ (1 / 2) half_mem_Icc_unit) ℝ) :
    ∃ c₁ c₂ : ℝ,
      (∀ᵐ θ ∂(μ.restrict (Set.Ico (0 : ℝ) (1 / 2))), x θ = c₁) ∧
      (∀ᵐ θ ∂(μ.restrict (Set.Icc (1 / 2 : ℝ) 1)), x θ = c₂) := by
  let P₁ := insertBreakpoint P₀ (1 / 2) half_mem_Icc_unit
  have hbd0 : boundaryPt P₁ (0 : Fin 2).castSucc = 0 := boundaryPt_zero P₁
  have hbd1 : boundaryPt P₁ (0 : Fin 2).succ = 1 / 2 := by
    change boundaryPt P₁ (0 : Fin 1).castSucc.succ = 1 / 2
    rw [boundaryPt_castSucc_succ, pts_zero_insert_half P₀]
  have hbd2 : boundaryPt P₁ (1 : Fin 2).succ = 1 := boundaryPt_last P₁
  obtain ⟨c₁, hc₁⟩ := hx 0; obtain ⟨c₂, hc₂⟩ := hx 1
  change ∀ᵐ θ ∂(μ.restrict (Set.Ioo (boundaryPt P₁ (0 : Fin 2).castSucc)
    (boundaryPt P₁ (0 : Fin 2).succ))), x θ = c₁ at hc₁
  change ∀ᵐ θ ∂(μ.restrict (Set.Ioo (boundaryPt P₁ (1 : Fin 2).castSucc)
    (boundaryPt P₁ (1 : Fin 2).succ))), x θ = c₂ at hc₂
  rw [hbd0, hbd1] at hc₁
  rw [show boundaryPt P₁ (1 : Fin 2).castSucc = 1 / 2 from hbd1, hbd2] at hc₂
  refine ⟨c₁, c₂, ?_, ?_⟩
  · rw [ae_iff] at hc₁ ⊢
    rw [Measure.restrict_apply' measurableSet_Ioo] at hc₁
    rw [Measure.restrict_apply' measurableSet_Ico]
    exact measure_mono_null (by
      rintro θ ⟨hneq, h0, hlt⟩
      exact (eq_or_lt_of_le h0).elim (fun h ↦ Or.inr (by subst h; rfl))
        (fun h ↦ Or.inl ⟨hneq, h, hlt⟩)) (measure_union_null hc₁ hzero)
  · rw [ae_iff] at hc₂ ⊢
    rw [Measure.restrict_apply' measurableSet_Ioo] at hc₂
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null (by
      rintro θ ⟨hneq, h0, h1⟩
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hneq, h0', h1'⟩) (measure_union_null hc₂ (measure_union_null hhalf hone))

private lemma convexOn_abs_sub_unit (c : ℝ) : ConvexOn ℝ univ (fun u : ℝ ↦ |u - c|) :=
  (show (fun u : ℝ ↦ |u - c|) = (norm : ℝ → ℝ) ∘ (fun u : ℝ ↦ u - c) by ext; simp) ▸
    convexOn_univ_norm.comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ c)

/-- **Joint continuous-domain piecewise-constant RSG witness** on `[0, 1]` with the uniform
probability measure `μ = volume.restrict [0, 1]`, `Ω = Metric.closedBall 0 2`, and non-smooth
objective `f(u, θ) = |u - (if θ < 1 / 2 then -1 else 1)|`: starting from the 0-breakpoint
partition `P 0` (`optVal = 1`) and refining at `1 / 2` to `P 1` (`V 0 ≠ V 1`, `optVal = 0`), every
hypothesis of fixed-inner deterministic overall convergence holds simultaneously and `outerRsgLoop`
achieves optimality gap `≤ 1 = 2 * ε`. -/
theorem exists_joint_piecewiseConst_rsg_witness :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
      (P : ∀ i : ℕ, IntervalPartition 0 1 i) (hfiner : ∀ i, IsFiner (P (i + 1)) (P i))
      (f : ℝ → ℝ → ℝ) (Ω : Set (Lp ℝ 2 μ)) (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
      (hneV : ∀ i, (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)).Nonempty)
      (gSel : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ) (x₀ : Lp ℝ 2 μ),
      P 1 = insertBreakpoint (P 0) (1 / 2) ⟨by norm_num, by norm_num⟩ ∧
      IsL2Lipschitz μ f 1 ∧ (∀ θ : ℝ, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      (∀ x : Lp ℝ 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ) ∧
      BddBelow (expectedObj μ f '' Ω) ∧
      (∀ i, (optSet (expectedObj μ f) (truncConstraint Ω
        (piecewiseConstSubspace μ (P i) ℝ))).Nonempty) ∧
      Monotone (fun i ↦ piecewiseConstSubspace μ (P i) ℝ) ∧
      piecewiseConstSubspace μ (P 0) ℝ ≠ piecewiseConstSubspace μ (P 1) ℝ ∧
      (∀ x ∈ Ω, expectedObj μ f x - optVal (expectedObj μ f) Ω ≤ 4) ∧
      x₀ ∈ truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ) ∧
      (∀ i, ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ),
        gSel i x ∈ subdiffOn (expectedObj μ f) (truncConstraint Ω
          (piecewiseConstSubspace μ (P i) ℝ)) x) ∧
      (∀ i, ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ), ‖gSel i x‖ ≤ 1) ∧
      1 / 2 ≤ rhoEps (expectedObj μ f) (truncConstraint Ω
        (piecewiseConstSubspace μ (P 1) ℝ)) (1 / 2) ∧
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ (P 1) ℝ)) -
        optVal (expectedObj μ f) Ω ≤ 0 ∧
      (let innerLoop := fun i xPrev ↦
        detRsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) (hneV i)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) 2 4 1 (gSel i)
          xPrev 16 (rsgStages 4 2 (1 / 2))
      expectedObj μ f (outerRsgLoop innerLoop x₀ 2) - optVal (expectedObj μ f) Ω ≤ 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_volume_Icc_unit
  have hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hIoo : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := ae_Ioo_unit_compl_zero
  let P : ∀ i : ℕ, IntervalPartition 0 1 i := unitHalfPartition
  have hP1 : P 1 = insertBreakpoint (P 0) (1 / 2) ⟨by norm_num, by norm_num⟩ := rfl
  have hfiner : ∀ i, IsFiner (P (i + 1)) (P i) :=
    fun i ↦ isFiner_insertBreakpoint (P i) zero_le_one (1 / 2) half_mem_Icc_unit
  have hV_mono : Monotone (fun i ↦ piecewiseConstSubspace μ (P i) ℝ) :=
    monotone_piecewiseConstSubspace_of_isFiner μ P hfiner
  have hV_eq : ∀ {i : ℕ}, i ≠ 0 →
      piecewiseConstSubspace μ (P i) ℝ = piecewiseConstSubspace μ (P 1) ℝ := fun hi ↦ by
    have hrange_succ : ∀ k, Set.range (P (k + 1)).pts = {1 / 2} := fun k ↦ by
      induction k with
      | zero =>
        change Set.range (insertBreakpoint (P 0) (1 / 2) half_mem_Icc_unit).pts = {1 / 2}
        rw [range_insertBreakpoint_pts]; ext y; simp [P, unitHalfPartition]
      | succ k ih =>
        change Set.range (insertBreakpoint (P (k + 1)) (1 / 2) half_mem_Icc_unit).pts = {1 / 2}
        rw [range_insertBreakpoint_pts, ih, insert_eq_self.mpr rfl]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact le_antisymm
      (piecewiseConstSubspace_mono μ (isFiner_of_range_subset zero_le_one
        (by rw [hrange_succ k, hrange_succ 0])))
      (piecewiseConstSubspace_mono μ (isFiner_of_range_subset zero_le_one
        (by rw [hrange_succ k, hrange_succ 0])))
  let c : ℝ → ℝ := fun θ ↦ if θ < 1 / 2 then -1 else 1
  let f : ℝ → ℝ → ℝ := fun u θ ↦ |u - c θ|
  have hc_lo : ∀ {θ : ℝ}, θ < 1 / 2 → c θ = -1 := fun h ↦ by dsimp only [c]; split_ifs; rfl
  have hc_hi : ∀ {θ : ℝ}, 1 / 2 ≤ θ → c θ = 1 := fun h ↦ by
    dsimp only [c]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)
  have hc_meas : Measurable c := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hc_mem : MemLp c 2 μ := MemLp.of_bound hc_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by dsimp [c]; split_ifs <;> norm_num)
  let b₀ : Lp ℝ 2 μ := unitConstIso μ 1
  let b₁ : Lp ℝ 2 μ := hc_mem.toLp c
  have hb₁_norm : ‖b₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae (hc_mem.coeFn_toLp.mono fun θ hθ ↦ by
        dsimp only; rw [show (b₁ : Lp ℝ 2 μ) θ = c θ from hθ]
        dsimp [c]; split_ifs <;> norm_num :
        (fun θ ↦ ⟪(b₁ : Lp ℝ 2 μ) θ, (b₁ : Lp ℝ 2 μ) θ⟫_ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, one_pow])
  have hb₀₁ : ⟪b₀, b₁⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (1 / 2))),
        ⟪(b₀ : Lp ℝ 2 μ) θ, (b₁ : Lp ℝ 2 μ) θ⟫_ℝ = -1 := by
      rw [← unit_restrict_Ico_eq]
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_const 2 μ (1 : ℝ)),
        ae_restrict_of_ae hc_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ico] with θ h0 h1 hI
      have h0' : (b₀ : Lp ℝ 2 μ) θ = 1 := h0
      rw [h0', h1, RCLike.inner_apply, conj_trivial, mul_one, hc_lo hI.2]
    have h2 : ∀ᵐ θ ∂(volume.restrict (Set.Icc (1 / 2 : ℝ) 1)),
        ⟪(b₀ : Lp ℝ 2 μ) θ, (b₁ : Lp ℝ 2 μ) θ⟫_ℝ = 1 := by
      rw [← unit_restrict_Icc_eq]
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_const 2 μ (1 : ℝ)),
        ae_restrict_of_ae hc_mem.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with θ h0 h1 hI
      have h0' : (b₀ : Lp ℝ 2 μ) θ = 1 := h0
      rw [h0', h1, RCLike.inner_apply, conj_trivial, mul_one, hc_hi hI.1]
    rw [integral_unit_piecewise_const (L2.integrable_inner b₀ b₁) h1 h2]; ring
  have hb₁_V1 : b₁ ∈ piecewiseConstSubspace μ (P 1) ℝ := by
    have hbd1 : boundaryPt (P 1) (0 : Fin 2).succ = 1 / 2 := by
      change boundaryPt (insertBreakpoint (unitHalfPartition 0) (1 / 2) half_mem_Icc_unit)
        (0 : Fin 1).castSucc.succ = 1 / 2
      rw [boundaryPt_castSucc_succ, pts_zero_insert_half (unitHalfPartition 0)]
    intro i; fin_cases i
    · refine ⟨-1, ?_⟩
      filter_upwards [ae_restrict_of_ae hc_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
        with θ hθ hIoo
      change θ ∈ Set.Ioo _ (boundaryPt (P 1) (0 : Fin 2).succ) at hIoo
      rw [hbd1] at hIoo; rw [hθ, hc_lo hIoo.2]
    · refine ⟨1, ?_⟩
      filter_upwards [ae_restrict_of_ae hc_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
        with θ hθ hIoo
      change θ ∈ Set.Ioo (boundaryPt (P 1) (0 : Fin 2).succ) _ at hIoo
      rw [hbd1] at hIoo; rw [hθ, hc_hi hIoo.1.le]
  have hV_ne : piecewiseConstSubspace μ (P 0) ℝ ≠ piecewiseConstSubspace μ (P 1) ℝ := by
    intro heq
    obtain ⟨r, hr⟩ := (trivialPartition_mem_iff_unitConstIso hIoo (P 0) b₁).mp (heq ▸ hb₁_V1)
    have hr_eq : unitConstIso μ r = r • b₀ :=
      calc unitConstIso μ r = unitConstIso μ (r • (1 : ℝ)) := by simp
        _ = r • b₀ := map_smul _ _ _
    have h1 : ⟪b₁, b₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb₁_norm, one_pow]
    have h0 : ⟪b₁, b₁⟫_ℝ = 0 :=
      calc ⟪b₁, b₁⟫_ℝ = ⟪unitConstIso μ r, b₁⟫_ℝ := by rw [← hr]
        _ = r * ⟪b₀, b₁⟫_ℝ := by rw [hr_eq, real_inner_smul_left]
        _ = 0 := by rw [hb₀₁, mul_zero]
    linarith
  have hint_f : ∀ x : Lp ℝ 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ := fun x ↦
    (((Lp.memLp x).integrable one_le_two).norm.add (integrable_const 1)).mono'
      ((Lp.aestronglyMeasurable x).sub hc_meas.aestronglyMeasurable).norm
      (Eventually.of_forall fun θ ↦ by
        have hc1 : |c θ| = 1 := by dsimp [c]; split_ifs <;> norm_num
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans_eq (by dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, hc1]))
  have hlip : IsL2Lipschitz μ f 1 := isL2Lipschitz_of_lipOn_Icc μ hsupp zero_le_one
    (fun θ _ u v ↦ by simpa [f] using abs_abs_sub_abs_le_abs_sub (u - c θ) (v - c θ)) hint_f
  have hconv_f : ∀ θ : ℝ, ConvexOn ℝ univ (fun u ↦ f u θ) := fun θ ↦ convexOn_abs_sub_unit (c θ)
  let Ω : Set (Lp ℝ 2 μ) := Metric.closedBall 0 2
  have hclosed : IsClosed Ω := Metric.isClosed_closedBall
  have hconvΩ : Convex ℝ Ω := convex_closedBall 0 2
  have h0_Ω : (0 : Lp ℝ 2 μ) ∈ Ω := Metric.mem_closedBall_self (by norm_num)
  have hb₁_Ω : b₁ ∈ Ω := by
    simp only [Ω, Metric.mem_closedBall, dist_zero_right, hb₁_norm]; norm_num
  have hneV : ∀ i, (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)).Nonempty :=
    fun i ↦ ⟨0, mem_truncConstraint_iff.mpr ⟨h0_Ω, (piecewiseConstSubspace μ (P i) ℝ).zero_mem⟩⟩
  have hb₁_zero : expectedObj μ f b₁ = 0 := by
    have hae : (fun θ ↦ f ((b₁ : Lp ℝ 2 μ) θ) θ) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hc_mem.coeFn_toLp.mono fun θ hθ ↦ by dsimp [f]; rw [hθ, sub_self, abs_zero]
    rw [expectedObj_def, integral_congr_ae hae, integral_zero]
  have hbdd_Ω : BddBelow (expectedObj μ f '' Ω) :=
    ⟨0, forall_mem_image.mpr fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _⟩
  have hopt_Ω : optVal (expectedObj μ f) Ω = 0 := le_antisymm
    ((optVal_le_of_mem hbdd_Ω hb₁_Ω).trans_eq hb₁_zero)
    (le_csInf ⟨_, mem_image_of_mem _ hb₁_Ω⟩
      (forall_mem_image.mpr fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
  have hb₁_in_V : ∀ {i : ℕ}, i ≠ 0 → b₁ ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ) :=
    fun hi ↦ mem_truncConstraint_iff.mpr ⟨hb₁_Ω, by rw [hV_eq hi]; exact hb₁_V1⟩
  have hopt1_eq : optVal (expectedObj μ f)
      (truncConstraint Ω (piecewiseConstSubspace μ (P 1) ℝ)) = 0 := le_antisymm
    ((optVal_le_of_mem (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1))
      (hb₁_in_V one_ne_zero)).trans_eq hb₁_zero)
    (le_csInf ⟨_, mem_image_of_mem _ (hb₁_in_V one_ne_zero)⟩
      (forall_mem_image.mpr fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
  have hV1_pair : ∀ x ∈ piecewiseConstSubspace μ (P 1) ℝ, ∃ c₁ c₂ : ℝ,
      (∀ᵐ θ ∂(μ.restrict (Set.Ico (0 : ℝ) (1 / 2))), x θ = c₁) ∧
      (∀ᵐ θ ∂(μ.restrict (Set.Icc (1 / 2 : ℝ) 1)), x θ = c₂) ∧
      expectedObj μ f x = (|c₁ + 1| + |c₂ - 1|) / 2 ∧
      ‖x - b₁‖ ^ 2 = ((c₁ + 1) ^ 2 + (c₂ - 1) ^ 2) / 2 := fun x hx ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂⟩ := ae_piecewise_of_insert_half (volume_Icc_restrict_singleton 0)
      (volume_Icc_restrict_singleton (1 / 2)) (volume_Icc_restrict_singleton 1) (P 0) x hx
    refine ⟨c₁, c₂, hc₁, hc₂, ?_, ?_⟩
    · have hae1 : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (1 / 2))), f (x θ) θ = |c₁ + 1| := by
        filter_upwards [unit_restrict_Ico_eq ▸ hc₁, ae_restrict_mem measurableSet_Ico] with θ hxθ hI
        dsimp [f]; rw [hxθ, hc_lo hI.2, sub_neg_eq_add]
      have hae2 : ∀ᵐ θ ∂(volume.restrict (Set.Icc (1 / 2 : ℝ) 1)), f (x θ) θ = |c₂ - 1| := by
        filter_upwards [unit_restrict_Icc_eq ▸ hc₂, ae_restrict_mem measurableSet_Icc] with θ hxθ hI
        dsimp [f]; rw [hxθ, hc_hi hI.1]
      exact integral_unit_piecewise_const (hint_f x) hae1 hae2
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae1 : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (1 / 2))),
          ⟪(x - b₁ : Lp ℝ 2 μ) θ, (x - b₁ : Lp ℝ 2 μ) θ⟫_ℝ = (c₁ + 1) ^ 2 := by
        filter_upwards [unit_restrict_Ico_eq ▸ hc₁,
          unit_restrict_Ico_eq ▸ ae_restrict_of_ae (Lp.coeFn_sub x b₁),
          unit_restrict_Ico_eq ▸ ae_restrict_of_ae hc_mem.coeFn_toLp,
          ae_restrict_mem measurableSet_Ico] with θ hxθ hs hb hI
        rw [hs, Pi.sub_apply, hxθ, hb, hc_lo hI.2, RCLike.inner_apply, conj_trivial]; ring
      have hae2 : ∀ᵐ θ ∂(volume.restrict (Set.Icc (1 / 2 : ℝ) 1)),
          ⟪(x - b₁ : Lp ℝ 2 μ) θ, (x - b₁ : Lp ℝ 2 μ) θ⟫_ℝ = (c₂ - 1) ^ 2 := by
        filter_upwards [unit_restrict_Icc_eq ▸ hc₂,
          unit_restrict_Icc_eq ▸ ae_restrict_of_ae (Lp.coeFn_sub x b₁),
          unit_restrict_Icc_eq ▸ ae_restrict_of_ae hc_mem.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with θ hxθ hs hb hI
        rw [hs, Pi.sub_apply, hxθ, hb, hc_hi hI.1, RCLike.inner_apply, conj_trivial]; ring
      exact integral_unit_piecewise_const (L2.integrable_inner (x - b₁) (x - b₁)) hae1 hae2
  have hoptV : ∀ i, (optSet (expectedObj μ f)
      (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ))).Nonempty := by
    intro i; by_cases hi : i = 0
    · subst hi
      have h0K : (0 : Lp ℝ 2 μ) ∈ truncConstraint Ω (piecewiseConstSubspace μ (P 0) ℝ) :=
        mem_truncConstraint_iff.mpr ⟨h0_Ω, (piecewiseConstSubspace μ (P 0) ℝ).zero_mem⟩
      refine ⟨0, h0K, le_antisymm ?_
        (optVal_le_of_mem (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1))
          h0K)⟩
      refine le_csInf ⟨_, mem_image_of_mem _ h0K⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨r, rfl⟩ :=
        (trivialPartition_mem_iff_unitConstIso hIoo (P 0) y).mp (mem_truncConstraint_iff.mp hy).2
      have hae0 : (fun θ ↦ f ((0 : Lp ℝ 2 μ) θ) θ) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
        (Lp.coeFn_zero ℝ 2 μ).mono fun θ h0 ↦ by
          dsimp only; rw [h0, Pi.zero_apply]; dsimp [f]; rw [zero_sub, abs_neg]
          dsimp [c]; split_ifs <;> norm_num
      have h0_exp : expectedObj μ f 0 = 1 := by
        rw [expectedObj_def, integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
      obtain ⟨c₁, c₂, hc₁, hc₂, hexp_r, _⟩ := hV1_pair (unitConstIso μ r)
        (hV_mono (Nat.zero_le 1)
          ((trivialPartition_mem_iff_unitConstIso hIoo (P 0) _).mpr ⟨r, rfl⟩))
      have := ae_neBot_unit_Ico; have := ae_neBot_unit_Icc
      obtain ⟨_, h1⟩ := (hc₁.and (ae_restrict_of_ae (Lp.coeFn_const 2 μ r))).exists
      obtain ⟨_, h2⟩ := (hc₂.and (ae_restrict_of_ae (Lp.coeFn_const 2 μ r))).exists
      simp only [Function.const_apply] at h1 h2
      rw [h0_exp, hexp_r, h1.1.symm.trans h1.2, h2.1.symm.trans h2.2]
      linarith [neg_le_abs (r - 1), le_abs_self (r + 1)]
    · have hb := hb₁_in_V hi
      refine ⟨b₁, hb, le_antisymm ?_
        (optVal_le_of_mem (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1))
          hb)⟩
      rw [hb₁_zero]; exact le_csInf ⟨_, mem_image_of_mem _ hb⟩
        (forall_mem_image.mpr fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hbound : ∀ x ∈ Ω, expectedObj μ f x - optVal (expectedObj μ f) Ω ≤ 4 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [hopt_Ω, sub_zero, expectedObj_def]
    have hnorm2 : ∫ θ, |x θ| ^ 2 ∂μ = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, ← sq, sq_abs])
    have hj := ConvexOn.map_integral_le (Even.convexOn_pow ⟨1, rfl⟩)
      (continuous_pow 2).continuousOn isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
      ((Lp.memLp x).integrable one_le_two).abs ((Lp.memLp x).norm.integrable_sq)
    have hL1 : ∫ θ, |x θ| ∂μ ≤ ‖x‖ :=
      (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg x)).mp (hnorm2 ▸ hj)
    have hpt : ∫ θ, |x θ - c θ| ∂μ ≤ ∫ θ, (|x θ| + 1) ∂μ :=
      integral_mono (hint_f x) (((Lp.memLp x).integrable one_le_two).abs.add (integrable_const 1))
        fun θ ↦ (abs_sub _ _).trans_eq (by
          have hc1 : |c θ| = 1 := by dsimp [c]; split_ifs <;> norm_num
          dsimp only [Pi.add_apply]; rw [hc1])
    rw [integral_add ((Lp.memLp x).integrable one_le_two).abs (integrable_const 1),
      integral_const, probReal_univ, one_smul] at hpt
    linarith
  let gFun : Lp ℝ 2 μ → ℝ → ℝ := fun x θ ↦ if x θ < c θ then -1 else if c θ < x θ then 1 else 0
  have hg_mem : ∀ x : Lp ℝ 2 μ, MemLp (gFun x) 2 μ := fun x ↦ by
    let x' := (Lp.aestronglyMeasurable x).mk x
    have hx'm : Measurable x' := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
    have hg'm : Measurable (fun θ ↦ if x' θ < c θ then (-1 : ℝ) else if c θ < x' θ then 1 else 0) :=
      Measurable.ite (measurableSet_lt hx'm hc_meas) measurable_const
        (Measurable.ite (measurableSet_lt hc_meas hx'm) measurable_const measurable_const)
    exact MemLp.of_bound (hg'm.aestronglyMeasurable.congr ((Lp.aestronglyMeasurable x).ae_eq_mk.mono
      fun θ hθ ↦ by dsimp only [x', gFun]; rw [hθ])) 1
      (Eventually.of_forall fun θ ↦ by dsimp [gFun]; split_ifs <;> norm_num)
  let gSel : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ :=
    fun i x ↦ truncSubgrad (piecewiseConstSubspace μ (P i) ℝ) ((hg_mem x).toLp (gFun x))
  have hg_norm : ∀ i, ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ),
      ‖gSel i x‖ ≤ 1 := fun i x _ ↦ by
    refine (norm_truncSubgrad_le (piecewiseConstSubspace μ (P i) ℝ) _).trans
      ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hle := integral_mono_ae (L2.integrable_inner _ _) (integrable_const (1 : ℝ))
      ((hg_mem x).coeFn_toLp.mono fun θ hθ ↦ by
        rw [hθ, RCLike.inner_apply, conj_trivial]; dsimp [gFun]; split_ifs <;> norm_num)
    simpa [integral_const] using hle
  have hg_sub : ∀ i, ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ),
      gSel i x ∈ subdiffOn (expectedObj μ f)
        (truncConstraint Ω (piecewiseConstSubspace μ (P i) ℝ)) x := by
    intro i x hx; rw [mem_subdiffOn_iff]; refine ⟨hx, fun y hy ↦ ?_⟩
    have hpws : IsPointwiseSubgrad μ f x ((hg_mem x).toLp (gFun x)) := fun z ↦
      (hg_mem x).coeFn_toLp.mono fun θ hθ ↦ by
        rw [hθ]; simp only [RCLike.inner_apply, conj_trivial, f, gFun]
        split_ifs with hlt hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [neg_le_abs (z θ - c θ)]
        · rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [le_abs_self (z θ - c θ)]
        · rw [le_antisymm (not_lt.mp hgt) (not_lt.mp hlt), sub_self, abs_zero, mul_zero, sub_zero]
          exact abs_nonneg _
    rw [inner_truncSubgrad_eq_of_mem_right (piecewiseConstSubspace μ (P i) ℝ) _
      ((piecewiseConstSubspace μ (P i) ℝ).sub_mem
        (mem_truncConstraint_iff.mp hy).2 (mem_truncConstraint_iff.mp hx).2)]
    exact mem_subdiff_iff.mp (mem_subdiff_expectedObj_of_isPointwiseSubgrad hpws hint_f) y
  have hρ_le : 1 / 2 ≤ rhoEps (expectedObj μ f)
      (truncConstraint Ω (piecewiseConstSubspace μ (P 1) ℝ)) (1 / 2) := by
    let K₁ := truncConstraint Ω (piecewiseConstSubspace μ (P 1) ℝ)
    let w₀ : Lp ℝ 2 μ := (1 / 2 : ℝ) • b₁
    have hw₀_V : w₀ ∈ piecewiseConstSubspace μ (P 1) ℝ :=
      (piecewiseConstSubspace μ (P 1) ℝ).smul_mem (1 / 2) hb₁_V1
    have hw₀_Ω : w₀ ∈ Ω := by
      simp only [Ω, Metric.mem_closedBall, dist_zero_right, w₀, norm_smul, Real.norm_eq_abs,
        hb₁_norm]
      norm_num
    have hw₀_lvl : w₀ ∈ levelSet (expectedObj μ f) K₁ (1 / 2) := by
      refine ⟨mem_truncConstraint_iff.mpr ⟨hw₀_Ω, hw₀_V⟩, ?_⟩
      obtain ⟨c₁, c₂, hc₁, hc₂, hexp_w, _⟩ := hV1_pair w₀ hw₀_V
      have := ae_neBot_unit_Ico; have := ae_neBot_unit_Icc
      have hw1 : ∀ᵐ θ ∂(μ.restrict (Set.Ico (0 : ℝ) (1 / 2))), w₀ θ = -1 / 2 := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (1 / 2 : ℝ) b₁),
          ae_restrict_of_ae hc_mem.coeFn_toLp,
          unit_restrict_Ico_eq.symm ▸ ae_restrict_mem measurableSet_Ico] with θ hs hb hI
        rw [hs, Pi.smul_apply, hb, smul_eq_mul, hc_lo hI.2]; ring
      have hw2 : ∀ᵐ θ ∂(μ.restrict (Set.Icc (1 / 2 : ℝ) 1)), w₀ θ = 1 / 2 := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (1 / 2 : ℝ) b₁),
          ae_restrict_of_ae hc_mem.coeFn_toLp,
          unit_restrict_Icc_eq.symm ▸ ae_restrict_mem measurableSet_Icc] with θ hs hb hI
        rw [hs, Pi.smul_apply, hb, smul_eq_mul, hc_hi hI.1]; ring
      obtain ⟨_, h1⟩ := (hc₁.and hw1).exists; obtain ⟨_, h2⟩ := (hc₂.and hw2).exists
      rw [hexp_w, h1.1.symm.trans h1.2, h2.1.symm.trans h2.2, hopt1_eq]; norm_num
    have hb₁_opt : b₁ ∈ optSet (expectedObj μ f) K₁ :=
      ⟨hb₁_in_V one_ne_zero, hb₁_zero.trans hopt1_eq.symm⟩
    have hdist_le : ∀ x ∈ levelSet (expectedObj μ f) K₁ (1 / 2),
        Metric.infDist x (optSet (expectedObj μ f) K₁) ≤ 1 := fun x ⟨hxK, hxl⟩ ↦ by
      obtain ⟨c₁, c₂, _, _, hexp_x, hnorm_x⟩ := hV1_pair x (mem_truncConstraint_iff.mp hxK).2
      rw [hopt1_eq, sub_zero, hexp_x] at hxl
      refine (Metric.infDist_le_dist_of_mem hb₁_opt).trans ?_
      rw [dist_eq_norm]
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [hnorm_x, ← sq_abs (c₁ + 1), ← sq_abs (c₂ - 1)]
      nlinarith [abs_nonneg (c₁ + 1), abs_nonneg (c₂ - 1)]
    have hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj μ f) K₁)) ''
        levelSet (expectedObj μ f) K₁ (1 / 2)) := ⟨1, forall_mem_image.mpr hdist_le⟩
    have hB_le : BEps (expectedObj μ f) K₁ (1 / 2) ≤ 1 :=
      csSup_le ⟨_, ⟨w₀, hw₀_lvl, rfl⟩⟩ (forall_mem_image.mpr hdist_le)
    have hB_pos : 0 < BEps (expectedObj μ f) K₁ (1 / 2) :=
      BEps_pos_of_nonempty_levelSet (isClosed_truncConstraint hclosed)
        (continuous_expectedObj_of_isL2Lipschitz hlip hint_f) (hoptV 1) ⟨w₀, hw₀_lvl⟩
        (by norm_num) hbddB
    have hdiv := div_BEps_le_rhoEps (hoptV 1) ⟨w₀, hw₀_lvl⟩ hB_pos hbddB
      (isClosed_truncConstraint hclosed) (continuous_expectedObj_of_isL2Lipschitz hlip hint_f)
      (convexOn_univ_expectedObj (Eventually.of_forall hconv_f) hint_f)
      (convex_truncConstraint hconvΩ)
      (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1))
    exact ((le_div_iff₀ hB_pos).mpr (by linarith)).trans hdiv
  have hmain := pc_overall_conv_fixed_inner_det P hfiner hclosed hconvΩ hneV
    (continuous_expectedObj_of_isL2Lipschitz hlip hint_f)
    (convexOn_univ_expectedObj (Eventually.of_forall hconv_f) hint_f) hbdd_Ω hoptV
    (α := 2) (ε₀ := 4) (G := 1) (ε := 1 / 2) (ρ := 1 / 2) (ε₁ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound
    (x₀ := 0) (t := fun _ ↦ 16)
    (mem_truncConstraint_iff.mpr ⟨h0_Ω, (piecewiseConstSubspace μ (P 0) ℝ).zero_mem⟩) hg_sub
    hg_norm 1 hρ_le (by norm_num) (by rw [hopt1_eq, hopt_Ω]; norm_num) (by norm_num)
  exact ⟨μ, hμ_prob, hsupp, P, hfiner, f, Ω, hclosed, hconvΩ, hneV, gSel, 0, hP1, hlip,
    hconv_f, hint_f, hbdd_Ω, hoptV, hV_mono, hV_ne, hbound,
    mem_truncConstraint_iff.mpr ⟨h0_Ω, (piecewiseConstSubspace μ (P 0) ℝ).zero_mem⟩,
    hg_sub, hg_norm, hρ_le, by rw [hopt1_eq, hopt_Ω]; norm_num, hmain.1.trans (by norm_num)⟩

end JointPiecewiseWitness

end Papers.arxiv_2207_02078

end
