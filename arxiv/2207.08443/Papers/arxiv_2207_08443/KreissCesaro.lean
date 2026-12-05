module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.KreissCharacterizations
public import Papers.arxiv_2207_08443.ResolventIntegral

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Equivalence of Kreiss and Cesàro Notions Under Eventual Positivity

This module establishes the equivalence between Kreiss and Cesàro boundedness under individual
eventual positivity (both continuous-time and discrete-time) together with the two-dimensional
counterexample when eventual positivity is dropped, proved under standard Lean axioms:

1. **Continuous-time equivalence**: For an individually eventually positive complex-linear
   $C_0$-semigroup on a Banach lattice complexification, Cesàro boundedness, strong Cesàro
   boundedness, uniform Kreiss boundedness, Kreiss boundedness, and Abel boundedness are all
   equivalent (`individuallyEventuallyPositive_kreiss_cesaro_tfae`), together with `Lp ℂ p μ`
   equivalences (`lpIndividuallyEventuallyPositive_kreiss_cesaro_tfae`) and pairwise corollaries.
2. **Discrete equivalence**: For an individually eventually positive bounded operator on a Banach
   lattice complexification, discrete Kreiss boundedness and discrete Cesàro boundedness are
   equivalent (`isDiscreteKreissBounded_iff_isDiscreteCesaroBounded`), together with `Lp ℂ p μ`
   equivalences (`isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp`).
3. **Counterexample without eventual positivity**: Explicit two-dimensional complex-linear
   $C_0$-semigroup on `Fin 2 → ℂ` and `TauCeti.Complexification (Fin 2 → ℝ)` that is Cesàro bounded
   yet not Kreiss bounded (`exists_cesaroBounded_not_kreissBounded_fin2`,
   `exists_cesaroBounded_not_kreissBounded_complexification_fin2`).

## Main declarations

- `Papers.arxiv_2207_08443.individuallyEventuallyPositive_kreiss_cesaro_tfae`
- `Papers.arxiv_2207_08443.IsCesaroBounded.isKreissBounded_of_individuallyEventuallyPositive`
- `Papers.arxiv_2207_08443.isKreissBounded_iff_isCesaroBounded_of_individuallyEventuallyPositive`
- `Papers.arxiv_2207_08443.lpIndividuallyEventuallyPositive_kreiss_cesaro_tfae`
- `isKreissBounded_iff_isCesaroBounded_of_lpIndividuallyEventuallyPositive`
- `IsDiscreteCesaroBounded.isDiscreteKreissBounded_of_individuallyEventuallyPositive`
- `Papers.arxiv_2207_08443.isDiscreteKreissBounded_iff_isDiscreteCesaroBounded`
- `Papers.arxiv_2207_08443.isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp`
- `Papers.arxiv_2207_08443.exists_cesaroBounded_not_kreissBounded_fin2`
- `Papers.arxiv_2207_08443.exists_cesaroBounded_not_kreissBounded_complexification_fin2`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
- Continuous-time equivalence (`main.tex:350-379`):
  `individuallyEventuallyPositive_kreiss_cesaro_tfae` and corollaries.
- Counterexample without eventual positivity (`main.tex:382-392`):
  `exists_cesaroBounded_not_kreissBounded_fin2`,
  `exists_cesaroBounded_not_kreissBounded_complexification_fin2`.
- Discrete equivalence (`main.tex:543-548`):
  `IsDiscreteCesaroBounded.isDiscreteKreissBounded_of_individuallyEventuallyPositive`,
  `isDiscreteKreissBounded_iff_isDiscreteCesaroBounded`,
  `isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08443

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Five-Way Equivalence for Individually Eventually Positive Semigroups -/

section ContinuousEquivalence

private lemma intervalIntegrable_circle_smul_realOp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {ε : ℝ → Circle} (hε : Measurable fun s : ℝ ↦ (ε s : ℂ)) (a b : ℝ) (x : X) :
    IntervalIntegrable (fun s : ℝ ↦ (ε s : ℂ) • S.realOperator s x) volume a b := by
  have hint := (S.continuous_realOperator_apply x).intervalIntegrable (μ := volume) a b
  exact ⟨hint.1.bdd_smul 1 (hε.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun s ↦ by simp),
    hint.2.bdd_smul 1 (hε.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun s ↦ by simp)⟩

private def circleCesaroCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ)
    (ε : ℝ → Circle) (hε : Measurable fun s : ℝ ↦ (ε s : ℂ)) : X →L[ℂ] X :=
  let M : ℝ := max 1 t
  LinearMap.mkContinuous
    { toFun := fun x ↦ t⁻¹ • ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s x
      map_add' := fun x y ↦ by
        have hx := intervalIntegrable_circle_smul_realOp S hε 0 t x
        have hy := intervalIntegrable_circle_smul_realOp S hε 0 t y
        have hcongr : (fun s : ℝ ↦ (ε s : ℂ) • S.realOperator s (x + y)) =
            fun s : ℝ ↦ (ε s : ℂ) • S.realOperator s x + (ε s : ℂ) • S.realOperator s y :=
          funext fun s ↦ by rw [map_add, smul_add]
        rw [hcongr, intervalIntegral.integral_add hx hy, smul_add]
      map_smul' := fun c x ↦ by
        have hcongr : (fun s : ℝ ↦ (ε s : ℂ) • S.realOperator s (c • x)) =
            fun s : ℝ ↦ c • ((ε s : ℂ) • S.realOperator s x) :=
          funext fun s ↦ by rw [hS.realOperator_map_smul, smul_comm]
        simp only [RingHom.id_apply]
        rw [hcongr, intervalIntegral.integral_smul, smul_comm] }
    (|t|⁻¹ * |t| * (Classical.choose (Classical.choose_spec S.existsGrowthBound) *
      Real.exp (max (Classical.choose S.existsGrowthBound) 0 * M)))
    (fun x ↦ by
      set ω₀ := Classical.choose S.existsGrowthBound
      set M₀ := Classical.choose (Classical.choose_spec S.existsGrowthBound)
      have hb₀ : S.HasGrowthBound ω₀ M₀ :=
        Classical.choose_spec (Classical.choose_spec S.existsGrowthBound)
      let K : ℝ := M₀ * Real.exp (max ω₀ 0 * M)
      have hbound_s : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖(ε s : ℂ) • S.realOperator s x‖ ≤ K * ‖x‖ := fun s hs ↦ by
        rw [norm_smul, Circle.norm_coe, one_mul]
        by_cases hs0 : 0 ≤ s
        · have hsM : s ≤ M :=
            hs.2.trans (max_le (zero_le_one.trans (le_max_left 1 t)) (le_max_right 1 t))
          exact ((S.realOperator s).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right
              (hb₀.norm_le_mul_exp_max_zero_mul_of_le hs0 hsM) (norm_nonneg x))
        · have hneg : s < 0 := not_le.mp hs0
          rw [S.realOperator_def, Real.toNNReal_of_nonpos hneg.le, S.map_zero,
            ContinuousLinearMap.id_apply]
          have h1K : 1 ≤ K :=
            one_mul (1 : ℝ) ▸ mul_le_mul hb₀.one_le
              (Real.one_le_exp (mul_nonneg (le_max_right _ _)
                (zero_le_one.trans (le_max_left _ _))))
              zero_le_one (zero_le_one.trans hb₀.one_le)
          exact (one_mul ‖x‖).symm.trans_le (mul_le_mul_of_nonneg_right h1K (norm_nonneg x))
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Real.norm_eq_abs, abs_inv]
      calc |t|⁻¹ * ‖∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s x‖
          ≤ |t|⁻¹ * ((K * ‖x‖) * |t - 0|) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.norm_integral_le_of_norm_le_const hbound_s)
              (inv_nonneg.mpr (abs_nonneg t))
        _ = |t|⁻¹ * |t| * K * ‖x‖ := by rw [sub_zero]; ring)

private lemma circleCesaroCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ)
    (ε : ℝ → Circle) (hε : Measurable fun s : ℝ ↦ (ε s : ℂ)) (x : X) :
    circleCesaroCLM S hS t ε hε x =
      t⁻¹ • ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s x :=
  rfl

private lemma cesaroBounded_imp_stronglyCesaroBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (hS : S.IsComplexLinear) (hpos : IsIndividuallyEventuallyPositive S)
    (hCB : IsCesaroBounded S) : IsStronglyCesaroBounded S := by
  obtain ⟨C₀, hC₀, hCB_bound⟩ := isCesaroBounded_iff_norm_integral_le.mp hCB
  obtain ⟨ω₀, M₀, hb₀⟩ := S.existsGrowthBound
  have hcone_pt : ∀ x : E, 0 ≤ x → ∃ Cx : ℝ, ∀ (t : ℝ), 0 < t →
      ∀ (ε : ℝ → Circle) (hε : Measurable fun s : ℝ ↦ (ε s : ℂ)),
        ‖circleCesaroCLM S hS t ε hε (TauCeti.Complexification.ofReal x)‖ ≤ Cx := by
    intro x hx
    set z := TauCeti.Complexification.ofReal x
    have hz_cone : z ∈ BanachLattice.nonnegCone E :=
      BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx
    obtain ⟨t₀, ht₀⟩ := isIndividuallyEventuallyPositive_iff.mp hpos z hz_cone
    let Kx : ℝ := M₀ * Real.exp (max ω₀ 0 * (t₀ : ℝ))
    have hKx_nn : 0 ≤ Kx := mul_nonneg (zero_le_one.trans hb₀.one_le) (Real.exp_pos _).le
    have hnorm_le_Kx : ∀ s : ℝ, 0 ≤ s → s ≤ (t₀ : ℝ) →
        ‖S.realOperator s z‖ ≤ Kx * ‖z‖ := fun s hs0 hst₀ ↦
      ((S.realOperator s).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right
          (hb₀.norm_le_mul_exp_max_zero_mul_of_le hs0 hst₀) (norm_nonneg z))
    refine ⟨(2 * Kx + C₀) * ‖z‖, fun t ht ε hε ↦ ?_⟩
    rw [circleCesaroCLM_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
      inv_mul_le_iff₀ ht]
    by_cases htt₀ : t ≤ (t₀ : ℝ)
    · have hbound_s : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖(ε s : ℂ) • S.realOperator s z‖ ≤ Kx * ‖z‖ := fun s hs ↦ by
        rw [Set.uIoc_of_le ht.le] at hs
        rw [norm_smul, Circle.norm_coe, one_mul]
        exact hnorm_le_Kx s hs.1.le (hs.2.trans htt₀)
      calc ‖∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s z‖
          ≤ (Kx * ‖z‖) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
        _ = t * (Kx * ‖z‖) := by rw [sub_zero, abs_of_pos ht]; ring
        _ ≤ t * ((2 * Kx + C₀) * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)) ht.le
    · have ht₀_lt : (t₀ : ℝ) < t := not_le.mp htt₀
      have ht₀_nn : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
      have hint_0_t₀ := intervalIntegrable_circle_smul_realOp S hε 0 (t₀ : ℝ) z
      have hint_t₀_t := intervalIntegrable_circle_smul_realOp S hε (t₀ : ℝ) t z
      have hsplit1 : ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s z =
          (∫ s in (0 : ℝ)..(t₀ : ℝ), (ε s : ℂ) • S.realOperator s z) +
            (∫ s in (t₀ : ℝ)..t, (ε s : ℂ) • S.realOperator s z) :=
        (intervalIntegral.integral_add_adjacent_intervals hint_0_t₀ hint_t₀_t).symm
      have hfirst_eps : ‖∫ s in (0 : ℝ)..(t₀ : ℝ), (ε s : ℂ) • S.realOperator s z‖ ≤
          Kx * ‖z‖ * t := by
        have hb1 : ∀ s ∈ Set.uIoc (0 : ℝ) (t₀ : ℝ),
            ‖(ε s : ℂ) • S.realOperator s z‖ ≤ Kx * ‖z‖ := fun s hs ↦ by
          rw [Set.uIoc_of_le ht₀_nn] at hs
          rw [norm_smul, Circle.norm_coe, one_mul]
          exact hnorm_le_Kx s hs.1.le hs.2
        calc ‖∫ s in (0 : ℝ)..(t₀ : ℝ), (ε s : ℂ) • S.realOperator s z‖
            ≤ (Kx * ‖z‖) * |(t₀ : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb1
          _ = Kx * ‖z‖ * (t₀ : ℝ) := by rw [sub_zero, abs_of_nonneg ht₀_nn]
          _ ≤ Kx * ‖z‖ * t :=
              mul_le_mul_of_nonneg_left ht₀_lt.le (mul_nonneg hKx_nn (norm_nonneg z))
      let u : ℝ → E := fun s ↦ (S.realOperator s z).re
      have hu_cont : Continuous u :=
        ((TauCeti.Complexification.reCLM E).continuous.comp
          (S.continuous_realOperator_apply z)).congr fun s ↦
            TauCeti.Complexification.reCLM_apply _
      have hpos_on : ∀ s ∈ Set.uIoc (t₀ : ℝ) t,
          S.realOperator s z = TauCeti.Complexification.ofReal (u s) ∧ 0 ≤ u s := by
        intro s hs
        rw [Set.uIoc_of_le ht₀_lt.le] at hs
        have hs_nn : 0 ≤ s := ht₀_nn.trans hs.1.le
        have hle_nn : t₀ ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le hs_nn).mpr hs.1.le
        have hmem := ht₀ s.toNNReal hle_nn
        rw [← S.realOperator_def] at hmem
        rcases BanachLattice.mem_nonnegCone_iff.mp hmem with ⟨him, hre⟩
        refine ⟨?_, hre⟩
        ext
        · simp [u]
        · simpa using him
      have heq_eps : ∫ s in (t₀ : ℝ)..t, (ε s : ℂ) • S.realOperator s z =
          ∫ s in (t₀ : ℝ)..t, (ε s : ℂ) • TauCeti.Complexification.ofReal (u s) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ by rw [(hpos_on s hs).1])
      have heq_plain : ∫ s in (t₀ : ℝ)..t, TauCeti.Complexification.ofReal (u s) =
          ∫ s in (t₀ : ℝ)..t, S.realOperator s z :=
        intervalIntegral.integral_congr_ae
          (ae_of_all _ fun s hs ↦ ((hpos_on s hs).1).symm)
      have hsolid : ‖∫ s in (t₀ : ℝ)..t, (ε s : ℂ) • S.realOperator s z‖ ≤
          ‖∫ s in (t₀ : ℝ)..t, S.realOperator s z‖ := by
        rw [heq_eps, ← heq_plain]
        exact BanachLattice.norm_intervalIntegral_smul_ofReal_le
          (hε.aestronglyMeasurable.restrict)
          (Eventually.of_forall fun s ↦ by simp)
          ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ (hpos_on s hs).2)
          (hu_cont.intervalIntegrable (t₀ : ℝ) t)
      have hsplit2 : ∫ s in (t₀ : ℝ)..t, S.realOperator s z =
          (∫ s in (0 : ℝ)..t, S.realOperator s z) -
            (∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s z) :=
        eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          ((S.continuous_realOperator_apply z).intervalIntegrable 0 (t₀ : ℝ))
          ((S.continuous_realOperator_apply z).intervalIntegrable (t₀ : ℝ) t))
      have hfirst_plain : ‖∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s z‖ ≤ Kx * ‖z‖ * t := by
        have hb2 : ∀ s ∈ Set.uIoc (0 : ℝ) (t₀ : ℝ),
            ‖S.realOperator s z‖ ≤ Kx * ‖z‖ := fun s hs ↦ by
          rw [Set.uIoc_of_le ht₀_nn] at hs
          exact hnorm_le_Kx s hs.1.le hs.2
        calc ‖∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s z‖
            ≤ (Kx * ‖z‖) * |(t₀ : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb2
          _ = Kx * ‖z‖ * (t₀ : ℝ) := by rw [sub_zero, abs_of_nonneg ht₀_nn]
          _ ≤ Kx * ‖z‖ * t :=
              mul_le_mul_of_nonneg_left ht₀_lt.le (mul_nonneg hKx_nn (norm_nonneg z))
      have htail : ‖∫ s in (t₀ : ℝ)..t, S.realOperator s z‖ ≤ (C₀ + Kx) * ‖z‖ * t := by
        rw [hsplit2]
        calc ‖(∫ s in (0 : ℝ)..t, S.realOperator s z) -
                (∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s z)‖
            ≤ ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖ +
                ‖∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s z‖ := norm_sub_le _ _
          _ ≤ C₀ * t * ‖z‖ + Kx * ‖z‖ * t := add_le_add (hCB_bound t ht z) hfirst_plain
          _ = (C₀ + Kx) * ‖z‖ * t := by ring
      rw [hsplit1]
      calc ‖(∫ s in (0 : ℝ)..(t₀ : ℝ), (ε s : ℂ) • S.realOperator s z) +
              (∫ s in (t₀ : ℝ)..t, (ε s : ℂ) • S.realOperator s z)‖
          ≤ ‖∫ s in (0 : ℝ)..(t₀ : ℝ), (ε s : ℂ) • S.realOperator s z‖ +
              ‖∫ s in (t₀ : ℝ)..t, (ε s : ℂ) • S.realOperator s z‖ := norm_add_le _ _
        _ ≤ Kx * ‖z‖ * t + ‖∫ s in (t₀ : ℝ)..t, S.realOperator s z‖ :=
            add_le_add hfirst_eps hsolid
        _ ≤ Kx * ‖z‖ * t + (C₀ + Kx) * ‖z‖ * t := add_le_add le_rfl htail
        _ = t * ((2 * Kx + C₀) * ‖z‖) := by ring
  let Idx := {p : ℝ × (ℝ → Circle) // 0 < p.1 ∧ Measurable fun s : ℝ ↦ (p.2 s : ℂ)}
  let fam : Idx → TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
    fun p ↦ circleCesaroCLM S hS p.1.1 p.1.2 p.2.2
  have hpt : ∀ z : TauCeti.Complexification E, ∃ Cz : ℝ, ∀ p : Idx, ‖fam p z‖ ≤ Cz := by
    intro z
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := BanachLattice.nonnegCone_spans z
    obtain ⟨Ca, hCa⟩ := hcone_pt a ha
    obtain ⟨Cb, hCb⟩ := hcone_pt b hb
    obtain ⟨Cc, hCc⟩ := hcone_pt c hc
    obtain ⟨Cd, hCd⟩ := hcone_pt d hd
    refine ⟨Ca + Cb + Cc + Cd, fun p ↦ ?_⟩
    set L := fam p
    rw [map_add, map_sub, map_smul, map_sub]
    calc ‖(L (TauCeti.Complexification.ofReal a) - L (TauCeti.Complexification.ofReal b)) +
          Complex.I • (L (TauCeti.Complexification.ofReal c) -
            L (TauCeti.Complexification.ofReal d))‖
        ≤ ‖L (TauCeti.Complexification.ofReal a) - L (TauCeti.Complexification.ofReal b)‖ +
          ‖Complex.I • (L (TauCeti.Complexification.ofReal c) -
            L (TauCeti.Complexification.ofReal d))‖ := norm_add_le _ _
      _ ≤ (‖L (TauCeti.Complexification.ofReal a)‖ + ‖L (TauCeti.Complexification.ofReal b)‖) +
          (‖L (TauCeti.Complexification.ofReal c)‖ + ‖L (TauCeti.Complexification.ofReal d)‖) := by
          rw [norm_smul, Complex.norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (Ca + Cb) + (Cc + Cd) :=
          add_le_add (add_le_add (hCa p.1.1 p.2.1 p.1.2 p.2.2) (hCb p.1.1 p.2.1 p.1.2 p.2.2))
            (add_le_add (hCc p.1.1 p.2.1 p.1.2 p.2.2) (hCd p.1.1 p.2.1 p.1.2 p.2.2))
      _ = Ca + Cb + Cc + Cd := by ring
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine (isStronglyCesaroBounded_iff_circle_average S).mpr ⟨max C' 1, by positivity,
    fun ε hε t ht z ↦ ?_⟩
  let p : Idx := ⟨(t, ε), ht, hε⟩
  calc ‖t⁻¹ • ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s z‖
      = ‖fam p z‖ := rfl
    _ ≤ ‖fam p‖ * ‖z‖ := (fam p).le_opNorm z
    _ ≤ max C' 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right ((hC' p).trans (le_max_left C' 1)) (norm_nonneg z)

/-- For an individually eventually positive complex-linear $C_0$-semigroup on a Banach lattice
complexification, Cesàro boundedness, strong Cesàro boundedness, uniform Kreiss boundedness, Kreiss
boundedness, and Abel boundedness are all equivalent. -/
theorem individuallyEventuallyPositive_kreiss_cesaro_tfae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (hS : S.IsComplexLinear) (hpos : IsIndividuallyEventuallyPositive S) :
    List.TFAE [
      IsCesaroBounded S,
      IsStronglyCesaroBounded S,
      IsUniformlyKreissBounded S,
      IsKreissBounded S hS,
      IsAbelBounded S hS
    ] := by
  tfae_have 1 → 2 := cesaroBounded_imp_stronglyCesaroBounded hS hpos
  tfae_have 2 → 3 := IsStronglyCesaroBounded.isUniformlyKreissBounded
  tfae_have 3 → 4 := IsUniformlyKreissBounded.isKreissBounded hS
  tfae_have 4 → 5 := IsKreissBounded.isAbelBounded
  tfae_have 5 → 1 := fun h ↦ h.isCesaroBounded_of_individuallyEventuallyPositive hpos
  tfae_finish

/-- An individually eventually positive Cesàro bounded $C_0$-semigroup on a Banach lattice
complexification is Kreiss bounded. -/
theorem IsCesaroBounded.isKreissBounded_of_individuallyEventuallyPositive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (hS : S.IsComplexLinear) (h : IsCesaroBounded S)
    (hpos : IsIndividuallyEventuallyPositive S) : IsKreissBounded S hS :=
  ((individuallyEventuallyPositive_kreiss_cesaro_tfae hS hpos).out 1 4).mp h

/-- Equivalence of Kreiss boundedness and Cesàro boundedness for individually eventually positive
$C_0$-semigroups on Banach lattice complexifications. -/
theorem isKreissBounded_iff_isCesaroBounded_of_individuallyEventuallyPositive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (hS : S.IsComplexLinear) (hpos : IsIndividuallyEventuallyPositive S) :
    IsKreissBounded S hS ↔ IsCesaroBounded S :=
  (individuallyEventuallyPositive_kreiss_cesaro_tfae hS hpos).out 4 1

private lemma posSMulMono_lp_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) :
    PosSMulMono ℝ (Lp ℝ p μ) :=
  PosSMulMono.of_smul_nonneg fun c hc f hf ↦ by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [Lp.coeFn_smul c f, hf] with ω hsmul hω
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc hω

/-- For an individually eventually positive complex-linear $C_0$-semigroup on `Lp ℂ p μ`
(`1 ≤ p`), Cesàro boundedness, strong Cesàro boundedness, uniform Kreiss boundedness, Kreiss
boundedness, and Abel boundedness are all equivalent. -/
theorem lpIndividuallyEventuallyPositive_kreiss_cesaro_tfae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} (hS : S.IsComplexLinear)
    (hpos : IsLpIndividuallyEventuallyPositive S) :
    List.TFAE [
      IsCesaroBounded S,
      IsStronglyCesaroBounded S,
      IsUniformlyKreissBounded S,
      IsKreissBounded S hS,
      IsAbelBounded S hS
    ] := by
  have : PosSMulMono ℝ (Lp ℝ p μ) := posSMulMono_lp_real μ p
  let e := MeasureTheory.Lp.complexificationEquiv p μ
  let S' := S.similar (e.symm.restrictScalars' ℝ)
  have hS' : S'.IsComplexLinear := isComplexLinear_similar hS e.symm
  have hpos' : IsIndividuallyEventuallyPositive S' :=
    (isLpIndividuallyEventuallyPositive_iff_similar S).mp hpos
  have hback : S'.similar (e.restrictScalars' ℝ) = S :=
    StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun f ↦ by
      rw [StronglyContinuousSemigroup.similar_apply_apply,
        StronglyContinuousSemigroup.similar_apply_apply]
      simp [ContinuousLinearEquiv.coe_restrictScalars']
  have htfae' := individuallyEventuallyPositive_kreiss_cesaro_tfae hS' hpos'
  tfae_have 1 → 2 := fun hCB ↦ by
    have hCB' : IsCesaroBounded S' := hCB.similar (e.symm.restrictScalars' ℝ)
    have hSCB' : IsStronglyCesaroBounded S' := (htfae'.out 1 2).mp hCB'
    have hSCB := hSCB'.similar e
    have htr : ∀ T : StronglyContinuousSemigroup (Lp ℂ p μ),
        T = S → IsStronglyCesaroBounded T → IsStronglyCesaroBounded S := by
      rintro T rfl h
      exact h
    exact htr _ hback hSCB
  tfae_have 2 → 3 := IsStronglyCesaroBounded.isUniformlyKreissBounded
  tfae_have 3 → 4 := IsUniformlyKreissBounded.isKreissBounded hS
  tfae_have 4 → 5 := IsKreissBounded.isAbelBounded
  tfae_have 5 → 1 := fun hAbel ↦ by
    have hAbel' : IsAbelBounded S' hS' := hAbel.similar e.symm
    have hCB' : IsCesaroBounded S' := (htfae'.out 5 1).mp hAbel'
    have hCB := hCB'.similar (e.restrictScalars' ℝ)
    rwa [hback] at hCB
  tfae_finish

/-- Equivalence of Kreiss boundedness and Cesàro boundedness for individually eventually positive
complex-linear $C_0$-semigroups on `Lp ℂ p μ` (`1 ≤ p`). -/
theorem isKreissBounded_iff_isCesaroBounded_of_lpIndividuallyEventuallyPositive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} (hS : S.IsComplexLinear)
    (hpos : IsLpIndividuallyEventuallyPositive S) :
    IsKreissBounded S hS ↔ IsCesaroBounded S :=
  (lpIndividuallyEventuallyPositive_kreiss_cesaro_tfae hS hpos).out 4 1

/-- An individually eventually positive Kreiss bounded $C_0$-semigroup on `Lp ℂ p μ` (`1 ≤ p`) is
Cesàro bounded. -/
theorem IsKreissBounded.isCesaroBounded_of_lpIndividuallyEventuallyPositive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} {hS : S.IsComplexLinear}
    (h : IsKreissBounded S hS) (hpos : IsLpIndividuallyEventuallyPositive S) :
    IsCesaroBounded S :=
  (isKreissBounded_iff_isCesaroBounded_of_lpIndividuallyEventuallyPositive hS hpos).mp h

/-- An individually eventually positive Cesàro bounded $C_0$-semigroup on `Lp ℂ p μ` (`1 ≤ p`) is
Kreiss bounded. -/
theorem IsCesaroBounded.isKreissBounded_of_lpIndividuallyEventuallyPositive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} (hS : S.IsComplexLinear)
    (h : IsCesaroBounded S) (hpos : IsLpIndividuallyEventuallyPositive S) :
    IsKreissBounded S hS :=
  (isKreissBounded_iff_isCesaroBounded_of_lpIndividuallyEventuallyPositive hS hpos).mpr h

end ContinuousEquivalence

/-! ### 2. Discrete Equivalence for Individually Eventually Positive Bounded Operators -/

section DiscreteEquivalence

private lemma norm_sum_smul_ofReal_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : ι → E) (hu : ∀ i ∈ s, 0 ≤ u i) :
    ‖∑ i ∈ s, c i • TauCeti.Complexification.ofReal (u i)‖ ≤
      ‖∑ i ∈ s, ((‖c i‖ : ℝ) : ℂ) • TauCeti.Complexification.ofReal (u i)‖ := by
  have hrhs_ofReal : ∑ i ∈ s, ((‖c i‖ : ℝ) : ℂ) • TauCeti.Complexification.ofReal (u i) =
      TauCeti.Complexification.ofReal (∑ i ∈ s, ‖c i‖ • u i) := by
    let L := (TauCeti.Complexification.ofRealLI E).toContinuousLinearMap
    have hL : ∀ x : E, L x = TauCeti.Complexification.ofReal x :=
      fun x ↦ TauCeti.Complexification.ofRealLI_apply x
    rw [← hL, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.coe_smul, ← hL, ← map_smul, hL]
  rw [hrhs_ofReal, TauCeti.Complexification.norm_ofReal]
  refine TauCeti.Complexification.norm_le_iff.mpr fun w ↦ ?_
  have hre : ((w : ℂ) • ∑ i ∈ s, c i • TauCeti.Complexification.ofReal (u i)).re =
      ∑ i ∈ s, ((w : ℂ) * c i).re • u i := by
    rw [Finset.smul_sum, ← TauCeti.Complexification.reCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.Complexification.reCLM_apply, smul_smul, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, smul_zero, sub_zero]
  have : IsOrderedModule ℝ E := {}
  have hterm : ∀ i ∈ s, -((‖c i‖) • u i) ≤ ((w : ℂ) * c i).re • u i ∧
      ((w : ℂ) * c i).re • u i ≤ ‖c i‖ • u i := fun i hi ↦ by
    have hre_le : |((w : ℂ) * c i).re| ≤ ‖c i‖ := by
      calc |((w : ℂ) * c i).re| ≤ ‖(w : ℂ) * c i‖ := Complex.abs_re_le_norm _
        _ = ‖c i‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    rw [abs_le] at hre_le
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ (((w : ℂ) * c i).re + ‖c i‖) • u i :=
        smul_nonneg (by linarith [hre_le.1]) (hu i hi)
      rw [add_smul, add_comm] at h1
      exact neg_le_iff_add_nonneg'.mpr h1
    · have h2 : 0 ≤ (‖c i‖ - ((w : ℂ) * c i).re) • u i :=
        smul_nonneg (by linarith [hre_le.2]) (hu i hi)
      rwa [sub_smul, sub_nonneg] at h2
  have hsum_lo : -(∑ i ∈ s, ‖c i‖ • u i) ≤ ∑ i ∈ s, ((w : ℂ) * c i).re • u i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hterm i hi).1
  have hsum_hi : ∑ i ∈ s, ((w : ℂ) * c i).re • u i ≤ ∑ i ∈ s, ‖c i‖ • u i :=
    Finset.sum_le_sum fun i hi ↦ (hterm i hi).2
  have hsum_nn : 0 ≤ ∑ i ∈ s, ‖c i‖ • u i :=
    Finset.sum_nonneg fun i hi ↦ smul_nonneg (norm_nonneg _) (hu i hi)
  rw [hre]
  exact HasSolidNorm.solid ((sup_le hsum_hi (neg_le.mp hsum_lo)).trans_eq
    (abs_of_nonneg hsum_nn).symm)

private lemma abel_summation_Ico {V : Type*} [AddCommGroup V] [Module ℝ V] (q : ℝ)
    (S : ℕ → V) (n₀ : ℕ) : ∀ N : ℕ, n₀ + 1 ≤ N →
    ∑ k ∈ Finset.Ico n₀ N, (q ^ (k + 1)) • (S (k + 1) - S k) =
      (q ^ N) • S N - (q ^ (n₀ + 1)) • S n₀ +
        (1 - q) • ∑ m ∈ Finset.Ico (n₀ + 1) N, (q ^ m) • S m := by
  refine Nat.le_induction ?_ ?_
  · rw [Finset.Ico_self, Finset.sum_empty, smul_zero, add_zero, Nat.Ico_succ_singleton,
      Finset.sum_singleton, smul_sub]
  · intro N hN ih
    have hle1 : n₀ ≤ N := Nat.le_of_succ_le hN
    have hcoeff : ((1 - q) * q ^ N) • S N = q ^ N • S N - q ^ (N + 1) • S N := by
      rw [show (1 - q) * q ^ N = q ^ N - q ^ (N + 1) by ring, sub_smul]
    rw [Finset.sum_Ico_succ_top hle1, ih, Finset.sum_Ico_succ_top hN, smul_add, smul_smul,
      hcoeff, smul_sub]
    abel

private lemma one_sub_mul_sum_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ N : ℕ, (1 - q) * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m ≤ q / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom : ∀ N : ℕ, (1 - q) * ∑ m ∈ Finset.range N, q ^ m = 1 - q ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have haux : ∀ N : ℕ, 1 ≤ N →
      (1 - q) * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m =
        (∑ m ∈ Finset.Ico 1 N, q ^ m) - ((N - 1 : ℕ) : ℝ) * q ^ N := by
    refine Nat.le_induction (by simp) fun N hN ih ↦ ?_
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Ico_succ_top hN]
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    have hN1cast : ((N + 1 - 1 : ℕ) : ℝ) = (N : ℝ) := by simp
    rw [hNcast, hN1cast]
    ring
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact div_nonneg hq0 (sub_pos.mpr hq1).le
  · rw [haux N hN]
    have hterm_nn : 0 ≤ ((N - 1 : ℕ) : ℝ) * q ^ N :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)
    have hsub_le : ∑ m ∈ Finset.Ico 1 N, q ^ m ≤ q * ∑ m ∈ Finset.range N, q ^ m := by
      have hico_range : ∑ m ∈ Finset.Ico 1 N, q ^ m =
          ∑ m ∈ Finset.range (N - 1), q ^ (m + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
      rw [hico_range, Finset.mul_sum]
      calc ∑ m ∈ Finset.range (N - 1), q ^ (m + 1)
          = ∑ m ∈ Finset.range (N - 1), q * q ^ m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
        _ ≤ ∑ m ∈ Finset.range N, q * q ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N 1))
              fun _ _ _ ↦ mul_nonneg hq0 (pow_nonneg hq0 _)
    have hgeom_le : ∑ m ∈ Finset.range N, q ^ m ≤ (1 - q)⁻¹ := by
      rw [← mul_le_mul_iff_right₀ h1q, hgeom N, mul_inv_cancel₀ h1q.ne']
      linarith [pow_nonneg hq0 N]
    calc (∑ m ∈ Finset.Ico 1 N, q ^ m) - ((N - 1 : ℕ) : ℝ) * q ^ N
        ≤ ∑ m ∈ Finset.Ico 1 N, q ^ m := sub_le_self _ hterm_nn
      _ ≤ q * ∑ m ∈ Finset.range N, q ^ m := hsub_le
      _ ≤ q * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom_le hq0
      _ = q / (1 - q) := div_eq_mul_inv q (1 - q)

/-- Every discrete Cesàro-bounded, individually eventually positive bounded complex-linear operator
on a Banach lattice complexification is discrete Kreiss bounded. -/
theorem IsDiscreteCesaroBounded.isDiscreteKreissBounded_of_individuallyEventuallyPositive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E}
    (hcesaro : IsDiscreteCesaroBounded T) (hpos : IsDiscreteIndividuallyEventuallyPositive T) :
    IsDiscreteKreissBounded T := by
  obtain ⟨C₀, hC₀, hCB⟩ := isDiscreteCesaroBounded_iff.mp hcesaro
  have hsum_bound : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, T ^ k‖ ≤ C₀ * (n : ℝ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact (inv_mul_le_iff₀ hn_pos).mp (hCB n hn) |>.trans_eq (mul_comm _ _)
  have hpow_bound : ∀ n : ℕ, ‖T ^ n‖ ≤ C₀ * (2 * (n : ℝ) + 1) := fun n ↦ by
    have heq : T ^ n = (∑ k ∈ Finset.range (n + 1), T ^ k) - ∑ k ∈ Finset.range n, T ^ k := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [heq]
    calc ‖(∑ k ∈ Finset.range (n + 1), T ^ k) - ∑ k ∈ Finset.range n, T ^ k‖
        ≤ ‖∑ k ∈ Finset.range (n + 1), T ^ k‖ + ‖∑ k ∈ Finset.range n, T ^ k‖ :=
          norm_sub_le _ _
      _ ≤ C₀ * ((n + 1 : ℕ) : ℝ) + C₀ * (n : ℝ) :=
          add_le_add (hsum_bound (n + 1)) (hsum_bound n)
      _ = C₀ * (2 * (n : ℝ) + 1) := by push_cast; ring
  have hseries : ∀ lam : ℂ, 1 < ‖lam‖ →
      lam ∈ resolventSet ℂ T ∧
        Summable (fun k : ℕ ↦ (lam⁻¹) ^ (k + 1) • T ^ k) ∧
        resolvent T lam = ∑' k : ℕ, (lam⁻¹) ^ (k + 1) • T ^ k := by
    intro lam hlam
    let q : ℝ := ‖lam‖⁻¹
    have hq0 : 0 < q := inv_pos.mpr (zero_lt_one.trans hlam)
    have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hlam
    have hnorm_q : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    have hsum1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * q ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
    have hsum0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 0 * q ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 0 hnorm_q
    simp only [pow_one] at hsum1
    simp only [pow_zero, one_mul] at hsum0
    have hdom_sum : Summable (fun k : ℕ ↦ q * C₀ * (2 * ((k : ℝ) * q ^ k) + q ^ k)) :=
      ((hsum1.mul_left 2).add hsum0).mul_left (q * C₀)
    have hsummable : Summable (fun k : ℕ ↦ (lam⁻¹) ^ (k + 1) • T ^ k) := by
      refine Summable.of_norm_bounded hdom_sum fun k ↦ ?_
      rw [norm_smul, norm_pow, norm_inv]
      calc q ^ (k + 1) * ‖T ^ k‖ ≤ q ^ (k + 1) * (C₀ * (2 * (k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hpow_bound k) (pow_nonneg hq0.le _)
        _ = q * C₀ * (2 * ((k : ℝ) * q ^ k) + q ^ k) := by rw [pow_succ]; ring
    let R : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
      ∑' k : ℕ, (lam⁻¹) ^ (k + 1) • T ^ k
    let A : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
      algebraMap ℂ (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) lam - T
    have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hlam).ne'
    have hteleL : ∀ N : ℕ,
        A * ∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • T ^ k =
          1 - (lam⁻¹) ^ N • T ^ N := fun N ↦ by
      have hA : A = lam • (1 : _ →L[ℂ] _) - T := by
        dsimp [A]
        rw [Algebra.algebraMap_eq_smul_one]
      rw [hA, sub_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ k ∈ Finset.range N, (lam • (1 : _ →L[ℂ] _)) * ((lam⁻¹) ^ (k + 1) • T ^ k) =
          ∑ k ∈ Finset.range N, (lam⁻¹) ^ k • T ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_smul_comm, one_mul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
      have h2 : ∑ k ∈ Finset.range N, T * ((lam⁻¹) ^ (k + 1) • T ^ k) =
          ∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • T ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_smul_comm, ← pow_succ']
      rw [h1, h2, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun k : ℕ ↦ (lam⁻¹) ^ k • T ^ k) N, pow_zero, one_smul, pow_zero]
    have hteleR : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • T ^ k) * A =
          1 - (lam⁻¹) ^ N • T ^ N := fun N ↦ by
      have hA : A = lam • (1 : _ →L[ℂ] _) - T := by
        dsimp [A]
        rw [Algebra.algebraMap_eq_smul_one]
      rw [hA, mul_sub, Finset.sum_mul, Finset.sum_mul]
      have h1 : ∑ k ∈ Finset.range N, ((lam⁻¹) ^ (k + 1) • T ^ k) * (lam • (1 : _ →L[ℂ] _)) =
          ∑ k ∈ Finset.range N, (lam⁻¹) ^ k • T ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_smul_comm, mul_one, pow_succ, mul_assoc, inv_mul_cancel₀ hlam_ne, mul_one]
      have h2 : ∑ k ∈ Finset.range N, ((lam⁻¹) ^ (k + 1) • T ^ k) * T =
          ∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • T ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, ← pow_succ]
      rw [h1, h2, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun k : ℕ ↦ (lam⁻¹) ^ k • T ^ k) N, pow_zero, one_smul, pow_zero]
    have htail_tend : Tendsto (fun N : ℕ ↦ (1 : _ →L[ℂ] _) - (lam⁻¹) ^ N • T ^ N) atTop (𝓝 1) := by
      have hrem : Tendsto (fun N : ℕ ↦ (lam⁻¹) ^ N • T ^ N) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ ↦ C₀ * (2 * (N : ℝ) + 1) * q ^ N)
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · rw [norm_smul, norm_pow, norm_inv]
          exact (mul_le_mul_of_nonneg_left (hpow_bound N) (pow_nonneg hq0.le N)).trans_eq
            (mul_comm _ _)
        · have htend0 := (hdom_sum.congr fun k ↦ show
              q * C₀ * (2 * ((k : ℝ) * q ^ k) + q ^ k) =
                q * (C₀ * (2 * (k : ℝ) + 1) * q ^ k) by ring).tendsto_atTop_zero
          simpa [hq0.ne'] using htend0.const_mul q⁻¹
      simpa using tendsto_const_nhds.sub hrem
    have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • T ^ k)
        atTop (𝓝 R) := hsummable.hasSum.tendsto_sum_nat
    have hinvL : A * R = 1 := by
      refine tendsto_nhds_unique
        ((continuous_const.mul continuous_id).tendsto R |>.comp hsum_tend) ?_
      exact htail_tend.congr fun N ↦ (hteleL N).symm
    have hinvR : R * A = 1 := by
      refine tendsto_nhds_unique
        ((continuous_id.mul continuous_const).tendsto R |>.comp hsum_tend) ?_
      exact htail_tend.congr fun N ↦ (hteleR N).symm
    have hmem : lam ∈ resolventSet ℂ T :=
      spectrum.mem_resolventSet_of_left_right_inverse hinvL hinvR
    have hres_eq : resolvent T lam = R := by
      have hisu : IsUnit A := hmem
      calc resolvent T lam = resolvent T lam * 1 := (mul_one _).symm
        _ = resolvent T lam * (A * R) := by rw [hinvL]
        _ = (resolvent T lam * A) * R := (mul_assoc _ _ _).symm
        _ = 1 * R := by rw [spectrum.resolvent_eq hmem, hisu.val_inv_mul]
        _ = R := one_mul R
    exact ⟨hmem, hsummable, hres_eq⟩
  have hcone_bound : ∀ x : E, 0 ≤ x → ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ lam : ℂ, 1 < ‖lam‖ →
      (‖lam‖ - 1) * ‖resolvent T lam (TauCeti.Complexification.ofReal x)‖ ≤ Kx := by
    intro x hx
    let z := TauCeti.Complexification.ofReal x
    obtain ⟨n₀, hn₀⟩ := isDiscreteIndividuallyEventuallyPositive_iff.mp hpos z
      (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx)
    let M_z : ℝ := ∑ k ∈ Finset.range n₀, ‖T ^ k‖
    have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨(M_z + C₀ * (n₀ : ℝ) + C₀) * ‖z‖, by positivity, fun lam hlam ↦ ?_⟩
    obtain ⟨_, hsummable, hres_eq⟩ := hseries lam hlam
    let r : ℝ := ‖lam‖
    let q : ℝ := r⁻¹
    have hr1 : 0 < r - 1 := sub_pos.mpr hlam
    have hq0 : 0 < q := inv_pos.mpr (zero_lt_one.trans hlam)
    have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hlam
    have hq_le_inv : q ≤ (r - 1)⁻¹ := by
      rw [inv_le_inv₀ (zero_lt_one.trans hlam) hr1]
      linarith
    have hq_div_eq : q / (1 - q) = (r - 1)⁻¹ := by
      have hr0 : r ≠ 0 := (zero_lt_one.trans hlam).ne'
      dsimp [q]
      field_simp
    let eval_z : (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) →L[ℂ]
        TauCeti.Complexification E := ContinuousLinearMap.apply ℂ _ z
    have hres_sum : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • (T ^ k) z)
        atTop (𝓝 (resolvent T lam z)) := by
      rw [hres_eq]
      have ht := ((eval_z.continuous.tendsto _).comp hsummable.hasSum.tendsto_sum_nat)
      refine ht.congr fun N ↦ ?_
      change (∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • T ^ k) z = _
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]
    let S : ℕ → TauCeti.Complexification E := fun m ↦ ∑ j ∈ Finset.range m, (T ^ j) z
    have hS_bound : ∀ m : ℕ, ‖S m‖ ≤ C₀ * (m : ℝ) * ‖z‖ := fun m ↦ by
      have heq : S m = (∑ j ∈ Finset.range m, T ^ j) z := by
        simp only [S, FunLike.coe_sum, Finset.sum_apply]
      rw [heq]
      exact ((∑ j ∈ Finset.range m, T ^ j).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hsum_bound m) (norm_nonneg z))
    have hpart_bound : ∀ N : ℕ, n₀ + 1 ≤ N →
        ‖∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖ ≤
          ((M_z + C₀ * (n₀ : ℝ) + C₀) * ‖z‖) / (r - 1) + q ^ N * (C₀ * (N : ℝ) * ‖z‖) := by
      intro N hN
      have hsplit : ∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • (T ^ k) z =
          (∑ k ∈ Finset.range n₀, (lam⁻¹) ^ (k + 1) • (T ^ k) z) +
            ∑ k ∈ Finset.Ico n₀ N, (lam⁻¹) ^ (k + 1) • (T ^ k) z :=
        (Finset.sum_range_add_sum_Ico _ (Nat.le_of_succ_le hN)).symm
      have hhead : ‖∑ k ∈ Finset.range n₀, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖ ≤
          M_z * ‖z‖ / (r - 1) := by
        calc ‖∑ k ∈ Finset.range n₀, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖
            ≤ ∑ k ∈ Finset.range n₀, ‖(lam⁻¹) ^ (k + 1) • (T ^ k) z‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n₀, q * (‖T ^ k‖ * ‖z‖) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, norm_pow, norm_inv]
              have hqk : q ^ (k + 1) ≤ q := by
                rw [pow_succ']
                exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
              exact mul_le_mul hqk ((T ^ k).le_opNorm z) (norm_nonneg _) hq0.le
          _ = q * (M_z * ‖z‖) := by
              dsimp [M_z]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ (r - 1)⁻¹ * (M_z * ‖z‖) :=
              mul_le_mul_of_nonneg_right hq_le_inv (mul_nonneg hMz_nn (norm_nonneg z))
          _ = M_z * ‖z‖ / (r - 1) := by ring
      let u : ℕ → E := fun k ↦ ((T ^ k) z).re
      have hIco_pos : ∀ k ∈ Finset.Ico n₀ N,
          0 ≤ u k ∧ (T ^ k) z = TauCeti.Complexification.ofReal (u k) := fun k hk ↦ by
        have hmem := BanachLattice.mem_nonnegCone_iff.mp (hn₀ k (Finset.mem_Ico.mp hk).1)
        refine ⟨hmem.2, ?_⟩
        ext <;> simp [u, hmem.1]
      have hsolid : ‖∑ k ∈ Finset.Ico n₀ N, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖ ≤
          ‖∑ k ∈ Finset.Ico n₀ N, (q ^ (k + 1)) • (T ^ k) z‖ := by
        have hc1 : ∑ k ∈ Finset.Ico n₀ N, (lam⁻¹) ^ (k + 1) • (T ^ k) z =
            ∑ k ∈ Finset.Ico n₀ N, ((lam⁻¹) ^ (k + 1)) • TauCeti.Complexification.ofReal (u k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [(hIco_pos k hk).2]
        have hc2 : ∑ k ∈ Finset.Ico n₀ N, (q ^ (k + 1)) • (T ^ k) z =
            ∑ k ∈ Finset.Ico n₀ N,
              ((‖(lam⁻¹) ^ (k + 1)‖ : ℝ) : ℂ) • TauCeti.Complexification.ofReal (u k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [norm_pow, norm_inv, ← (hIco_pos k hk).2, Complex.coe_smul]
        rw [hc1, hc2]
        exact norm_sum_smul_ofReal_le (Finset.Ico n₀ N) _ u fun k hk ↦ (hIco_pos k hk).1
      have htele_S : ∑ k ∈ Finset.Ico n₀ N, (q ^ (k + 1)) • (T ^ k) z =
          (q ^ N) • S N - (q ^ (n₀ + 1)) • S n₀ +
            (1 - q) • ∑ m ∈ Finset.Ico (n₀ + 1) N, (q ^ m) • S m := by
        have hcongr : ∑ k ∈ Finset.Ico n₀ N, (q ^ (k + 1)) • (T ^ k) z =
            ∑ k ∈ Finset.Ico n₀ N, (q ^ (k + 1)) • (S (k + 1) - S k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp [S]
            rw [Finset.sum_range_succ, add_sub_cancel_left]
        rw [hcongr]
        exact abel_summation_Ico q S n₀ N hN
      have htail : ‖∑ k ∈ Finset.Ico n₀ N, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖ ≤
          (C₀ * (n₀ : ℝ) + C₀) * ‖z‖ / (r - 1) + q ^ N * (C₀ * (N : ℝ) * ‖z‖) := by
        refine hsolid.trans ?_
        rw [htele_S]
        have h1 : ‖(q ^ N) • S N‖ ≤ q ^ N * (C₀ * (N : ℝ) * ‖z‖) := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq0.le N)]
          exact mul_le_mul_of_nonneg_left (hS_bound N) (pow_nonneg hq0.le N)
        have h2 : ‖(q ^ (n₀ + 1)) • S n₀‖ ≤ C₀ * (n₀ : ℝ) * ‖z‖ / (r - 1) := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
          have hqn : q ^ (n₀ + 1) ≤ q := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
          calc q ^ (n₀ + 1) * ‖S n₀‖ ≤ q * (C₀ * (n₀ : ℝ) * ‖z‖) :=
                mul_le_mul hqn (hS_bound n₀) (norm_nonneg _) hq0.le
            _ ≤ (r - 1)⁻¹ * (C₀ * (n₀ : ℝ) * ‖z‖) :=
                mul_le_mul_of_nonneg_right hq_le_inv (by positivity)
            _ = C₀ * (n₀ : ℝ) * ‖z‖ / (r - 1) := by ring
        have h3 : ‖(1 - q) • ∑ m ∈ Finset.Ico (n₀ + 1) N, (q ^ m) • S m‖ ≤
            C₀ * ‖z‖ / (r - 1) := by
          have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
          rw [norm_smul, Real.norm_of_nonneg h1q]
          calc (1 - q) * ‖∑ m ∈ Finset.Ico (n₀ + 1) N, (q ^ m) • S m‖
              ≤ (1 - q) * ∑ m ∈ Finset.Ico (n₀ + 1) N, ‖(q ^ m) • S m‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) h1q
            _ ≤ (1 - q) * ∑ m ∈ Finset.Ico (n₀ + 1) N, (C₀ * ‖z‖) * ((m : ℝ) * q ^ m) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) h1q
                rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq0.le m)]
                exact (mul_le_mul_of_nonneg_left (hS_bound m) (pow_nonneg hq0.le m)).trans_eq
                  (by ring)
            _ ≤ (1 - q) * ∑ m ∈ Finset.range N, (C₀ * ‖z‖) * ((m : ℝ) * q ^ m) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
                  fun _ _ _ ↦ by positivity) h1q
            _ = (C₀ * ‖z‖) * ((1 - q) * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (C₀ * ‖z‖) * (q / (1 - q)) :=
                mul_le_mul_of_nonneg_left (one_sub_mul_sum_mul_pow_le hq0.le hq1 N) (by positivity)
            _ = C₀ * ‖z‖ / (r - 1) := by rw [hq_div_eq, div_eq_mul_inv]
        calc ‖(q ^ N) • S N - (q ^ (n₀ + 1)) • S n₀ +
                (1 - q) • ∑ m ∈ Finset.Ico (n₀ + 1) N, (q ^ m) • S m‖
            ≤ (‖(q ^ N) • S N‖ + ‖(q ^ (n₀ + 1)) • S n₀‖) +
                ‖(1 - q) • ∑ m ∈ Finset.Ico (n₀ + 1) N, (q ^ m) • S m‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ (q ^ N * (C₀ * (N : ℝ) * ‖z‖) + C₀ * (n₀ : ℝ) * ‖z‖ / (r - 1)) +
                C₀ * ‖z‖ / (r - 1) := add_le_add (add_le_add h1 h2) h3
          _ = (C₀ * (n₀ : ℝ) + C₀) * ‖z‖ / (r - 1) + q ^ N * (C₀ * (N : ℝ) * ‖z‖) := by ring
      rw [hsplit]
      calc ‖(∑ k ∈ Finset.range n₀, (lam⁻¹) ^ (k + 1) • (T ^ k) z) +
              ∑ k ∈ Finset.Ico n₀ N, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖
          ≤ ‖∑ k ∈ Finset.range n₀, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖ +
              ‖∑ k ∈ Finset.Ico n₀ N, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖ := norm_add_le _ _
        _ ≤ M_z * ‖z‖ / (r - 1) +
              ((C₀ * (n₀ : ℝ) + C₀) * ‖z‖ / (r - 1) + q ^ N * (C₀ * (N : ℝ) * ‖z‖)) :=
            add_le_add hhead htail
        _ = ((M_z + C₀ * (n₀ : ℝ) + C₀) * ‖z‖) / (r - 1) + q ^ N * (C₀ * (N : ℝ) * ‖z‖) := by
            ring
    have hnorm_tend : Tendsto
        (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, (lam⁻¹) ^ (k + 1) • (T ^ k) z‖)
        atTop (𝓝 ‖resolvent T lam z‖) := hres_sum.norm
    have hrhs_tend : Tendsto
        (fun N : ℕ ↦ ((M_z + C₀ * (n₀ : ℝ) + C₀) * ‖z‖) / (r - 1) + q ^ N * (C₀ * (N : ℝ) * ‖z‖))
        atTop (𝓝 (((M_z + C₀ * (n₀ : ℝ) + C₀) * ‖z‖) / (r - 1))) := by
      have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
      have hsum_q : Summable (fun N : ℕ ↦ (N : ℝ) ^ 1 * q ^ N) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
      simp only [pow_one] at hsum_q
      have h0 : Tendsto (fun N : ℕ ↦ q ^ N * (C₀ * (N : ℝ) * ‖z‖)) atTop (𝓝 0) := by
        have ht := (hsum_q.mul_left (C₀ * ‖z‖)).tendsto_atTop_zero
        simpa [mul_comm, mul_left_comm, mul_assoc] using ht
      simpa using tendsto_const_nhds.add h0
    exact (le_div_iff₀' hr1).mp (le_of_tendsto_of_tendsto hnorm_tend hrhs_tend
      (eventually_atTop.mpr ⟨n₀ + 1, fun N hN ↦ hpart_bound N hN⟩))
  let Idx := {lam : ℂ // 1 < ‖lam‖}
  let fam : Idx → TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
    fun lam ↦ (‖lam.1‖ - 1) • resolvent T lam.1
  have hpt : ∀ z : TauCeti.Complexification E, ∃ Cz : ℝ, ∀ lam : Idx, ‖fam lam z‖ ≤ Cz := by
    intro z
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := BanachLattice.nonnegCone_spans z
    obtain ⟨Ka, _, hKa⟩ := hcone_bound a ha
    obtain ⟨Kb, _, hKb⟩ := hcone_bound b hb
    obtain ⟨Kc, _, hKc⟩ := hcone_bound c hc
    obtain ⟨Kd, _, hKd⟩ := hcone_bound d hd
    refine ⟨Ka + Kb + Kc + Kd, fun lam ↦ ?_⟩
    have hr1 : 0 ≤ ‖lam.1‖ - 1 := sub_nonneg.mpr lam.2.le
    set L := fam lam
    have hL_apply : ∀ w : TauCeti.Complexification E,
        ‖L w‖ = (‖lam.1‖ - 1) * ‖resolvent T lam.1 w‖ := fun w ↦ by
      dsimp [L, fam]
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hr1]
    rw [map_add, map_sub, map_smul, map_sub]
    calc ‖(L (TauCeti.Complexification.ofReal a) - L (TauCeti.Complexification.ofReal b)) +
          Complex.I • (L (TauCeti.Complexification.ofReal c) -
            L (TauCeti.Complexification.ofReal d))‖
        ≤ (‖L (TauCeti.Complexification.ofReal a)‖ + ‖L (TauCeti.Complexification.ofReal b)‖) +
            (‖L (TauCeti.Complexification.ofReal c)‖ +
              ‖L (TauCeti.Complexification.ofReal d)‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_smul, Complex.norm_I, one_mul]
          exact norm_sub_le _ _
      _ ≤ (Ka + Kb) + (Kc + Kd) := by
          rw [hL_apply, hL_apply, hL_apply, hL_apply]
          exact add_le_add (add_le_add (hKa lam.1 lam.2) (hKb lam.1 lam.2))
            (add_le_add (hKc lam.1 lam.2) (hKd lam.1 lam.2))
      _ = Ka + Kb + Kc + Kd := by ring
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  rw [isDiscreteKreissBounded_iff]
  refine ⟨max C' 1, zero_lt_one.trans_le (le_max_right _ _), fun lam hlam ↦ (hseries lam hlam).1,
    fun lam hlam ↦ ?_⟩
  have hr1 : 0 < ‖lam‖ - 1 := sub_pos.mpr hlam
  have hnorm_fam : ‖fam ⟨lam, hlam⟩‖ ≤ max C' 1 := (hC' ⟨lam, hlam⟩).trans (le_max_left _ _)
  dsimp [fam] at hnorm_fam
  rw [norm_smul, Real.norm_of_nonneg hr1.le] at hnorm_fam
  exact (le_div_iff₀' hr1).mpr hnorm_fam

/-- Equivalence of discrete Kreiss boundedness and discrete Cesàro boundedness for individually
eventually positive bounded complex-linear operators on Banach lattice complexifications. -/
theorem isDiscreteKreissBounded_iff_isDiscreteCesaroBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E}
    (hpos : IsDiscreteIndividuallyEventuallyPositive T) :
    IsDiscreteKreissBounded T ↔ IsDiscreteCesaroBounded T :=
  ⟨fun h ↦ h.isDiscreteCesaroBounded_of_individuallyEventuallyPositive hpos,
   fun h ↦ h.isDiscreteKreissBounded_of_individuallyEventuallyPositive hpos⟩

/-- Equivalence of discrete Kreiss boundedness and discrete Cesàro boundedness for individually
eventually positive bounded complex-linear operators on `Lp ℂ p μ` (`1 ≤ p`). -/
theorem isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} (hpos : IsLpDiscreteIndividuallyEventuallyPositive T) :
    IsDiscreteKreissBounded T ↔ IsDiscreteCesaroBounded T := by
  have : PosSMulMono ℝ (Lp ℝ p μ) := posSMulMono_lp_real μ p
  let e := MeasureTheory.Lp.complexificationEquiv p μ
  let T' := e.symm.conjContinuousAlgEquiv T
  have hpos' : IsDiscreteIndividuallyEventuallyPositive T' :=
    (isLpDiscreteIndividuallyEventuallyPositive_iff_conj T).mp hpos
  have hback : e.conjContinuousAlgEquiv T' = T := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    dsimp [T']
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · intro hKB
    have hCB' : IsDiscreteCesaroBounded T' :=
      (isDiscreteKreissBounded_iff_isDiscreteCesaroBounded hpos').mp (hKB.conj e.symm)
    have hCB := hCB'.conj e
    rwa [hback] at hCB
  · intro hCB
    have hKB' : IsDiscreteKreissBounded T' :=
      (isDiscreteKreissBounded_iff_isDiscreteCesaroBounded hpos').mpr (hCB.conj e.symm)
    have hKB := hKB'.conj e
    rwa [hback] at hKB

/-- An individually eventually positive discrete Kreiss bounded bounded operator on `Lp ℂ p μ`
(`1 ≤ p`) is discrete Cesàro bounded. -/
theorem IsDiscreteKreissBounded.isDiscreteCesaroBounded_of_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} (h : IsDiscreteKreissBounded T)
    (hpos : IsLpDiscreteIndividuallyEventuallyPositive T) : IsDiscreteCesaroBounded T :=
  (isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp hpos).mp h

/-- An individually eventually positive discrete Cesàro bounded bounded operator on `Lp ℂ p μ`
(`1 ≤ p`) is discrete Kreiss bounded. -/
theorem IsDiscreteCesaroBounded.isDiscreteKreissBounded_of_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} (h : IsDiscreteCesaroBounded T)
    (hpos : IsLpDiscreteIndividuallyEventuallyPositive T) : IsDiscreteKreissBounded T :=
  (isDiscreteKreissBounded_iff_isDiscreteCesaroBounded_of_lp hpos).mpr h

end DiscreteEquivalence

/-! ### 3. Two-Dimensional Counterexample Without Eventual Positivity -/

section CounterexampleFin2

private def counterexampleGen : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![Complex.I * v 0 + v 1, Complex.I * v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [RingHom.id_apply] <;> ring }

private def counterexampleGenInv : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![-Complex.I * v 0 + v 1, -Complex.I * v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [RingHom.id_apply] <;> ring }

private lemma counterexampleGen_apply (v : Fin 2 → ℂ) :
    counterexampleGen v = ![Complex.I * v 0 + v 1, Complex.I * v 1] := rfl

private lemma counterexampleGenInv_apply (v : Fin 2 → ℂ) :
    counterexampleGenInv v = ![-Complex.I * v 0 + v 1, -Complex.I * v 1] := rfl

private lemma counterexampleGen_comp_inv (v : Fin 2 → ℂ) :
    counterexampleGen (counterexampleGenInv v) = v := by
  ext i
  fin_cases i <;>
    simp only [counterexampleGen_apply, counterexampleGenInv_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · calc Complex.I * (-Complex.I * v 0 + v 1) + -Complex.I * v 1
        = -(Complex.I * Complex.I) * v 0 + Complex.I * v 1 - Complex.I * v 1 := by ring
      _ = v 0 := by rw [Complex.I_mul_I]; ring
  · calc Complex.I * (-Complex.I * v 1) = -(Complex.I * Complex.I) * v 1 := by ring
      _ = v 1 := by rw [Complex.I_mul_I]; ring

private lemma counterexampleGen_real_eq_restrictScalars :
    (((counterexampleGen.restrictScalars ℝ : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ)).toPMap ⊤)) =
      ((counterexampleGen : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).toPMap ⊤).restrictScalars ℝ := by
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.restrictScalars_domain]
    ext x
    simp
  · intro x _ _
    simp [LinearPMap.restrictScalars_apply]

private lemma norm_fin2_e1 : ‖(![0, 1] : Fin 2 → ℂ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · change ‖(0 : ℂ)‖ ≤ 1; simp
    · change ‖(1 : ℂ)‖ ≤ 1; simp
  · simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℂ) 1

private def counterexampleSemigroup : StronglyContinuousSemigroup (Fin 2 → ℂ) :=
  StronglyContinuousSemigroup.ofBounded (counterexampleGen.restrictScalars ℝ)

private lemma counterexampleSemigroup_orbit (v : Fin 2 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    counterexampleSemigroup.realOperator t v =
      ![Complex.exp (Complex.I * (t : ℂ)) * (v 0 + (t : ℂ) * v 1),
        Complex.exp (Complex.I * (t : ℂ)) * v 1] := by
  let w : Fin 2 → ℂ := ![v 1, 0]
  let z : ℝ → Fin 2 → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ)) • (v + (s : ℂ) • w)
  have hz_cont : Continuous z :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  have hz_deriv : ∀ s : ℝ,
      HasDerivAt z ((counterexampleGen.restrictScalars ℝ) (z s)) s := fun s ↦ by
    have hcexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    have hlin : HasDerivAt (fun u : ℝ ↦ v + (u : ℂ) • w) w s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).smul_const w).const_add v
    convert hcexp.smul hlin using 1
    ext i
    fin_cases i <;>
      simp [z, w, counterexampleGen_apply, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hz0 : z 0 = v := by simp [z]
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (A := counterexampleGen.restrictScalars ℝ) hz_cont.continuousOn
    (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) ht
  rw [hz0] at heq
  rw [counterexampleSemigroup,
    StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht v, ← heq]
  ext i
  fin_cases i <;> simp [z, w, Matrix.vecHead, Matrix.vecTail]

private lemma norm_counterexampleGenInv_le (v : Fin 2 → ℂ) :
    ‖counterexampleGenInv v‖ ≤ 2 * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · change ‖-Complex.I * v 0 + v 1‖ ≤ 2 * ‖v‖
    calc ‖-Complex.I * v 0 + v 1‖ ≤ ‖-Complex.I * v 0‖ + ‖v 1‖ := norm_add_le _ _
      _ = ‖v 0‖ + ‖v 1‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ ‖v‖ + ‖v‖ := add_le_add (norm_le_pi_norm v 0) (norm_le_pi_norm v 1)
      _ = 2 * ‖v‖ := by ring
  · change ‖-Complex.I * v 1‖ ≤ 2 * ‖v‖
    calc ‖-Complex.I * v 1‖ = ‖v 1‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ ‖v‖ := norm_le_pi_norm v 1
      _ ≤ 2 * ‖v‖ := by linarith [norm_nonneg v]

private lemma norm_counterexampleOrbit_le (w : Fin 2 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖counterexampleSemigroup.realOperator t w‖ ≤ (1 + t) * ‖w‖ := by
  rw [counterexampleSemigroup_orbit w ht, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hexp1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero]
  fin_cases i
  · change ‖Complex.exp (Complex.I * (t : ℂ)) * (w 0 + (t : ℂ) * w 1)‖ ≤ (1 + t) * ‖w‖
    rw [norm_mul, hexp1, one_mul]
    calc ‖w 0 + (t : ℂ) * w 1‖ ≤ ‖w 0‖ + ‖(t : ℂ) * w 1‖ := norm_add_le _ _
      _ = ‖w 0‖ + t * ‖w 1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      _ ≤ ‖w‖ + t * ‖w‖ := add_le_add (norm_le_pi_norm w 0)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm w 1) ht)
      _ = (1 + t) * ‖w‖ := by ring
  · change ‖Complex.exp (Complex.I * (t : ℂ)) * w 1‖ ≤ (1 + t) * ‖w‖
    rw [norm_mul, hexp1, one_mul]
    calc ‖w 1‖ ≤ ‖w‖ := norm_le_pi_norm w 1
      _ ≤ (1 + t) * ‖w‖ := le_mul_of_one_le_left (norm_nonneg w) (by linarith)

/-- Existence of a complex-linear $C_0$-semigroup on `Fin 2 → ℂ` that is Cesàro bounded, has
operator norm growing at least linearly (`t ≤ ‖S.realOperator t‖`), and fails to be Kreiss bounded.
-/
theorem exists_cesaroBounded_not_kreissBounded_fin2 :
    ∃ (S : StronglyContinuousSemigroup (Fin 2 → ℂ)) (hS : S.IsComplexLinear),
      IsCesaroBounded S ∧ (∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖) ∧ ¬ IsKreissBounded S hS := by
  have hgen : counterexampleSemigroup.generator =
      ((counterexampleGen : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).toPMap ⊤).restrictScalars ℝ := by
    rw [counterexampleSemigroup, StronglyContinuousSemigroup.ofBounded_generator]
    exact counterexampleGen_real_eq_restrictScalars
  have hS : counterexampleSemigroup.IsComplexLinear :=
    counterexampleSemigroup.isComplexLinear_of_generator_eq_restrictScalars hgen
  have hCG : counterexampleSemigroup.complexGenerator hS =
      (counterexampleGen : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).toPMap ⊤ :=
    counterexampleSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars hS hgen
  have hCB : IsCesaroBounded counterexampleSemigroup := by
    rw [isCesaroBounded_iff_norm_integral_le]
    refine ⟨6, by norm_num, fun t ht v ↦ ?_⟩
    rcases lt_or_ge t 1 with ht1 | ht1
    · calc ‖∫ s in (0 : ℝ)..t, counterexampleSemigroup.realOperator s v‖
          ≤ ∫ s in (0 : ℝ)..t, ‖counterexampleSemigroup.realOperator s v‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.le
        _ ≤ ∫ _ in (0 : ℝ)..t, 2 * ‖v‖ := by
            refine intervalIntegral.integral_mono_on ht.le
              ((counterexampleSemigroup.continuous_realOperator_apply v).norm.intervalIntegrable
                0 t)
              intervalIntegrable_const fun s hs ↦ ?_
            exact (norm_counterexampleOrbit_le v hs.1).trans
              (mul_le_mul_of_nonneg_right (by linarith [hs.2, ht1]) (norm_nonneg v))
        _ = 2 * t * ‖v‖ := by simp; ring
        _ ≤ 6 * t * ‖v‖ := by nlinarith [norm_nonneg v]
    · have hid : ∫ s in (0 : ℝ)..t, counterexampleSemigroup.realOperator s v =
          counterexampleSemigroup.realOperator t (counterexampleGenInv v) -
            counterexampleGenInv v := by
        have hftc := ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral
          (counterexampleGen.restrictScalars ℝ) t (counterexampleGenInv v)
        rw [← StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht.le] at hftc
        have hcongr : ∫ u in (0 : ℝ)..t,
            NormedSpace.exp (u • counterexampleGen.restrictScalars ℝ)
              ((counterexampleGen.restrictScalars ℝ) (counterexampleGenInv v)) =
            ∫ u in (0 : ℝ)..t, counterexampleSemigroup.realOperator u v := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le ht.le] at hu
          have hcomp : (counterexampleGen.restrictScalars ℝ) (counterexampleGenInv v) = v :=
            counterexampleGen_comp_inv v
          rw [hcomp, ← StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ hu.1]
          rfl
        exact hcongr.symm.trans hftc.symm
      rw [hid]
      calc ‖counterexampleSemigroup.realOperator t (counterexampleGenInv v) -
              counterexampleGenInv v‖
          ≤ ‖counterexampleSemigroup.realOperator t (counterexampleGenInv v)‖ +
              ‖counterexampleGenInv v‖ :=
            norm_sub_le _ _
        _ ≤ (1 + t) * ‖counterexampleGenInv v‖ + ‖counterexampleGenInv v‖ :=
            add_le_add (norm_counterexampleOrbit_le (counterexampleGenInv v) ht.le) le_rfl
        _ = (2 + t) * ‖counterexampleGenInv v‖ := by ring
        _ ≤ (2 + t) * (2 * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_counterexampleGenInv_le v) (by linarith)
        _ ≤ 6 * t * ‖v‖ := by nlinarith [norm_nonneg v]
  have hnorm_ge : ∀ t : ℝ, 0 ≤ t → t ≤ ‖counterexampleSemigroup.realOperator t‖ :=
      fun t ht ↦ by
    let v₀ : Fin 2 → ℂ := ![0, 1]
    have hv₀_norm : ‖v₀‖ = 1 := norm_fin2_e1
    have hval0 : ‖counterexampleSemigroup.realOperator t v₀ 0‖ = t := by
      rw [counterexampleSemigroup_orbit v₀ ht]
      change ‖Complex.exp (Complex.I * (t : ℂ)) * ((0 : ℂ) + (t : ℂ) * 1)‖ = t
      simp [Complex.norm_exp, Real.norm_of_nonneg ht]
    calc t = ‖counterexampleSemigroup.realOperator t v₀ 0‖ := hval0.symm
      _ ≤ ‖counterexampleSemigroup.realOperator t v₀‖ := norm_le_pi_norm _ 0
      _ ≤ ‖counterexampleSemigroup.realOperator t‖ * ‖v₀‖ :=
          (counterexampleSemigroup.realOperator t).le_opNorm v₀
      _ = ‖counterexampleSemigroup.realOperator t‖ := by rw [hv₀_norm, mul_one]
  have hnotKB : ¬ IsKreissBounded counterexampleSemigroup hS := by
    intro hKB
    obtain ⟨C, hC, hmem, hbound⟩ := isKreissBounded_iff.mp hKB
    let α : ℝ := (2 * C)⁻¹
    have hα : 0 < α := inv_pos.mpr (by positivity)
    let lam : ℂ := (α : ℂ) + Complex.I
    have hlam_re : 0 < lam.re := by simpa [lam] using hα
    let x : Fin 2 → ℂ := ![(α : ℂ)⁻¹ ^ 2, (α : ℂ)⁻¹]
    let y : Fin 2 → ℂ := ![0, 1]
    have hy_norm : ‖y‖ = 1 := norm_fin2_e1
    have hx_dom : x ∈ (counterexampleSemigroup.complexGenerator hS).domain := by
      rw [hCG]; trivial
    have hsub : lam • x - (counterexampleSemigroup.complexGenerator hS) ⟨x, hx_dom⟩ = y := by
      have hGx : (counterexampleSemigroup.complexGenerator hS) ⟨x, hx_dom⟩ =
          counterexampleGen x := by
        have h : ∀ (L : (Fin 2 → ℂ) →ₗ.[ℂ] (Fin 2 → ℂ)) (hx : x ∈ L.domain),
            L = (counterexampleGen : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).toPMap ⊤ →
            L ⟨x, hx⟩ = counterexampleGen x := by
          rintro L hx rfl
          rfl
        exact h _ hx_dom hCG
      rw [hGx]
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      ext i
      fin_cases i
      · change lam * x 0 - (Complex.I * x 0 + x 1) = y 0
        simp only [lam, x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        ring
      · change lam * x 1 - (Complex.I * x 1) = y 1
        simp only [lam, x, y, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        ring
    have hres_y : LinearPMap.resolvent (counterexampleSemigroup.complexGenerator hS) lam y = x := by
      rw [← hsub]
      exact LinearPMap.resolvent_smul_sub_apply (hmem lam hlam_re) ⟨x, hx_dom⟩
    have hx_low : α⁻¹ ^ 2 ≤ ‖x‖ := by
      have hx0 : ‖x 0‖ = α⁻¹ ^ 2 := by
        change ‖(α : ℂ)⁻¹ ^ 2‖ = α⁻¹ ^ 2
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
      exact hx0 ▸ norm_le_pi_norm x 0
    have hx_up : ‖x‖ ≤ C / α := by
      calc ‖x‖ = ‖LinearPMap.resolvent (counterexampleSemigroup.complexGenerator hS) lam y‖ := by
            rw [hres_y]
        _ ≤ ‖LinearPMap.resolvent (counterexampleSemigroup.complexGenerator hS) lam‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ y
        _ ≤ (C / lam.re) * 1 := by
            rw [hy_norm]
            exact mul_le_mul_of_nonneg_right (hbound lam hlam_re) zero_le_one
        _ = C / α := by simp [lam]
    have hCα : C / α = C * α⁻¹ := div_eq_mul_inv C α
    have hineq : α⁻¹ ≤ C := by
      nlinarith [hx_low, hx_up, hCα]
    have hcontra : 2 * C ≤ C := by
      simpa [α] using hineq
    linarith
  exact ⟨counterexampleSemigroup, hS, hCB, hnorm_ge, hnotKB⟩

private lemma equivPi_norm_eq {ι : Type*} [Fintype ι] (z : TauCeti.Complexification (ι → ℝ)) :
    ‖TauCeti.Complexification.equivPi ι z‖ = ‖z‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro i
    let ci : ℂ := TauCeti.Complexification.equivPi ι z i
    by_cases hci : ci = 0
    · change ‖ci‖ ≤ ‖z‖
      rw [hci, norm_zero]
      exact norm_nonneg z
    · have hu : star ci / (‖ci‖ : ℂ) ∈ Submonoid.unitSphere ℂ :=
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ci),
            div_self (norm_ne_zero_iff.mpr hci)])
      let w : Circle := ⟨star ci / (‖ci‖ : ℂ), hu⟩
      have hre_ci : ((w : ℂ) * ci).re = ‖ci‖ := by
        have hnorm_ne : (‖ci‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hci)
        have hmul : (w : ℂ) * ci = ((‖ci‖ : ℝ) : ℂ) := by
          change (star ci / (‖ci‖ : ℂ)) * ci = (‖ci‖ : ℂ)
          rw [div_mul_eq_mul_div, div_eq_iff hnorm_ne, RCLike.star_def, Complex.conj_mul']
          ring
        rw [hmul, Complex.ofReal_re]
      have hre_smul : ((w : ℂ) • z).re i = ((w : ℂ) * ci).re := by
        rw [TauCeti.Complexification.smul_re, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        simp only [ci, TauCeti.Complexification.equivPi_apply, Complex.mul_re]
      calc ‖TauCeti.Complexification.equivPi ι z i‖ = ‖ci‖ := rfl
        _ = |((w : ℂ) * ci).re| := by rw [hre_ci, abs_of_nonneg (norm_nonneg ci)]
        _ = |((w : ℂ) • z).re i| := by rw [hre_smul]
        _ = ‖((w : ℂ) • z).re i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖((w : ℂ) • z).re‖ := norm_le_pi_norm _ i
        _ ≤ ‖z‖ := TauCeti.Complexification.norm_circle_smul_re_le w z
  · rw [TauCeti.Complexification.norm_le_iff]
    intro w
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    let ci : ℂ := TauCeti.Complexification.equivPi ι z i
    have hre_smul : ((w : ℂ) • z).re i = ((w : ℂ) * ci).re := by
      rw [TauCeti.Complexification.smul_re, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      simp only [ci, TauCeti.Complexification.equivPi_apply, Complex.mul_re]
    calc ‖((w : ℂ) • z).re i‖ = |((w : ℂ) * ci).re| := by rw [hre_smul, Real.norm_eq_abs]
      _ ≤ ‖(w : ℂ) * ci‖ := Complex.abs_re_le_norm _
      _ = ‖ci‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
      _ ≤ ‖TauCeti.Complexification.equivPi ι z‖ := norm_le_pi_norm _ i

/-- Existence of a complex-linear $C_0$-semigroup on `TauCeti.Complexification (Fin 2 → ℝ)` that
is Cesàro bounded, satisfies `t ≤ ‖S.realOperator t‖` for all `t ≥ 0`, and fails to be Kreiss
bounded. -/
theorem exists_cesaroBounded_not_kreissBounded_complexification_fin2 :
    ∃ (S : StronglyContinuousSemigroup (TauCeti.Complexification (Fin 2 → ℝ)))
      (hS : S.IsComplexLinear),
      IsCesaroBounded S ∧ (∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖) ∧ ¬ IsKreissBounded S hS := by
  obtain ⟨S₀, hS₀, hCB₀, hnorm₀, hnotKB₀⟩ := exists_cesaroBounded_not_kreissBounded_fin2
  let e := TauCeti.Complexification.equivPi (Fin 2)
  let S := S₀.similar (e.symm.restrictScalars' ℝ)
  have hS : S.IsComplexLinear := isComplexLinear_similar hS₀ e.symm
  have hCB : IsCesaroBounded S := hCB₀.similar (e.symm.restrictScalars' ℝ)
  have hnorm_ge : ∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖ := fun t ht ↦ by
    have hop_le : ‖S₀.realOperator t‖ ≤ ‖S.realOperator t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have heq_op : S.realOperator t (e.symm v) = e.symm (S₀.realOperator t v) := by
        rw [StronglyContinuousSemigroup.similar_realOperator_apply]
        simp [ContinuousLinearEquiv.coe_restrictScalars']
      have hnv : ‖e.symm v‖ = ‖v‖ := by
        rw [← equivPi_norm_eq (e.symm v), e.apply_symm_apply]
      have hnout : ‖S₀.realOperator t v‖ = ‖S.realOperator t (e.symm v)‖ := by
        rw [heq_op, ← equivPi_norm_eq (e.symm (S₀.realOperator t v)), e.apply_symm_apply]
      rw [hnout, ← hnv]
      exact (S.realOperator t).le_opNorm _
    exact (hnorm₀ t ht).trans hop_le
  have hnotKB : ¬ IsKreissBounded S hS := by
    intro hKB
    have hKB_sim : IsKreissBounded (S.similar (e.restrictScalars' ℝ))
        (isComplexLinear_similar hS e) := hKB.similar e
    have hback : S.similar (e.restrictScalars' ℝ) = S₀ :=
      StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [StronglyContinuousSemigroup.similar_apply_apply,
          StronglyContinuousSemigroup.similar_apply_apply]
        simp [ContinuousLinearEquiv.coe_restrictScalars']
    have htr : ∀ (T : StronglyContinuousSemigroup (Fin 2 → ℂ)) (hT : T.IsComplexLinear),
        T = S₀ → IsKreissBounded T hT → IsKreissBounded S₀ hS₀ := by
      rintro T hT rfl h
      exact h
    exact hnotKB₀ (htr _ _ hback hKB_sim)
  exact ⟨S, hS, hCB, hnorm_ge, hnotKB⟩

end CounterexampleFin2

end Papers.arxiv_2207_08443

end
