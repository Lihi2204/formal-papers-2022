module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.MarkovMixing.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.TFAE

/-!
# Markov Mixing Reductions and Submultiplicativity (Setting 1.1 Part 4)

This module formalizes Setting 1.1 Part 4 of Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), proved under standard Lean axioms, building on and re-exporting
`Papers.arxiv_2210_00355.MarkovMixing.Basic`.

## Source correspondence

Corresponds to `main.tex` (Setting 1.1 Part 4, lines 311–362,
–).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Function

namespace Papers.arxiv_2210_00355

private lemma integral_mul_condExp_left {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g : Ω → ℝ}
    (hf_meas : Measurable[m] f) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * P[g | m] ω ∂P := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf_meas.stronglyMeasurable
    (hf.integrable_mul hg) (hg.integrable one_le_two))

private lemma integral_mul_condExp_right {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hg_meas : Measurable[m] g) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, P[f | m] ω * g ω ∂P := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg_meas.stronglyMeasurable
    (hf.integrable_mul hg) (hf.integrable one_le_two))

private lemma integrable_mul_of_ae_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} {M₁ M₂ : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ᵐ ω ∂P, |f ω| ≤ M₁) (hbg : ∀ᵐ ω ∂P, |g ω| ≤ M₂) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine Integrable.of_bound (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (M₁ * M₂) ?_
  filter_upwards [hbf, hbg] with ω h1 h2
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-! ### 2. Setting 1.1 Part 4: Reduction to Single-Coordinate Dependence and Submultiplicativity -/

section MarkovMixingPart4

/-- Master Markov past–future factorization: for square-integrable `pastSigma X 0`-measurable `f`
and `futureSigma X n`-measurable `g`, `E[f * g] = E[E[f | X_0] * E[g | X_n]]`. -/
theorem IsMarkovChain.integral_mul_eq_condExp_rvSigma {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsMarkovChain X P) (n : ℕ) {f g : Ω → ℝ}
    (hf_meas : Measurable[pastSigma X 0] f) (hf : MemLp f 2 P)
    (hg_meas : Measurable[futureSigma X (n : ℤ)] g) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, P[f | rvSigma (X 0)] ω * P[g | rvSigma (X (n : ℤ))] ω ∂P := by
  have hpast0 : pastSigma X 0 ≤ ‹MeasurableSpace Ω› := ProbabilityTheory.pastSigma_le hX.1 0
  have hfutn : futureSigma X (n : ℤ) ≤ ‹MeasurableSpace Ω› :=
    ProbabilityTheory.futureSigma_le hX.1 (n : ℤ)
  have hrv0 : rvSigma (X 0) ≤ ‹MeasurableSpace Ω› := rvSigma_le (hX.1 0)
  have hrvn : rvSigma (X (n : ℤ)) ≤ ‹MeasurableSpace Ω› := rvSigma_le (hX.1 (n : ℤ))
  let f₀ : Ω → ℝ := P[f | rvSigma (X 0)]
  let g_fut : Ω → ℝ := P[g | pastSigma X 0]
  let g₀ : Ω → ℝ := P[g | rvSigma (X 0)]
  let gₙ : Ω → ℝ := P[g | rvSigma (X (n : ℤ))]
  have hf₀ : MemLp f₀ 2 P := hf.condExp one_le_two
  have hg₀ : MemLp g₀ 2 P := hg.condExp one_le_two
  have hmc_fut : g_fut =ᵐ[P] g₀ := hX.condExp_future_eq hg
    (hg_meas.mono (ProbabilityTheory.futureSigma_anti X (Int.natCast_nonneg n)) le_rfl)
  have hmc_past : P[f₀ | futureSigma X (n : ℤ)] =ᵐ[P] P[f₀ | rvSigma (X (n : ℤ))] :=
    hX.condExp_past_eq_condExp_rvSigma_of_memLp hf₀ (stronglyMeasurable_condExp.measurable.mono
      (rvSigma_le_pastSigma X (Int.natCast_nonneg n)) le_rfl)
  calc ∫ ω, f ω * g ω ∂P
      = ∫ ω, f ω * g_fut ω ∂P := integral_mul_condExp_left hpast0 hf_meas hf hg
    _ = ∫ ω, f ω * g₀ ω ∂P := integral_congr_ae (hmc_fut.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, f₀ ω * g₀ ω ∂P :=
        integral_mul_condExp_right hrv0 stronglyMeasurable_condExp.measurable hf hg₀
    _ = ∫ ω, f₀ ω * g_fut ω ∂P :=
        integral_congr_ae (hmc_fut.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, f₀ ω * g ω ∂P :=
        (integral_mul_condExp_left hpast0 (stronglyMeasurable_condExp.measurable.mono
          (rvSigma_le_pastSigma X le_rfl) le_rfl) hf₀ hg).symm
    _ = ∫ ω, P[f₀ | futureSigma X (n : ℤ)] ω * g ω ∂P :=
        integral_mul_condExp_right hfutn hg_meas hf₀ hg
    _ = ∫ ω, P[f₀ | rvSigma (X (n : ℤ))] ω * g ω ∂P :=
        integral_congr_ae (hmc_past.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, P[f₀ | rvSigma (X (n : ℤ))] ω * gₙ ω ∂P :=
        integral_mul_condExp_left hrvn stronglyMeasurable_condExp.measurable
          (hf₀.condExp one_le_two) hg
    _ = ∫ ω, f₀ ω * gₙ ω ∂P :=
        (integral_mul_condExp_right hrvn stronglyMeasurable_condExp.measurable hf₀
          (hg.condExp one_le_two)).symm

/-- For a Markov chain, `alphaMixingCoeff X P n = alphaDep (rvSigma (X 0)) (rvSigma (X n)) P`. -/
theorem IsMarkovChain.alphaMixingCoeff_eq_rvSigma {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsMarkovChain X P) (n : ℕ) :
    alphaMixingCoeff X P n = alphaDep (rvSigma (X 0)) (rvSigma (X (n : ℤ))) P := by
  rw [alphaMixingCoeff_def]
  refine le_antisymm ?_ (alphaDep_mono (rvSigma_le_pastSigma X le_rfl)
    (rvSigma_le_futureSigma X le_rfl))
  rw [alphaDep_le_iff]
  intro A B hA hB
  have hAm := ProbabilityTheory.pastSigma_le hX.1 0 A hA
  have hBm := ProbabilityTheory.futureSigma_le hX.1 (n : ℤ) B hB
  let f := A.indicator (1 : Ω → ℝ); let g := B.indicator (1 : Ω → ℝ)
  let f₀ := P[f | rvSigma (X 0)]; let gₙ := P[g | rvSigma (X (n : ℤ))]
  have hf_mem : MemLp f 2 P := MemLp.indicator hAm.nullMeasurableSet (memLp_const (1 : ℝ))
  have hg_mem : MemLp g 2 P := MemLp.indicator hBm.nullMeasurableSet (memLp_const (1 : ℝ))
  have hAB_eq : P.real (A ∩ B) = ∫ ω, f₀ ω * gₙ ω ∂P := by
    have hind : ∀ ω, (A ∩ B).indicator (1 : Ω → ℝ) ω = f ω * g ω := fun ω ↦ by
      by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [f, g, h1, h2]
    calc P.real (A ∩ B) = ∫ ω, (A ∩ B).indicator (1 : Ω → ℝ) ω ∂P :=
          (integral_indicator_one (hAm.inter hBm)).symm
      _ = ∫ ω, f ω * g ω ∂P := integral_congr_ae (ae_of_all P hind)
      _ = ∫ ω, f₀ ω * gₙ ω ∂P := hX.integral_mul_eq_condExp_rvSigma n
          (measurable_const.indicator hA) hf_mem (measurable_const.indicator hB) hg_mem
  have hcov : P.real (A ∩ B) - P.real A * P.real B =
      cov[fun ω ↦ f₀ ω + (-1 / 2), fun ω ↦ gₙ ω + (-1 / 2); P] := by
    rw [ProbabilityTheory.covariance_add_const_left integrable_condExp (-1 / 2),
      ProbabilityTheory.covariance_add_const_right integrable_condExp (-1 / 2),
      ProbabilityTheory.covariance_eq_sub (hf_mem.condExp one_le_two) (hg_mem.condExp one_le_two)]
    change _ = ∫ ω, (f₀ * gₙ) ω ∂P - (∫ ω, f₀ ω ∂P) * ∫ ω, gₙ ω ∂P
    rw [hAB_eq, integral_condExp (rvSigma_le (hX.1 0)), integral_condExp (rvSigma_le (hX.1 n)),
      integral_indicator_one hAm, integral_indicator_one hBm]; rfl
  have hbdd : ∀ {S : Set Ω} {m : MeasurableSpace Ω},
      ∀ᵐ ω ∂P, |P[S.indicator (1 : Ω → ℝ) | m] ω + (-1 / 2)| ≤ 1 / 2 := fun {S m} ↦ by
    have h0 : ∀ᵐ ω ∂P, 0 ≤ P[S.indicator (1 : Ω → ℝ) | m] ω :=
      condExp_nonneg (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω])
    have h1 : ∀ᵐ ω ∂P, P[S.indicator (1 : Ω → ℝ) | m] ω ≤ 1 := condExp_le_nonneg_const
      zero_le_one (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω])
    filter_upwards [h0, h1] with ω hω0 hω1
    rw [abs_le]; constructor <;> linarith
  have h_ib := ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing
    (rvSigma_le (hX.1 0)) (rvSigma_le (hX.1 (n : ℤ)))
    (stronglyMeasurable_condExp.add stronglyMeasurable_const)
    (stronglyMeasurable_condExp.add stronglyMeasurable_const) (hbdd (S := A)) (hbdd (S := B))
  change |cov[fun ω ↦ f₀ ω + (-1 / 2), fun ω ↦ gₙ ω + (-1 / 2); P]| ≤ _ at h_ib
  rw [hcov, alphaDep_def]; linarith

private lemma sum_condExp_mul_le_partition {Ω : Type*} {m mA : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) (hmA : mA ≤ mΩ) {k : ℕ} (hk : 0 < k) {A : Fin k → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (G : Fin k → Ω → ℝ)
    (hGm : ∀ i, Measurable (G i)) {M : ℝ} (hGbdd : ∀ i, ∀ᵐ ω ∂P, |G i ω| ≤ M) :
    ∃ C : Fin k → Set Ω, IsFiniteMeasurablePartition m C ∧
      ∑ i : Fin k, ∫ ω, P[(A i).indicator (1 : Ω → ℝ) | m] ω * G i ω ∂P ≤
        ∑ i : Fin k, ∫ ω in C i, G i ω ∂P := by
  classical
  let a : Fin k → Ω → ℝ := fun i ↦ P[(A i).indicator (1 : Ω → ℝ) | m]
  let H : Fin k → Ω → ℝ := fun i ↦ P[G i | m]
  have ha_bdd : ∀ i, ∀ᵐ ω ∂P, |a i ω| ≤ 1 := fun i ↦ ae_bdd_abs_condExp_of_ae_bdd_abs
    (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ A i <;> simp [hω])
  have ha_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω := fun i ↦ condExp_nonneg (ae_of_all P fun ω ↦ by
    by_cases hω : ω ∈ A i <;> simp [hω])
  have ha_sum : ∀ᵐ ω ∂P, ∑ i : Fin k, a i ω = 1 := by
    have hpart_sum : ∑ i ∈ Finset.univ, (A i).indicator (1 : Ω → ℝ) = 1 := by
      ext ω; rcases Set.mem_iUnion.mp (hA.2.2 ▸ Set.mem_univ ω) with ⟨i₀, hi₀⟩
      simp only [Finset.sum_apply, Pi.one_apply]
      refine (Finset.sum_eq_single i₀ (fun i _ hne ↦ Set.indicator_of_notMem
        (fun hi ↦ Set.disjoint_left.mp (hA.2.1 hne) hi hi₀) _)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hi₀])
    have hce := condExp_finsetSum (μ := P) (m := m) (s := Finset.univ)
      (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hmA _ (hA.1 i)))
    have hlhs : P[∑ i : Fin k, (A i).indicator (1 : Ω → ℝ) | m] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      rw [show (∑ i : Fin k, (A i).indicator (1 : Ω → ℝ)) = fun _ ↦ (1 : ℝ) from hpart_sum,
        condExp_const hm]
    filter_upwards [hce.symm.trans hlhs] with ω hω
    simpa [a, Finset.sum_apply, Pi.one_def] using hω
  have hGi : ∀ i, Integrable (G i) P := fun i ↦ Integrable.of_bound
    (hGm i).aestronglyMeasurable M (by simpa only [Real.norm_eq_abs] using hGbdd i)
  have hH_bdd : ∀ i, ∀ᵐ ω ∂P, |H i ω| ≤ M := fun i ↦ ae_bdd_abs_condExp_of_ae_bdd_abs (hGbdd i)
  have haG_int : ∀ i, Integrable (fun ω ↦ a i ω * G i ω) P := fun i ↦
    integrable_mul_of_ae_bdd (stronglyMeasurable_condExp.measurable.mono hm le_rfl)
      (hGm i) (ha_bdd i) (hGbdd i)
  have haH_int : ∀ i, Integrable (fun ω ↦ a i ω * H i ω) P := fun i ↦ integrable_mul_of_ae_bdd
    (stronglyMeasurable_condExp.measurable.mono hm le_rfl)
    (stronglyMeasurable_condExp.measurable.mono hm le_rfl) (ha_bdd i) (hH_bdd i)
  let C : Fin k → Set Ω := fun i ↦
    {ω | (∀ j : Fin k, j < i → H j ω < H i ω) ∧ ∀ j : Fin k, H j ω ≤ H i ω}
  have hHm : ∀ i, Measurable[m] (H i) := fun _ ↦ stronglyMeasurable_condExp.measurable
  have hCm : ∀ i, MeasurableSet[m] (C i) := fun i ↦ by
    change MeasurableSet[m] ({ω | ∀ j : Fin k, j < i → H j ω < H i ω} ∩
      {ω | ∀ j : Fin k, H j ω ≤ H i ω})
    rw [show {ω | ∀ j : Fin k, j < i → H j ω < H i ω} =
        ⋂ j : Fin k, if j < i then {ω | H j ω < H i ω} else Set.univ by ext ω; simp,
      show {ω | ∀ j : Fin k, H j ω ≤ H i ω} = ⋂ j : Fin k, {ω | H j ω ≤ H i ω} by ext ω; simp]
    refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_)
      (MeasurableSet.iInter fun j ↦ measurableSet_le (hHm j) (hHm i))
    split_ifs; exacts [measurableSet_lt (hHm j) (hHm i), @MeasurableSet.univ Ω m]
  have hdisj : Pairwise (Disjoint on C) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω hω1 hω2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (hω2.1 i₁ hlt) (not_lt.mpr (hω1.2 i₂))
    · exact hne rfl
    · exact absurd (hω1.1 i₂ hgt) (not_lt.mpr (hω2.2 i₁))
  have hcov : (⋃ i : Fin k, C i) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ H j ω)
    let M₀ := Finset.univ.sup' hne (fun j ↦ H j ω)
    let S := Finset.univ.filter (fun j : Fin k ↦ H j ω = M₀)
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.symm⟩
    have hi₀ : H (S.min' ⟨j₀, hj₀S⟩) ω = M₀ := (Finset.mem_filter.mp (S.min'_mem ⟨j₀, hj₀S⟩)).2
    refine ⟨S.min' ⟨j₀, hj₀S⟩, fun j hj ↦ lt_of_le_of_ne ((Finset.le_sup' (fun t ↦ H t ω)
      (Finset.mem_univ j)).trans_eq hi₀.symm) fun heq ↦ absurd (S.min'_le j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hi₀⟩)) (not_le.mpr hj),
      fun j ↦ (Finset.le_sup' (fun t ↦ H t ω) (Finset.mem_univ j)).trans_eq hi₀.symm⟩
  refine ⟨C, ⟨hCm, hdisj, hcov⟩, ?_⟩
  have hind_H : ∀ i, (fun ω ↦ (C i).indicator (1 : Ω → ℝ) ω * H i ω) = (C i).indicator (H i) :=
    fun i ↦ by ext ω; by_cases hω : ω ∈ C i <;> simp [hω]
  have h_sum_int : Integrable (fun ω ↦ ∑ i : Fin k, (C i).indicator (1 : Ω → ℝ) ω * H i ω) P :=
    integrable_finsetSum _ fun i _ ↦ by
      rw [hind_H i]; exact integrable_condExp.indicator (hm _ (hCm i))
  have h_ae : ∀ᵐ ω ∂P, ∑ i : Fin k, a i ω * H i ω ≤
      ∑ i : Fin k, (C i).indicator (1 : Ω → ℝ) ω * H i ω := by
    filter_upwards [ae_all_iff.mpr ha_nn, ha_sum] with ω hnn hsum
    rcases Set.mem_iUnion.mp (hcov ▸ Set.mem_univ ω) with ⟨i₀, hi₀⟩
    have h_lhs : ∑ i : Fin k, a i ω * H i ω ≤ H i₀ ω := calc
      ∑ i : Fin k, a i ω * H i ω ≤ ∑ i : Fin k, a i ω * H i₀ ω :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi₀.2 i) (hnn i)
      _ = H i₀ ω := by rw [← Finset.sum_mul, hsum, one_mul]
    have h_rhs : ∑ i : Fin k, (C i).indicator (1 : Ω → ℝ) ω * H i ω = H i₀ ω :=
      (Finset.sum_eq_single i₀ (fun i _ hne ↦ by
        rw [Set.indicator_of_notMem (fun hi ↦ Set.disjoint_left.mp (hdisj hne) hi hi₀), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hi₀])
    linarith
  calc ∑ i : Fin k, ∫ ω, a i ω * G i ω ∂P
      = ∑ i : Fin k, ∫ ω, a i ω * H i ω ∂P := Finset.sum_congr rfl fun i _ ↦ by
        rw [← integral_condExp hm]
        exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
          (stronglyMeasurable_condExp (m := m)) (haG_int i) (hGi i))
    _ = ∫ ω, ∑ i : Fin k, a i ω * H i ω ∂P := (integral_finsetSum _ fun i _ ↦ haH_int i).symm
    _ ≤ ∫ ω, ∑ i : Fin k, (C i).indicator (1 : Ω → ℝ) ω * H i ω ∂P :=
        integral_mono_ae (integrable_finsetSum _ fun i _ ↦ haH_int i) h_sum_int h_ae
    _ = ∑ i : Fin k, ∫ ω, (C i).indicator (1 : Ω → ℝ) ω * H i ω ∂P :=
        integral_finsetSum _ fun i _ ↦ by
          rw [hind_H i]; exact integrable_condExp.indicator (hm _ (hCm i))
    _ = ∑ i : Fin k, ∫ ω in C i, H i ω ∂P := Finset.sum_congr rfl fun i _ ↦ by
        rw [← integral_indicator (hm _ (hCm i))]
        exact integral_congr_ae (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ C i <;> simp [hω])
    _ = ∑ i : Fin k, ∫ ω in C i, G i ω ∂P := Finset.sum_congr rfl fun i _ ↦
        setIntegral_condExp hm (hGi i) (hCm i)

private lemma sum_eps_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (g : ι → Ω → ℝ) (hc : ∀ i, |c i| ≤ 1) (hg : ∀ i, ∀ᵐ ω ∂P, |g i ω| ≤ 2) :
    ∀ᵐ ω ∂P, |∑ i : ι, c i * g i ω| ≤ 2 * (Fintype.card ι : ℝ) := by
  filter_upwards [ae_all_iff.mpr hg] with ω hω
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ))
    fun i _ ↦ ?_).trans_eq (by simp [mul_comm]))
  rw [abs_mul]; nlinarith [hc i, hω i, abs_nonneg (c i), abs_nonneg (g i ω)]

/-- For a Markov chain, `betaMixingCoeff X P n = betaDep (rvSigma (X 0)) (rvSigma (X n)) P`. -/
theorem IsMarkovChain.betaMixingCoeff_eq_rvSigma {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsMarkovChain X P) (n : ℕ) :
    betaMixingCoeff X P n = betaDep (rvSigma (X 0)) (rvSigma (X (n : ℤ))) P := by
  rw [betaMixingCoeff_def]
  have hpast0 := ProbabilityTheory.pastSigma_le hX.1 0
  have hfutn := ProbabilityTheory.futureSigma_le hX.1 (n : ℤ)
  have hrv0 := rvSigma_le (hX.1 0); have hrvn := rvSigma_le (hX.1 (n : ℤ))
  refine le_antisymm ?_ (betaDep_mono hpast0 hfutn (rvSigma_le_pastSigma X le_rfl)
    (rvSigma_le_futureSigma X le_rfl))
  rw [betaDep_le_iff hpast0 hfutn]
  intro I J hI hJ A B hA hB
  let ε : Fin I → Fin J → ℝ := fun i j ↦
    if 0 ≤ P.real (A i ∩ B j) - P.real (A i) * P.real (B j) then 1 else -1
  let a : Fin I → Ω → ℝ := fun i ↦ P[(A i).indicator (1 : Ω → ℝ) | rvSigma (X 0)]
  let b : Fin J → Ω → ℝ := fun j ↦ P[(B j).indicator (1 : Ω → ℝ) | rvSigma (X (n : ℤ))]
  have ha_bdd : ∀ i, ∀ᵐ ω ∂P, |a i ω| ≤ 1 := fun i ↦ ae_bdd_abs_condExp_of_ae_bdd_abs
    (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ A i <;> simp [hω])
  have hb_bdd : ∀ j, ∀ᵐ ω ∂P, |b j ω| ≤ 1 := fun j ↦ ae_bdd_abs_condExp_of_ae_bdd_abs
    (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ B j <;> simp [hω])
  have hpr1 : ∀ S : Set Ω, |P.real S| ≤ 1 := fun S ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  have ha_val : ∀ i, ∫ ω, a i ω ∂P = P.real (A i) := fun i ↦ by
    rw [integral_condExp hrv0]; exact integral_indicator_one (hpast0 _ (hA.1 i))
  have hb_val : ∀ j, ∫ ω, b j ω ∂P = P.real (B j) := fun j ↦ by
    rw [integral_condExp hrvn]; exact integral_indicator_one (hfutn _ (hB.1 j))
  have hab_eq : ∀ i j, P.real (A i ∩ B j) = ∫ ω, a i ω * b j ω ∂P := fun i j ↦ by
    have hind : ∀ ω, (A i ∩ B j).indicator (1 : Ω → ℝ) ω =
        (A i).indicator (1 : Ω → ℝ) ω * (B j).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
      by_cases h1 : ω ∈ A i <;> by_cases h2 : ω ∈ B j <;> simp [h1, h2]
    calc P.real (A i ∩ B j) = ∫ ω, (A i ∩ B j).indicator (1 : Ω → ℝ) ω ∂P :=
          (integral_indicator_one ((hpast0 _ (hA.1 i)).inter (hfutn _ (hB.1 j)))).symm
      _ = ∫ ω, (A i).indicator (1 : Ω → ℝ) ω * (B j).indicator (1 : Ω → ℝ) ω ∂P :=
          integral_congr_ae (ae_of_all P hind)
      _ = ∫ ω, a i ω * b j ω ∂P := hX.integral_mul_eq_condExp_rvSigma n
          (measurable_const.indicator (hA.1 i))
          (MemLp.indicator (hpast0 _ (hA.1 i)).nullMeasurableSet (memLp_const 1))
          (measurable_const.indicator (hB.1 j))
          (MemLp.indicator (hfutn _ (hB.1 j)).nullMeasurableSet (memLp_const 1))
  let G : Fin I → Ω → ℝ := fun i ω ↦ ∑ j : Fin J, ε i j * (b j ω - P.real (B j))
  have hG_bdd : ∀ i, ∀ᵐ ω ∂P, |G i ω| ≤ 2 * (J : ℝ) := fun i ↦ by
    have hb2 : ∀ j, ∀ᵐ ω ∂P, |b j ω - P.real (B j)| ≤ 2 := fun j ↦
      (hb_bdd j).mono fun ω hω ↦ (abs_sub (b j ω) (P.real (B j))).trans (by linarith [hpr1 (B j)])
    simpa [Fintype.card_fin] using sum_eps_bdd (fun j ↦ ε i j) (fun j ω ↦ b j ω - P.real (B j))
      (fun j ↦ by dsimp [ε]; split_ifs <;> norm_num) hb2
  have hG_meas : ∀ i, Measurable (G i) := fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((stronglyMeasurable_condExp.measurable.mono hrvn le_rfl).sub
      measurable_const)
  obtain ⟨C, hC_part, hC_le⟩ := sum_condExp_mul_le_partition hrv0 hpast0 hI hA G hG_meas hG_bdd
  have hstep1 : ∑ i : Fin I, ∑ j : Fin J,
      |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| =
      ∑ i : Fin I, ∫ ω, a i ω * G i ω ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_j : ∀ j, Integrable (fun ω ↦ ε i j * (a i ω * (b j ω - P.real (B j)))) P := fun j ↦
      (integrable_mul_of_ae_bdd (M₁ := 1) (M₂ := 2)
        ((stronglyMeasurable_condExp (m := rvSigma (X 0))).measurable.mono hrv0 le_rfl)
        (((stronglyMeasurable_condExp (m := rvSigma (X (n : ℤ)))).measurable.mono hrvn le_rfl).sub
          measurable_const) (ha_bdd i)
        ((hb_bdd j).mono fun ω hω ↦ (abs_sub (b j ω) (P.real (B j))).trans
          (by linarith [hpr1 (B j)]))).const_mul (ε i j)
    rw [show (fun ω ↦ a i ω * G i ω) =
        fun ω ↦ ∑ j : Fin J, ε i j * (a i ω * (b j ω - P.real (B j))) from by
          ext ω; dsimp [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      integral_finsetSum _ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hab_i := integrable_mul_of_ae_bdd (M₁ := 1) (M₂ := 1)
      ((stronglyMeasurable_condExp (m := rvSigma (X 0))).measurable.mono hrv0 le_rfl)
      ((stronglyMeasurable_condExp (m := rvSigma (X (n : ℤ)))).measurable.mono hrvn le_rfl)
      (ha_bdd i) (hb_bdd j)
    have hterm : ∫ ω, a i ω * (b j ω - P.real (B j)) ∂P =
        P.real (A i ∩ B j) - P.real (A i) * P.real (B j) := by
      rw [show (fun ω ↦ a i ω * (b j ω - P.real (B j))) =
            fun ω ↦ a i ω * b j ω - a i ω * P.real (B j) by ext ω; ring,
        integral_sub hab_i (integrable_condExp.mul_const _), integral_mul_const, hab_eq i j,
        ha_val i]
    rw [integral_const_mul, hterm]; dsimp [ε]
    split_ifs with hp; exacts [by rw [one_mul, abs_of_nonneg hp],
      by rw [neg_one_mul, abs_of_neg (not_le.mp hp)]]
  let G' : Fin J → Ω → ℝ := fun j ω ↦
    ∑ i : Fin I, ε i j * ((C i).indicator (1 : Ω → ℝ) ω - P.real (C i))
  have hG'_bdd : ∀ j, ∀ᵐ ω ∂P, |G' j ω| ≤ 2 * (I : ℝ) := fun j ↦ by
    have hc2 : ∀ i, ∀ᵐ ω ∂P, |(C i).indicator (1 : Ω → ℝ) ω - P.real (C i)| ≤ 2 := fun i ↦
      ae_of_all P fun ω ↦ (abs_sub ((C i).indicator (1 : Ω → ℝ) ω) (P.real (C i))).trans (by
        have hC1 : |(C i).indicator (1 : Ω → ℝ) ω| ≤ 1 := by by_cases hω : ω ∈ C i <;> simp [hω]
        linarith [hpr1 (C i)])
    simpa [Fintype.card_fin] using sum_eps_bdd (fun i ↦ ε i j)
      (fun i ω ↦ (C i).indicator (1 : Ω → ℝ) ω - P.real (C i))
      (fun i ↦ by dsimp [ε]; split_ifs <;> norm_num) hc2
  have hG'_meas : ∀ j, Measurable (G' j) := fun j ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_const.indicator (hrv0 _ (hC_part.1 i))).sub measurable_const)
  obtain ⟨D, hD_part, hD_le⟩ := sum_condExp_mul_le_partition hrvn hfutn hJ hB G' hG'_meas hG'_bdd
  have hstep2 : ∑ i : Fin I, ∫ ω in C i, G i ω ∂P = ∑ j : Fin J, ∫ ω, b j ω * G' j ω ∂P := by
    have hCi : ∀ i, ∫ ω in C i, G i ω ∂P =
        ∑ j : Fin J, ε i j * (∫ ω in C i, b j ω ∂P - P.real (C i) * P.real (B j)) := fun i ↦ by
      have hint_j : ∀ j : Fin J, IntegrableOn (fun ω ↦ ε i j * (b j ω - P.real (B j))) (C i) P :=
        fun j ↦ ((integrable_condExp.sub (integrable_const (P.real (B j)))).const_mul
          (ε i j)).integrableOn
      dsimp [G]; rw [integral_finsetSum _ fun j _ ↦ hint_j j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_sub integrable_condExp.integrableOn (integrable_const _),
        setIntegral_const, smul_eq_mul]
    simp_rw [hCi]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_i : ∀ i, Integrable (fun ω ↦ ε i j * (b j ω *
        ((C i).indicator (1 : Ω → ℝ) ω - P.real (C i)))) P := fun i ↦
      (integrable_mul_of_ae_bdd (M₁ := 1) (M₂ := 2)
        ((stronglyMeasurable_condExp (m := rvSigma (X (n : ℤ)))).measurable.mono hrvn le_rfl)
        ((measurable_const.indicator (hrv0 _ (hC_part.1 i))).sub measurable_const) (hb_bdd j)
        (ae_of_all P fun ω ↦ (abs_sub ((C i).indicator (1 : Ω → ℝ) ω) (P.real (C i))).trans
          (by have hC1 : |(C i).indicator (1 : Ω → ℝ) ω| ≤ 1 := by
                by_cases hω : ω ∈ C i <;> simp [hω]
              linarith [hpr1 (C i)]))).const_mul (ε i j)
    rw [show (fun ω ↦ b j ω * G' j ω) = fun ω ↦ ∑ i : Fin I, ε i j *
        (b j ω * ((C i).indicator (1 : Ω → ℝ) ω - P.real (C i))) from by
          ext ω; dsimp [G']; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      integral_finsetSum _ fun i _ ↦ hint_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hCm := hrv0 _ (hC_part.1 i)
    have hbi1 : Integrable (fun ω ↦ b j ω * (C i).indicator (1 : Ω → ℝ) ω) P :=
      integrable_mul_of_ae_bdd (M₁ := 1) (M₂ := 1)
        ((stronglyMeasurable_condExp (m := rvSigma (X (n : ℤ)))).measurable.mono hrvn le_rfl)
        (measurable_const.indicator hCm) (hb_bdd j)
        (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ C i <;> simp [hω])
    have h_ind : ∫ ω, b j ω * (C i).indicator (1 : Ω → ℝ) ω ∂P = ∫ ω in C i, b j ω ∂P := by
      rw [← integral_indicator hCm]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ C i <;> simp [hω])
    rw [integral_const_mul]; congr 1
    rw [show (fun ω ↦ b j ω * ((C i).indicator (1 : Ω → ℝ) ω - P.real (C i))) =
          fun ω ↦ b j ω * (C i).indicator (1 : Ω → ℝ) ω - b j ω * P.real (C i) by ext ω; ring,
      integral_sub hbi1 (integrable_condExp.mul_const _), h_ind, integral_mul_const,
      hb_val j, mul_comm (P.real (B j))]
  have hstep3 : ∑ j : Fin J, ∫ ω in D j, G' j ω ∂P ≤
      ∑ i : Fin I, ∑ j : Fin J, |P.real (C i ∩ D j) - P.real (C i) * P.real (D j)| := by
    have hDj : ∀ j, ∫ ω in D j, G' j ω ∂P =
        ∑ i : Fin I, ε i j * (P.real (C i ∩ D j) - P.real (C i) * P.real (D j)) := fun j ↦ by
      have hint_i : ∀ i : Fin I, IntegrableOn
          (fun ω ↦ ε i j * ((C i).indicator (1 : Ω → ℝ) ω - P.real (C i))) (D j) P := fun i ↦
        (((integrable_const (1 : ℝ)).indicator (hrv0 _ (hC_part.1 i))).sub
          (integrable_const (P.real (C i)))).const_mul (ε i j) |>.integrableOn
      dsimp [G']; rw [integral_finsetSum _ fun i _ ↦ hint_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : ∫ a in D j, (C i).indicator (1 : Ω → ℝ) a - P.real (C i) ∂P =
          ∫ a in D j, (C i).indicator (1 : Ω → ℝ) a ∂P - ∫ _ in D j, P.real (C i) ∂P :=
        integral_sub ((integrable_const (1 : ℝ)).indicator (hrv0 _ (hC_part.1 i))).integrableOn
          (integrable_const _)
      rw [integral_const_mul, hsub, setIntegral_indicator (hrv0 _ (hC_part.1 i))]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]; ring
    simp_rw [hDj]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc ε i j * (P.real (C i ∩ D j) - P.real (C i) * P.real (D j))
        ≤ |ε i j * (P.real (C i ∩ D j) - P.real (C i) * P.real (D j))| := le_abs_self _
      _ = |P.real (C i ∩ D j) - P.real (C i) * P.real (D j)| := by
          rw [abs_mul]; dsimp [ε]; split_ifs <;> simp
  linarith [le_betaDep (P := P) hrv0 hrvn hI hJ hC_part hD_part]

/-- For a Markov chain, `rhoMixingCoeff X P n = rhoDep (rvSigma (X 0)) (rvSigma (X n)) P`. -/
theorem IsMarkovChain.rhoMixingCoeff_eq_rvSigma {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsMarkovChain X P) (n : ℕ) :
    rhoMixingCoeff X P n = rhoDep (rvSigma (X 0)) (rvSigma (X (n : ℤ))) P := by
  rw [rhoMixingCoeff_def]
  refine le_antisymm ?_ (rhoDep_mono (rvSigma_le_pastSigma X le_rfl)
    (rvSigma_le_futureSigma X le_rfl))
  rw [rhoDep_eq_sSup_centered]
  refine csSup_le ⟨0, 0, 0, measurable_const, measurable_const, MemLp.zero, MemLp.zero,
    by simp, by simp, by simp⟩ ?_
  rintro - ⟨Y, Z, hYm, hZm, hYL2, hZL2, hY0, hZ0, rfl⟩
  let Y₀ : Ω → ℝ := P[Y | rvSigma (X 0)]; let Zₙ : Ω → ℝ := P[Z | rvSigma (X (n : ℤ))]
  have h_eq : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y₀ ω * Zₙ ω ∂P :=
    hX.integral_mul_eq_condExp_rvSigma n hYm hYL2 hZm hZL2
  have h_le := abs_integral_mul_le_rhoDep_mul_eLpNorm stronglyMeasurable_condExp.measurable
    stronglyMeasurable_condExp.measurable (hYL2.condExp one_le_two) (hZL2.condExp one_le_two)
    ((integral_condExp (rvSigma_le (hX.1 0))).trans hY0)
    ((integral_condExp (rvSigma_le (hX.1 (n : ℤ)))).trans hZ0)
  have h_nY : (eLpNorm Y₀ 2 P).toReal ≤ (eLpNorm Y 2 P).toReal :=
    ENNReal.toReal_mono hYL2.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm Y one_le_two)
  have h_nZ : (eLpNorm Zₙ 2 P).toReal ≤ (eLpNorm Z 2 P).toReal :=
    ENNReal.toReal_mono hZL2.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm Z one_le_two)
  by_cases h_zero : (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal = 0
  · have h_sub_zero : (eLpNorm Y₀ 2 P).toReal * (eLpNorm Zₙ 2 P).toReal = 0 := by
      linarith [mul_le_mul h_nY h_nZ ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm Y₀ 2 P))
          (ENNReal.toReal_nonneg (a := eLpNorm Zₙ 2 P))]
    rw [mul_assoc, show (eLpNorm Y₀ 2 P).toReal * (eLpNorm Zₙ 2 P).toReal = 0 from h_sub_zero,
      mul_zero] at h_le
    rw [h_eq, le_antisymm h_le (abs_nonneg _), zero_div]; exact rhoDep_nonneg _ _ _
  · rw [div_le_iff₀ (lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Ne.symm h_zero)), h_eq]
    refine h_le.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h_nY h_nZ ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (rhoDep_nonneg _ _ _)

private lemma identDistrib_pair_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (j : ℤ) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ (X j ω, X (j + (n : ℤ)) ω))
      (fun ω ↦ (X 0 ω, X (n : ℤ) ω)) P P := by
  have hpair := (isStrictlyStationary_iff_fin.mp hstat).2 j 2 ![0, (n : ℤ)]
  let φ : (Fin 2 → E) → E × E := fun y ↦ (y 0, y 1)
  have hφ : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  refine ⟨((hstat.1 j).prodMk (hstat.1 (j + n))).aemeasurable,
    ((hstat.1 0).prodMk (hstat.1 n)).aemeasurable, ?_⟩
  rw [show (fun ω ↦ (X j ω, X (j + (n : ℤ)) ω)) = φ ∘ fun ω i ↦ X (![0, (n : ℤ)] i + j) ω by
      ext ω <;> simp [φ, add_comm],
    show (fun ω ↦ (X 0 ω, X (n : ℤ) ω)) = φ ∘ fun ω i ↦ X (![0, (n : ℤ)] i) ω by
      ext ω <;> simp [φ],
    ← Measure.map_map hφ (Measurable.of_eval fun i ↦ hstat.1 (![0, (n : ℤ)] i + j)), hpair,
    Measure.map_map hφ (Measurable.of_eval fun i ↦ hstat.1 (![0, (n : ℤ)] i))]

private lemma rvSigma_eq_comap_fst {Ω E : Type*} [MeasurableSpace E] (Y Z : Ω → E) :
    rvSigma Y = (MeasurableSpace.comap Prod.fst inferInstance).comap (fun ω ↦ (Y ω, Z ω)) := by
  rw [rvSigma_def, MeasurableSpace.comap_comp]; rfl

private lemma rvSigma_eq_comap_snd {Ω E : Type*} [MeasurableSpace E] (Y Z : Ω → E) :
    rvSigma Z = (MeasurableSpace.comap Prod.snd inferInstance).comap (fun ω ↦ (Y ω, Z ω)) := by
  rw [rvSigma_def, MeasurableSpace.comap_comp]; rfl

/-- Shifted single-coordinate $\alpha$-dependence for a strictly stationary Markov chain:
$\alpha(\sigma(X_j), \sigma(X_{j+n})) = \alpha_X(n)$. -/
theorem IsMarkovChain.alphaDep_rvSigma_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (j : ℤ) (n : ℕ) :
    alphaDep (rvSigma (X j)) (rvSigma (X (j + (n : ℤ)))) P = alphaMixingCoeff X P n := by
  rw [rvSigma_eq_comap_fst (X j) (X (j + n)), rvSigma_eq_comap_snd (X j) (X (j + n)),
    alphaDep_comap measurable_fst.comap_le measurable_snd.comap_le ((hstat.1 j).prodMk (hstat.1 _)),
    (identDistrib_pair_shift hstat j n).map_eq, ← alphaDep_comap measurable_fst.comap_le
      measurable_snd.comap_le ((hstat.1 0).prodMk (hstat.1 _)),
    ← rvSigma_eq_comap_fst (X 0) (X n), ← rvSigma_eq_comap_snd (X 0) (X n),
    ← hX.alphaMixingCoeff_eq_rvSigma n]

/-- Shifted single-coordinate $\beta$-dependence for a strictly stationary Markov chain:
$\beta(\sigma(X_j), \sigma(X_{j+n})) = \beta_X(n)$. -/
theorem IsMarkovChain.betaDep_rvSigma_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (j : ℤ) (n : ℕ) :
    betaDep (rvSigma (X j)) (rvSigma (X (j + (n : ℤ)))) P = betaMixingCoeff X P n := by
  rw [rvSigma_eq_comap_fst (X j) (X (j + n)), rvSigma_eq_comap_snd (X j) (X (j + n)),
    betaDep_comap measurable_fst.comap_le measurable_snd.comap_le ((hstat.1 j).prodMk (hstat.1 _)),
    (identDistrib_pair_shift hstat j n).map_eq, ← betaDep_comap measurable_fst.comap_le
      measurable_snd.comap_le ((hstat.1 0).prodMk (hstat.1 _)),
    ← rvSigma_eq_comap_fst (X 0) (X n), ← rvSigma_eq_comap_snd (X 0) (X n),
    ← hX.betaMixingCoeff_eq_rvSigma n]

/-- Shifted single-coordinate $\rho$-dependence for a strictly stationary Markov chain:
$\rho(\sigma(X_j), \sigma(X_{j+n})) = \rho_X(n)$. -/
theorem IsMarkovChain.rhoDep_rvSigma_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (j : ℤ) (n : ℕ) :
    rhoDep (rvSigma (X j)) (rvSigma (X (j + (n : ℤ)))) P = rhoMixingCoeff X P n := by
  rw [rvSigma_eq_comap_fst (X j) (X (j + n)), rvSigma_eq_comap_snd (X j) (X (j + n)),
    rhoDep_comap measurable_fst.comap_le measurable_snd.comap_le ((hstat.1 j).prodMk (hstat.1 _)),
    (identDistrib_pair_shift hstat j n).map_eq, ← rhoDep_comap measurable_fst.comap_le
      measurable_snd.comap_le ((hstat.1 0).prodMk (hstat.1 _)),
    ← rvSigma_eq_comap_fst (X 0) (X n), ← rvSigma_eq_comap_snd (X 0) (X n),
    ← hX.rhoMixingCoeff_eq_rvSigma n]

/-- Submultiplicativity of $\rho_X$ for a strictly stationary Markov chain:
$\rho_X(m + n) \le \rho_X(m)\rho_X(n)$. -/
theorem IsMarkovChain.rhoMixingCoeff_add_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (m n : ℕ) :
    rhoMixingCoeff X P (m + n) ≤ rhoMixingCoeff X P m * rhoMixingCoeff X P n := by
  rw [hX.rhoMixingCoeff_eq_rvSigma (m + n),
    rhoDep_eq_sSup_condExp (rvSigma_le (hX.1 ((m + n : ℕ) : ℤ)))]
  refine csSup_le ⟨0, 0, measurable_const, MemLp.zero, by simp, by simp [condExp_zero]⟩ ?_
  rintro - ⟨Y, hYm, hYL2, hY0, rfl⟩
  let Z : Ω → ℝ := P[Y | rvSigma (X (m : ℤ))]
  have hZm : Measurable[rvSigma (X (m : ℤ))] Z := stronglyMeasurable_condExp.measurable
  have hZL2 : MemLp Z 2 P := hYL2.condExp one_le_two
  have hZ0 : ∫ ω, Z ω ∂P = 0 := (integral_condExp (rvSigma_le (hX.1 (m : ℤ)))).trans hY0
  have htower : P[Y | rvSigma (X ((m + n : ℕ) : ℤ))] =ᵐ[P]
      P[Z | rvSigma (X ((m + n : ℕ) : ℤ))] := by
    have hmc := hX.condExp_past_eq_condExp_rvSigma_of_memLp hYL2
      (hYm.mono (rvSigma_le_pastSigma X (Int.natCast_nonneg m)) le_rfl)
    have h1 := (condExp_condExp_of_le (μ := P) (f := Y)
      (rvSigma_le_futureSigma X (show (m : ℤ) ≤ ((m + n : ℕ) : ℤ) by omega))
      (ProbabilityTheory.futureSigma_le hX.1 (m : ℤ))).symm
    have h2 : P[P[Y | futureSigma X (m : ℤ)] | rvSigma (X ((m + n : ℕ) : ℤ))] =ᵐ[P]
        P[Z | rvSigma (X ((m + n : ℕ) : ℤ))] := condExp_congr_ae hmc
    exact h1.trans h2
  have h_le1 : (eLpNorm P[Z | rvSigma (X ((m + n : ℕ) : ℤ))] 2 P).toReal ≤
      rhoMixingCoeff X P n * (eLpNorm Z 2 P).toReal := by
    have hrho := hX.rhoDep_rvSigma_eq hstat (m : ℤ) n
    rw [show (m : ℤ) + (n : ℤ) = ((m + n : ℕ) : ℤ) by push_cast; rfl] at hrho
    rw [← hrho]
    exact eLpNorm_condExp_le_rhoDep_mul (rvSigma_le (hX.1 ((m + n : ℕ) : ℤ))) hZm hZL2 hZ0
  have h_le2 : (eLpNorm Z 2 P).toReal ≤ rhoMixingCoeff X P m * (eLpNorm Y 2 P).toReal := by
    rw [hX.rhoMixingCoeff_eq_rvSigma m]
    exact eLpNorm_condExp_le_rhoDep_mul (rvSigma_le (hX.1 (m : ℤ))) hYm hYL2 hY0
  have h_prod : (eLpNorm P[Y | rvSigma (X ((m + n : ℕ) : ℤ))] 2 P).toReal ≤
      (rhoMixingCoeff X P m * rhoMixingCoeff X P n) * (eLpNorm Y 2 P).toReal := by
    rw [eLpNorm_congr_ae htower]
    calc (eLpNorm P[Z | rvSigma (X ((m + n : ℕ) : ℤ))] 2 P).toReal
        ≤ rhoMixingCoeff X P n * (eLpNorm Z 2 P).toReal := h_le1
      _ ≤ rhoMixingCoeff X P n * (rhoMixingCoeff X P m * (eLpNorm Y 2 P).toReal) :=
          mul_le_mul_of_nonneg_left h_le2 (rhoMixingCoeff_nonneg X P n)
      _ = (rhoMixingCoeff X P m * rhoMixingCoeff X P n) * (eLpNorm Y 2 P).toReal := by ring
  by_cases hY_zero : (eLpNorm Y 2 P).toReal = 0
  · rw [hY_zero, mul_zero] at h_prod
    rw [le_antisymm h_prod ENNReal.toReal_nonneg, zero_div]
    exact mul_nonneg (rhoMixingCoeff_nonneg X P m) (rhoMixingCoeff_nonneg X P n)
  · exact (div_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hY_zero))).mpr h_prod

/-- For a strictly stationary Markov chain, $\rho_X(m n) \le \rho_X(m)^n$ for all
`m : ℕ` and `n ≥ 1`. -/
theorem IsMarkovChain.rhoMixingCoeff_mul_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    rhoMixingCoeff X P (m * n) ≤ (rhoMixingCoeff X P m) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    calc rhoMixingCoeff X P (m * (k + 1)) = rhoMixingCoeff X P (m * k + m) := by ring_nf
      _ ≤ rhoMixingCoeff X P (m * k) * rhoMixingCoeff X P m := hX.rhoMixingCoeff_add_le hstat _ _
      _ ≤ (rhoMixingCoeff X P m) ^ k * rhoMixingCoeff X P m :=
          mul_le_mul_of_nonneg_right ih (rhoMixingCoeff_nonneg X P m)
      _ = (rhoMixingCoeff X P m) ^ (k + 1) := (pow_succ _ k).symm

/-- For a strictly stationary Markov chain, $\rho_X(n) \le \rho_X(1)^n$ for all `n ≥ 1`. -/
theorem IsMarkovChain.rhoMixingCoeff_le_pow {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) {n : ℕ} (hn : 1 ≤ n) :
    rhoMixingCoeff X P n ≤ (rhoMixingCoeff X P 1) ^ n := by
  simpa using hX.rhoMixingCoeff_mul_le hstat 1 hn

/-- Three-way equivalence for $\rho$-mixing of a strictly stationary Markov chain:
existence of `m ≥ 1` with `rhoMixingCoeff X P m < 1`, `IsRhoMixing X P`, and
exponential decay `TendstoExpFast (rhoMixingCoeff X P)`. -/
theorem tfae_isRhoMixing_of_isMarkovChain {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) :
    List.TFAE
      [∃ m ≥ 1, rhoMixingCoeff X P m < 1,
       IsRhoMixing X P,
       TendstoExpFast (rhoMixingCoeff X P)] := by
  tfae_have 3 → 2 := fun h ↦ h.tendsto_zero
  tfae_have 2 → 1 := by
    intro hrho
    obtain ⟨m, hm1, hm2⟩ := ((hrho.eventually (Iio_mem_nhds one_pos)).and
      (eventually_ge_atTop 1)).exists
    exact ⟨m, hm2, hm1⟩
  tfae_have 1 → 3 := by
    rintro ⟨m, hm, hr⟩
    let r := rhoMixingCoeff X P m
    rcases eq_or_lt_of_le (rhoMixingCoeff_nonneg X P m) with hr_zero | hr_pos
    · refine tendstoExpFast_of_eventually_le (fun n _ ↦ rhoMixingCoeff_nonneg X P n)
        (C := 1) (c := 1) zero_lt_one ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hk1 : 1 ≤ n / m := Nat.div_pos hn hm
      have h_le : rhoMixingCoeff X P n ≤ r ^ (n / m) :=
        (rhoMixingCoeff_anti X P (Nat.mul_div_le n m)).trans
          (hX.rhoMixingCoeff_mul_le hstat m hk1)
      dsimp only [r] at h_le
      rw [← hr_zero, zero_pow (Nat.ne_of_gt hk1)] at h_le; exact h_le.trans (by positivity)
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      let c : ℝ := -Real.log r / m
      have hc_pos : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hr_pos hr)) hm_pos
      refine tendstoExpFast_of_eventually_le (fun n _ ↦ rhoMixingCoeff_nonneg X P n)
        (C := Real.exp (c * m)) (c := c) hc_pos ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have h_le : rhoMixingCoeff X P n ≤ r ^ (n / m) :=
        (rhoMixingCoeff_anti X P (Nat.mul_div_le n m)).trans
          (hX.rhoMixingCoeff_mul_le hstat m (Nat.div_pos hn hm))
      have h_pow : r ^ (n / m) = Real.exp (-c * ((m : ℝ) * (n / m : ℕ))) := by
        dsimp only [r]; conv_lhs => rw [← Real.exp_log hr_pos]
        rw [← Real.exp_nat_mul]; congr 1
        have hcm : c * m = -Real.log r := div_mul_cancel₀ _ hm_pos.ne'; nlinarith
      have h_div : (n : ℝ) - m ≤ (m : ℝ) * (n / m : ℕ) := by
        have h1 : (m : ℝ) * (n / m : ℕ) + (n % m : ℕ) = n := by
          exact_mod_cast Nat.div_add_mod n m
        have h2 : ((n % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
        linarith
      refine h_le.trans (h_pow.le.trans ?_)
      rw [show Real.exp (c * m) * Real.exp (-c * n) = Real.exp (-c * ((n : ℝ) - m)) by
        rw [← Real.exp_add]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith)
  tfae_finish

end MarkovMixingPart4

end Papers.arxiv_2210_00355
