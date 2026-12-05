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

public import Papers.arxiv_2207_02078.FixedLevelRSG

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stochastic Coin Counterexamples for Fixed-Level RSG (`theorem::subgradientfixed`)

Sharpness counterexamples showing why the multi-stage stochastic claim of
`theorem::subgradientfixed` (`arXiv:2207.02078v1`, Section 4.1 and Appendix A.2) fails under the
un-enlarged iteration count `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`:

1. **Product fair-coin space (`CoinSpace`, `fairCoin`, `coinProb`)**: filtered i.i.d. Bernoulli
   subgradient oracle `gEst` satisfying every standing assumption of Section 4.1 (`K_dom = [0, ε₀]`,
   `F = id`, `G = 1`, `V = 1`, `ρ = rhoEps F K_dom 1 = 1`, finite `BEps`, conditional subgradient
   unbiasedness, and conditional second-moment bound `2 = G ^ 2 + V ^ 2`).
2. **0-indexed and 1-indexed counterexamples**: `not_theorem_subgradientfixed_zero_idx` (with
   `α = 2, t = 8, K = 13, ε₀ = 8192, ε = 1`, exceeding `3 * ε > 2 * ε`) and
   `not_theorem_subgradientfixed_one_idx` (matching Algorithm 1 `rsgFixedLoopOneIdx` with
   `α = 3, t = 18, K = 14, ε₀ = 3 ^ 14, ε = 1`, exceeding `2 * ε`).
3. **Appendix A.2 Jensen counterexample**: `not_appendix_jensen_step_det` isolates the reversed
   Jensen step `(E[‖xPrev - p‖]) ^ 2 ≥ E[‖xPrev - p‖ ^ 2]` on `(Bool, fairCoin)`.

## Main declarations

- `Papers.arxiv_2207_02078.CoinSpace`,
  `Papers.arxiv_2207_02078.fairCoin`,
  `Papers.arxiv_2207_02078.coinProb`,
  `Papers.arxiv_2207_02078.not_theorem_subgradientfixed_zero_idx_id`,
  `Papers.arxiv_2207_02078.not_theorem_subgradientfixed_zero_idx`,
  `Papers.arxiv_2207_02078.not_theorem_subgradientfixed_one_idx`,
  `Papers.arxiv_2207_02078.not_appendix_jensen_step_det`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 4.1 (`\label{theorem::subgradientfixed}`, lines 364–366):
  `not_theorem_subgradientfixed_zero_idx_id`, `not_theorem_subgradientfixed_zero_idx`,
  `not_theorem_subgradientfixed_one_idx`.
- Appendix A.2 (lines 781–790): `not_appendix_jensen_step_det`.

## Formalization Notes

- Section 4.1 & Appendix A.2 (lines 781–790): on
  `CoinSpace N`, `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2` leaves expected optimality gap `> 3 * ε`
  (0-indexed) and `> 2 * ε` (1-indexed), pinpointing the unconditioned `x_{k-1} ∉ S_ε` expectation
  and reversed Jensen inequality `(E[‖w - w†‖]) ^ 2` vs `E[‖w - w†‖ ^ 2]`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2207_02078

section Theorem41Counterexamples

/-- Sample space of `N` independent fair coin flips for the Section 4.1 counterexamples. -/
abbrev CoinSpace (N : ℕ) := Fin N → Bool

/-- Fair Bernoulli measure `uniformOn univ` on `Bool`. -/
noncomputable def fairCoin : Measure Bool := uniformOn (Set.univ : Set Bool)

/-- Product fair-coin probability measure on `CoinSpace N`. -/
noncomputable def coinProb (N : ℕ) : Measure (CoinSpace N) := Measure.pi fun _ : Fin N ↦ fairCoin

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin :=
  isProbabilityMeasure_uniformOn finite_univ univ_nonempty

private instance instIsProbabilityMeasureCoinProb (N : ℕ) : IsProbabilityMeasure (coinProb N) :=
  Measure.pi.instIsProbabilityMeasure _

private def coinFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (CoinSpace N)) where
  seq s := MeasurableSpace.comap
    (fun (ω : CoinSpace N) (j : {j : Fin N // j.1 < s}) ↦ ω j.1) inferInstance
  mono' s₁ s₂ hs := by
    let proj : (∀ _ : {j : Fin N // j.1 < s₂}, Bool) → (∀ _ : {j : Fin N // j.1 < s₁}, Bool) :=
      fun x j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hs⟩
    have hproj : Measurable proj := Measurable.of_eval fun j ↦ measurable_pi_apply _
    exact (hproj.comp (comap_measurable
      (fun (ω : CoinSpace N) (j : {j : Fin N // j.1 < s₂}) ↦ ω j.1))).comap_le
  le' _ := (Measurable.of_eval fun j ↦ measurable_pi_apply j.1).comap_le

private def coinFlip {N : ℕ} (m : Fin N) (ω : CoinSpace N) : CoinSpace N :=
  fun j ↦ if j = m then !ω m else ω j

private lemma measurePreserving_coinFlip {N : ℕ} (m : Fin N) :
    MeasurePreserving (coinFlip m) (coinProb N) (coinProb N) := by
  have hfun : coinFlip m = fun ω i ↦ (if i = m then Bool.not else id) (ω i) := by
    ext ω i; dsimp [coinFlip]; split_ifs with h <;> simp [h]
  rw [hfun]
  refine measurePreserving_pi (fun _ : Fin N ↦ fairCoin) (fun _ : Fin N ↦ fairCoin) fun i ↦ ?_
  by_cases hi : i = m
  · simp only [hi, ↓reduceIte]
    refine ⟨Measurable.of_discrete, ?_⟩
    exact Equiv.map_uniformOn_univ ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  · simp only [hi, ↓reduceIte]
    exact MeasurePreserving.id fairCoin

private def coinOracle (N t : ℕ) (k s : ℕ) (_ : ℝ) (ω : CoinSpace N) : ℝ :=
  if h : k * t + s < N then if ω ⟨k * t + s, h⟩ then (2 : ℝ) else 0 else 1

private lemma coinOracle_nonneg (N t k s : ℕ) (x : ℝ) (ω : CoinSpace N) :
    0 ≤ coinOracle N t k s x ω := by
  dsimp only [coinOracle]; split_ifs <;> norm_num

private lemma coinOracle_le_two (N t k s : ℕ) (x : ℝ) (ω : CoinSpace N) :
    ‖coinOracle N t k s x ω‖ ≤ 2 := by
  dsimp only [coinOracle]; split_ifs <;> norm_num

private lemma coinOracle_measurable (N t k s : ℕ) (x : ℝ) :
    Measurable[coinFiltration N (k * t + s + 1)] (coinOracle N t k s x) := by
  have hdef : coinOracle N t k s x =
      fun ω ↦ if h : k * t + s < N then if ω ⟨k * t + s, h⟩ then (2 : ℝ) else 0 else 1 := rfl
  rw [hdef]
  split_ifs with h
  · let idx : {j : Fin N // j.1 < k * t + s + 1} := ⟨⟨k * t + s, h⟩, Nat.lt_succ_self _⟩
    have hcoord : Measurable[coinFiltration N (k * t + s + 1)]
        (fun ω : CoinSpace N ↦ ω ⟨k * t + s, h⟩) :=
      (measurable_pi_apply idx).comp (comap_measurable
        (fun (ω : CoinSpace N) (j : {j : Fin N // j.1 < k * t + s + 1}) ↦ ω j.1))
    exact Measurable.ite (measurableSet_eq_fun hcoord measurable_const)
      measurable_const measurable_const
  · exact measurable_const

private lemma integrable_coinProb (N : ℕ) {f : CoinSpace N → ℝ} (hf : Measurable f) :
    Integrable f (coinProb N) := by
  let B : ℝ := ∑ ω : CoinSpace N, ‖f ω‖
  refine Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω)

private lemma coinOracle_condExp_one (N t k s : ℕ) (hkt : k * t + s < N) :
    (coinProb N)[fun ω ↦ coinOracle N t k s 0 ω | coinFiltration N (k * t + s)] =ᵐ[coinProb N]
      fun _ ↦ (1 : ℝ) := by
  let P := coinProb N
  let mIdx : Fin N := ⟨k * t + s, hkt⟩
  have hm_le : coinFiltration N (k * t + s) ≤ MeasurableSpace.pi := (coinFiltration N).le _
  have hmp := measurePreserving_coinFlip mIdx
  have hmeas0 : Measurable (fun ω ↦ coinOracle N t k s 0 ω) :=
    (coinOracle_measurable N t k s 0).mono ((coinFiltration N).le _) le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le (integrable_coinProb N hmeas0)
    (fun _ _ _ ↦ integrableOn_const (measure_ne_top P _)) (fun A hAm _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hpre : coinFlip mIdx ⁻¹' A = A := by
    rcases hAm with ⟨T, _, rfl⟩
    ext ω; simp only [mem_preimage]
    have hfn : (fun j : {j : Fin N // j.1 < k * t + s} ↦ coinFlip mIdx ω j.1) =
        fun j ↦ ω j.1 := by
      ext ⟨j, hj⟩; exact ite_eq_right fun h ↦ absurd (congrArg Fin.val h) (by dsimp [mIdx]; omega)
    rw [hfn]
  have hA_meas : MeasurableSet A := hm_le A hAm
  have hfg_on : IntegrableOn (fun ω' ↦ coinOracle N t k s 0 ω') A P :=
    (integrable_coinProb N hmeas0).integrableOn
  have hflip_on : IntegrableOn (fun ω' ↦ coinOracle N t k s 0 (coinFlip mIdx ω')) A P :=
    (integrable_coinProb N (hmeas0.comp hmp.measurable)).integrableOn
  have hcomp_eq : ∫ ω in A, coinOracle N t k s 0 ω ∂P =
      ∫ ω in A, coinOracle N t k s 0 (coinFlip mIdx ω) ∂P := by
    rw [← integral_indicator hA_meas, ← integral_indicator hA_meas]
    calc ∫ ω, A.indicator (fun ω' ↦ coinOracle N t k s 0 ω') ω ∂P
        = ∫ ω, A.indicator (fun ω' ↦ coinOracle N t k s 0 ω') ω ∂(P.map (coinFlip mIdx)) := by
          rw [hmp.map_eq]
      _ = ∫ ω, A.indicator (fun ω' ↦ coinOracle N t k s 0 ω') (coinFlip mIdx ω) ∂P :=
          integral_map hmp.measurable.aemeasurable (hmeas0.indicator hA_meas).aestronglyMeasurable
      _ = ∫ ω, A.indicator (fun ω' ↦ coinOracle N t k s 0 (coinFlip mIdx ω')) ω ∂P := by
          congr 1; ext ω; by_cases hω : ω ∈ A
          · have hω' : coinFlip mIdx ω ∈ A := by rwa [← hpre] at hω
            simp [hω, hω']
          · have hω' : coinFlip mIdx ω ∉ A := by rwa [← hpre] at hω
            simp [hω, hω']
  have hsum2 : 2 * ∫ ω in A, coinOracle N t k s 0 ω ∂P = 2 * P.real A := by
    calc 2 * ∫ ω in A, coinOracle N t k s 0 ω ∂P
        = ∫ ω in A, coinOracle N t k s 0 ω ∂P +
            ∫ ω in A, coinOracle N t k s 0 (coinFlip mIdx ω) ∂P := by
          rw [← hcomp_eq]; ring
      _ = ∫ ω in A, (coinOracle N t k s 0 ω + coinOracle N t k s 0 (coinFlip mIdx ω)) ∂P := by
          rw [← integral_add hfg_on hflip_on]
      _ = ∫ _ in A, (2 : ℝ) ∂P := by
          congr 1; ext ω; simp only [coinOracle, hkt, ↓reduceDIte, coinFlip, mIdx, ↓reduceIte]
          cases ω ⟨k * t + s, hkt⟩ <;> simp
      _ = 2 * P.real A := by rw [setIntegral_const, smul_eq_mul]; ring
  rw [setIntegral_const, smul_eq_mul, mul_one]; linarith

private lemma coinOracle_condExp_sq_two (N t k s : ℕ) (hkt : k * t + s < N) :
    (coinProb N)[fun ω ↦ ‖coinOracle N t k s 0 ω‖ ^ 2 | coinFiltration N (k * t + s)] =ᵐ[coinProb N]
      fun _ ↦ (2 : ℝ) := by
  let P := coinProb N
  let mIdx : Fin N := ⟨k * t + s, hkt⟩
  have hm_le : coinFiltration N (k * t + s) ≤ MeasurableSpace.pi := (coinFiltration N).le _
  have hmp := measurePreserving_coinFlip mIdx
  have hmeas_sq : Measurable (fun ω : CoinSpace N ↦ ‖coinOracle N t k s 0 ω‖ ^ 2) :=
    ((coinOracle_measurable N t k s 0).mono ((coinFiltration N).le _) le_rfl).norm.pow_const 2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le (integrable_coinProb N hmeas_sq)
    (fun _ _ _ ↦ integrableOn_const (measure_ne_top P _)) (fun A hAm _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hpre : coinFlip mIdx ⁻¹' A = A := by
    rcases hAm with ⟨T, _, rfl⟩
    ext ω; simp only [mem_preimage]
    have hfn : (fun j : {j : Fin N // j.1 < k * t + s} ↦ coinFlip mIdx ω j.1) =
        fun j ↦ ω j.1 := by
      ext ⟨j, hj⟩; exact ite_eq_right fun h ↦ absurd (congrArg Fin.val h) (by dsimp [mIdx]; omega)
    rw [hfn]
  have hA_meas : MeasurableSet A := hm_le A hAm
  have hfg_on : IntegrableOn (fun ω' ↦ ‖coinOracle N t k s 0 ω'‖ ^ 2) A P :=
    (integrable_coinProb N hmeas_sq).integrableOn
  have hflip_on : IntegrableOn (fun ω' ↦ ‖coinOracle N t k s 0 (coinFlip mIdx ω')‖ ^ 2) A P :=
    (integrable_coinProb N (hmeas_sq.comp hmp.measurable)).integrableOn
  have hcomp_eq : ∫ ω in A, ‖coinOracle N t k s 0 ω‖ ^ 2 ∂P =
      ∫ ω in A, ‖coinOracle N t k s 0 (coinFlip mIdx ω)‖ ^ 2 ∂P := by
    rw [← integral_indicator hA_meas, ← integral_indicator hA_meas]
    calc ∫ ω, A.indicator (fun ω' ↦ ‖coinOracle N t k s 0 ω'‖ ^ 2) ω ∂P
        = ∫ ω, A.indicator (fun ω' ↦ ‖coinOracle N t k s 0 ω'‖ ^ 2) ω ∂(P.map (coinFlip mIdx)) := by
          rw [hmp.map_eq]
      _ = ∫ ω, A.indicator (fun ω' ↦ ‖coinOracle N t k s 0 ω'‖ ^ 2) (coinFlip mIdx ω) ∂P :=
          integral_map hmp.measurable.aemeasurable (hmeas_sq.indicator hA_meas).aestronglyMeasurable
      _ = ∫ ω, A.indicator (fun ω' ↦ ‖coinOracle N t k s 0 (coinFlip mIdx ω')‖ ^ 2) ω ∂P := by
          congr 1; ext ω; by_cases hω : ω ∈ A
          · have hω' : coinFlip mIdx ω ∈ A := by rwa [← hpre] at hω
            simp [hω, hω']
          · have hω' : coinFlip mIdx ω ∉ A := by rwa [← hpre] at hω
            simp [hω, hω']
  have hsum4 : 2 * ∫ ω in A, ‖coinOracle N t k s 0 ω‖ ^ 2 ∂P = 4 * P.real A := by
    calc 2 * ∫ ω in A, ‖coinOracle N t k s 0 ω‖ ^ 2 ∂P
        = ∫ ω in A, ‖coinOracle N t k s 0 ω‖ ^ 2 ∂P +
            ∫ ω in A, ‖coinOracle N t k s 0 (coinFlip mIdx ω)‖ ^ 2 ∂P := by
          rw [← hcomp_eq]; ring
      _ = ∫ ω in A, (‖coinOracle N t k s 0 ω‖ ^ 2 +
            ‖coinOracle N t k s 0 (coinFlip mIdx ω)‖ ^ 2) ∂P := by
          rw [← integral_add hfg_on hflip_on]
      _ = ∫ _ in A, (4 : ℝ) ∂P := by
          congr 1; ext ω; simp only [coinOracle, hkt, ↓reduceDIte, coinFlip, mIdx, ↓reduceIte]
          cases ω ⟨k * t + s, hkt⟩ <;> norm_num
      _ = 4 * P.real A := by rw [setIntegral_const, smul_eq_mul]; ring
  rw [setIntegral_const, smul_eq_mul]; linarith

private lemma sgStep_Icc_ge_sub {ε₀ : ℝ} (hne : (Set.Icc (0 : ℝ) ε₀).Nonempty)
    (hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀)) (hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀))
    {η g y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) ε₀) (hηg : 0 ≤ η * g) :
    y - η * g ≤ sgStep (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η g y := by
  set p := sgStep (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η g y
  have hinner := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (y - η • g)
    (show ε₀ ∈ Set.Icc (0 : ℝ) ε₀ from ⟨hy.1.trans hy.2, le_rfl⟩)
  change ⟪(y - η * g) - p, ε₀ - p⟫_ℝ ≤ 0 at hinner
  simp only [RCLike.inner_apply, conj_trivial] at hinner
  by_contra hlt; push Not at hlt
  have hpos1 : 0 < (y - η * g) - p := sub_pos.mpr hlt
  have hpos2 : 0 < ε₀ - p := by linarith [hy.2]
  linarith [mul_pos hpos2 hpos1]

private lemma rhoEps_id_Icc_one {ε₀ : ℝ} (hε₀ : 1 < ε₀) :
    rhoEps (id : ℝ → ℝ) (Set.Icc (0 : ℝ) ε₀) 1 = 1 := by
  let K := Set.Icc (0 : ℝ) ε₀
  have hopt_val : optVal (id : ℝ → ℝ) K = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩ ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩)
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩⟩ (forall_mem_image.mpr fun _ hx ↦ hx.1))
  have hlvl_eq : levelSet (id : ℝ → ℝ) K 1 = {1} := by
    ext x; simp only [mem_levelSet_iff, hopt_val, sub_zero, id_eq, mem_singleton_iff, K]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨⟨zero_le_one, hε₀.le⟩, rfl⟩⟩
  have hcone : Optimization.normalCone K 1 = {0} := by
    ext v; simp only [Optimization.mem_normalCone_iff, mem_singleton_iff, K]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ⟨⟨zero_le_one, hε₀.le⟩, fun z _ ↦ by simp [hv]⟩⟩
    have h0 := hv.2 0 ⟨le_rfl, by linarith⟩
    have h1 := hv.2 ε₀ ⟨by linarith, le_rfl⟩
    simp only [RCLike.inner_apply, conj_trivial] at h0 h1
    nlinarith [show 0 < ε₀ - 1 by linarith]
  have hsub : subdiff (id : ℝ → ℝ) 1 = {1} := by
    ext g; simp only [mem_subdiff_iff, id_eq, mem_singleton_iff, RCLike.inner_apply, conj_trivial]
    refine ⟨fun hg ↦ ?_, fun hg y ↦ by subst hg; linarith⟩
    have h0 := hg 0; have h2 := hg 2
    linarith
  have hres : firstOrderResidual (id : ℝ → ℝ) K 1 = 1 := by
    rw [firstOrderResidual_def, hsub, hcone]
    have hset : {r : ℝ | ∃ g ∈ ({1} : Set ℝ), ∃ v ∈ ({0} : Set ℝ), r = ‖g + v‖} = {1} := by
      ext r; simp
    rw [hset, csInf_singleton]
  rw [rhoEps_def, hlvl_eq, image_singleton, hres, csInf_singleton]

private def badCoinEvent (N t : ℕ) : Set (CoinSpace N) :=
  {ω : CoinSpace N | ∀ j : Fin N, j.1 < t → ω j = false}

private lemma badCoinEvent_eq_pi (N t : ℕ) :
    badCoinEvent N t = Set.univ.pi fun j : Fin N ↦
      if j.1 < t then ({false} : Set Bool) else Set.univ := by
  ext ω
  simp only [badCoinEvent, Set.mem_ofPred_eq, Set.mem_univ_pi]
  refine forall_congr' fun j ↦ ?_
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma measurableSet_badCoinEvent (N t : ℕ) : MeasurableSet (badCoinEvent N t) := by
  rw [badCoinEvent_eq_pi]
  exact MeasurableSet.univ_pi fun j ↦ by split_ifs <;> simp

private lemma measurableSet_badCoinEvent_filtration {N t r : ℕ} (htr : t ≤ r) :
    MeasurableSet[coinFiltration N r] (badCoinEvent N t) := by
  let S : Set (∀ j : {j : Fin N // j.1 < r}, Bool) := Set.univ.pi fun j ↦
    if j.1.1 < t then ({false} : Set Bool) else Set.univ
  refine ⟨S, MeasurableSet.univ_pi fun j ↦ by split_ifs <;> simp, ?_⟩
  ext ω; simp only [mem_preimage, S, Set.mem_univ_pi, badCoinEvent, mem_ofPred_eq]
  exact ⟨fun h j hj ↦ by simpa [hj] using h ⟨j, lt_of_lt_of_le hj htr⟩,
    fun h j ↦ by split_ifs with hlt <;> [exact h j.1 hlt; trivial]⟩

private lemma coinProb_real_badCoinEvent {N t : ℕ} (htN : t ≤ N) :
    (coinProb N).real (badCoinEvent N t) = (1 / 2 : ℝ) ^ t := by
  rw [Measure.real, coinProb, badCoinEvent_eq_pi, Measure.pi_pi]
  have hsingle : fairCoin {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [fairCoin, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]; simp
  have hprod : ∏ j : Fin N, fairCoin (if j.1 < t then {false} else Set.univ) =
      ∏ _ ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t), (2 : ℝ≥0∞)⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N ↦ j.1 < t)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t),
        fairCoin (if j.1 < t then {false} else Set.univ) =
        ∏ _ ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t), (2 : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2, hsingle]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < t),
        fairCoin (if j.1 < t then {false} else Set.univ) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hnot : ¬ j.1 < t := (Finset.mem_filter.mp hj).2
        simp only [hnot, ↓reduceIte, measure_univ]
    rw [h1, h2, mul_one]
  have hcard : (Finset.univ.filter (fun j : Fin N ↦ j.1 < t)).card = t := by
    rw [show Finset.univ.filter (fun j : Fin N ↦ j.1 < t) =
        Finset.image (fun j : Fin t ↦ ⟨j.1, lt_of_lt_of_le j.2 htN⟩) Finset.univ by
      ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.2⟩]
    rw [Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp hab),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod, Finset.prod_const, hcard, ENNReal.toReal_pow]
  norm_num

private lemma badCoin_traj_stage_zero {N t : ℕ} {ε₀ η : ℝ} (hε₀ : 0 ≤ ε₀)
    (hne : (Set.Icc (0 : ℝ) ε₀).Nonempty) (hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀))
    (hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)) (htN : t ≤ N) {ω : CoinSpace N}
    (hω : ω ∈ badCoinEvent N t) :
    ∀ s ≤ t, sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t 0)
      (fun _ ↦ ε₀) s ω = ε₀ := by
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    have hst : s < t := Nat.lt_of_succ_le hs
    have ih' := ih (Nat.le_of_succ_le hs)
    have hltN : 0 * t + s < N := by omega
    have hfalse : ω ⟨0 * t + s, hltN⟩ = false := hω ⟨0 * t + s, hltN⟩ (by simpa using hst)
    rw [sgTrajectory_succ, ih']
    simp only [coinOracle, hltN, ↓reduceDIte, hfalse, Bool.false_eq_true, ↓reduceIte,
      sgStep_def, smul_zero, sub_zero]
    exact GameTheory.hilbertProjection_eq_self hne hcomp hconv ⟨hε₀, le_rfl⟩

private lemma coin_stage_lower_bound {N t : ℕ} {ε₀ η : ℝ} (hη : 0 < η)
    (hne : (Set.Icc (0 : ℝ) ε₀).Nonempty) (hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀))
    (hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)) (ht_pos : 0 < t) {k : ℕ} (hk1 : 1 ≤ k)
    (hktN : (k + 1) * t ≤ N) {xStart : CoinSpace N → ℝ}
    (hxStart_mem : ∀ ω, xStart ω ∈ Set.Icc (0 : ℝ) ε₀) (hxStart_meas : Measurable xStart) :
    (∫ ω in badCoinEvent N t, xStart ω ∂(coinProb N) -
        η * (((t - 1 : ℕ) : ℝ) / 2) * (coinProb N).real (badCoinEvent N t) ≤
      ∫ ω in badCoinEvent N t, sgAvg (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t k)
        xStart t ω ∂(coinProb N)) ∧
    (∫ ω in badCoinEvent N t, xStart ω ∂(coinProb N) -
        η * (((t + 1 : ℕ) : ℝ) / 2) * (coinProb N).real (badCoinEvent N t) ≤
      ∫ ω in badCoinEvent N t, sgAvgOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η
        (coinOracle N t k) xStart t ω ∂(coinProb N)) := by
  let P := coinProb N
  let E₀ := badCoinEvent N t
  let traj := sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t k) xStart
  have htraj_pt : ∀ s ω, xStart ω - η * ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω ≤
      traj s ω := by
    intro s ω; induction s with
    | zero => simp [traj]
    | succ s ih =>
      have hge := sgStep_Icc_ge_sub hne hcomp hconv (sgTrajectory_mem hne hcomp hconv η
        (coinOracle N t k) hxStart_mem s ω) (g := coinOracle N t k s 0 ω) (η := η)
        (mul_nonneg hη.le (coinOracle_nonneg N t k s 0 ω))
      have hstep : traj (s + 1) ω = sgStep (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η
          (coinOracle N t k s 0 ω) (traj s ω) := rfl
      rw [hstep, Finset.sum_range_succ]; linarith
  have hE₀_meas : MeasurableSet E₀ := measurableSet_badCoinEvent N t
  have hg_intE : ∀ j < t, ∫ ω in E₀, coinOracle N t k j 0 ω ∂P = P.real E₀ := by
    intro j hj
    have hkj : k * t + j < N := by nlinarith
    have hE₀_filt : MeasurableSet[coinFiltration N (k * t + j)] E₀ :=
      measurableSet_badCoinEvent_filtration (by nlinarith)
    have hint_f : Integrable (fun ω ↦ coinOracle N t k j 0 ω) P :=
      integrable_coinProb N
        ((coinOracle_measurable N t k j 0).mono ((coinFiltration N).le _) le_rfl)
    calc ∫ ω in E₀, coinOracle N t k j 0 ω ∂P
        = ∫ ω in E₀, P[fun ω' ↦ coinOracle N t k j 0 ω' | coinFiltration N (k * t + j)] ω ∂P :=
          (setIntegral_condExp ((coinFiltration N).le _) hint_f hE₀_filt).symm
      _ = ∫ _ in E₀, (1 : ℝ) ∂P := setIntegral_congr_ae hE₀_meas
          (Filter.Eventually.mono (coinOracle_condExp_one N t k j hkj) fun _ h _ ↦ h)
      _ = P.real E₀ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hsum_int : ∀ R : Finset ℕ, (∀ s ∈ R, s ≤ t) →
      ∫ ω in E₀, (∑ s ∈ R, ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω) ∂P =
        ((∑ s ∈ R, (s : ℝ)) * P.real E₀) := by
    intro R hR
    have hpair : ∀ s ∈ R, ∫ ω in E₀, (∑ j ∈ Finset.range s, coinOracle N t k j 0 ω) ∂P =
        (s : ℝ) * P.real E₀ := fun s hs ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (integrable_coinProb N
        ((coinOracle_measurable N t k j 0).mono ((coinFiltration N).le _) le_rfl)).integrableOn]
      have hjs : ∑ j ∈ Finset.range s, ∫ ω in E₀, coinOracle N t k j 0 ω ∂P =
          ∑ _ ∈ Finset.range s, P.real E₀ := Finset.sum_congr rfl fun j hj ↦
        hg_intE j (lt_of_lt_of_le (Finset.mem_range.mp hj) (hR s hs))
      rw [hjs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ (integrable_finsetSum (Finset.range s)
      fun j _ ↦ integrable_coinProb N ((coinOracle_measurable N t k j 0).mono
        ((coinFiltration N).le _) le_rfl)).integrableOn,
      Finset.sum_congr rfl hpair, ← Finset.sum_mul]
  have hxStart_int : Integrable (fun ω ↦ xStart ω) (P.restrict E₀) :=
    (integrable_coinProb N hxStart_meas).integrableOn
  have hmeas_traj : ∀ s, Measurable (traj s) := fun s ↦ by
    induction s with
    | zero => exact hxStart_meas
    | succ s ih =>
      exact (GameTheory.continuous_hilbertProjection _ _ _ _).measurable.comp
        (ih.sub (measurable_const.mul ((coinOracle_measurable N t k s 0).mono
          ((coinFiltration N).le _) le_rfl)))
  have hsum_range : (∑ s ∈ Finset.range t, (s : ℝ)) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * ∑ s ∈ Finset.range t, s = t * (t - 1) := by
      simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two t
    have hsub : 1 ≤ t := ht_pos
    have hnat' : (2 : ℝ) * ((∑ s ∈ Finset.range t, s : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [hsub] at hnat' ⊢; linarith
  have hsum_ico : (∑ s ∈ Finset.Ico 1 (t + 1), (s : ℝ)) =
      (t : ℝ) * ((t + 1 : ℕ) : ℝ) / 2 := by
    have h1 : (∑ s ∈ Finset.Ico 1 (t + 1), s) = ∑ s ∈ Finset.range (t + 1), s := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left 1 t)]; simp
    have hnat : 2 * ∑ s ∈ Finset.Ico 1 (t + 1), s = t * (t + 1) := by
      rw [h1]; simpa [Nat.add_sub_cancel, Nat.mul_comm] using Finset.sum_range_id_mul_two (t + 1)
    have hnat' : (2 : ℝ) * ((∑ s ∈ Finset.Ico 1 (t + 1), s : ℕ) : ℝ) =
        ((t * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hnat' ⊢; linarith
  have havg_meas0 : Measurable (sgAvg (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η
      (coinOracle N t k) xStart t) := by
    have hfun : sgAvg (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t k) xStart t =
        fun ω ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, traj s ω := by
      ext ω; rw [sgAvg_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
    rw [hfun]; exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hmeas_traj s)
  have havg_meas1 : Measurable (sgAvgOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η
      (coinOracle N t k) xStart t) := by
    have hfun : sgAvgOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t k) xStart t =
        fun ω ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Ico 1 (t + 1), traj s ω := by
      ext ω; rw [sgAvgOneIdx_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
    rw [hfun]; exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hmeas_traj s)
  have ht_pos_r : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  constructor
  · have hpt : ∀ ω, xStart ω - (η * (t : ℝ)⁻¹) * ∑ s ∈ Finset.range t,
        ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω ≤
        sgAvg (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t k) xStart t ω := fun ω ↦ by
      rw [sgAvg_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
      have h1 : (t : ℝ) * xStart ω - η * ∑ s ∈ Finset.range t, ∑ j ∈ Finset.range s,
          coinOracle N t k j 0 ω ≤ ∑ s ∈ Finset.range t, traj s ω := by
        calc (t : ℝ) * xStart ω - η * ∑ s ∈ Finset.range t, ∑ j ∈ Finset.range s,
              coinOracle N t k j 0 ω
            = ∑ s ∈ Finset.range t, (xStart ω - η * ∑ j ∈ Finset.range s,
                coinOracle N t k j 0 ω) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                Finset.mul_sum]
          _ ≤ ∑ s ∈ Finset.range t, traj s ω := Finset.sum_le_sum fun s _ ↦ htraj_pt s ω
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos_r.le)
      have heq : (t : ℝ)⁻¹ * ((t : ℝ) * xStart ω - η * ∑ s ∈ Finset.range t,
          ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω) =
          xStart ω - (η * (t : ℝ)⁻¹) * ∑ s ∈ Finset.range t,
            ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω := by
        field_simp [ht_pos_r.ne']
      rwa [heq] at hmul
    have hint_g := integrable_finsetSum (Finset.range t) fun s _ ↦
      integrable_finsetSum (Finset.range s) fun j _ ↦
        integrable_coinProb N ((coinOracle_measurable N t k j 0).mono
          ((coinFiltration N).le _) le_rfl)
    have hle := integral_mono (hxStart_int.sub (hint_g.integrableOn.const_mul _))
      (integrable_coinProb N havg_meas0).integrableOn hpt
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hxStart_int (hint_g.integrableOn.const_mul _), integral_const_mul,
      hsum_int (Finset.range t) fun s hs ↦ (Finset.mem_range.mp hs).le, hsum_range] at hle
    have heq : (η * (t : ℝ)⁻¹) * ((t : ℝ) * ((t - 1 : ℕ) : ℝ) / 2 * P.real E₀) =
        η * (((t - 1 : ℕ) : ℝ) / 2) * P.real E₀ := by field_simp [ht_pos_r.ne']
    rwa [heq] at hle
  · have hpt : ∀ ω, xStart ω - (η * (t : ℝ)⁻¹) * ∑ s ∈ Finset.Ico 1 (t + 1),
        ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω ≤
        sgAvgOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv η (coinOracle N t k) xStart t ω :=
      fun ω ↦ by
        rw [sgAvgOneIdx_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
        have h1 : (t : ℝ) * xStart ω - η * ∑ s ∈ Finset.Ico 1 (t + 1), ∑ j ∈ Finset.range s,
            coinOracle N t k j 0 ω ≤ ∑ s ∈ Finset.Ico 1 (t + 1), traj s ω := by
          calc (t : ℝ) * xStart ω - η * ∑ s ∈ Finset.Ico 1 (t + 1), ∑ j ∈ Finset.range s,
                coinOracle N t k j 0 ω
              = ∑ s ∈ Finset.Ico 1 (t + 1), (xStart ω - η * ∑ j ∈ Finset.range s,
                  coinOracle N t k j 0 ω) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
                  Nat.add_sub_cancel, nsmul_eq_mul, Finset.mul_sum]
            _ ≤ ∑ s ∈ Finset.Ico 1 (t + 1), traj s ω := Finset.sum_le_sum fun s _ ↦ htraj_pt s ω
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos_r.le)
        have heq : (t : ℝ)⁻¹ * ((t : ℝ) * xStart ω - η * ∑ s ∈ Finset.Ico 1 (t + 1),
            ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω) =
            xStart ω - (η * (t : ℝ)⁻¹) * ∑ s ∈ Finset.Ico 1 (t + 1),
              ∑ j ∈ Finset.range s, coinOracle N t k j 0 ω := by
          field_simp [ht_pos_r.ne']
        rwa [heq] at hmul
    have hint_g := integrable_finsetSum (Finset.Ico 1 (t + 1)) fun s _ ↦
      integrable_finsetSum (Finset.range s) fun j _ ↦
        integrable_coinProb N ((coinOracle_measurable N t k j 0).mono
          ((coinFiltration N).le _) le_rfl)
    have hle := integral_mono (hxStart_int.sub (hint_g.integrableOn.const_mul _))
      (integrable_coinProb N havg_meas1).integrableOn hpt
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hxStart_int (hint_g.integrableOn.const_mul _), integral_const_mul,
      hsum_int (Finset.Ico 1 (t + 1)) fun s hs ↦ Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2,
      hsum_ico] at hle
    have heq : (η * (t : ℝ)⁻¹) * ((t : ℝ) * ((t + 1 : ℕ) : ℝ) / 2 * P.real E₀) =
        η * (((t + 1 : ℕ) : ℝ) / 2) * P.real E₀ := by field_simp [ht_pos_r.ne']
    rwa [heq] at hle

private lemma coin_loop_badEvent_lower (t K : ℕ) (ht_pos : 0 < t) (hK_pos : 1 ≤ K)
    {α ε₀ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hne : (Set.Icc (0 : ℝ) ε₀).Nonempty) (hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀))
    (hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)) :
    let N := K * t
    ∀ k, 1 ≤ k → k ≤ K →
      ((1 / 2 : ℝ) ^ t * (ε₀ - (((t - 1 : ℕ) : ℝ) / 2) *
          ∑ j ∈ Finset.Ico 1 k, rsgStepSize ε₀ α 1 1 j) ≤
        ∫ ω in badCoinEvent N t, rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
          (coinOracle N t) (fun _ ↦ ε₀) t k ω ∂(coinProb N)) ∧
      ((1 / 2 : ℝ) ^ t * (ε₀ - (((t + 1 : ℕ) : ℝ) / 2) *
          ∑ j ∈ Finset.Ico 1 k, rsgStepSize ε₀ α 1 1 j) ≤
        ∫ ω in badCoinEvent N t, rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
          (coinOracle N t) (fun _ ↦ ε₀) t k ω ∂(coinProb N)) := by
  intro N
  have htN : t ≤ N := Nat.le_mul_of_pos_left t hK_pos
  have hP_E₀ : (coinProb N).real (badCoinEvent N t) = (1 / 2 : ℝ) ^ t :=
    coinProb_real_badCoinEvent htN
  have hmeas0 : ∀ k, Measurable (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
      (coinOracle N t) (fun _ ↦ ε₀) t k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hm_traj : ∀ s, Measurable (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
          (rsgStepSize ε₀ α 1 1 k) (coinOracle N t k)
          (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
            (fun _ ↦ ε₀) t k) s) := fun s ↦ by
        induction s with
        | zero => exact ih
        | succ s ihs =>
          exact (GameTheory.continuous_hilbertProjection _ _ _ _).measurable.comp
            (ihs.sub (measurable_const.mul ((coinOracle_measurable N t k s 0).mono
              ((coinFiltration N).le _) le_rfl)))
      have heq : rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
          (fun _ ↦ ε₀) t (k + 1) = fun ω ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
            sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv (rsgStepSize ε₀ α 1 1 k)
              (coinOracle N t k) (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
                (coinOracle N t) (fun _ ↦ ε₀) t k) s ω := by
        ext ω; rw [rsgFixedLoop_succ, sgAvg_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
      rw [heq]; exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hm_traj s)
  have hmeas1 : ∀ k, Measurable (rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
      (coinOracle N t) (fun _ ↦ ε₀) t k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hm_traj : ∀ s, Measurable (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
          (rsgStepSize ε₀ α 1 1 k) (coinOracle N t k)
          (rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
            (fun _ ↦ ε₀) t k) s) := fun s ↦ by
        induction s with
        | zero => exact ih
        | succ s ihs =>
          exact (GameTheory.continuous_hilbertProjection _ _ _ _).measurable.comp
            (ihs.sub (measurable_const.mul ((coinOracle_measurable N t k s 0).mono
              ((coinFiltration N).le _) le_rfl)))
      have heq : rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
          (coinOracle N t) (fun _ ↦ ε₀) t (k + 1) = fun ω ↦ (t : ℝ)⁻¹ *
            ∑ s ∈ Finset.Ico 1 (t + 1), sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
              (rsgStepSize ε₀ α 1 1 k) (coinOracle N t k)
              (rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
                (fun _ ↦ ε₀) t k) s ω := by
        ext ω
        rw [rsgFixedLoopOneIdx_succ, sgAvgOneIdx_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
      rw [heq]; exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hm_traj s)
  intro k hk1 hkK
  induction k with
  | zero => exact absurd hk1 (by omega)
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk1 with h1 | hk1'
    · obtain rfl : k = 0 := Nat.succ.inj h1.symm
      have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      have hx0 : rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
          (fun _ ↦ ε₀) t 0 = fun _ ↦ ε₀ := funext fun _ ↦ rfl
      have hx1 : rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
          (fun _ ↦ ε₀) t 0 = fun _ ↦ ε₀ := funext fun _ ↦ rfl
      have heq0 : Set.EqOn (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
          (coinOracle N t) (fun _ ↦ ε₀) t 1) (fun _ ↦ ε₀) (badCoinEvent N t) := fun ω hω ↦ by
        rw [rsgFixedLoop_succ, hx0, sgAvg_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
        have hs : ∑ s ∈ Finset.range t, sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
            (rsgStepSize ε₀ α 1 1 0) (coinOracle N t 0) (fun _ ↦ ε₀) s ω = (t : ℝ) * ε₀ := by
          calc ∑ s ∈ Finset.range t, _ = ∑ _ ∈ Finset.range t, ε₀ :=
                Finset.sum_congr rfl fun s hs ↦ badCoin_traj_stage_zero hε₀.le hne hcomp hconv htN
                  hω s (Finset.mem_range.mp hs).le
            _ = (t : ℝ) * ε₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hs, inv_mul_cancel_left₀ ht_r]
      have heq1 : Set.EqOn (rsgFixedLoopOneIdx (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ 1 1
          (coinOracle N t) (fun _ ↦ ε₀) t 1) (fun _ ↦ ε₀) (badCoinEvent N t) := fun ω hω ↦ by
        rw [rsgFixedLoopOneIdx_succ, hx1,
          sgAvgOneIdx_pos _ hne hcomp hconv _ _ _ ht_pos ω, smul_eq_mul]
        have hs : ∑ s ∈ Finset.Ico 1 (t + 1), sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
            (rsgStepSize ε₀ α 1 1 0) (coinOracle N t 0) (fun _ ↦ ε₀) s ω = (t : ℝ) * ε₀ := by
          calc ∑ s ∈ Finset.Ico 1 (t + 1), _ = ∑ _ ∈ Finset.Ico 1 (t + 1), ε₀ :=
                Finset.sum_congr rfl fun s hs ↦ badCoin_traj_stage_zero hε₀.le hne hcomp hconv htN
                  hω s (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2)
            _ = (t : ℝ) * ε₀ := by
                rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [hs, inv_mul_cancel_left₀ ht_r]
      simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
      rw [setIntegral_congr_fun (measurableSet_badCoinEvent N t) heq0,
        setIntegral_congr_fun (measurableSet_badCoinEvent N t) heq1,
        setIntegral_const, smul_eq_mul, hP_E₀, mul_comm]
      exact ⟨le_rfl, le_rfl⟩
    · have hk1_le : 1 ≤ k := Nat.lt_succ_iff.mp hk1'
      obtain ⟨ih0, ih1⟩ := ih hk1_le (Nat.le_of_succ_le hkK)
      have hη : 0 < rsgStepSize ε₀ α 1 1 k := rsgStepSize_pos hε₀ (by linarith) (by norm_num) k
      have hktN : (k + 1) * t ≤ N := Nat.mul_le_mul_right t hkK
      have hsum_step : ∑ j ∈ Finset.Ico 1 (k + 1), rsgStepSize ε₀ α 1 1 j =
          (∑ j ∈ Finset.Ico 1 k, rsgStepSize ε₀ α 1 1 j) + rsgStepSize ε₀ α 1 1 k :=
        Finset.sum_Ico_succ_top hk1_le _
      have hst0 := (coin_stage_lower_bound hη hne hcomp hconv ht_pos hk1_le hktN
        (rsgFixedLoop_mem hne hcomp hconv α ε₀ 1 1 (coinOracle N t) (fun _ ↦ ⟨hε₀.le, le_rfl⟩)
          t k) (hmeas0 k)).1
      have hst1 := (coin_stage_lower_bound hη hne hcomp hconv ht_pos hk1_le hktN
        (rsgFixedLoopOneIdx_mem hne hcomp hconv α ε₀ 1 1 (coinOracle N t)
          (fun _ ↦ ⟨hε₀.le, le_rfl⟩) t k) (hmeas1 k)).2
      rw [hP_E₀] at hst0 hst1
      simp only [rsgFixedLoop_succ, rsgFixedLoopOneIdx_succ, hsum_step]
      exact ⟨by linarith [hst0, ih0], by linarith [hst1, ih1]⟩

private lemma coin_oracle_assumptions (t K : ℕ) {α ε₀ : ℝ}
    (hne : (Set.Icc (0 : ℝ) ε₀).Nonempty) (hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀))
    (hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)) :
    let N := K * t
    let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (CoinSpace N)) := fun k ↦
      { seq := fun s ↦ coinFiltration N (k * t + s)
        mono' := fun _ _ hs ↦ (coinFiltration N).mono (Nat.add_le_add_left hs _)
        le' := fun s ↦ (coinFiltration N).le (k * t + s) }
    ∀ (xPrev : ℕ → CoinSpace N → ℝ), (∀ k ω, xPrev k ω ∈ Set.Icc (0 : ℝ) ε₀) →
      ∀ (k : ℕ), k < K → ∀ s < t,
      StronglyMeasurable[ℱ k (s + 1)] (fun ω ↦ coinOracle N t k s
        (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv (rsgStepSize ε₀ α 1 1 k)
          (coinOracle N t k) (xPrev k) s ω) ω) ∧
      MemLp (fun ω ↦ coinOracle N t k s
        (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv (rsgStepSize ε₀ α 1 1 k)
          (coinOracle N t k) (xPrev k) s ω) ω) 2 (coinProb N) ∧
      (∀ᵐ ω ∂coinProb N, (coinProb N)[fun ω' ↦ coinOracle N t k s
          (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv (rsgStepSize ε₀ α 1 1 k)
            (coinOracle N t k) (xPrev k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn id (Set.Icc (0 : ℝ) ε₀) (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
          (rsgStepSize ε₀ α 1 1 k) (coinOracle N t k) (xPrev k) s ω)) ∧
      (coinProb N)[fun ω' ↦ ‖coinOracle N t k s
          (sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv (rsgStepSize ε₀ α 1 1 k)
            (coinOracle N t k) (xPrev k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[coinProb N]
        fun _ ↦ (1 : ℝ) ^ 2 + 1 ^ 2 := by
  intro N ℱ xPrev hxPrev_mem k hk s hs
  have hkt : k * t + s < N := calc
    k * t + s < k * t + t := Nat.add_lt_add_left hs _
    _ = (k + 1) * t := by ring
    _ ≤ K * t := Nat.mul_le_mul_right t hk
  have hm0 : Measurable (coinOracle N t k s 0) :=
    (coinOracle_measurable N t k s 0).mono ((coinFiltration N).le _) le_rfl
  refine ⟨(coinOracle_measurable N t k s 0).stronglyMeasurable,
    MemLp.of_bound hm0.aestronglyMeasurable 2 (Eventually.of_forall (coinOracle_le_two N t k s 0)),
    ?_, ?_⟩
  · filter_upwards [coinOracle_condExp_one N t k s hkt] with ω hω
    rw [mem_subdiffOn_iff]
    refine ⟨sgTrajectory_mem hne hcomp hconv _ _ (hxPrev_mem k) s ω, fun y _ ↦ ?_⟩
    have hce : (coinProb N)[fun ω' ↦ coinOracle N t k s 0 ω' | ℱ k s] ω = (1 : ℝ) := hω
    change id _ + ⟪(coinProb N)[fun ω' ↦ coinOracle N t k s 0 ω' | ℱ k s] ω, y - _⟫_ℝ ≤ id y
    rw [hce]; simp
  · filter_upwards [coinOracle_condExp_sq_two N t k s hkt] with ω hω
    change (coinProb N)[fun ω' ↦ ‖coinOracle N t k s 0 ω'‖ ^ 2 | coinFiltration N (k * t + s)] ω ≤ _
    rw [hω]; norm_num

/-- **Explicit `F = id` stochastic coin counterexample to `theorem::subgradientfixed`**
(0-indexed averaging): with `H = ℝ`, `K_dom = [0, 8192]`, `F = id`, `α = 2, G = 1, V = 1, ε = 1`,
`ρ = 1, t = 8, K = 13`, all standing assumptions hold with `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`,
yet `E[id x_K - optVal id K_dom] > 3 > 2 * ε`. -/
theorem not_theorem_subgradientfixed_zero_idx_id :
    ∃ (ΩProb : Type) (mΩ : MeasurableSpace ΩProb) (P : Measure ΩProb) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → Filtration ℕ mΩ) (K_dom : Set ℝ) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
      (hconvΩ : Convex ℝ K_dom) (α ε₀ G V ε ρ : ℝ) (gEst : ℕ → ℕ → ℝ → ΩProb → ℝ)
      (x₀ : ΩProb → ℝ) (t : ℕ),
      K_dom = Set.Icc (0 : ℝ) ε₀ ∧ BddBelow ((id : ℝ → ℝ) '' K_dom) ∧
      (optSet (id : ℝ → ℝ) K_dom).Nonempty ∧
      (BddAbove ((fun x ↦ Metric.infDist x (optSet (id : ℝ → ℝ) K_dom)) ''
        levelSet (id : ℝ → ℝ) K_dom ε)) ∧
      1 < α ∧ 0 < ε₀ ∧ 0 < G ∧ 0 < V ∧ 0 < ε ∧ ρ = rhoEps (id : ℝ → ℝ) K_dom ε ∧ 0 < ρ ∧
      (∀ x ∈ K_dom, (id : ℝ → ℝ) x - optVal (id : ℝ → ℝ) K_dom ≤ ε₀) ∧
      (∀ ω, x₀ ω ∈ K_dom) ∧ (∀ k, StronglyMeasurable[ℱ k 0] x₀) ∧
      (∀ k, ℱ k t ≤ ℱ (k + 1) 0) ∧
      (t : ℝ) = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2 ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
        (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
        (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
        P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
          subdiffOn (id : ℝ → ℝ) K_dom (sgTrajectory K_dom hne hcomp hconvΩ
            (rsgStepSize ε₀ α G V k) (gEst k)
            (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t,
        P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
          fun _ ↦ G ^ 2 + V ^ 2) ∧
      3 * ε < ∫ ω, ((id : ℝ → ℝ) (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
        (rsgStages ε₀ α ε) ω) - optVal (id : ℝ → ℝ) K_dom) ∂P := by
  let t := 8; let K := 13; let N := K * t
  let α : ℝ := 2; let ε₀ : ℝ := 8192; let G : ℝ := 1; let V : ℝ := 1; let ε : ℝ := 1
  let K_dom : Set ℝ := Set.Icc 0 ε₀
  have hne : K_dom.Nonempty := ⟨0, le_rfl, by norm_num [ε₀]⟩
  have hcomp : IsComplete K_dom := isClosed_Icc.isComplete
  have hconvΩ : Convex ℝ K_dom := convex_Icc 0 ε₀
  let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (CoinSpace N)) := fun k ↦
    { seq := fun s ↦ coinFiltration N (k * t + s)
      mono' := fun _ _ hs ↦ (coinFiltration N).mono (Nat.add_le_add_left hs _)
      le' := fun s ↦ (coinFiltration N).le (k * t + s) }
  let gEst := coinOracle N t
  let x₀ : CoinSpace N → ℝ := fun _ ↦ ε₀
  have hK : rsgStages ε₀ α ε = K := by
    rw [rsgStages_def, show ε₀ / ε = (2 : ℝ) ^ (13 : ℕ) by norm_num [ε₀, ε],
      ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    exact Nat.ceil_natCast K
  have hopt_val : optVal (id : ℝ → ℝ) K_dom = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩ ⟨0, ⟨le_rfl, by norm_num [ε₀]⟩, rfl⟩)
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, by norm_num [ε₀]⟩, rfl⟩⟩ (forall_mem_image.mpr fun _ hx ↦ hx.1))
  have hρ_eq : rhoEps (id : ℝ → ℝ) K_dom ε = 1 := rhoEps_id_Icc_one (by norm_num [ε₀, ε])
  have h0_opt : (0 : ℝ) ∈ optSet id K_dom := ⟨⟨le_rfl, by norm_num [ε₀]⟩, hopt_val.symm⟩
  have hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet id K_dom)) '' levelSet id K_dom ε) :=
    ⟨ε₀, forall_mem_image.mpr fun x ⟨hx, _⟩ ↦ (Metric.infDist_le_dist_of_mem h0_opt).trans (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2)⟩
  have hco := coin_oracle_assumptions t K (α := α) (ε₀ := ε₀) hne hcomp hconvΩ
    (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t)
    (fun k ω ↦ rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst
      (fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩) t k ω)
  refine ⟨CoinSpace N, inferInstance, coinProb N, instIsProbabilityMeasureCoinProb N, ℱ,
    K_dom, hne, hcomp, hconvΩ, α, ε₀, G, V, ε, 1, gEst, x₀, t, rfl,
    ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩, ⟨0, h0_opt⟩, hbddB, by norm_num [α],
    by norm_num [ε₀], by norm_num [G], by norm_num [V], by norm_num [ε], hρ_eq.symm, one_pos,
    fun x hx ↦ by dsimp [id]; linarith [hx.2], fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩,
    fun _ ↦ stronglyMeasurable_const, fun k ↦ (coinFiltration N).mono (by omega),
    by norm_num [t, α, G, V],
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).1,
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).2.1,
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).2.2.1,
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).2.2.2, ?_⟩
  have hlow := (coin_loop_badEvent_lower t K (by omega) (by omega) (α := α) (ε₀ := ε₀)
    (by norm_num [α]) (by norm_num [ε₀]) hne hcomp hconvΩ K (by omega) le_rfl).1
  have hsum_val : ∑ j ∈ Finset.Ico 1 K, rsgStepSize ε₀ α 1 1 j = 4095 / 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [K, ε₀, α, rsgStepSize_def, rsgStageBound_def, Finset.sum_range_succ]
  have hnum : 3 * ε < (1 / 2 : ℝ) ^ t * (ε₀ - (((t - 1 : ℕ) : ℝ) / 2) * (4095 / 2)) := by
    norm_num [t, ε₀, ε]
  have hge : ∫ ω in badCoinEvent N t,
      rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t K ω ∂(coinProb N) ≤
      ∫ ω, rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t K ω ∂(coinProb N) := by
    refine setIntegral_le_integral (Integrable.of_bound ?_ ε₀ (Eventually.of_forall fun ω ↦ ?_))
      (Eventually.of_forall fun ω ↦ (rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst
        (fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩) t K ω).1)
    · exact (measurable_of_finite _).aestronglyMeasurable
    · have hm := rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst
        (fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩) t K ω
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2
  rw [hK]; simp only [id_eq, hopt_val, sub_zero]
  rw [hsum_val] at hlow
  dsimp only [N, G, V, gEst, x₀, K_dom] at hge ⊢
  exact hnum.trans_le (hlow.trans hge)

/-- **Exact stochastic coin counterexample to `theorem::subgradientfixed` (0-indexed averaging)**:
with `H = ℝ`, `K_dom = [0, 8192]`, `F = id`, `α = 2, G = 1, V = 1, ε = 1, ρ = 1, t = 8, K = 13`,
all assumptions of Section 4.1 hold with `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`, yet
`E[F x_K - optVal F K_dom] > 3 > 2 * ε`. -/
theorem not_theorem_subgradientfixed_zero_idx :
    ∃ (ΩProb : Type) (mΩ : MeasurableSpace ΩProb) (P : Measure ΩProb) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → Filtration ℕ mΩ) (K_dom : Set ℝ) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
      (hconvΩ : Convex ℝ K_dom) (F : ℝ → ℝ) (α ε₀ G V ε ρ : ℝ) (gEst : ℕ → ℕ → ℝ → ΩProb → ℝ)
      (x₀ : ΩProb → ℝ) (t : ℕ),
      Continuous F ∧ ConvexOn ℝ univ F ∧ BddBelow (F '' K_dom) ∧ (optSet F K_dom).Nonempty ∧
      (BddAbove ((fun x ↦ Metric.infDist x (optSet F K_dom)) '' levelSet F K_dom ε)) ∧
      1 < α ∧ 0 < ε₀ ∧ 0 < G ∧ 0 < V ∧ 0 < ε ∧ ρ = rhoEps F K_dom ε ∧ 0 < ρ ∧
      (∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀) ∧
      (∀ ω, x₀ ω ∈ K_dom) ∧ (∀ k, StronglyMeasurable[ℱ k 0] x₀) ∧
      (∀ k, ℱ k t ≤ ℱ (k + 1) 0) ∧
      (t : ℝ) = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2 ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
        (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
        (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
        P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
          subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
            (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t,
        P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
          fun _ ↦ G ^ 2 + V ^ 2) ∧
      3 * ε < ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
        (rsgStages ε₀ α ε) ω) - optVal F K_dom) ∂P := by
  obtain ⟨ΩProb, mΩ, P, hP, ℱ, K_dom, hne, hcomp, hconvΩ, α, ε₀, G, V, ε, ρ, gEst, x₀, t,
    _, hbdd, hopt, hbddB, hα, hε₀, hG, hV, hε, hρ_eq, hρ, hbound, hx₀K, hx₀_meas, hℱ_link, ht_eq,
    hg_meas, hg_L2, hg_sub, hg_mom, hgt⟩ := not_theorem_subgradientfixed_zero_idx_id
  exact ⟨ΩProb, mΩ, P, hP, ℱ, K_dom, hne, hcomp, hconvΩ, id, α, ε₀, G, V, ε, ρ, gEst, x₀, t,
    continuous_id, convexOn_id convex_univ, hbdd, hopt, hbddB, hα, hε₀, hG, hV, hε, hρ_eq, hρ,
    hbound, hx₀K, hx₀_meas, hℱ_link, ht_eq, hg_meas, hg_L2, hg_sub, hg_mom, hgt⟩

/-- **Exact stochastic coin counterexample to `theorem::subgradientfixed` (1-indexed averaging,
Algorithm 1)**: with `H = ℝ`, `K_dom = [0, 3^14]`, `F = id`,
`α = 3, G = 1, V = 1, ε = 1, ρ = 1, t = 18, K = 14`, all assumptions hold with
`t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`, yet `E[F x_K - optVal F K_dom] > 2 * ε`. -/
theorem not_theorem_subgradientfixed_one_idx :
    ∃ (ΩProb : Type) (mΩ : MeasurableSpace ΩProb) (P : Measure ΩProb) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → Filtration ℕ mΩ) (K_dom : Set ℝ) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
      (hconvΩ : Convex ℝ K_dom) (F : ℝ → ℝ) (α ε₀ G V ε ρ : ℝ) (gEst : ℕ → ℕ → ℝ → ΩProb → ℝ)
      (x₀ : ΩProb → ℝ) (t : ℕ),
      Continuous F ∧ ConvexOn ℝ univ F ∧ BddBelow (F '' K_dom) ∧ (optSet F K_dom).Nonempty ∧
      (BddAbove ((fun x ↦ Metric.infDist x (optSet F K_dom)) '' levelSet F K_dom ε)) ∧
      1 < α ∧ 0 < ε₀ ∧ 0 < G ∧ 0 < V ∧ 0 < ε ∧ ρ = rhoEps F K_dom ε ∧ 0 < ρ ∧
      (∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀) ∧
      (∀ ω, x₀ ω ∈ K_dom) ∧ (∀ k, StronglyMeasurable[ℱ k 0] x₀) ∧
      (∀ k, ℱ k t ≤ ℱ (k + 1) 0) ∧
      (t : ℝ) = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2 ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
        (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
        (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
        P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
          subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
            (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t,
        P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 |
          ℱ k s] ≤ᵐ[P] fun _ ↦ G ^ 2 + V ^ 2) ∧
      2 * ε < ∫ ω, (F (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
        (rsgStages ε₀ α ε) ω) - optVal F K_dom) ∂P := by
  let t := 18; let K := 14; let N := K * t
  let α : ℝ := 3; let ε₀ : ℝ := (3 : ℝ) ^ (14 : ℕ); let G : ℝ := 1; let V : ℝ := 1; let ε : ℝ := 1
  let K_dom : Set ℝ := Set.Icc 0 ε₀
  have hne : K_dom.Nonempty := ⟨0, le_rfl, by norm_num [ε₀]⟩
  have hcomp : IsComplete K_dom := isClosed_Icc.isComplete
  have hconvΩ : Convex ℝ K_dom := convex_Icc 0 ε₀
  let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (CoinSpace N)) := fun k ↦
    { seq := fun s ↦ coinFiltration N (k * t + s)
      mono' := fun _ _ hs ↦ (coinFiltration N).mono (Nat.add_le_add_left hs _)
      le' := fun s ↦ (coinFiltration N).le (k * t + s) }
  let gEst := coinOracle N t
  let x₀ : CoinSpace N → ℝ := fun _ ↦ ε₀
  have hK : rsgStages ε₀ α ε = K := by
    rw [rsgStages_def, show ε₀ / ε = (3 : ℝ) ^ (14 : ℕ) by norm_num [ε₀, ε],
      ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    exact Nat.ceil_natCast K
  have hopt_val : optVal (id : ℝ → ℝ) K_dom = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩ ⟨0, ⟨le_rfl, by norm_num [ε₀]⟩, rfl⟩)
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, by norm_num [ε₀]⟩, rfl⟩⟩ (forall_mem_image.mpr fun _ hx ↦ hx.1))
  have hρ_eq : rhoEps (id : ℝ → ℝ) K_dom ε = 1 := rhoEps_id_Icc_one (by norm_num [ε₀, ε])
  have h0_opt : (0 : ℝ) ∈ optSet id K_dom := ⟨⟨le_rfl, by norm_num [ε₀]⟩, hopt_val.symm⟩
  have hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet id K_dom)) '' levelSet id K_dom ε) :=
    ⟨ε₀, forall_mem_image.mpr fun x ⟨hx, _⟩ ↦ (Metric.infDist_le_dist_of_mem h0_opt).trans (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2)⟩
  have hco := coin_oracle_assumptions t K (α := α) (ε₀ := ε₀) hne hcomp hconvΩ
    (rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t)
    (fun k ω ↦ rsgFixedLoopOneIdx_mem hne hcomp hconvΩ α ε₀ G V gEst
      (fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩) t k ω)
  refine ⟨CoinSpace N, inferInstance, coinProb N, instIsProbabilityMeasureCoinProb N, ℱ,
    K_dom, hne, hcomp, hconvΩ, id, α, ε₀, G, V, ε, 1, gEst, x₀, t, continuous_id,
    convexOn_id convex_univ, ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩,
    ⟨0, h0_opt⟩, hbddB, by norm_num [α], by norm_num [ε₀],
    by norm_num [G], by norm_num [V], by norm_num [ε], hρ_eq.symm, one_pos,
    fun x hx ↦ by dsimp [id]; linarith [hx.2], fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩,
    fun _ ↦ stronglyMeasurable_const, fun k ↦ (coinFiltration N).mono (by omega),
    by norm_num [t, α, G, V],
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).1,
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).2.1,
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).2.2.1,
    fun k hk s hs ↦ (hco k (hK ▸ hk) s hs).2.2.2, ?_⟩
  have hlow := (coin_loop_badEvent_lower t K (by omega) (by omega) (α := α) (ε₀ := ε₀)
    (by norm_num [α]) (by norm_num [ε₀]) hne hcomp hconvΩ K (by omega) le_rfl).2
  have hsum_val : ∑ j ∈ Finset.Ico 1 K, rsgStepSize ε₀ α 1 1 j = (3 ^ 13 - 1) / 4 := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [K, ε₀, α, rsgStepSize_def, rsgStageBound_def, Finset.sum_range_succ]
  have hnum : 2 * ε < (1 / 2 : ℝ) ^ t * (ε₀ - (((t + 1 : ℕ) : ℝ) / 2) * ((3 ^ 13 - 1) / 4)) := by
    norm_num [t, ε₀, ε]
  have hge : ∫ ω in badCoinEvent N t,
      rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t K ω ∂(coinProb N) ≤
      ∫ ω, rsgFixedLoopOneIdx K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t K ω ∂(coinProb N) := by
    refine setIntegral_le_integral (Integrable.of_bound ?_ ε₀ (Eventually.of_forall fun ω ↦ ?_))
      (Eventually.of_forall fun ω ↦ (rsgFixedLoopOneIdx_mem hne hcomp hconvΩ α ε₀ G V gEst
        (fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩) t K ω).1)
    · exact (measurable_of_finite _).aestronglyMeasurable
    · have hm := rsgFixedLoopOneIdx_mem hne hcomp hconvΩ α ε₀ G V gEst
        (fun _ ↦ ⟨by norm_num [ε₀], le_rfl⟩) t K ω
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2
  rw [hK]; simp only [id_eq, hopt_val, sub_zero]
  rw [hsum_val] at hlow
  dsimp only [N, G, V, gEst, x₀, K_dom] at hge ⊢
  exact hnum.trans_le (hlow.trans hge)

/-- **Counterexample isolating the reversed Jensen step in Appendix A.2**: on `(Bool, fairCoin)`,
with `K_dom = [0, 200]`, `F = id`, `ε = 1`, `εPrev = 100`, `ρ = rhoEps F K_dom 1 = 1`, and
`xPrev ω = if ω then 200 else 0`, both `E[F xPrev - optVal] ≤ εPrev + ε` and
`E[‖xPrev - p‖] ≤ E[F xPrev - F p] / ρ ≤ εPrev / ρ` hold, yet
`E[‖xPrev - p‖ ^ 2] > (εPrev / ρ) ^ 2`. -/
theorem not_appendix_jensen_step_det :
    ∃ (ΩProb : Type) (_ : MeasurableSpace ΩProb) (P : Measure ΩProb) (_ : IsProbabilityMeasure P)
      (K_dom : Set ℝ) (F : ℝ → ℝ) (ε εPrev ρ : ℝ) (xPrev : ΩProb → ℝ)
      (hne : (sublevelSet F K_dom ε).Nonempty)
      (hclosed : IsClosed K_dom) (hcont : ContinuousOn F K_dom) (hconv : ConvexOn ℝ K_dom F),
      (optSet F K_dom).Nonempty ∧
      0 < ε ∧ 0 < εPrev ∧ ρ = rhoEps F K_dom ε ∧ 0 < ρ ∧ (∀ ω, xPrev ω ∈ K_dom) ∧
      ∫ ω, (F (xPrev ω) - optVal F K_dom) ∂P ≤ εPrev + ε ∧
      let p := fun ω ↦ closestInSublevel F K_dom ε hne hclosed hcont hconv (xPrev ω)
      ∫ ω, (F (xPrev ω) - F (p ω)) ∂P ≤ εPrev ∧
      ∫ ω, ‖xPrev ω - p ω‖ ∂P ≤ εPrev / ρ ∧
      (εPrev / ρ) ^ 2 < ∫ ω, ‖xPrev ω - p ω‖ ^ 2 ∂P := by
  let K_dom : Set ℝ := Set.Icc 0 200
  let P := fairCoin
  let xPrev : Bool → ℝ := fun b ↦ if b then 200 else 0
  have hopt_val : optVal (id : ℝ → ℝ) K_dom = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ (forall_mem_image.mpr fun _ hx ↦ hx.1))
  have hopt : (optSet (id : ℝ → ℝ) K_dom).Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩, hopt_val.symm⟩
  have hne : (sublevelSet (id : ℝ → ℝ) K_dom 1).Nonempty :=
    nonempty_sublevelSet_of_optSet hopt zero_le_one
  have hclosed : IsClosed K_dom := isClosed_Icc
  have hcont : ContinuousOn (id : ℝ → ℝ) K_dom := continuousOn_id
  have hconv : ConvexOn ℝ K_dom (id : ℝ → ℝ) := (convexOn_id convex_univ).subset (subset_univ _)
    (convex_Icc 0 200)
  have hρ_eq : rhoEps (id : ℝ → ℝ) K_dom 1 = 1 := rhoEps_id_Icc_one (by norm_num)
  have hp_true : closestInSublevel id K_dom 1 hne hclosed hcont hconv (xPrev true) = 1 := by
    symm; rw [closestInSublevel_def]
    refine (GameTheory.eq_hilbertProjection_iff hne (isComplete_sublevelSet hclosed hcont 1)
      (convex_sublevelSet hconv 1)).mpr ⟨⟨⟨by norm_num, by norm_num⟩, by rw [hopt_val]; norm_num⟩,
        fun y ⟨hyK, hy1⟩ ↦ ?_⟩
    rw [hopt_val, sub_zero] at hy1
    dsimp only [xPrev, id] at hy1 ⊢
    simp only [↓reduceIte, RCLike.inner_apply, conj_trivial]
    nlinarith
  have hp_false : closestInSublevel id K_dom 1 hne hclosed hcont hconv (xPrev false) = 0 :=
    closestInSublevel_eq_self hne hclosed hcont hconv
      ⟨⟨le_rfl, by norm_num [xPrev]⟩, by simp [xPrev, hopt_val]⟩
  have hint_eval : ∀ g : Bool → ℝ, ∫ ω, g ω ∂P = (g true + g false) / 2 := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Bool) g
    change ∫ ω, g ω ∂P = (Fintype.card Bool : ℝ)⁻¹ • ∑ b : Bool, g b at h
    rw [h]; simp; ring
  simp only [xPrev, ↓reduceIte, Bool.false_eq_true] at hp_true hp_false
  refine ⟨Bool, inferInstance, P, instIsProbabilityMeasureFairCoin, K_dom, id, 1, 100, 1, xPrev,
    hne, hclosed, hcont, hconv, hopt, zero_lt_one, by norm_num, hρ_eq.symm, one_pos,
    fun ω ↦ by cases ω <;> simp [xPrev, K_dom], ?_, ?_⟩
  · rw [hint_eval]; simp [xPrev, hopt_val]; norm_num
  · dsimp only [id]
    refine ⟨?_, ?_, ?_⟩
    · rw [hint_eval]; dsimp only [xPrev]; simp [hp_true, hp_false]; norm_num
    · rw [hint_eval]; dsimp only [xPrev]; simp [hp_true, hp_false]; norm_num
    · rw [hint_eval]; dsimp only [xPrev]; simp [hp_true, hp_false]; norm_num

end Theorem41Counterexamples

end Papers.arxiv_2207_02078
