module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.RandomMeasure.FactorialPoissonConvergence
public import Papers.arxiv_2204_13947.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.UniformSpace.Compact

/-!
# Poisson Point Process Limit for Rescaled Potential Values (Lemma 1 & First Lemma 2)

This module formalizes the first half of Section 3 (`main.tex` lines 506–513 and 1096–1875) of
Kawaai, Maruyama, and Nakano (`arXiv:2204.13947`), establishing the uniform exceedance decay and
moment asymptotics of Lemma 1, constructing the canonical Poisson point process law
`poissonPointProcessNu` on `(0, ∞)` with intensity `intensityNu`, and proving vague convergence in
distribution of the rescaled diagonal potential point process `ξ_L^V` (First Lemma 2).

## Main declarations

* `assumption2_zero_alpha`: verification of Assumption 2 when `α = 0` and `Γ_L = |Λ_L|`.
* `eventually_forall_siteExceedProb_le`, `lemma1_zero`, `lemma1_one`, `lemma1_two`: uniform tail
  decay `max_{n ∈ Λ_L} p_n(x) → 0` and normalized moment asymptotics (Lemma 1).
* `poissonPointProcessNu`, `poissonPointProcessNu_def`,
  `isPoissonRandomMeasure_poissonPointProcessNu`, `laplaceFunctional_poissonPointProcessNu`,
  `tendsto_poissonPointProcessNu_iff_laplace`: canonical Poisson point process law on `(0, ∞)` with
  intensity `intensityNu` and Kallenberg's Laplace functional convergence criterion.
* `potentialPointProcess_tendsto_poisson`: vague convergence in distribution of `ξ_L^V` to
  `poissonPointProcessNu` (First Lemma 2).

## Source correspondence

* Section 1 (`main.tex` lines 506–513): `assumption2_zero_alpha`.
* Section 3 (`main.tex` lines 1104–1219): `eventually_forall_siteExceedProb_le`, `lemma1_zero`,
  `lemma1_one`, `lemma1_two`.
* Section 3 (`main.tex` lines 1253–1875): `potentialPointProcess_tendsto_poisson`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

/-! ### 1. Tail monotonicity, `α = 0` remark, and Lemma 1 -/

section Lemma1

private lemma eventually_measureReal_tail_eq_inv {μ : Measure ℝ} {f : ℝ → ℝ}
    (htail : HasTailInv μ f) (hf_pos : ∀ x > 0, 0 < f x)
    (hR : ∃ R > 0, StrictMonoOn f (Set.Ici R))
    (hf_top : Tendsto f atTop atTop) (hf_cont : ContinuousOn f (Set.Ioi 0)) :
    ∀ᶠ y in atTop, μ.real {u : ℝ | 0 < u ∧ y ≤ f u} = 1 / y := by
  obtain ⟨R, hR_pos, hf_mono⟩ := hR
  have hf_all_mono := monotoneOn_Ioi_of_hasTailInv htail hf_pos
  have hR1 : 0 < R + 1 := by linarith
  filter_upwards [eventually_gt_atTop (f (R + 1))] with y hy
  obtain ⟨W, hW_ge, hW_gt⟩ :=
    ((eventually_ge_atTop (R + 1)).and (hf_top.eventually (eventually_gt_atTop y))).exists
  obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc hW_ge
    (hf_cont.mono fun t (ht : t ∈ Set.Icc (R + 1) W) ↦ hR1.trans_le ht.1) ⟨hy.le, hW_gt.le⟩
  have hz_pos : 0 < z := hR1.trans_le hz_mem.1
  have hset : {u : ℝ | 0 < u ∧ y ≤ f u} = Set.Ici z := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hu_pos, hfu⟩ ↦ ?_, fun hzu ↦
      ⟨hz_pos.trans_le hzu, hfz ▸ hf_all_mono hz_pos (hz_pos.trans_le hzu) hzu⟩⟩
    by_contra hlt; push Not at hlt
    by_cases huR : R ≤ u
    · linarith [hf_mono huR (Set.mem_Ici.mpr (by linarith [hz_mem.1])) hlt, hfz]
    · push Not at huR
      have h1 := hf_all_mono hu_pos hR_pos huR.le
      have h2 := hf_mono Set.self_mem_Ici (Set.mem_Ici.mpr (by linarith))
        (show R < R + 1 by linarith)
      linarith [h1, h2, hy, hfu]
  rw [hset, (hasTailInv_def μ f).mp htail z hz_pos, hfz]

private lemma siteExceedProb_zero_alpha_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : (Fin d → ℤ) → Ω → ℝ} {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) {L : ℕ} (hΓ_pos : 0 < Γ L)
    (n : Fin d → ℤ) {x : ℝ} :
    siteExceedProb P 0 X f Γ L n x = (P.map (X 0)).real {u : ℝ | 0 < u ∧ Γ L * x ≤ f u} := by
  have hS : MeasurableSet {u : ℝ | 0 < u ∧ Γ L * x ≤ f u} := by
    have hfc : Continuous (fun u : Set.Ioi (0 : ℝ) ↦ f u.1) :=
      hf_cont.comp_continuous continuous_subtype_val fun u ↦ u.2
    have himg : {u : ℝ | 0 < u ∧ Γ L * x ≤ f u} = Subtype.val ''
        {u : Set.Ioi (0 : ℝ) | Γ L * x ≤ f u.1} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, Set.mem_Ioi]
      exact ⟨fun ⟨hu, hb⟩ ↦ ⟨u, hu, hb, rfl⟩, fun ⟨v, hv, hb, hvu⟩ ↦ hvu ▸ ⟨hv, hb⟩⟩
    rw [himg]
    exact isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      (isClosed_le continuous_const hfc).measurableSet
  have hpre : {ω | 0 < potentialVal 0 (fun m ↦ X m ω) n ∧
      x ≤ f (potentialVal 0 (fun m ↦ X m ω) n) / Γ L} =
      X n ⁻¹' {u : ℝ | 0 < u ∧ Γ L * x ≤ f u} := by
    ext ω; simp [potentialVal_def, le_div_iff₀ hΓ_pos, mul_comm x (Γ L)]
  rw [siteExceedProb_def, hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hX_ident n).aemeasurable_fst hS, (hX_ident n).map_eq]
  rfl

/-- **Remark (`α = 0` verification of Assumption 2)**: when `α = 0` and `Γ L = |Λ_L|`, Assumption 1
together with identically distributed marginals satisfying `HasTailInv` implies Assumption 2. -/
theorem assumption2_zero_alpha {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : (Fin d → ℤ) → Ω → ℝ} {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ)
    (hΓ : ∀ L, Γ L = ((box d L).card : ℝ)) : Assumption2 P 0 X f Γ := by
  obtain ⟨hf_pos, hR, hf_top, hf_diff, hΓ_top, _, _⟩ := (assumption1_def d f Γ).mp hA1
  rw [assumption2_def]; intro x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Tendsto.atTop_mul_const hx hΓ_top).eventually
    (eventually_measureReal_tail_eq_inv htail hf_pos hR hf_top hf_diff.continuousOn),
    hΓ_top.eventually (eventually_gt_atTop (0 : ℝ))] with L hL_tail hL_pos
  have hterm (n : Fin d → ℤ) : siteExceedProb P 0 X f Γ L n x = 1 / (Γ L * x) := by
    rw [siteExceedProb_zero_alpha_eq hX_ident hf_diff.continuousOn hL_pos n, hL_tail]
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_const, nsmul_eq_mul, ← hΓ L]
  have hne : Γ L ≠ 0 := hL_pos.ne'
  have hxne : x ≠ 0 := hx.ne'
  field_simp

/-- **Lemma 1 (uniform bound)**: for `α ≥ 0` and sufficiently large `L`, every site exceedance
probability satisfies `p_n^(L)(x) ≤ 1 / (Γ_L * x)` uniformly in `n : ℤ^d`. -/
theorem eventually_forall_siteExceedProb_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} (hα : 0 ≤ α) {X : (Fin d → ℤ) → Ω → ℝ}
    {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ L in atTop, ∀ n : Fin d → ℤ, siteExceedProb P α X f Γ L n x ≤ 1 / (Γ L * x) := by
  obtain ⟨hf_pos, hR, hf_top, hf_diff, hΓ_top, _, _⟩ := (assumption1_def d f Γ).mp hA1
  have hf_all_mono := monotoneOn_Ioi_of_hasTailInv htail hf_pos
  filter_upwards [(Tendsto.atTop_mul_const hx hΓ_top).eventually
    (eventually_measureReal_tail_eq_inv htail hf_pos hR hf_top hf_diff.continuousOn),
    hΓ_top.eventually (eventually_gt_atTop (0 : ℝ))] with L hL_tail hL_pos n
  have hbr_ge : 1 ≤ (bracket n) ^ α := Real.one_le_rpow (one_le_bracket n) hα
  have hsub : {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      x ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} ⊆
      {ω | 0 < potentialVal 0 (fun m ↦ X m ω) n ∧
        x ≤ f (potentialVal 0 (fun m ↦ X m ω) n) / Γ L} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, potentialVal_def, Real.rpow_zero, div_one] at hω ⊢
    have hX_pos : 0 < X n ω := (div_pos_iff_of_pos_right (zero_lt_one.trans_le hbr_ge)).mp hω.1
    exact ⟨hX_pos, hω.2.trans (div_le_div_of_nonneg_right
      (hf_all_mono hω.1 hX_pos (div_le_self hX_pos.le hbr_ge)) hL_pos.le)⟩
  calc siteExceedProb P α X f Γ L n x
      ≤ siteExceedProb P 0 X f Γ L n x := by
        rw [siteExceedProb_def, siteExceedProb_def]
        exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    _ = 1 / (Γ L * x) := by
        rw [siteExceedProb_zero_alpha_eq hX_ident hf_diff.continuousOn hL_pos n, hL_tail]

/-- **Lemma 1(0)**: `max_{n ∈ Λ_L} p_n^(L)(x) → 0` as `L → ∞` for every `x > 0`. -/
theorem lemma1_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} (hα : 0 ≤ α) {X : (Fin d → ℤ) → Ω → ℝ}
    {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L ↦ Finset.univ.sup' Finset.univ_nonempty
      fun n : ↥(box d L) ↦ siteExceedProb P α X f Γ L n.1 x) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hΓ_top, _, _⟩ := (assumption1_def d f Γ).mp hA1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Tendsto.atTop_mul_const hx hΓ_top))
    (Eventually.of_forall fun L ↦ measureReal_nonneg.trans
      (Finset.le_sup' (fun n : ↥(box d L) ↦ siteExceedProb P α X f Γ L n.1 x)
        Finset.univ_nonempty.choose_spec)) ?_
  filter_upwards [eventually_forall_siteExceedProb_le hα hX_ident htail hA1 hx] with L hL
  exact Finset.sup'_le _ _ fun n _ ↦ hL n.1

/-- **Lemma 1(1)**: `∑_{n ∈ Λ_L} p_n^(L)(x) / (1 - p_n^(L)(y)) → 1 / x` for `x, y > 0`. -/
theorem lemma1_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} (hα : 0 ≤ α) {X : (Fin d → ℤ) → Ω → ℝ}
    {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ)
    (hA2 : Assumption2 P α X f Γ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun L ↦ ∑ n ∈ box d L,
      siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y))
      atTop (𝓝 (1 / x)) := by
  let M : ℕ → ℝ := fun L ↦ Finset.univ.sup' Finset.univ_nonempty
    fun n : ↥(box d L) ↦ siteExceedProb P α X f Γ L n.1 y
  let S : ℕ → ℝ := fun L ↦ ∑ n ∈ box d L, siteExceedProb P α X f Γ L n x
  have hM0 : Tendsto M atTop (𝓝 0) := lemma1_zero hα hX_ident htail hA1 hy
  have hS : Tendsto S atTop (𝓝 (1 / x)) := (assumption2_def P α X f Γ).mp hA2 x hx
  have hdiff0 : Tendsto (fun L ↦ (∑ n ∈ box d L,
      siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y)) - S L)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul hM0).mul hS)) ?_ ?_
    · filter_upwards [hM0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hML
      dsimp only [S]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun n hn ↦ ?_
      have hpy_le : siteExceedProb P α X f Γ L n y ≤ M L :=
        Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 y)
          (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L)))
      have hpy_nn : 0 ≤ siteExceedProb P α X f Γ L n y := measureReal_nonneg
      have hpx_nn : 0 ≤ siteExceedProb P α X f Γ L n x := measureReal_nonneg
      exact sub_nonneg.mpr
        ((le_div_iff₀ (by linarith)).mpr (mul_le_of_le_one_right hpx_nn (by linarith)))
    · filter_upwards [hM0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hML
      dsimp only [S]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hpy_le : siteExceedProb P α X f Γ L n y ≤ M L :=
        Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 y)
          (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L)))
      have hpy_nn : 0 ≤ siteExceedProb P α X f Γ L n y := measureReal_nonneg
      have hpx_nn : 0 ≤ siteExceedProb P α X f Γ L n x := measureReal_nonneg
      have hden_ge : 1 / 2 ≤ 1 - siteExceedProb P α X f Γ L n y := by linarith
      have hden_pos : 0 < 1 - siteExceedProb P α X f Γ L n y := by linarith
      rw [show siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y) -
          siteExceedProb P α X f Γ L n x = siteExceedProb P α X f Γ L n x *
            (siteExceedProb P α X f Γ L n y / (1 - siteExceedProb P α X f Γ L n y)) by
        field_simp [hden_pos.ne']; ring]
      have hfrac : siteExceedProb P α X f Γ L n y / (1 - siteExceedProb P α X f Γ L n y) ≤
          2 * M L := by rw [div_le_iff₀ hden_pos]; nlinarith
      nlinarith
  simpa using hdiff0.add hS

/-- **Lemma 1(2)**: `∑_{n ∈ Λ_L} (p_n^(L)(x) / (1 - p_n^(L)(y)))^k → 0` for `k ≥ 2`. -/
theorem lemma1_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} (hα : 0 ≤ α) {X : (Fin d → ℤ) → Ω → ℝ}
    {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ)
    (hA2 : Assumption2 P α X f Γ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun L ↦ ∑ n ∈ box d L,
      (siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y)) ^ k)
      atTop (𝓝 0) := by
  let Mx : ℕ → ℝ := fun L ↦ Finset.univ.sup' Finset.univ_nonempty
    fun n : ↥(box d L) ↦ siteExceedProb P α X f Γ L n.1 x
  let My : ℕ → ℝ := fun L ↦ Finset.univ.sup' Finset.univ_nonempty
    fun n : ↥(box d L) ↦ siteExceedProb P α X f Γ L n.1 y
  let Q : ℕ → ℝ := fun L ↦ ∑ n ∈ box d L,
    siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y)
  have hMx0 := lemma1_zero hα hX_ident htail hA1 hx
  have hMy0 := lemma1_zero hα hX_ident htail hA1 hy
  have hQ := lemma1_one hα hX_ident htail hA1 hA2 hx hy
  have hk1 : k - 1 ≠ 0 := by omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Q, hk1] using (((tendsto_const_nhds (x := (2 : ℝ))).mul hMx0).pow (k - 1)).mul hQ)
    ?_ ?_
  · filter_upwards [hMy0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hMyL
    refine Finset.sum_nonneg fun n hn ↦ pow_nonneg (div_nonneg measureReal_nonneg ?_) k
    have hpy_le : siteExceedProb P α X f Γ L n y ≤ My L :=
      Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 y)
        (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L)))
    linarith
  · filter_upwards [hMy0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hMyL
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hpx_le : siteExceedProb P α X f Γ L n x ≤ Mx L :=
      Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 x)
        (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L)))
    have hpy_le : siteExceedProb P α X f Γ L n y ≤ My L :=
      Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 y)
        (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L)))
    have hden_ge : 1 / 2 ≤ 1 - siteExceedProb P α X f Γ L n y := by linarith
    have hden_pos : 0 < 1 - siteExceedProb P α X f Γ L n y := by linarith
    have hq_nn : 0 ≤ siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y) :=
      div_nonneg measureReal_nonneg hden_pos.le
    have hq_le : siteExceedProb P α X f Γ L n x / (1 - siteExceedProb P α X f Γ L n y) ≤
        2 * Mx L := by
      have hMx_nn : 0 ≤ Mx L := measureReal_nonneg.trans hpx_le
      rw [div_le_iff₀ hden_pos]; nlinarith
    rw [show k = (k - 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_nn hq_le (k - 1)) hq_nn

end Lemma1

/-! ### 2. Canonical Poisson point process law on `(0, ∞)` -/

section PoissonLaw

/-- Canonical Poisson point process law on `(0, ∞)` with intensity measure `intensityNu`. -/
def poissonPointProcessNu : ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ))) :=
  intensityNu.poissonLocallyFiniteLaw

/-- Definitional expansion of `Papers.«arxiv-2204.13947».poissonPointProcessNu`. -/
theorem poissonPointProcessNu_def :
    poissonPointProcessNu = intensityNu.poissonLocallyFiniteLaw :=
  rfl

/-- `poissonPointProcessNu` is a Poisson random measure with intensity `intensityNu`. -/
theorem isPoissonRandomMeasure_poissonPointProcessNu :
    TauCeti.Probability.IsPoissonRandomMeasure
      (poissonPointProcessNu : Measure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ))))
      LocallyFiniteMeasure.toMeasure intensityNu := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  rw [poissonPointProcessNu_def]
  exact intensityNu.isPoissonRandomMeasure_poissonLocallyFiniteLaw

/-- Laplace functional formula for `poissonPointProcessNu` on nonnegative compactly supported
continuous test functions `g : C_c((0, ∞), ℝ)`. -/
theorem laplaceFunctional_poissonPointProcessNu
    {g : C_c(Set.Ioi (0 : ℝ), ℝ)} (hg : ∀ t, 0 ≤ g t) :
    ∫ η, Real.exp (- ∫ t, g t ∂(η : Measure (Set.Ioi (0 : ℝ))))
        ∂(poissonPointProcessNu : Measure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))) =
      Real.exp (- ∫ t, (1 - Real.exp (- g t)) ∂intensityNu) := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  rw [poissonPointProcessNu_def]
  exact intensityNu.integral_exp_neg_poissonLocallyFiniteLaw hg

private lemma probabilityMeasure_map_id {α : Type*} [MeasurableSpace α]
    (Q : ProbabilityMeasure α) :
    (ProbabilityMeasure.map ⟨(Q : Measure α), inferInstance⟩ id : ProbabilityMeasure α) = Q := by
  ext s hs
  exact Q.map_apply' aemeasurable_id hs

/-- Vague convergence in distribution of random locally finite measures `ξ L` on `(0, ∞)` to
`poissonPointProcessNu` is equivalent to convergence of Laplace functionals on nonnegative
compactly supported continuous test functions `g : C_c((0, ∞), ℝ)`. -/
theorem tendsto_poissonPointProcessNu_iff_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → LocallyFiniteMeasure (Set.Ioi (0 : ℝ))} (hξ : ∀ L, Measurable (ξ L)) :
    Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩ (ξ L) :
        ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      atTop (𝓝 poissonPointProcessNu) ↔
    ∀ g : C_c(Set.Ioi (0 : ℝ), ℝ), (∀ t, 0 ≤ g t) →
      Tendsto (fun L ↦ ∫ ω, Real.exp (- ∫ t, g t ∂(ξ L ω : Measure (Set.Ioi (0 : ℝ)))) ∂P)
        atTop (𝓝 (Real.exp (- ∫ t, (1 - Real.exp (- g t)) ∂intensityNu))) := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  conv_lhs => rw [← probabilityMeasure_map_id poissonPointProcessNu]
  rw [tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    (P := fun _ ↦ P)
    (P' := (poissonPointProcessNu : Measure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
    (ξ := ξ) (ξ' := id) hξ measurable_id]
  refine forall₂_congr fun g hg ↦ ?_
  simp only [id_eq, laplaceFunctional_poissonPointProcessNu hg]

end PoissonLaw

/-! ### 3. First Lemma 2: Poisson convergence of `potentialPointProcess` -/

section FirstLemma2

private def extendZeroIoi (g : C_c(Set.Ioi (0 : ℝ), ℝ)) (y : ℝ) : ℝ :=
  if hy : 0 < y then g ⟨y, hy⟩ else 0

private def evalRescaled (f : ℝ → ℝ) (γ : ℝ) (g : C_c(Set.Ioi (0 : ℝ), ℝ)) (e : ℝ) : ℝ :=
  if 0 < e then extendZeroIoi g (f e / γ) else 0

private lemma exists_Ioo_tsupport_subset (g : C_c(Set.Ioi (0 : ℝ), ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ t : Set.Ioi (0 : ℝ), t ∈ tsupport g → a < (t : ℝ) ∧ (t : ℝ) < b := by
  let K : Set ℝ := (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' tsupport g
  by_cases hKne : K.Nonempty
  · have hKc : IsCompact K := g.hasCompactSupport.image continuous_subtype_val
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := hKc.exists_isMinOn hKne continuousOn_id
    obtain ⟨xmax, hxmax_mem, hxmax⟩ := hKc.exists_isMaxOn hKne continuousOn_id
    obtain ⟨tmin, _, rfl⟩ := hxmin_mem
    have htmin_pos : (0 : ℝ) < tmin := tmin.2
    have hmin_le_max : (tmin : ℝ) ≤ xmax := hxmin hxmax_mem
    refine ⟨(tmin : ℝ) / 2, max xmax 1 + 1, half_pos htmin_pos,
      by linarith [le_max_left xmax 1], fun t ht ↦ ?_⟩
    have htK : (t : ℝ) ∈ K := ⟨t, ht, rfl⟩
    have ht_ge : (tmin : ℝ) ≤ (t : ℝ) := hxmin htK
    have ht_le : (t : ℝ) ≤ xmax := hxmax htK
    exact ⟨(half_lt_self htmin_pos).trans_le ht_ge,
      ht_le.trans_lt (by linarith [le_max_left xmax 1])⟩
  · exact ⟨1, 2, zero_lt_one, one_lt_two, fun t ht ↦ False.elim (hKne ⟨(t : ℝ), t, ht, rfl⟩)⟩

private lemma continuous_extendZeroIoi (g : C_c(Set.Ioi (0 : ℝ), ℝ)) :
    Continuous (extendZeroIoi g) := by
  obtain ⟨a, _, ha, _, hsupp⟩ := exists_Ioo_tsupport_subset g
  rw [continuous_iff_continuousAt]; intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds hy_neg] with z hz; simp [extendZeroIoi, not_lt.mpr hz.le]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds ha] with z hz
    by_cases hz_pos : 0 < z
    · have hnt : (⟨z, hz_pos⟩ : Set.Ioi (0 : ℝ)) ∉ tsupport g := fun hm ↦ by
        have h1 : a < z := (hsupp ⟨z, hz_pos⟩ hm).1
        linarith
      simp [extendZeroIoi, hz_pos, image_eq_zero_of_notMem_tsupport hnt]
    · simp [extendZeroIoi, hz_pos]
  · have h1 : ContinuousAt (fun t : Set.Ioi (0 : ℝ) ↦ g t)
        ⟨max y (y / 2), lt_max_of_lt_right (half_pos hy_pos)⟩ := g.continuous.continuousAt
    refine (h1.comp ((continuous_id.max continuous_const).subtype_mk
      (fun z ↦ lt_max_of_lt_right (half_pos hy_pos))).continuousAt).congr ?_
    filter_upwards [eventually_gt_nhds (half_lt_self hy_pos)] with z hz
    have hz_pos : 0 < z := (half_pos hy_pos).trans hz
    dsimp only [Function.comp_apply, id_eq]
    simp only [extendZeroIoi, dite_eq_left hz_pos]
    exact congrArg g (Subtype.ext (max_eq_left hz.le))

private lemma measurable_evalRescaled {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (γ : ℝ) (g : C_c(Set.Ioi (0 : ℝ), ℝ)) : Measurable (evalRescaled f γ g) :=
  ContinuousOn.measurable_piecewise
    ((continuous_extendZeroIoi g).comp_continuousOn (hf_cont.div_const γ))
    continuousOn_const measurableSet_Ioi

private lemma tendsto_finset_sum_aux {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {ι : Type*} (s : Finset ι) (f : ι → α → M) (a : ι → M)
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_rescaledEigPointProcess_lcsc {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type*} [Fintype ι]
    (μ : ι → LocallyFiniteMeasure X) (g : C_c(X, ℝ)) :
    ∫ t, g t ∂((∑ i : ι, μ i : LocallyFiniteMeasure X) : Measure X) =
      ∑ i : ι, ∫ t, g t ∂(μ i : Measure X) := by
  classical
  rw [LocallyFiniteMeasure.toMeasure_sum]
  have hint : ∀ t : Finset ι,
      Integrable g (∑ i ∈ t, (μ i : Measure X)) ∧
        ∫ x, g x ∂(∑ i ∈ t, (μ i : Measure X)) = ∑ i ∈ t, ∫ x, g x ∂(μ i : Measure X) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨g.integrable.add_measure ih.1,
        by rw [integral_add_measure g.integrable ih.1, ih.2]⟩
  exact (hint Finset.univ).2

private lemma integral_rescaledEigPointProcess {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (f : ℝ → ℝ) (γ : ℝ) (g : C_c(Set.Ioi (0 : ℝ), ℝ)) :
    ∫ t, g t ∂(rescaledEigPointProcess E f γ : Measure (Set.Ioi (0 : ℝ))) =
      ∑ i : ι, evalRescaled f γ g (E i) := by
  classical
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  rw [rescaledEigPointProcess_def, integral_rescaledEigPointProcess_lcsc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : 0 < E i
  · by_cases h2 : 0 < f (E i) / γ
    · simp only [evalRescaled, extendZeroIoi, h1, h2, ↓reduceDIte, ↓reduceIte,
        and_self, LocallyFiniteMeasure.toMeasure_dirac,
        integral_dirac' (g : Set.Ioi (0 : ℝ) → ℝ) _ g.continuous.stronglyMeasurable]
    · simp [evalRescaled, extendZeroIoi, h1, h2]
  · simp [evalRescaled, h1]

private lemma sum_eigenvalues₀_potentialMatrix {d L : ℕ} (α : ℝ) (ω : (Fin d → ℤ) → ℝ)
    (ψ : ℝ → ℝ) :
    ∑ j : Fin (Fintype.card ↥(box d L)),
        ψ ((isHermitian_potentialMatrix d L α ω).eigenvalues₀ j) =
      ∑ n ∈ box d L, ψ (potentialVal α ω n) := by
  let v : ↥(box d L) → ℝ := fun n ↦ potentialVal α ω n.1
  have hD : (Matrix.diagonal v).IsHermitian := Matrix.isHermitian_diagonal v
  have hroots : (Matrix.diagonal v).charpoly.roots = Multiset.map v Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hmult : Multiset.map hD.eigenvalues₀ Finset.univ.val = Multiset.map v Finset.univ.val := by
    have hspec := hD.roots_charpoly_eq_eigenvalues₀
    rw [hroots] at hspec
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hspec.symm
  have heq : (isHermitian_potentialMatrix d L α ω).eigenvalues₀ = hD.eigenvalues₀ := rfl
  rw [heq]
  have hsum : (Multiset.map ψ (Multiset.map hD.eigenvalues₀ Finset.univ.val)).sum =
      (Multiset.map ψ (Multiset.map v Finset.univ.val)).sum :=
    congrArg Multiset.sum (congrArg (Multiset.map ψ) hmult)
  simp only [Multiset.map_map, Function.comp_def] at hsum
  change (Multiset.map (fun j ↦ ψ (hD.eigenvalues₀ j)) Finset.univ.val).sum = _
  rw [hsum]
  exact Finset.sum_coe_sort (box d L) (fun n ↦ ψ (potentialVal α ω n))

private lemma measurableSet_exceed_Ici {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {α : ℝ}
    {X : (Fin d → ℤ) → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (γ : ℝ) (n : Fin d → ℤ) (b : ℝ) :
    MeasurableSet {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      b ≤ f (potentialVal α (fun m ↦ X m ω) n) / γ} := by
  have hV_meas : Measurable (fun ω ↦ potentialVal α (fun m ↦ X m ω) n) := by
    simp only [potentialVal_def]; exact (hX_meas n).div_const _
  have hfc : Continuous (fun u : Set.Ioi (0 : ℝ) ↦ f u.1 / γ) :=
    (hf_cont.div_const γ).comp_continuous continuous_subtype_val fun u ↦ u.2
  have himg : {u : ℝ | 0 < u ∧ b ≤ f u / γ} = Subtype.val ''
      {u : Set.Ioi (0 : ℝ) | b ≤ f u.1 / γ} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, Set.mem_Ioi]
    exact ⟨fun ⟨hu, hb⟩ ↦ ⟨u, hu, hb, rfl⟩, fun ⟨v, hv, hb, hvu⟩ ↦ hvu ▸ ⟨hv, hb⟩⟩
  rw [show {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      b ≤ f (potentialVal α (fun m ↦ X m ω) n) / γ} =
      (fun ω ↦ potentialVal α (fun m ↦ X m ω) n) ⁻¹' {u : ℝ | 0 < u ∧ b ≤ f u / γ} by rfl,
    himg]
  exact hV_meas (isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
    (isClosed_le continuous_const hfc).measurableSet)

private lemma integrable_one_sub_exp_evalRescaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (γ : ℝ) {g : C_c(Set.Ioi (0 : ℝ), ℝ)} (hg : ∀ t, 0 ≤ g t) (n : Fin d → ℤ) :
    Integrable (fun ω ↦ 1 - Real.exp (- evalRescaled f γ g
      (potentialVal α (fun m ↦ X m ω) n))) P := by
  have hV_m : Measurable (fun ω ↦ potentialVal α (fun m ↦ X m ω) n) := by
    simp only [potentialVal_def]; exact (hX_meas n).div_const _
  have hev_m := (measurable_evalRescaled hf_cont γ g).comp hV_m
  refine Integrable.of_bound
    (measurable_const.sub (Real.continuous_exp.measurable.comp hev_m.neg)).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  have hev_nn : 0 ≤ evalRescaled f γ g (potentialVal α (fun m ↦ X m ω) n) := by
    dsimp only [evalRescaled, extendZeroIoi]; split_ifs <;> [exact hg _; exact le_rfl; exact le_rfl]
  have hexp_le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hev_nn)
  have hexp_pos := Real.exp_pos (- evalRescaled f γ g (potentialVal α (fun m ↦ X m ω) n))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith

private lemma tendsto_sum_siteExceedProb_Ico {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hA1 : Assumption1 d f Γ) (hA2 : Assumption2 P α X f Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L ↦ ∑ n ∈ box d L,
      P.real {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
        a ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L ∧
        f (potentialVal α (fun m ↦ X m ω) n) / Γ L < b})
      atTop (𝓝 (intensityNu {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ) ∧ (t : ℝ) < b}).toReal) := by
  obtain ⟨_, _, _, hf_diff, _, _, _⟩ := (assumption1_def d f Γ).mp hA1
  rw [intensityNu_Ico ha hab,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (one_div_le_one_div_of_le ha hab))]
  refine (((assumption2_def P α X f Γ).mp hA2 a ha).sub
    ((assumption2_def P α X f Γ).mp hA2 b (ha.trans_le hab))).congr fun L ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  let A : Set Ω := {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
    a ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L ∧
    f (potentialVal α (fun m ↦ X m ω) n) / Γ L < b}
  let B : Set Ω := {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
    b ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L}
  have hC_eq : {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      a ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} = A ∪ B := by
    ext ω; simp only [A, B, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩)
      (fun h2 ↦ ⟨h2.1, hab.trans h2.2⟩)⟩
    rcases lt_or_ge (f (potentialVal α (fun m ↦ X m ω) n) / Γ L) b with hlt | hge
    · exact Or.inl ⟨h1, h2, hlt⟩
    · exact Or.inr ⟨h1, hge⟩
  rw [siteExceedProb_def, siteExceedProb_def]
  change P.real {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
    a ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} - P.real B = P.real A
  rw [hC_eq]
  rw [measureReal_union (s₁ := A) (s₂ := B)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2.2)
    (measurableSet_exceed_Ici hX_meas hf_diff.continuousOn (Γ L) n b), add_sub_cancel_right]

private lemma tendsto_sum_one_sub_exp_potential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hA1 : Assumption1 d f Γ) (hA2 : Assumption2 P α X f Γ)
    {g : C_c(Set.Ioi (0 : ℝ), ℝ)} (hg : ∀ t, 0 ≤ g t) :
    Tendsto (fun L ↦ ∑ n ∈ box d L,
      ∫ ω, (1 - Real.exp (- evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n))) ∂P)
      atTop (𝓝 (∫ t, (1 - Real.exp (- g t)) ∂intensityNu)) := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨_, _, _, hf_diff, _, _, _⟩ := (assumption1_def d f Γ).mp hA1
  let h : C_c(Set.Ioi (0 : ℝ), ℝ) :=
    ⟨⟨fun t ↦ 1 - Real.exp (- g t),
        continuous_const.sub (Real.continuous_exp.comp g.continuous.neg)⟩,
      HasCompactSupport.comp_left (g := fun y : ℝ ↦ 1 - Real.exp (- y)) g.hasCompactSupport
        (by simp)⟩
  have hh_nn (t : Set.Ioi (0 : ℝ)) : 0 ≤ h t := by
    change 0 ≤ 1 - Real.exp (- g t); linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg t))]
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_Ioo_tsupport_subset g
  rw [Metric.tendsto_nhds]; intro ε hε
  let M_nu : ℝ := 1 / a - 1 / b + 1
  have hM_nu_pos : 0 < M_nu := by linarith [sub_nonneg.mpr (one_div_le_one_div_of_le ha hab.le)]
  let η : ℝ := ε / (4 * M_nu)
  have hη_pos : 0 < η := by positivity
  have : CompactSpace ↥(Set.Icc a b) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Set.Icc a b))
  let φ : Set.Icc a b → Set.Ioi (0 : ℝ) := fun x ↦ ⟨x.1, ha.trans_le x.2.1⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (α := Set.Icc a b)
      (h.continuous.comp (continuous_subtype_val.subtype_mk
        fun x : Set.Icc a b ↦ ha.trans_le (Set.mem_Icc.mp x.2).1))) η hη_pos
  let N : ℕ := Nat.floor ((b - a) / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]; have hlt := Nat.lt_floor_add_one ((b - a) / δ)
    rw [div_lt_iff₀ hδ_pos] at hlt; simpa [N, mul_comm] using hlt
  let pt : ℕ → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / (N : ℝ))
  have hpt_mono : ∀ j ≤ N, a ≤ pt j ∧ pt j ≤ b := fun j hj ↦ by
    dsimp only [pt]; have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
    refine ⟨by nlinarith [show 0 < (b - a) / (N : ℝ) by positivity], ?_⟩
    calc a + (j : ℝ) * ((b - a) / (N : ℝ)) ≤ a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
      _ = b := by field_simp [hN_pos.ne']; ring
  have hpt_lt (j : Fin N) : pt j.1 < pt (j.1 + 1) := by
    dsimp only [pt]; push_cast; nlinarith [show 0 < (b - a) / (N : ℝ) by positivity]
  let lo : Fin N → ℝ := fun j ↦ max (h (φ ⟨pt j.1, hpt_mono j.1 j.2.le⟩) - η) 0
  let hi : Fin N → ℝ := fun j ↦ h (φ ⟨pt j.1, hpt_mono j.1 j.2.le⟩) + η
  have hpart : ∀ t : Set.Ioi (0 : ℝ),
      (a ≤ (t : ℝ) ∧ (t : ℝ) < b) ↔ ∃! j : Fin N, pt j.1 ≤ (t : ℝ) ∧ (t : ℝ) < pt (j.1 + 1) := by
    intro t; refine ⟨fun ⟨hta, htb⟩ ↦ ?_, fun ⟨j, hj, _⟩ ↦
      ⟨(hpt_mono j.1 j.2.le).1.trans hj.1, hj.2.trans_le (hpt_mono (j.1 + 1) j.2).2⟩⟩
    let idx : ℕ := Nat.floor (((t : ℝ) - a) / ((b - a) / (N : ℝ)))
    have hstep_pos : 0 < (b - a) / (N : ℝ) := by positivity
    have hq_nn : 0 ≤ ((t : ℝ) - a) / ((b - a) / (N : ℝ)) := div_nonneg (by linarith) hstep_pos.le
    have hidx_lt : idx < N := (Nat.floor_lt hq_nn).mpr (by
      rw [div_lt_iff₀ hstep_pos]
      calc (t : ℝ) - a < b - a := by linarith
        _ = (N : ℝ) * ((b - a) / (N : ℝ)) := by field_simp [hN_pos.ne'])
    have hlo_t : pt idx ≤ (t : ℝ) := by
      dsimp only [pt, idx]
      have h1 := Nat.floor_le hq_nn; rw [le_div_iff₀ hstep_pos] at h1; linarith
    have hhi_t : (t : ℝ) < pt (idx + 1) := by
      dsimp only [pt, idx]; push_cast
      have h1 := Nat.lt_floor_add_one (((t : ℝ) - a) / ((b - a) / (N : ℝ)))
      rw [div_lt_iff₀ hstep_pos] at h1; linarith
    refine ⟨⟨idx, hidx_lt⟩, ⟨hlo_t, hhi_t⟩, fun j hj ↦ ?_⟩
    ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : pt (j.1 + 1) ≤ pt idx := by dsimp only [pt]; gcongr; exact Nat.cast_le.mpr hlt
      linarith [hj.2, hlo_t]
    · have : pt (idx + 1) ≤ pt j.1 := by dsimp only [pt]; gcongr; exact Nat.cast_le.mpr hgt
      linarith [hj.1, hhi_t]
  let I_set : Fin N → Set (Set.Ioi (0 : ℝ)) :=
    fun j ↦ {t | pt j.1 ≤ (t : ℝ) ∧ (t : ℝ) < pt (j.1 + 1)}
  have hI_meas (j : Fin N) : MeasurableSet (I_set j) :=
    (measurableSet_le measurable_const continuous_subtype_val.measurable).inter
      (measurableSet_lt continuous_subtype_val.measurable measurable_const)
  have h_ptwise (t : Set.Ioi (0 : ℝ)) :
      ∑ j : Fin N, (I_set j).indicator (fun _ ↦ lo j) t ≤ h t ∧
        h t ≤ ∑ j : Fin N, (I_set j).indicator (fun _ ↦ hi j) t := by
    by_cases htab : a ≤ (t : ℝ) ∧ (t : ℝ) < b
    · obtain ⟨j₀, hj₀, huniq⟩ := (hpart t).mp htab
      have hsum_eq (c : Fin N → ℝ) : ∑ j : Fin N, (I_set j).indicator (fun _ ↦ c j) t = c j₀ := by
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀ _
        · intro j _ hne; exact Set.indicator_of_notMem (fun hm ↦ hne (huniq j hm)) _
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      rw [hsum_eq lo, hsum_eq hi]
      have ht_ab : (t : ℝ) ∈ Set.Icc a b :=
        ⟨(hpt_mono j₀.1 j₀.2.le).1.trans hj₀.1, hj₀.2.le.trans (hpt_mono (j₀.1 + 1) j₀.2).2⟩
      have hval := hδ (show dist (⟨(t : ℝ), ht_ab⟩ : Set.Icc a b)
          ⟨pt j₀.1, hpt_mono j₀.1 j₀.2.le⟩ < δ by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj₀.1)]
        have : (t : ℝ) - pt j₀.1 < (b - a) / (N : ℝ) := by
          have := hj₀.2; dsimp only [pt] at this ⊢; push_cast at this; linarith
        exact this.trans hstep_lt)
      rw [Real.dist_eq, abs_lt] at hval
      change -η < h t - h (φ ⟨pt j₀.1, hpt_mono j₀.1 j₀.2.le⟩) ∧
        h t - h (φ ⟨pt j₀.1, hpt_mono j₀.1 j₀.2.le⟩) < η at hval
      exact ⟨max_le (by linarith) (hh_nn t), by linarith⟩
    · have h0 : ∀ j : Fin N, t ∉ I_set j := fun j hm ↦
        htab ⟨(hpt_mono j.1 j.2.le).1.trans hm.1, hm.2.trans_le (hpt_mono (j.1 + 1) j.2).2⟩
      have hnt : t ∉ tsupport g := fun hm ↦ htab ⟨(hsupp t hm).1.le, (hsupp t hm).2⟩
      simp [h, image_eq_zero_of_notMem_tsupport hnt, h0]
  let L_lim : ℝ := ∑ j : Fin N, lo j * (intensityNu (I_set j)).toReal
  let U_lim : ℝ := ∑ j : Fin N, hi j * (intensityNu (I_set j)).toReal
  have hfin_I (j : Fin N) : intensityNu (I_set j) ≠ ⊤ := by
    rw [intensityNu_Ico (ha.trans_le (hpt_mono j.1 j.2.le).1) (hpt_lt j).le]
    exact ENNReal.ofReal_ne_top
  have hint_sand : L_lim ≤ ∫ t, h t ∂intensityNu ∧ ∫ t, h t ∂intensityNu ≤ U_lim := by
    have hint_step (c : Fin N → ℝ) :
        ∑ j : Fin N, c j * (intensityNu (I_set j)).toReal =
          ∫ t, ∑ j : Fin N, (I_set j).indicator (fun _ ↦ c j) t ∂intensityNu := by
      rw [integral_finsetSum Finset.univ fun j _ ↦
        (integrableOn_const (hs := hfin_I j)).integrable_indicator (hI_meas j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator (hI_meas j), setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [show L_lim = _ from hint_step lo, show U_lim = _ from hint_step hi]
    exact ⟨integral_mono (integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_const (hs := hfin_I j)).integrable_indicator (hI_meas j)) h.integrable
        fun t ↦ (h_ptwise t).1,
      integral_mono h.integrable (integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_const (hs := hfin_I j)).integrable_indicator (hI_meas j))
        fun t ↦ (h_ptwise t).2⟩
  have hgap : U_lim - L_lim < ε / 2 := by
    have hsum_nu : ∑ j : Fin N, (intensityNu (I_set j)).toReal = 1 / a - 1 / b := by
      have hdisj : Pairwise (fun j₁ j₂ : Fin N ↦ Disjoint (I_set j₁) (I_set j₂)) := by
        intro j₁ j₂ hne; rw [Set.disjoint_left]; intro t ht₁ ht₂
        exact hne (((hpart t).mp ⟨(hpt_mono j₁.1 j₁.2.le).1.trans ht₁.1,
          ht₁.2.trans_le (hpt_mono (j₁.1 + 1) j₁.2).2⟩).unique ht₁ ht₂)
      have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin N)), I_set j) =
          {t : Set.Ioi (0 : ℝ) | a ≤ (t : ℝ) ∧ (t : ℝ) < b} := by
        ext t
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, I_set, Set.mem_ofPred_eq]
        exact ⟨fun ⟨j, hj⟩ ↦ (hpart t).mpr ⟨j, hj, fun j' hj' ↦
          ((hpart t).mp ⟨(hpt_mono j.1 j.2.le).1.trans hj.1,
            hj.2.trans_le (hpt_mono (j.1 + 1) j.2).2⟩).unique hj' hj⟩,
          fun ht ↦ let ⟨j, hj, _⟩ := (hpart t).mp ht; ⟨j, hj⟩⟩
      rw [← ENNReal.toReal_sum (fun j _ ↦ hfin_I j),
        ← measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hdisj hne) (fun j _ ↦ hI_meas j),
        hunion, intensityNu_Ico ha hab.le,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (one_div_le_one_div_of_le ha hab.le))]
    have hdiff_le : U_lim - L_lim ≤ 2 * η * ∑ j : Fin N, (intensityNu (I_set j)).toReal := by
      dsimp only [U_lim, L_lim]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : hi j - lo j ≤ 2 * η := by
        dsimp only [hi, lo]; linarith [le_max_left (h (φ ⟨pt j.1, hpt_mono j.1 j.2.le⟩) - η) 0]
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
    rw [hsum_nu] at hdiff_le
    have h1 : 2 * η * (1 / a - 1 / b) < 2 * η * M_nu := by gcongr; dsimp only [M_nu]; linarith
    have h2 : 2 * η * M_nu = ε / 2 := by dsimp only [η]; field_simp [hM_nu_pos.ne']; ring
    linarith
  let E_ev : ℕ → (Fin d → ℤ) → Fin N → Set Ω := fun L n j ↦
    {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      pt j.1 ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L ∧
      f (potentialVal α (fun m ↦ X m ω) n) / Γ L < pt (j.1 + 1)}
  have hE_meas (L : ℕ) (n : Fin d → ℤ) (j : Fin N) : MeasurableSet (E_ev L n j) := by
    rw [show E_ev L n j = {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
          pt j.1 ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} \
        {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
          pt (j.1 + 1) ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} by
      ext ω; simp only [E_ev, Set.mem_ofPred_eq, Set.mem_sdiff]; grind]
    exact (measurableSet_exceed_Ici hX_meas hf_diff.continuousOn (Γ L) n (pt j.1)).diff
      (measurableSet_exceed_Ici hX_meas hf_diff.continuousOn (Γ L) n (pt (j.1 + 1)))
  have h_pt_sand (L : ℕ) (n : Fin d → ℤ) (ω : Ω) :
      (∑ j : Fin N, (E_ev L n j).indicator (fun _ ↦ lo j) ω) ≤
        (1 - Real.exp (- evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n))) ∧
      (1 - Real.exp (- evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n))) ≤
        (∑ j : Fin N, (E_ev L n j).indicator (fun _ ↦ hi j) ω) := by
    by_cases hy_pos : 0 < potentialVal α (fun m ↦ X m ω) n ∧
        0 < f (potentialVal α (fun m ↦ X m ω) n) / Γ L
    · let t : Set.Ioi (0 : ℝ) := ⟨f (potentialVal α (fun m ↦ X m ω) n) / Γ L, hy_pos.2⟩
      rw [show 1 - Real.exp (- evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n)) = h t by
        simp [evalRescaled, extendZeroIoi, hy_pos.1, hy_pos.2, h, t]]
      refine ⟨(Finset.sum_le_sum fun j _ ↦ ?_).trans (h_ptwise t).1,
        (h_ptwise t).2.trans (Finset.sum_le_sum fun j _ ↦ ?_)⟩ <;>
      · by_cases hj : ω ∈ E_ev L n j
        · have hjt : t ∈ I_set j := ⟨hj.2.1, hj.2.2⟩; simp [hj, hjt]
        · have hjt : t ∉ I_set j := fun hm ↦ hj ⟨hy_pos.1, hm.1, hm.2⟩; simp [hj, hjt]
    · have hval0 : 1 - Real.exp (- evalRescaled f (Γ L) g
          (potentialVal α (fun m ↦ X m ω) n)) = 0 := by
        dsimp only [evalRescaled, extendZeroIoi]; split_ifs with h1 h2
        · exfalso; exact hy_pos ⟨h1, h2⟩
        · simp
        · simp
      have hsum0 (c : Fin N → ℝ) : ∑ j : Fin N, (E_ev L n j).indicator (fun _ ↦ c j) ω = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
          (fun (hm : ω ∈ E_ev L n j) ↦
            hy_pos ⟨hm.1, (ha.trans_le (hpt_mono j.1 j.2.le).1).trans_le hm.2.1⟩) _
      rw [hval0, hsum0 lo, hsum0 hi]; exact ⟨le_rfl, le_rfl⟩
  have h_fin_sand (L : ℕ) :
      (∑ j : Fin N, lo j * ∑ n ∈ box d L, P.real (E_ev L n j)) ≤
        (∑ n ∈ box d L, ∫ ω, (1 - Real.exp (- evalRescaled f (Γ L) g
          (potentialVal α (fun m ↦ X m ω) n))) ∂P) ∧
      (∑ n ∈ box d L, ∫ ω, (1 - Real.exp (- evalRescaled f (Γ L) g
          (potentialVal α (fun m ↦ X m ω) n))) ∂P) ≤
        (∑ j : Fin N, hi j * ∑ n ∈ box d L, P.real (E_ev L n j)) := by
    have h_step_eq (c : Fin N → ℝ) :
        (∑ j : Fin N, c j * ∑ n ∈ box d L, P.real (E_ev L n j)) =
          ∑ n ∈ box d L, ∫ ω, ∑ j : Fin N, (E_ev L n j).indicator (fun _ ↦ c j) ω ∂P := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦
        (integrable_const (c j)).indicator (hE_meas L n j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator (hE_meas L n j), setIntegral_const, smul_eq_mul, mul_comm]
    rw [h_step_eq lo, h_step_eq hi]
    exact ⟨Finset.sum_le_sum fun n _ ↦ integral_mono
        (integrable_finsetSum Finset.univ fun j _ ↦
          (integrable_const (lo j)).indicator (hE_meas L n j))
        (integrable_one_sub_exp_evalRescaled hX_meas hf_diff.continuousOn (Γ L) hg n)
        fun ω ↦ (h_pt_sand L n ω).1,
      Finset.sum_le_sum fun n _ ↦ integral_mono
        (integrable_one_sub_exp_evalRescaled hX_meas hf_diff.continuousOn (Γ L) hg n)
        (integrable_finsetSum Finset.univ fun j _ ↦
          (integrable_const (hi j)).indicator (hE_meas L n j))
        fun ω ↦ (h_pt_sand L n ω).2⟩
  have hL_tendsto := tendsto_finset_sum_aux Finset.univ
    (fun j L ↦ lo j * ∑ n ∈ box d L, P.real (E_ev L n j))
    (fun j ↦ lo j * (intensityNu (I_set j)).toReal) fun j _ ↦
      tendsto_const_nhds.mul (tendsto_sum_siteExceedProb_Ico hX_meas hA1 hA2
        (ha.trans_le (hpt_mono j.1 j.2.le).1) (hpt_lt j).le)
  have hU_tendsto := tendsto_finset_sum_aux Finset.univ
    (fun j L ↦ hi j * ∑ n ∈ box d L, P.real (E_ev L n j))
    (fun j ↦ hi j * (intensityNu (I_set j)).toReal) fun j _ ↦
      tendsto_const_nhds.mul (tendsto_sum_siteExceedProb_Ico hX_meas hA1 hA2
        (ha.trans_le (hpt_mono j.1 j.2.le).1) (hpt_lt j).le)
  filter_upwards [Metric.tendsto_nhds.mp hL_tendsto (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hU_tendsto (ε / 2) (half_pos hε)] with L hLL hUL
  rw [Real.dist_eq, abs_lt] at hLL hUL ⊢
  have h_lo_gt : L_lim - ε / 2 < ∑ i : Fin N, lo i * ∑ n ∈ box d L, P.real (E_ev L n i) := by
    change -(ε / 2) < _ - L_lim ∧ _ - L_lim < ε / 2 at hLL
    linarith [hLL.1]
  have h_hi_lt : ∑ i : Fin N, hi i * ∑ n ∈ box d L, P.real (E_ev L n i) < U_lim + ε / 2 := by
    change -(ε / 2) < _ - U_lim ∧ _ - U_lim < ε / 2 at hUL
    linarith [hUL.2]
  have hInt_eq : ∫ t, (1 - Real.exp (- g t)) ∂intensityNu = ∫ t, h t ∂intensityNu := rfl
  rw [hInt_eq]
  have hgap1 : (∫ t, h t ∂intensityNu) - L_lim < ε / 2 := by linarith [hint_sand.2, hgap]
  have hgap2 : U_lim - (∫ t, h t ∂intensityNu) < ε / 2 := by linarith [hint_sand.1, hgap]
  exact ⟨by linarith [(h_fin_sand L).1], by linarith [(h_fin_sand L).2]⟩

private lemma neg_sub_two_sq_le_log_one_sub {u : ℝ} (hu1 : u ≤ 1 / 2) :
    - u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ - u := by
  have hpos : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp [hpos.ne']; ring] at hinv
  have hquad : u / (1 - u) ≤ u + 2 * u ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith
  linarith

/-- **First Lemma 2**: under i.i.d. site variables with tail inverse `f` and Assumptions 1 and 2,
the rescaled diagonal potential point process `ξ_L^V` converges in distribution (in the vague
topology on locally finite measures on `(0, ∞)`) to `poissonPointProcessNu`. -/
theorem potentialPointProcess_tendsto_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {X : (Fin d → ℤ) → Ω → ℝ} {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ)
    (hA2 : Assumption2 P α X f Γ) :
    Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      atTop (𝓝 poissonPointProcessNu) := by
  obtain ⟨_, _, _, hf_diff, _, _, _⟩ := (assumption1_def d f Γ).mp hA1
  rw [tendsto_poissonPointProcessNu_iff_laplace fun L ↦
    measurable_potentialPointProcess_of_continuousOn_Ioi
      (L := L) α hX_meas hf_diff.continuousOn Γ]
  intro g hg
  obtain ⟨a, _, ha, _, hsupp⟩ := exists_Ioo_tsupport_subset g
  let q : ℕ → (Fin d → ℤ) → ℝ := fun L n ↦
    ∫ ω, (1 - Real.exp (- evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n))) ∂P
  have h_fac (L : ℕ) :
      (∫ ω, Real.exp (- ∫ t, g t ∂(potentialPointProcess d L α f Γ (fun m ↦ X m ω) :
          Measure (Set.Ioi (0 : ℝ)))) ∂P) = ∏ n ∈ box d L, (1 - q L n) := by
    have hpt (ω : Ω) :
        Real.exp (- ∫ t, g t ∂(potentialPointProcess d L α f Γ (fun m ↦ X m ω) :
          Measure (Set.Ioi (0 : ℝ)))) =
        ∏ n : ↥(box d L), Real.exp (- evalRescaled f (Γ L) g ((X n.1 ω) / (bracket n.1) ^ α)) := by
      rw [potentialPointProcess_def, integral_rescaledEigPointProcess,
        sum_eigenvalues₀_potentialMatrix, ← Finset.sum_neg_distrib, Real.exp_sum,
        ← Finset.prod_coe_sort (box d L)]
      refine Finset.prod_congr rfl fun n _ ↦ ?_; rw [potentialVal_def]
    simp_rw [hpt]
    let φ : ↥(box d L) → ℝ → ℝ :=
      fun n u ↦ Real.exp (- evalRescaled f (Γ L) g (u / (bracket n.1) ^ α))
    have hφ_meas (n : ↥(box d L)) : Measurable (φ n) :=
      Real.continuous_exp.measurable.comp
        (((measurable_evalRescaled hf_diff.continuousOn (Γ L) g).comp
          (measurable_id.div_const _)).neg)
    rw [(hX_indep.precomp Subtype.val_injective).integral_fun_prod_comp
      (fun n ↦ (hX_meas n.1).aemeasurable) (fun n ↦ (hφ_meas n).aestronglyMeasurable),
      ← Finset.prod_coe_sort (box d L) (fun n ↦ 1 - q L n)]
    refine Finset.prod_congr rfl fun n _ ↦ ?_; dsimp only [φ, q]
    have hint_φ : Integrable (fun ω ↦ Real.exp (- evalRescaled f (Γ L) g
        (potentialVal α (fun m ↦ X m ω) n.1))) P := by
      have hm : Measurable (fun ω ↦ Real.exp (- evalRescaled f (Γ L) g
          (potentialVal α (fun m ↦ X m ω) n.1))) := by
        simpa only [Function.comp_def, φ, potentialVal_def] using (hφ_meas n).comp (hX_meas n.1)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hev_nn : 0 ≤ evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n.1) := by
        dsimp only [evalRescaled, extendZeroIoi]
        split_ifs <;> [exact hg _; exact le_rfl; exact le_rfl]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hev_nn)
    rw [integral_sub (integrable_const 1) hint_φ, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, potentialVal_def]; ring
  have hq_nn (L : ℕ) (n : Fin d → ℤ) : 0 ≤ q L n := by
    refine integral_nonneg fun ω ↦ ?_
    have hev_nn : 0 ≤ evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n) := by
      dsimp only [evalRescaled, extendZeroIoi]
      split_ifs <;> [exact hg _; exact le_rfl; exact le_rfl]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hev_nn))
  have hq_le (L : ℕ) (n : Fin d → ℤ) : q L n ≤ siteExceedProb P α X f Γ L n a := by
    let A : Set Ω := {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      a ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L}
    have hA_meas : MeasurableSet A :=
      measurableSet_exceed_Ici (α := α) hX_meas hf_diff.continuousOn (Γ L) n a
    rw [siteExceedProb_def, show P.real A = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]]
    refine integral_mono
      (integrable_one_sub_exp_evalRescaled hX_meas hf_diff.continuousOn (Γ L) hg n)
      ((integrable_const (1 : ℝ)).indicator hA_meas) fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · simp only [hω, Set.indicator_of_mem]
      linarith [Real.exp_pos (- evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n))]
    · simp only [hω, not_false_eq_true, Set.indicator_of_notMem]
      have h0 : evalRescaled f (Γ L) g (potentialVal α (fun m ↦ X m ω) n) = 0 := by
        dsimp only [evalRescaled, extendZeroIoi]; split_ifs with h1 h2
        · exact image_eq_zero_of_notMem_tsupport fun hm ↦
            not_lt.mpr (hsupp _ hm).1.le (lt_of_not_ge fun hge ↦ hω ⟨h1, hge⟩)
        · rfl
        · rfl
      simp [h0]
  have hsum1 := tendsto_sum_one_sub_exp_potential hX_meas hA1 hA2 hg
  have hM0 := lemma1_zero hα hX_ident htail hA1 ha
  have hq_le_sup (L : ℕ) {n : Fin d → ℤ} (hn : n ∈ box d L) :
      q L n ≤ Finset.univ.sup' Finset.univ_nonempty
        fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 a :=
    (hq_le L n).trans (Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 a)
      (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L))))
  have hsum2 : Tendsto (fun L ↦ ∑ n ∈ box d L, (q L n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hM0.mul ((assumption2_def P α X f Γ).mp hA2 a ha))
      (Eventually.of_forall fun L ↦ Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
      (Eventually.of_forall fun L ↦ ?_)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
    have h1 := hq_le L n
    have h2 : siteExceedProb P α X f Γ L n a ≤ Finset.univ.sup' Finset.univ_nonempty
        fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 a :=
      Finset.le_sup' (fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 a)
        (Finset.mem_univ (⟨n, hn⟩ : ↥(box d L)))
    calc (q L n) ^ 2 = q L n * q L n := sq _
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty
            fun m : ↥(box d L) ↦ siteExceedProb P α X f Γ L m.1 a) *
          siteExceedProb P α X f Γ L n a :=
          mul_le_mul (hq_le_sup L hn) h1 (hq_nn L n) (measureReal_nonneg.trans h2)
  have hlog : Tendsto (fun L ↦ Real.log (∏ n ∈ box d L, (1 - q L n))) atTop
      (𝓝 (- ∫ t, (1 - Real.exp (- g t)) ∂intensityNu)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hsum1.neg.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hsum2))
      hsum1.neg ?_ ?_
    · filter_upwards [hM0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hML
      rw [Real.log_prod (fun n hn ↦ by linarith [hq_le_sup L hn]), ← Finset.sum_neg_distrib,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun n hn ↦
        (neg_sub_two_sq_le_log_one_sub (by linarith [hq_le_sup L hn])).1
    · filter_upwards [hM0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hML
      rw [Real.log_prod (fun n hn ↦ by linarith [hq_le_sup L hn]), ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun n hn ↦
        (neg_sub_two_sq_le_log_one_sub (by linarith [hq_le_sup L hn])).2
  refine (((Real.continuous_exp.tendsto _).comp hlog).congr' ?_).congr fun L ↦ (h_fac L).symm
  filter_upwards [hM0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hML
  exact Real.exp_log (Finset.prod_pos fun n hn ↦ by linarith [hq_le_sup L hn])

end FirstLemma2

end Papers.arxiv_2204_13947
