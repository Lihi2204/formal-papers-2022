module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00035.Construction

import Mathlib.Probability.Independence.Integration

/-!
# Continuity and Closed-Graph Identification of Statistically Self-Affine Functions

This module proves almost-sure continuity of the limit function `statSelfAffineFun` and
identifies its graph with the random attractor $\Gamma = \bigcap_{n \ge 1} \bigcup_{w \in
\mathcal{I}_n} R_w$:
* exponential moment decay $\exists r > 1,\, \sum_i \mathbb{E}[a_i^r] < 1$
  (`exists_sum_integral_rpow_lt_one`) and exact product identity for
  $\sum_{w \in \mathcal{I}_n} \mathbb{E}[h_w^r]$ (`integral_sum_wordHeight_rpow`);
* the good-realization event (`GoodRealization`) where $\max_{w \in \mathcal{I}_n} h_w \to 0$,
  together with its full-measure proof (`ae_goodRealization`) via Markov's inequality and the
  first Borel--Cantelli lemma;
* the measurable limit function `statSelfAffineFun`, its joint measurability
  (`measurable_uncurry_statSelfAffineFun`), pointwise rectangle bounds, endpoint evaluations at
  $b_w$ and $b_{w'}$, graph equality (`attractorSet_eq_graph_of_goodRealization`), and continuity
  via the closed-graph theorem on $[0, 1]^2$;
* almost-sure continuity and graph identification (`ae_continuous_and_attractorSet_eq_graph`,
  `ae_exists_continuous_unit_graph`).

## Main declarations

* `Papers.«arxiv-2208.00035».exists_sum_integral_rpow_lt_one`,
  `Papers.«arxiv-2208.00035».integral_sum_wordHeight_rpow`: moment decay for $r > 1$.
* `Papers.«arxiv-2208.00035».GoodRealization`,
  `Papers.«arxiv-2208.00035».ae_goodRealization`: uniform height decay on full measure.
* `Papers.«arxiv-2208.00035».statSelfAffineFun`,
  `Papers.«arxiv-2208.00035».measurable_uncurry_statSelfAffineFun`,
  `Papers.«arxiv-2208.00035».measurable_statSelfAffineFun`: measurable limit function.
* `Papers.«arxiv-2208.00035».statSelfAffineFun_wordLeftPt`,
  `Papers.«arxiv-2208.00035».statSelfAffineFun_wordRightPt`,
  `Papers.«arxiv-2208.00035».attractorSet_eq_graph_of_goodRealization`,
  `Papers.«arxiv-2208.00035».continuousOn_statSelfAffineFun_of_goodRealization`,
  `Papers.«arxiv-2208.00035».continuous_statSelfAffineFun_of_goodRealization`:
  deterministic continuity and graph identification on good realizations.
* `Papers.«arxiv-2208.00035».ae_continuous_and_attractorSet_eq_graph`,
  `Papers.«arxiv-2208.00035».ae_exists_continuous_unit_graph`: almost-sure continuity and
  graph identification of $\Gamma$.

## Source correspondence

* `random-self-affine-functions.tex`:
  - `\label{prop:cont}`, `\label{def of F}`, and `\label{eq:max-height}`:
    `exists_sum_integral_rpow_lt_one`, `integral_sum_wordHeight_rpow`, `GoodRealization`,
    `ae_goodRealization`, `statSelfAffineFun`, `ae_continuous_and_attractorSet_eq_graph`,
    `ae_exists_continuous_unit_graph`.

## Formalization notes

Uses the sibling-difference convention documented in `Construction.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

section Continuity

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}

private lemma tendsto_integral_baseRatio_rpow (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] (i : Fin m) :
    Tendsto (fun r : ℕ ↦ ∫ θ, baseRatio Y i θ ^ (r : ℝ) ∂μ) atTop (𝓝 0) := by
  have h_meas : ∀ r : ℕ, AEStronglyMeasurable (fun θ ↦ baseRatio Y i θ ^ (r : ℝ)) μ := fun r ↦
    ((measurable_baseRatio i
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) [])).pow_const
        (r : ℝ)).aestronglyMeasurable
  have h_bound : ∀ r : ℕ, ∀ᵐ θ ∂μ, ‖baseRatio Y i θ ^ (r : ℝ)‖ ≤ (1 : ℝ) := fun r ↦
    ae_of_all μ fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (baseRatio_nonneg Y i θ) _)]
      exact Real.rpow_le_one (baseRatio_nonneg Y i θ)
        (baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)) (Nat.cast_nonneg r)
  have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun r : ℕ ↦ baseRatio Y i θ ^ (r : ℝ)) atTop (𝓝 0) := by
    filter_upwards [ae_baseRatio_lt_one (μ := μ) (Y := Y) P i] with θ hθ
    have ht : Tendsto (fun r : ℕ ↦ baseRatio Y i θ ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (baseRatio_nonneg Y i θ) hθ
    simpa [Real.rpow_natCast] using ht
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) h_meas
    (integrable_const 1) h_bound h_lim

/-- There exists $r > 1$ such that $\rho := \sum_{i=0}^{m-1} \mathbb{E}[a_i^r] < 1$. -/
theorem exists_sum_integral_rpow_lt_one (P : UnitPartition m) [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∃ r : ℝ, 1 < r ∧ ∑ i : Fin m, ∫ θ, baseRatio Y i θ ^ r ∂μ < 1 := by
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i : Fin m, ∫ θ, baseRatio Y i θ ^ (n : ℝ) ∂μ)
      atTop (𝓝 (∑ _i : Fin m, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_integral_baseRatio_rpow P i
  rw [Finset.sum_const_zero] at hsum
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsum.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨((max N 2 : ℕ) : ℝ), ?_, hN (max N 2) (le_max_left N 2)⟩
  have hn2 : (2 : ℝ) ≤ ((max N 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (le_max_right N 2)
  linarith

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product expectation identity:
$\sum_{w \in \mathcal{I}_n} \mathbb{E}[h_w^r] =
\bigl(\sum_{i=0}^{m-1} \mathbb{E}[a_i^r]\bigr)^n$. -/
theorem integral_sum_wordHeight_rpow [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (n : ℕ) (r : ℝ) :
    ∑ w ∈ wordsOfLength m n, ∫ θ, wordHeight Y w θ ^ r ∂μ =
      (∑ i : Fin m, ∫ θ, baseRatio Y i θ ^ r ∂μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_wordsOfLength_succ, pow_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlen_w : w.length = n := mem_wordsOfLength.mp hw
    let f : Fin (n + 1) → Θ → ℝ := fun k θ ↦
      stepRatio Y (w.take k.1) (if hk : k.1 < n then w[k.1]'(hlen_w ▸ hk) else i) θ ^ r
    have hinj : Function.Injective (fun k : Fin (n + 1) ↦ w.take k.1) := by
      intro a b hab
      have hlen := congrArg List.length hab
      simp only [List.length_take, hlen_w] at hlen
      rw [min_eq_left (Nat.lt_succ_iff.mp a.2), min_eq_left (Nat.lt_succ_iff.mp b.2)] at hlen
      exact Fin.ext hlen
    have hind : iIndepFun f μ :=
      (iIndepFun_stepRatio (Y := Y) (μ := μ) (fun k : Fin (n + 1) ↦ w.take k.1) hinj
        (fun k : Fin (n + 1) ↦ if hk : k.1 < n then w[k.1]'(hlen_w ▸ hk) else i)).comp
          (fun _ x ↦ x ^ r) fun _ ↦ measurable_id.pow_const r
    have hmeas_f : ∀ k : Fin (n + 1), AEStronglyMeasurable (f k) μ := fun k ↦
      ((measurable_stepRatio (w.take k.1) _
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).pow_const
        r).aestronglyMeasurable
    have hprod_w : (fun θ ↦ wordHeight Y (w ++ [i]) θ ^ r) =
        fun θ ↦ ∏ k : Fin (n + 1), f k θ := by
      ext θ
      have hpow_prod : wordHeight Y (w ++ [i]) θ ^ r =
          ∏ k : Fin (w ++ [i]).length, wordRatio Y ((w ++ [i]).take (k.1 + 1)) θ ^ r := by
        rw [wordHeight_eq_prod]
        exact finset_prod_rpow _ _ (fun k _ ↦ wordRatio_nonneg _ _ _) r
      have hlen_wi : n + 1 = (w ++ [i]).length := by simp [hlen_w]
      rw [hpow_prod, ← Fin.prod_congr' _ hlen_wi]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Fin.cast, f]
      by_cases hk : k.1 < n
      · have htake : (w ++ [i]).take (k.1 + 1) = w.take k.1 ++ [w[k.1]'(hlen_w ▸ hk)] := by
          rw [List.take_append_of_le_length (by omega), List.take_add_one,
            List.getElem?_eq_getElem (hlen_w ▸ hk), Option.toList_some]
        rw [htake, wordRatio_append_singleton]
        split_ifs
        rfl
      · have hkn : k.1 = n := by omega
        have htake : (w ++ [i]).take (k.1 + 1) = w ++ [i] := by
          rw [hkn, ← hlen_w, List.take_length_add_append]; simp
        have htake_w : w.take k.1 = w := by rw [hkn, ← hlen_w, List.take_length]
        rw [htake, htake_w, wordRatio_append_singleton]
        split_ifs
        rfl
    rw [hprod_w, hind.integral_fun_prod_eq_prod_integral hmeas_f, Fin.prod_univ_castSucc]
    have hlast : μ[f (Fin.last n)] = ∫ θ, baseRatio Y i θ ^ r ∂μ := by
      have hflast : f (Fin.last n) = fun θ ↦ stepRatio Y w i θ ^ r := by
        ext θ
        have htake_w : w.take n = w := by rw [← hlen_w, List.take_length]
        simp [f, htake_w]
      rw [hflast]
      exact ((identDistrib_stepRatio w i).comp (measurable_id.pow_const r)).integral_eq
    have hpref : (∏ k : Fin n, μ[f k.castSucc]) = ∫ θ, wordHeight Y w θ ^ r ∂μ := by
      have hind_sub : iIndepFun (fun k : Fin n ↦ f k.castSucc) μ :=
        hind.precomp (Fin.castSucc_injective n)
      have hprod_pref : (fun θ ↦ wordHeight Y w θ ^ r) = fun θ ↦ ∏ k : Fin n, f k.castSucc θ := by
        ext θ
        have hpow_prod : wordHeight Y w θ ^ r =
            ∏ k : Fin w.length, wordRatio Y (w.take (k.1 + 1)) θ ^ r := by
          rw [wordHeight_eq_prod]
          exact finset_prod_rpow _ _ (fun k _ ↦ wordRatio_nonneg _ _ _) r
        rw [hpow_prod, ← Fin.prod_congr' _ hlen_w.symm]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have htake : w.take (k.1 + 1) = w.take k.1 ++ [w[k.1]'(hlen_w ▸ k.2)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (hlen_w ▸ k.2), Option.toList_some]
        simp only [Fin.cast, f, Fin.val_castSucc]
        rw [htake, wordRatio_append_singleton]
        split_ifs with hlt
        · rfl
        · exact absurd k.2 hlt
      rw [hprod_pref, hind_sub.integral_fun_prod_eq_prod_integral fun k ↦ hmeas_f k.castSucc]
    rw [hpref, hlast]

/-- Good realization predicate on $\Theta$: $Y$ takes values in $[0, 1]$ everywhere, and
$\max_{w \in \mathcal{I}_n} h_w(\theta) \to 0$ as $n \to \infty$. -/
def GoodRealization (m : ℕ) {Θ : Type*}
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) : Prop :=
  (∀ w i, Y w θ i ∈ Icc (0 : ℝ) 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ wordsOfLength m n, wordHeight Y w θ < ε

theorem goodRealization_def (m : ℕ) {Θ : Type*}
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    GoodRealization m Y θ =
      ((∀ w i, Y w θ i ∈ Icc (0 : ℝ) 1) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ wordsOfLength m n, wordHeight Y w θ < ε) := rfl

@[simp, grind =]
theorem goodRealization_iff {m : ℕ} {Θ : Type*}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} :
    GoodRealization m Y θ ↔
      (∀ w i, Y w θ i ∈ Icc (0 : ℝ) 1) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ wordsOfLength m n, wordHeight Y w θ < ε :=
  Iff.rfl

/-- Almost every realization $\theta \in \Theta$ is a `GoodRealization`. -/
theorem ae_goodRealization (P : UnitPartition m) [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] : ∀ᵐ θ ∂μ, GoodRealization m Y θ := by
  obtain ⟨r, hr1, hrho_lt⟩ := exists_sum_integral_rpow_lt_one (μ := μ) (Y := Y) P
  let ρ : ℝ := ∑ i : Fin m, ∫ θ, baseRatio Y i θ ^ r ∂μ
  have hrho_nonneg : 0 ≤ ρ := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun θ ↦ Real.rpow_nonneg (baseRatio_nonneg Y i θ) r
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hae_eps : ∀ k : ℕ,
      ∀ᵐ θ ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        ∑ w ∈ wordsOfLength m n, wordHeight Y w θ ^ r < (1 / ((k : ℝ) + 1)) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let s : ℕ → Set Θ := fun n ↦ {θ | ε ≤ ∑ w ∈ wordsOfLength m n, wordHeight Y w θ ^ r}
    have hmarkov : ∀ n : ℕ, μ (s n) ≤ ENNReal.ofReal (ρ ^ n / ε) := by
      intro n
      let S : Θ → ℝ := fun θ ↦ ∑ w ∈ wordsOfLength m n, wordHeight Y w θ ^ r
      have hS_nonneg : 0 ≤ᵐ[μ] S := ae_of_all μ fun θ ↦
        Finset.sum_nonneg fun w _ ↦ Real.rpow_nonneg (wordHeight_nonneg Y w θ) r
      have hS_int : Integrable S μ :=
        integrable_finsetSum _ fun w _ ↦ integrable_wordHeight_rpow w hr_pos.le
      have hmk := mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int ε
      have hint_eq : ∫ θ, S θ ∂μ = ρ ^ n := by
        simpa [S, ρ] using
          (integral_finsetSum (wordsOfLength m n) fun w _ ↦
            integrable_wordHeight_rpow (μ := μ) (Y := Y) w hr_pos.le).trans
            (integral_sum_wordHeight_rpow (μ := μ) (Y := Y) n r)
      have hle : μ.real (s n) ≤ ρ ^ n / ε := (le_div_iff₀' hε).mpr (hint_eq ▸ hmk)
      rw [← ofReal_measureReal (measure_ne_top μ (s n))]
      exact ENNReal.ofReal_le_ofReal hle
    have htsum_ne_top : (∑' n, μ (s n)) ≠ ∞ := by
      have hle_sum : ∑' n, μ (s n) ≤ ∑' n, ENNReal.ofReal (ρ ^ n / ε) :=
        tsum_le_tsum hmarkov
      have hsr : Summable fun n : ℕ ↦ ρ ^ n / ε :=
        (summable_geometric_of_lt_one hrho_nonneg hrho_lt).div_const ε
      have hgeo_ne_top : (∑' n, ENNReal.ofReal (ρ ^ n / ε)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ div_nonneg (pow_nonneg hrho_nonneg n) hε.le) hsr]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hgeo_ne_top hle_sum
    have hmeas_ae := ae_eventually_notMem htsum_ne_top
    filter_upwards [hmeas_ae] with θ hθ
    rw [eventually_atTop] at hθ
    obtain ⟨N, hN⟩ := hθ
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [s, ε] using hN n hn
  have hae_all : ∀ᵐ θ ∂μ, ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∑ w ∈ wordsOfLength m n, wordHeight Y w θ ^ r < (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.mpr hae_eps
  filter_upwards [hae_all] with θ hθ
  refine ⟨fun w i ↦ IsStatSelfAffineProcess.mem_Icc (μ := μ) w θ i, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (Real.rpow_pos_of_pos hδ r)
  obtain ⟨N, hN⟩ := hθ k
  refine ⟨N, fun n hn w hw ↦ ?_⟩
  have hle_sum : wordHeight Y w θ ^ r ≤ ∑ u ∈ wordsOfLength m n, wordHeight Y u θ ^ r :=
    Finset.single_le_sum (fun u _ ↦ Real.rpow_nonneg (wordHeight_nonneg Y u θ) r) hw
  have hlt_rpow : wordHeight Y w θ ^ r < δ ^ r :=
    hle_sum.trans_lt (by simpa using (hN n hn).trans hk)
  exact (Real.rpow_lt_rpow_iff (wordHeight_nonneg Y w θ) hδ.le hr_pos).mp hlt_rpow

/-- Random self-affine function $F_\theta : \mathbb{R} \to \mathbb{R}$, extending $x \in [0, 1]$
by $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$. -/
noncomputable def statSelfAffineFun (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else ⨆ n : ℕ, rectBot Y (infPrefix (P.digitCode x) n) θ

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_def (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) (x : ℝ) :
    statSelfAffineFun P Y θ x =
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else ⨆ n : ℕ, rectBot Y (infPrefix (P.digitCode x) n) θ := rfl

omit [MeasurableSpace Θ] in
@[grind =]
theorem statSelfAffineFun_of_nonpos (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) {x : ℝ} (hx : x ≤ 0) :
    statSelfAffineFun P Y θ x = 0 := by simp [statSelfAffineFun, hx]

omit [MeasurableSpace Θ] in
@[simp, grind =]
theorem statSelfAffineFun_zero (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    statSelfAffineFun P Y θ 0 = 0 := statSelfAffineFun_of_nonpos P Y θ le_rfl

omit [MeasurableSpace Θ] in
@[grind =]
theorem statSelfAffineFun_of_one_le (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) {x : ℝ} (hx : 1 ≤ x) :
    statSelfAffineFun P Y θ x = 1 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  simp [statSelfAffineFun, hx, hx0]

omit [MeasurableSpace Θ] in
@[simp, grind =]
theorem statSelfAffineFun_one (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    statSelfAffineFun P Y θ 1 = 1 := statSelfAffineFun_of_one_le P Y θ le_rfl

private lemma measurableSet_infPrefix_digitCode_eq (P : UnitPartition m) (n : ℕ)
    (w : List (Fin m)) : MeasurableSet {x : ℝ | infPrefix (P.digitCode x) n = w} := by
  by_cases hw : w.length = n
  · have hset : {x : ℝ | infPrefix (P.digitCode x) n = w} =
        ⋂ k : Fin n, (fun x ↦ P.digitCode x k.1) ⁻¹' {w[k.1]'(hw ▸ k.2)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      constructor
      · intro h k
        have hget := congrArg (fun l : List (Fin m) ↦ l[k.1]?) h
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (hw ▸ k.2),
          Option.some.injEq, getElem_infPrefix] at hget
        exact hget
      · intro hk
        refine List.ext_getElem (by simp [hw]) fun j hj1 _ ↦ ?_
        have hjn : j < n := by simpa using hj1
        rw [getElem_infPrefix]; exact hk ⟨j, hjn⟩
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ P.measurable_digitCode k.1 (measurableSet_singleton _)
  · have hset : {x : ℝ | infPrefix (P.digitCode x) n = w} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro heq; exact hw (by rw [← heq, length_infPrefix])
    rw [hset]; exact MeasurableSet.empty

private lemma measurable_rectBot_infPrefix_digitCode (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (hY : ∀ w, Measurable (Y w)) (n : ℕ) :
    Measurable fun p : Θ × ℝ ↦ rectBot Y (infPrefix (P.digitCode p.2) n) p.1 := by
  have hmap : (fun p : Θ × ℝ ↦ rectBot Y (infPrefix (P.digitCode p.2) n) p.1) =
      fun p ↦ ∑ w ∈ wordsOfLength m n,
        if w = infPrefix (P.digitCode p.2) n then rectBot Y w p.1 else 0 := by
    ext ⟨θ, x⟩
    have hsum_eq : (∑ w ∈ wordsOfLength m n,
        if w = infPrefix (P.digitCode x) n then rectBot Y w θ else 0) =
        if infPrefix (P.digitCode x) n ∈ wordsOfLength m n then
          rectBot Y (infPrefix (P.digitCode x) n) θ else 0 :=
      Finset.sum_ite_eq' (wordsOfLength m n) (infPrefix (P.digitCode x) n)
        (fun w ↦ rectBot Y w θ)
    rw [hsum_eq]
    split_ifs with hmem
    · rfl
    · exact absurd (infPrefix_mem_wordsOfLength _ n) hmem
  rw [hmap]
  refine Finset.measurable_fun_sum (wordsOfLength m n) fun w _ ↦ ?_
  have hmset : MeasurableSet {p : Θ × ℝ | w = infPrefix (P.digitCode p.2) n} := by
    simpa [eq_comm] using measurable_snd (measurableSet_infPrefix_digitCode_eq P n w)
  exact Measurable.ite hmset ((measurable_rectBot w hY).comp measurable_fst) measurable_const

@[fun_prop]
theorem measurable_uncurry_statSelfAffineFun (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (hY : ∀ w, Measurable (Y w)) :
    Measurable (Function.uncurry (statSelfAffineFun P Y)) := by
  have heq : Function.uncurry (statSelfAffineFun P Y) = fun p : Θ × ℝ ↦
      if p.2 ≤ 0 then 0
      else if 1 ≤ p.2 then 1
      else ⨆ n : ℕ, rectBot Y (infPrefix (P.digitCode p.2) n) p.1 := by
    ext ⟨θ, x⟩; rfl
  rw [heq]
  refine Measurable.ite (measurable_snd measurableSet_Iic) measurable_const ?_
  refine Measurable.ite (measurable_snd measurableSet_Ici) measurable_const ?_
  exact Measurable.iSup fun n ↦ measurable_rectBot_infPrefix_digitCode P hY n

omit [MeasurableSpace Θ] in
@[fun_prop]
theorem measurable_statSelfAffineFun (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    Measurable (statSelfAffineFun P Y θ) := by
  have heq : statSelfAffineFun P Y θ = fun x : ℝ ↦
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else ⨆ n : ℕ, rectBot Y (infPrefix (P.digitCode x) n) θ := rfl
  rw [heq]
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  refine Measurable.iSup fun n ↦ ?_
  have hsum : (fun x : ℝ ↦ rectBot Y (infPrefix (P.digitCode x) n) θ) = fun x ↦
      ∑ w ∈ wordsOfLength m n,
        if w = infPrefix (P.digitCode x) n then rectBot Y w θ else 0 := by
    ext x
    have hsum_eq : (∑ w ∈ wordsOfLength m n,
        if w = infPrefix (P.digitCode x) n then rectBot Y w θ else 0) =
        if infPrefix (P.digitCode x) n ∈ wordsOfLength m n then
          rectBot Y (infPrefix (P.digitCode x) n) θ else 0 :=
      Finset.sum_ite_eq' (wordsOfLength m n) (infPrefix (P.digitCode x) n)
        (fun w ↦ rectBot Y w θ)
    rw [hsum_eq]
    split_ifs with hmem
    · rfl
    · exact absurd (infPrefix_mem_wordsOfLength _ n) hmem
  rw [hsum]
  refine Finset.measurable_fun_sum (wordsOfLength m n) fun w _ ↦ ?_
  have hmset : MeasurableSet {x : ℝ | w = infPrefix (P.digitCode x) n} := by
    simpa [eq_comm] using measurableSet_infPrefix_digitCode_eq P n w
  exact Measurable.ite hmset measurable_const measurable_const

omit [MeasurableSpace Θ] in
theorem monotone_rectBot_infPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) (ω : ℕ → Fin m) :
    Monotone fun n ↦ rectBot Y (infPrefix ω n) θ :=
  fun _ _ h ↦ rectBot_mono_of_isPrefix P Y θ hY (infPrefix_isPrefix_of_le ω h)

omit [MeasurableSpace Θ] in
theorem antitone_rectTop_infPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) (ω : ℕ → Fin m) :
    Antitone fun n ↦ rectTop Y (infPrefix ω n) θ :=
  fun _ _ h ↦ rectTop_anti_of_isPrefix P Y θ hY (infPrefix_isPrefix_of_le ω h)

omit [MeasurableSpace Θ] in
private lemma bddAbove_range_rectBot_infPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) (ω : ℕ → Fin m) :
    BddAbove (range fun n : ℕ ↦ rectBot Y (infPrefix ω n) θ) :=
  ⟨1, forall_mem_range.mpr fun n ↦ (rectBot_mem_Icc P Y (infPrefix ω n) θ hY).2⟩

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_mem_Icc (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    statSelfAffineFun P Y θ x ∈ Icc (0 : ℝ) 1 := by
  rw [statSelfAffineFun_def]
  split_ifs with hx0 hx1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨le_ciSup_of_le (bddAbove_range_rectBot_infPrefix P Y θ hY (P.digitCode x)) 0
        (by simp), ciSup_le fun n ↦ (rectBot_mem_Icc P Y _ θ hY).2⟩

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_mem_rect_infPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    statSelfAffineFun P Y θ x ∈
      Icc (rectBot Y (infPrefix (P.digitCode x) n) θ)
        (rectTop Y (infPrefix (P.digitCode x) n) θ) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp only [statSelfAffineFun_zero, P.digitCode_zero]
    have hrep : infPrefix (fun _ ↦ (⟨0, P.pos⟩ : Fin m)) n =
        List.replicate n ⟨0, P.pos⟩ := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [hrep]
    have hleft : wordLeftY Y (List.replicate n ⟨0, P.pos⟩) θ = 0 := by
      simpa using wordLeftY_append_replicate_zero_mk Y [] n (h := P.pos) θ
    rw [← hleft]
    exact ⟨rectBot_le_wordLeftY _ _ _, wordLeftY_le_rectTop _ _ _⟩
  · have hx_n0 : ¬ x ≤ 0 := not_le.mpr hx_pos
    have hx_n1 : ¬ 1 ≤ x := not_le.mpr hx.2
    rw [statSelfAffineFun_def, ite_eq_right (fun h ↦ absurd h hx_n0),
      ite_eq_right (fun h ↦ absurd h hx_n1)]
    refine ⟨le_ciSup (bddAbove_range_rectBot_infPrefix P Y θ hY _) n, ciSup_le fun k ↦ ?_⟩
    rcases le_total k n with hkn | hnk
    · exact (monotone_rectBot_infPrefix P Y θ hY _ hkn).trans (rectBot_le_rectTop _ _ _)
    · exact (rectBot_le_rectTop _ _ _).trans (antitone_rectTop_infPrefix P Y θ hY _ hnk)

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_wordLeftPt (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    (w : List (Fin m)) : statSelfAffineFun P Y θ (P.wordLeftPt w) = wordLeftY Y w θ := by
  have hx := P.wordLeftPt_mem_Ico w
  have hle : |statSelfAffineFun P Y θ (P.wordLeftPt w) - wordLeftY Y w θ| ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hθ.2 ε hε
    let k := max N w.length
    have hkN : N ≤ k := le_max_left N w.length
    have hinf : infPrefix (P.digitCode (P.wordLeftPt w)) k =
        w ++ List.replicate (k - w.length) ⟨0, P.pos⟩ := by
      refine List.ext_getElem (by simp; omega) fun j hj1 _ ↦ ?_
      have hjk : j < k := by simpa using hj1
      rw [getElem_infPrefix]
      by_cases hjw : j < w.length
      · rw [List.getElem_append_left hjw]
        have hpref := P.infPrefix_digitCode_wordLeftPt w
        have hget := congrArg (fun l : List (Fin m) ↦ l[j]?) hpref
        rw [List.getElem?_eq_getElem (by simpa using hjw), List.getElem?_eq_getElem hjw,
          Option.some.injEq, getElem_infPrefix] at hget
        exact hget
      · rw [List.getElem_append_right (not_lt.mp hjw), List.getElem_replicate]
        exact P.digitCode_wordLeftPt_eq_zero_mk w (not_lt.mp hjw)
    have hmemF := statSelfAffineFun_mem_rect_infPrefix P Y θ hθ.1 hx k
    have hmemY : wordLeftY Y w θ ∈
        Icc (rectBot Y (infPrefix (P.digitCode (P.wordLeftPt w)) k) θ)
          (rectTop Y (infPrefix (P.digitCode (P.wordLeftPt w)) k) θ) := by
      rw [hinf]
      exact wordLeftY_mem_Icc_append_replicate_zero Y w (k - w.length) (h := P.pos) θ
    have hheight : wordHeight Y (infPrefix (P.digitCode (P.wordLeftPt w)) k) θ < ε :=
      hN k hkN _ (infPrefix_mem_wordsOfLength _ k)
    have hdiff : rectTop Y (infPrefix (P.digitCode (P.wordLeftPt w)) k) θ -
        rectBot Y (infPrefix (P.digitCode (P.wordLeftPt w)) k) θ < ε := by
      simpa [rectTop_sub_rectBot] using hheight
    rw [zero_add, abs_lt]
    constructor <;> linarith [hmemF.1, hmemF.2, hmemY.1, hmemY.2]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_wordRightPt (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    (w : List (Fin m)) : statSelfAffineFun P Y θ (P.wordRightPt w) = wordRightY Y w θ := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    by_cases hlast : i.1 + 1 < m
    · rw [← P.wordLeftPt_append_succ u i hlast,
        wordRightY_append_singleton_eq_wordLeftY_append_succ Y u i hlast θ,
        statSelfAffineFun_wordLeftPt P hθ]
    · have him : i = ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ := by
        have hlt := i.isLt; ext; change i.1 = m - 1; omega
      subst him
      have hr : P.wordRightPt (u ++ [⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩]) = P.wordRightPt u :=
        P.wordRightPt_append_last_mk u
      have hy : wordRightY Y (u ++ [⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩]) θ = wordRightY Y u θ :=
        wordRightY_append_last_mk Y u (hm := P.pos) θ
      rw [hr, hy, ih]

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_wordRightPt_sub_wordLeftPt (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    (w : List (Fin m)) :
    statSelfAffineFun P Y θ (P.wordRightPt w) - statSelfAffineFun P Y θ (P.wordLeftPt w) =
      wordSignedHeight Y w θ := by
  rw [statSelfAffineFun_wordRightPt P hθ, statSelfAffineFun_wordLeftPt P hθ,
    wordRightY_sub_wordLeftY]

omit [MeasurableSpace Θ] in
theorem abs_statSelfAffineFun_wordRightPt_sub_wordLeftPt (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    (w : List (Fin m)) :
    |statSelfAffineFun P Y θ (P.wordRightPt w) - statSelfAffineFun P Y θ (P.wordLeftPt w)| =
      wordHeight Y w θ := by
  rw [statSelfAffineFun_wordRightPt_sub_wordLeftPt P hθ, wordHeight_def]

omit [MeasurableSpace Θ] in
theorem statSelfAffineFun_mem_Icc_rect_of_mem_wordIcc (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    {w : List (Fin m)} {x : ℝ} (hx : x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w)) :
    statSelfAffineFun P Y θ x ∈ Icc (rectBot Y w θ) (rectTop Y w θ) := by
  rcases eq_or_lt_of_le hx.2 with hrx | hlt
  · rw [hrx, statSelfAffineFun_wordRightPt P hθ w]
    exact ⟨rectBot_le_wordRightY _ _ _, wordRightY_le_rectTop _ _ _⟩
  · have hx0 : x ∈ Ico (0 : ℝ) 1 :=
      ⟨(P.wordLeftPt_nonneg w).trans hx.1, hlt.trans_le (P.wordRightPt_le_one w)⟩
    have hinf : infPrefix (P.digitCode x) w.length = w :=
      (P.infPrefix_digitCode_eq_iff hx0 w).mpr ⟨hx.1, hlt⟩
    simpa [hinf] using statSelfAffineFun_mem_rect_infPrefix P Y θ hθ.1 hx0 w.length

omit [MeasurableSpace Θ] in
theorem pair_statSelfAffineFun_mem_wordRect (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    {w : List (Fin m)} {x : ℝ} (hx : x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w)) :
    (x, statSelfAffineFun P Y θ x) ∈ wordRect P Y w θ := by
  rw [wordRect_eq_prod]
  exact ⟨hx, statSelfAffineFun_mem_Icc_rect_of_mem_wordIcc P hθ hx⟩

omit [MeasurableSpace Θ] in
/-- Under a good realization, $\Gamma = \{(x, F_\theta(x)) \mid x \in [0, 1]\}$. -/
theorem attractorSet_eq_graph_of_goodRealization (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ) :
    attractorSet P Y θ = (fun x ↦ (x, statSelfAffineFun P Y θ x)) '' Icc (0 : ℝ) 1 := by
  rw [attractorSet_eq_iInter_nat P Y θ hθ.1]
  ext ⟨x, y⟩
  constructor
  · intro hxy
    have h0 := mem_iInter.mp hxy 0
    simp only [wordsOfLength_zero, Finset.mem_singleton, iUnion_iUnion_eq_left,
      wordRect_eq_prod] at h0
    have hx_unit : x ∈ Icc (0 : ℝ) 1 := by simpa using h0.1
    refine ⟨x, hx_unit, Prod.ext rfl ?_⟩
    have hle : |statSelfAffineFun P Y θ x - y| ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hθ.2 ε hε
      have hN_mem := mem_iInter.mp hxy N
      simp only [mem_iUnion, exists_prop] at hN_mem
      rcases hN_mem with ⟨w, hw, hpw⟩
      rw [wordRect_eq_prod] at hpw
      have hF : statSelfAffineFun P Y θ x ∈ Icc (rectBot Y w θ) (rectTop Y w θ) :=
        statSelfAffineFun_mem_Icc_rect_of_mem_wordIcc P hθ hpw.1
      have hy : y ∈ Icc (rectBot Y w θ) (rectTop Y w θ) := hpw.2
      have hheight : wordHeight Y w θ < ε := hN N le_rfl w hw
      have hdiff : rectTop Y w θ - rectBot Y w θ < ε := by
        simpa [rectTop_sub_rectBot] using hheight
      rw [zero_add, abs_lt]
      constructor <;> linarith [hF.1, hF.2, hy.1, hy.2]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · rintro ⟨x, hx, hxy⟩
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    rw [mem_iInter]
    intro n
    have hcov := P.biUnion_wordsOfLength_wordIcc n
    have hmem : x ∈ ⋃ w ∈ wordsOfLength m n, Icc (P.wordLeftPt w) (P.wordRightPt w) :=
      hcov ▸ hx
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    rcases hmem with ⟨w, hw, hxw⟩
    exact ⟨w, hw, pair_statSelfAffineFun_mem_wordRect P hθ hxw⟩

omit [MeasurableSpace Θ] in
/-- Under a good realization, `statSelfAffineFun P Y θ` is continuous on $[0, 1]$. -/
theorem continuousOn_statSelfAffineFun_of_goodRealization (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ) :
    ContinuousOn (statSelfAffineFun P Y θ) (Icc (0 : ℝ) 1) := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x ↦
    ⟨statSelfAffineFun P Y θ x.1, statSelfAffineFun_mem_Icc P Y θ hθ.1 x.1⟩
  have hgraph : f.graph =
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ⁻¹' attractorSet P Y θ := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [Set.mem_preimage, Prod.map_apply, attractorSet_eq_graph_of_goodRealization P hθ]
    simp only [Function.mem_graph, mem_image, Prod.mk.injEq, f]
    constructor
    · intro h; exact ⟨x, hx, rfl, congrArg Subtype.val h⟩
    · rintro ⟨z, _, rfl, hz⟩; exact Subtype.ext hz
  have hclosed_graph : IsClosed f.graph := by
    rw [hgraph]
    exact (isClosed_attractorSet P Y θ).preimage
      (continuous_subtype_val.prodMap continuous_subtype_val)
  have hcont_f : Continuous f := continuous_of_isClosed_graph hclosed_graph
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hcont_f

omit [MeasurableSpace Θ] in
/-- Under a good realization, `statSelfAffineFun P Y θ : ℝ → ℝ` is continuous on $\mathbb{R}$. -/
theorem continuous_statSelfAffineFun_of_goodRealization (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ) :
    Continuous (statSelfAffineFun P Y θ) := by
  have h1 : ContinuousOn (statSelfAffineFun P Y θ) (Iic 0) :=
    continuousOn_const.congr fun x hx ↦ statSelfAffineFun_of_nonpos P Y θ hx
  have h2 : ContinuousOn (statSelfAffineFun P Y θ) (Icc 0 1) :=
    continuousOn_statSelfAffineFun_of_goodRealization P hθ
  have h3 : ContinuousOn (statSelfAffineFun P Y θ) (Ici 1) :=
    continuousOn_const.congr fun x hx ↦ statSelfAffineFun_of_one_le P Y θ hx
  have h12 : ContinuousOn (statSelfAffineFun P Y θ) (Iic 0 ∪ Icc 0 1) :=
    h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have h123 : ContinuousOn (statSelfAffineFun P Y θ) ((Iic 0 ∪ Icc 0 1) ∪ Ici 1) :=
    h12.union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Iic (0 : ℝ) ∪ Icc 0 1) ∪ Ici 1 = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x 0 with hx0 | hx0
    · exact Or.inl (Or.inl hx0)
    · rcases le_total x 1 with hx1 | hx1
      · exact Or.inl (Or.inr ⟨hx0, hx1⟩)
      · exact Or.inr hx1
  rw [huniv, continuousOn_univ] at h123
  exact h123

/-- Almost surely, `statSelfAffineFun P Y θ` is continuous on $[0, 1]$, takes values in $[0, 1]$,
and has graph equal to the random attractor $\Gamma(\theta)$. -/
theorem ae_continuous_and_attractorSet_eq_graph (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, ContinuousOn (statSelfAffineFun P Y θ) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, statSelfAffineFun P Y θ x ∈ Icc (0 : ℝ) 1) ∧
      attractorSet P Y θ = (fun x ↦ (x, statSelfAffineFun P Y θ x)) '' Icc (0 : ℝ) 1 := by
  filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P] with θ hθ
  refine ⟨continuousOn_statSelfAffineFun_of_goodRealization P hθ,
    fun x _ ↦ statSelfAffineFun_mem_Icc P Y θ hθ.1 x,
    attractorSet_eq_graph_of_goodRealization P hθ⟩

/-- Almost surely, the random attractor $\Gamma(\theta)$ is the graph of a continuous function
$[0, 1] \to [0, 1]$. -/
theorem ae_exists_continuous_unit_graph (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, ∃ F : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      Continuous F ∧ attractorSet P Y θ =
        {p : ℝ × ℝ | ∃ x : Icc (0 : ℝ) 1, p = ((x : ℝ), (F x : ℝ))} := by
  filter_upwards [ae_continuous_and_attractorSet_eq_graph (μ := μ) (Y := Y) P] with θ
    ⟨hcont, hmem, hgraph⟩
  refine ⟨fun x ↦ ⟨statSelfAffineFun P Y θ x.1, hmem x.1 x.2⟩, ?_, ?_⟩
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont) _
  · rw [hgraph]
    ext ⟨a, b⟩
    simp only [mem_image, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨x, hx, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, h⟩
      rcases Prod.mk.inj h with ⟨hxa, hxb⟩
      exact ⟨x, hx, Prod.ext hxa.symm hxb.symm⟩

end Continuity

end Papers.arxiv_2208_00035

