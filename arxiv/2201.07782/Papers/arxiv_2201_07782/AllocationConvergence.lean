module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2201_07782.InfiniteSampling
public import Papers.arxiv_2201_07782.OptimalAllocation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Optimal Allocation Convergence of GP-C-OCBA

This module formalizes almost-sure convergence of the empirical sampling allocation of GP-C-OCBA to
the unique KKT optimal static allocation under diagonal Gaussian-process priors and uninformative
priors for Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with
Gaussian Processes* (`arXiv:2201.07782v1`, Section 6.2) in Lean with standard axioms.

## Main declarations

- **Pathwise & almost-sure KKT allocation convergence (diagonal GP prior)**:
  `IsAsymptoticKKTAllocation`,
  `gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal_of_mem_goodEvent`,
  `gpCOcba_kkt_and_tendsto_optimalAllocation_isDiag_of_mem_goodEvent`,
  `ae_gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal`,
  `ae_gpCOcba_kkt_and_tendsto_optimalAllocation_isDiag`,
  `ae_tendsto_empFracGlobal_gpCOcba_diagonal`,
  `exists_diagonal_consistentGPPrior_allocation_convergence`.
- **Pathwise & almost-sure KKT allocation convergence (uninformative prior)**:
  `uninfGpCOcba_kkt_and_tendsto_optimalAllocation_of_mem_goodEvent`,
  `ae_uninfGpCOcba_kkt_and_tendsto_optimalAllocation`,
  `ae_tendsto_empFracGlobal_uninfGpCOcba`.

## Source correspondence

- Section 6.2 (, lines 558--569):
  `gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal_of_mem_goodEvent`,
  `ae_gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal`,
  `ae_gpCOcba_kkt_and_tendsto_optimalAllocation_isDiag`,
  `uninfGpCOcba_kkt_and_tendsto_optimalAllocation_of_mem_goodEvent`,
  `ae_uninfGpCOcba_kkt_and_tendsto_optimalAllocation`.

## Formalization Notes

- Section 6.2 (, lines 573--601): see
  `Papers.arxiv_2201_07782.AdaptiveRateCounterexample` for the `Fin 3 × Fin 2` adaptive
  convergence-rate counterexample and `Papers.arxiv_2201_07782.RateFunction` for the repaired
  non-adaptive optimal exponential convergence-rate theorems.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### 1. Unified Deterministic Trajectory Analysis for Diagonal and Uninformative GP-C-OCBA -/

section TrajectoryAnalysis

private lemma eventually_le_of_frequently_active {ι : Type*} [Finite ι]
    {u : ℕ → ι → ℝ} {active : ℕ → ι → Prop} {γ : ℝ}
    (hfreq : ∀ i : ι, ∃ᶠ t in atTop, active t i)
    (hstep : ∀ ε > 0, ∀ᶠ t in atTop, ∀ i : ι,
      (¬ active t i → u (t + 1) i ≤ u t i) ∧ (active t i → u (t + 1) i ≤ γ + ε)) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ i : ι, u t i ≤ γ + ε := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro ε hε; obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hstep ε hε)
  choose s hs_ge hs_act using fun i : ι ↦ (Filter.frequently_atTop.mp (hfreq i)) T₀
  have hind (i : ι) {t : ℕ} (ht : s i + 1 ≤ t) : u t i ≤ γ + ε :=
    Nat.le_induction ((hT₀ (s i) (hs_ge i) i).2 (hs_act i)) (fun m hm ih ↦
      have hm₀ := (hs_ge i).trans (Nat.le_of_succ_le hm)
      if ha : active m i then (hT₀ m hm₀ i).2 ha else ((hT₀ m hm₀ i).1 ha).trans ih) t ht
  exact eventually_atTop.mpr ⟨Finset.univ.sup (fun i : ι ↦ s i + 1), fun t ht i ↦
    hind i ((Finset.le_sup (f := fun j : ι ↦ s j + 1) (Finset.mem_univ i)).trans ht)⟩

private lemma frequently_choice_eq {K C : Type*} [DecidableEq K] [DecidableEq C]
    {N : ℕ → K → C → ℕ} {ch : ℕ → K × C}
    (hstep : ∀ t, N (t + 1) = incrementCount (N t) (ch t)) {k : K} {c : C}
    (htop : Tendsto (fun t ↦ N t k c) atTop atTop) : ∃ᶠ t in atTop, ch t = (k, c) := by
  by_contra hnot; obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Filter.not_frequently.mp hnot)
  have hconst : ∀ t ≥ T₀, N t k c = N T₀ k c := fun t ht ↦ Nat.le_induction rfl
    (fun m hm ih ↦ by rw [hstep m, incrementCount_of_ne _ (Ne.symm (hT₀ m hm)), ih]) t ht
  obtain ⟨t, h1, h2⟩ := ((eventually_ge_atTop T₀).and (htop.eventually_gt_atTop (N T₀ k c))).exists
  exact h2.ne' (hconst t h1)

private lemma eventually_predictedBest_eq {K C : Type*} [Fintype K] [Nonempty K] [LinearOrder K]
    [Finite C] {F : K → C → ℝ} {πStar : C → K} (hF : IsUniqueBest F πStar)
    {μ : ℕ → K → C → ℝ} (hμ : ∀ k c, Tendsto (fun t ↦ μ t k c) atTop (𝓝 (F k c))) :
    ∀ᶠ t in atTop, (fun c ↦ predictedBest (μ t) c) = πStar := by
  have hc : ∀ c : C, ∀ᶠ t in atTop, predictedBest (μ t) c = πStar c := fun c ↦ by
    filter_upwards [Filter.eventually_all.mpr fun k : {k : K // k ≠ πStar c} ↦
      (hμ k.1 c).eventually_lt (hμ (πStar c) c) (hF.lt k.2)] with t ht
    exact predictedBest_eq_of_strict fun k hne ↦ ht ⟨k, hne⟩
  filter_upwards [Filter.eventually_all.mpr hc] with t ht; ext c; exact ht c

private def trajQuad {K C : Type*} (σSq α : K → C → ℝ) (N : ℕ → K → C → ℕ)
    (t : ℕ) (k : K) (c : C) : ℝ := (N t k c : ℝ) ^ 2 / σSq k c + α k c * (N t k c : ℝ)

private lemma trajQuad_succ_sub {K C : Type*} (σSq α : K → C → ℝ) (N : ℕ → K → C → ℕ)
    {t : ℕ} {k : K} {c : C} (hinc : N (t + 1) k c = N t k c + 1) :
    trajQuad σSq α N (t + 1) k c - trajQuad σSq α N t k c =
      (2 * (N t k c : ℝ) + 1) / σSq k c + α k c := by
  simp only [trajQuad, hinc, Nat.cast_add, Nat.cast_one]
  rw [← sub_add_sub_comm, ← sub_div, show ((N t k c : ℝ) + 1) ^ 2 - (N t k c : ℝ) ^ 2 =
    2 * (N t k c : ℝ) + 1 by ring]; ring

private lemma abs_add_or_sub_le_max {D δ : ℝ} (hδ : 0 ≤ δ) :
    (D < 0 → |D + δ| ≤ max |D| δ) ∧ (0 ≤ D → |D - δ| ≤ max |D| δ) :=
  ⟨fun h ↦ abs_le.mpr ⟨by linarith [abs_of_neg h, le_max_left |D| δ],
      by linarith [abs_of_neg h, le_max_right |D| δ]⟩,
   fun h ↦ abs_le.mpr ⟨by linarith [abs_of_nonneg h, le_max_right |D| δ],
      by linarith [abs_of_nonneg h, le_max_left |D| δ]⟩⟩

private def ratCurve (Δ a b q : ℝ) : ℝ := Δ * q / (a * q + b)

private lemma ratCurve_sub (Δ : ℝ) {a b q₁ q₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    ratCurve Δ a b q₂ - ratCurve Δ a b q₁ =
      Δ * b * (q₂ - q₁) / ((a * q₂ + b) * (a * q₁ + b)) := by
  simp only [ratCurve]
  field_simp [(by positivity : a * q₁ + b ≠ 0), (by positivity : a * q₂ + b ≠ 0)]; ring

private lemma ratCurve_mono {Δ a b q₁ q₂ : ℝ} (hΔ : 0 ≤ Δ) (ha : 0 < a) (hb : 0 < b)
    (hq₁ : 0 ≤ q₁) (hle : q₁ ≤ q₂) : ratCurve Δ a b q₁ ≤ ratCurve Δ a b q₂ := by
  have hq₂ := hq₁.trans hle; rw [← sub_nonneg, ratCurve_sub Δ ha hb hq₁ hq₂]; positivity

private lemma ratCurve_strictMono {Δ a b q₁ q₂ : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hb : 0 < b)
    (hq₁ : 0 ≤ q₁) (hlt : q₁ < q₂) : ratCurve Δ a b q₁ < ratCurve Δ a b q₂ := by
  have hq₂ := hq₁.trans hlt.le; rw [← sub_pos, ratCurve_sub Δ ha hb hq₁ hq₂]
  exact div_pos (mul_pos (mul_pos hΔ hb) (sub_pos.mpr hlt)) (by positivity)

private lemma ratCurve_lipschitz {Δ a b q₁ q₂ : ℝ} (hΔ : 0 ≤ Δ) (ha : 0 < a) (hb : 0 < b)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    |ratCurve Δ a b q₂ - ratCurve Δ a b q₁| ≤ (Δ / b) * |q₂ - q₁| := by
  rw [ratCurve_sub Δ ha hb hq₁ hq₂]
  have hd₁ : b ≤ a * q₁ + b := le_add_of_nonneg_left (mul_nonneg ha.le hq₁)
  have hd₂ : b ≤ a * q₂ + b := le_add_of_nonneg_left (mul_nonneg ha.le hq₂)
  have hden := mul_le_mul hd₂ hd₁ hb.le (hb.le.trans hd₂)
  rw [abs_div, abs_of_pos ((mul_pos hb hb).trans_le hden), abs_mul,
    abs_of_nonneg (mul_nonneg hΔ hb.le)]
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hb hb) hden).trans_eq
    (by field_simp [hb.ne'])

private lemma tendsto_of_eventually_le_and_tendsto_sum {ι : Type*} (s : Finset ι)
    {P : ℕ → ι → ℝ} {PStar : ι → ℝ}
    (hle : ∀ i ∈ s, ∀ δ > 0, ∀ᶠ t in atTop, P t i ≤ PStar i + δ)
    (hsum : Tendsto (fun t ↦ ∑ i ∈ s, P t i) atTop (𝓝 (∑ i ∈ s, PStar i)))
    {i₀ : ι} (hi₀ : i₀ ∈ s) : Tendsto (fun t ↦ P t i₀) atTop (𝓝 (PStar i₀)) := by
  classical
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let ε := (PStar i₀ - a) / 2; let δ := ε / ((s.card : ℝ) + 1)
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hsum.eventually (eventually_gt_nhds (by linarith :
        ∑ i ∈ s, PStar i - ε < ∑ i ∈ s, PStar i)),
      s.eventually_all.mpr fun i hi ↦ hle i hi δ hδ] with t hst hub
    have herase : ∑ i ∈ s.erase i₀, P t i ≤
        ∑ i ∈ s.erase i₀, PStar i + ((s.erase i₀).card : ℝ) * δ :=
      (Finset.sum_le_sum fun i hi ↦ hub i (Finset.mem_of_mem_erase hi)).trans_eq
        (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
    have hc : ((s.erase i₀).card : ℝ) < (s.card : ℝ) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le (Finset.card_erase_le (s := s) (a := i₀))
    have hcard_lt : ((s.erase i₀).card : ℝ) * δ < ε :=
      (mul_lt_mul_of_pos_right hc hδ).trans_eq (mul_div_cancel₀ ε (by positivity))
    have hlt : PStar i₀ - 2 * ε < P t i₀ := by
      linarith [Finset.add_sum_erase s (fun i ↦ P t i) hi₀, Finset.add_sum_erase s PStar hi₀]
    dsimp only [ε] at hlt; linarith
  · filter_upwards [hle i₀ hi₀ ((b - PStar i₀) / 2) (by linarith)] with t ht; linarith

private structure DiagOcbaTraj {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (F σSq : K → C → ℝ) (πStar : C → K) where
  N : ℕ → K → C → ℕ
  μ : ℕ → K → C → ℝ
  v : ℕ → K → C → ℝ
  α : K → C → ℝ
  hα_nn : ∀ k c, 0 ≤ α k c
  hstep : ∀ t, N (t + 1) = incrementCount (N t) (gpCOcbaChoice (μ t) (v t) (N t))
  hN_top : ∀ k c, Tendsto (fun t ↦ N t k c) atTop atTop
  hμ_lim : ∀ k c, Tendsto (fun t ↦ μ t k c) atTop (𝓝 (F k c))
  hv_eq : ∀ t k c, 0 < N t k c → v t k c = 1 / (α k c + (N t k c : ℝ) / σSq k c)

section FixedTrajectory

variable {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
  [Fintype C] [Nonempty C] [LinearOrder C] {F σSq : K → C → ℝ} {πStar : C → K}

private lemma div_var_eq_trajQuad (hσ : ∀ k c, 0 < σSq k c)
    (d : DiagOcbaTraj F σSq πStar) {t : ℕ} {k : K} {c : C} (hpos : 0 < d.N t k c) :
    (d.N t k c : ℝ) / d.v t k c = trajQuad σSq d.α d.N t k c := by
  have := d.hα_nn k c; have := hσ k c
  rw [d.hv_eq t k c hpos, trajQuad]; field_simp [(hσ k c).ne']; ring

private lemma tendsto_mul_var (hσ : ∀ k c, 0 < σSq k c) (d : DiagOcbaTraj F σSq πStar)
    (k : K) (c : C) : Tendsto (fun t ↦ (d.N t k c : ℝ) * d.v t k c) atTop (𝓝 (σSq k c)) := by
  have hden : Tendsto (fun t ↦ d.α k c / (d.N t k c : ℝ) + 1 / σSq k c) atTop
      (𝓝 (0 + 1 / σSq k c)) :=
    ((tendsto_const_nhds (x := d.α k c)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (d.hN_top k c))).add tendsto_const_nhds
  have hne : (0 : ℝ) + 1 / σSq k c ≠ 0 := by have := hσ k c; positivity
  refine (by convert tendsto_const_nhds.div hden hne using 2; rw [zero_add, one_div_one_div] :
    Tendsto (fun t ↦ 1 / (d.α k c / (d.N t k c : ℝ) + 1 / σSq k c)) atTop (𝓝 (σSq k c))).congr' ?_
  filter_upwards [(d.hN_top k c).eventually_gt_atTop 0] with t ht
  have hNR_pos : (0 : ℝ) < (d.N t k c : ℝ) := Nat.cast_pos.mpr ht
  have := d.hα_nn k c; have := hσ k c
  rw [d.hv_eq t k c ht]; field_simp [hNR_pos.ne', (hσ k c).ne']

private lemma context_balance_linear_bound (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    (d : DiagOcbaTraj F σSq πStar) (c : C) :
    ∃ C₁ B₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ B₀ ∧ ∀ᶠ t in atTop,
      |trajQuad σSq d.α d.N t (πStar c) c -
        ∑ k ∈ Finset.univ.erase (πStar c), trajQuad σSq d.α d.N t k c| ≤
        C₁ * (contextCount (d.N t) c : ℝ) + B₀ := by
  let S_c := Finset.univ.erase (πStar c); let Q (t : ℕ) (k : K) := trajQuad σSq d.α d.N t k c
  let D (t : ℕ) := Q t (πStar c) - ∑ k ∈ S_c, Q t k
  let C₁ := Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ 2 / σSq k c)
  let C₀ := Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ 1 / σSq k c + d.α k c)
  have hC₁_nn : 0 ≤ C₁ := (by have := hσ (πStar c) c; positivity :
    0 ≤ 2 / σSq (πStar c) c).trans (Finset.le_sup' (fun k : K ↦ 2 / σSq k c) (Finset.mem_univ _))
  have hC₀_nn : 0 ≤ C₀ := (by have := hσ (πStar c) c; have := d.hα_nn (πStar c) c; positivity :
    0 ≤ 1 / σSq (πStar c) c + d.α (πStar c) c).trans
    (Finset.le_sup' (fun k : K ↦ 1 / σSq k c + d.α k c) (Finset.mem_univ _))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <|
    (eventually_predictedBest_eq hF d.hμ_lim).and
      (Filter.eventually_all.mpr fun k : K ↦ (d.hN_top k c).eventually_gt_atTop 0)
  let B₀ : ℝ := C₀ + |D T₀|
  refine ⟨C₁, B₀, hC₁_nn, by positivity, eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩⟩
  refine Nat.le_induction (by
    have : 0 ≤ C₁ * (contextCount (d.N T₀) c : ℝ) := by positivity
    dsimp only [B₀]; linarith [hC₀_nn]) (fun m hm ih ↦ ?_) t ht
  obtain ⟨hpb_all, hpos⟩ := hT₀ m hm; have hpb := congrFun hpb_all c
  have hctx_mono : (contextCount (d.N m) c : ℝ) ≤ (contextCount (d.N (m + 1)) c : ℝ) := by
    rw [d.hstep m, contextCount_incrementCount]
    split_ifs <;> [ (push_cast; linarith); exact le_rfl ]
  have hstep_ub (k : K) : (2 * (d.N m k c : ℝ) + 1) / σSq k c + d.α k c ≤
      C₁ * (contextCount (d.N m) c : ℝ) + C₀ := by
    have h1 := Finset.le_sup' (fun j : K ↦ 2 / σSq j c) (Finset.mem_univ k)
    have h2 := Finset.le_sup' (fun j : K ↦ 1 / σSq j c + d.α j c) (Finset.mem_univ k)
    have hNle : (d.N m k c : ℝ) ≤ (contextCount (d.N m) c : ℝ) :=
      Nat.cast_le.mpr (le_contextCount (d.N m) k c)
    calc (2 * (d.N m k c : ℝ) + 1) / σSq k c + d.α k c
        = (2 / σSq k c) * (d.N m k c : ℝ) + (1 / σSq k c + d.α k c) := by ring
      _ ≤ C₁ * (contextCount (d.N m) c : ℝ) + C₀ := add_le_add ((mul_le_mul_of_nonneg_right h1
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left hNle hC₁_nn)) h2
  suffices hmax : |D (m + 1)| ≤ max |D m| (C₁ * (contextCount (d.N m) c : ℝ) + C₀) from
    (hmax.trans (max_le ih (by dsimp only [B₀]; linarith [abs_nonneg (D T₀)]))).trans
      (add_le_add (mul_le_mul_of_nonneg_left hctx_mono hC₁_nn) le_rfl)
  by_cases hp2 : (gpCOcbaChoice (d.μ m) (d.v m) (d.N m)).2 = c
  · have hmin2 : (gpCOcbaMinPair (d.μ m) (d.v m)).2 = c := by simpa [gpCOcbaChoice_snd] using hp2
    have hpsi_iff : gpCOcbaPsi1 (empFracGlobal (d.N m)) (d.μ m) (d.v m) c <
        gpCOcbaPsi2 (empFracGlobal (d.N m)) (d.μ m) (d.v m) c ↔ D m < 0 := by
      rw [gpCOcbaPsi_lt_empFracGlobal_iff ((hpos (πStar c)).trans_le (le_totalCount _ _ _)), hpb,
        div_var_eq_trajQuad hσ d (hpos (πStar c)),
        Finset.sum_congr rfl fun k _ ↦ div_var_eq_trajQuad hσ d (hpos k)]
      exact ⟨sub_neg_of_lt, lt_of_sub_neg⟩
    have hsame_of : ∀ {k₀ : K}, gpCOcbaChoice (d.μ m) (d.v m) (d.N m) = (k₀, c) →
        ∀ k ≠ k₀, Q (m + 1) k = Q m k := fun hch k hne ↦ by
      simp only [Q, trajQuad, d.hstep m]
      rw [hch, incrementCount_of_ne _ fun h ↦ hne (Prod.mk.inj h).1]
    by_cases hDlt : D m < 0
    · have hp_eq : gpCOcbaChoice (d.μ m) (d.v m) (d.N m) = (πStar c, c) := by
        rw [gpCOcbaChoice_def]; dsimp only
        split_ifs with hlt
        · rw [hmin2, hpb]
        · rw [hmin2] at hlt; exact absurd (hpsi_iff.mpr hDlt) hlt
      have hinc : d.N (m + 1) (πStar c) c = d.N m (πStar c) c + 1 := by rw [d.hstep m, hp_eq]; simp
      let δ := (2 * (d.N m (πStar c) c : ℝ) + 1) / σSq (πStar c) c + d.α (πStar c) c
      have hδ_nn : 0 ≤ δ := by have := hσ (πStar c) c; have := d.hα_nn (πStar c) c; positivity
      rw [show D (m + 1) = D m + δ by
        dsimp only [D]
        rw [Finset.sum_congr rfl fun k hk ↦ hsame_of hp_eq k (Finset.mem_erase.mp hk).1]
        dsimp only [Q, δ]; rw [← trajQuad_succ_sub σSq d.α d.N hinc]; ring]
      exact ((abs_add_or_sub_le_max hδ_nn).1 hDlt).trans (max_le_max le_rfl (hstep_ub (πStar c)))
    · let qPair := gpCOcbaMinPair (d.μ m) (d.v m)
      have hp_eq : gpCOcbaChoice (d.μ m) (d.v m) (d.N m) = (qPair.1, c) := by
        rw [gpCOcbaChoice_def]; dsimp only
        split_ifs with hlt
        · exact absurd (hpsi_iff.mp (hmin2 ▸ hlt)) hDlt
        · exact Prod.ext rfl hmin2
      have hq_mem : qPair.1 ∈ S_c := Finset.mem_erase.mpr ⟨by
        have hne := gpCOcbaMinPair_fst_ne_predictedBest (d.μ m) (d.v m); rwa [hmin2, hpb] at hne,
        Finset.mem_univ _⟩
      have hinc : d.N (m + 1) qPair.1 c = d.N m qPair.1 c + 1 := by rw [d.hstep m, hp_eq]; simp
      let δ := (2 * (d.N m qPair.1 c : ℝ) + 1) / σSq qPair.1 c + d.α qPair.1 c
      have hδ_nn : 0 ≤ δ := by have := hσ qPair.1 c; have := d.hα_nn qPair.1 c; positivity
      rw [show D (m + 1) = D m - δ by
        dsimp only [D]
        rw [hsame_of hp_eq _ (Finset.mem_erase.mp hq_mem).1.symm,
          ← Finset.add_sum_erase S_c (Q (m + 1)) hq_mem, ← Finset.add_sum_erase S_c (Q m) hq_mem,
          Finset.sum_congr rfl fun k hk ↦ hsame_of hp_eq k (Finset.mem_erase.mp hk).1]
        dsimp only [Q, δ]; rw [← trajQuad_succ_sub σSq d.α d.N hinc]; ring]
      exact ((abs_add_or_sub_le_max hδ_nn).2 (not_lt.mp hDlt)).trans
        (max_le_max le_rfl (hstep_ub qPair.1))
  · have hsame : ∀ k : K, Q (m + 1) k = Q m k := fun k ↦ by
      simp only [Q, trajQuad, d.hstep m, incrementCount_of_ne _ fun h ↦ hp2 (Prod.mk.inj h).2.symm]
    rw [show D (m + 1) = D m by
      dsimp only [D]; rw [hsame (πStar c), Finset.sum_congr rfl fun k _ ↦ hsame k]]
    exact le_max_left _ _

private lemma context_ratio_bounded_and_balance_tendsto (hF : IsUniqueBest F πStar)
    (hσ : ∀ k c, 0 < σSq k c) (d : DiagOcbaTraj F σSq πStar) (c : C) :
    let q (t : ℕ) (k : K) : ℝ := (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ)
    (∃ C_rat : ℝ, 0 < C_rat ∧ ∀ᶠ t in atTop,
      (contextCount (d.N t) c : ℝ) ≤ C_rat * (d.N t (πStar c) c : ℝ)) ∧
      Tendsto (fun t ↦ ∑ k ∈ Finset.univ.erase (πStar c), (q t k) ^ 2 / σSq k c)
        atTop (𝓝 (1 / σSq (πStar c) c)) := by
  intro q; obtain ⟨C₁, B₀, hC₁_nn, hB₀_nn, hD_ev⟩ := context_balance_linear_bound hF hσ d c
  let S_c := Finset.univ.erase (πStar c); let K_card : ℝ := (Fintype.card K : ℝ)
  have hK_pos : 0 < K_card := Nat.cast_pos.mpr Fintype.card_pos
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ σSq k c)
  have hσ_max_pos : 0 < σ_max :=
    (hσ (πStar c) c).trans_le (Finset.le_sup' (fun k : K ↦ σSq k c) (Finset.mem_univ _))
  let A_coef := 2 * σ_max * K_card ^ 2 * (1 / σSq (πStar c) c + d.α (πStar c) c)
  let C_rat := max K_card (A_coef + 1); have hC_rat_pos : 0 < C_rat := lt_max_of_lt_left hK_pos
  have hctx_top : Tendsto (fun t ↦ (contextCount (d.N t) c : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_atTop_mono (fun t ↦ le_contextCount (d.N t) (πStar c) c) (d.hN_top (πStar c) c))
  let L_thr := max (B₀ + 1) (2 * σ_max * K_card ^ 2 * (C₁ + 1) + 1)
  have hbound : ∀ᶠ t in atTop,
      (contextCount (d.N t) c : ℝ) ≤ C_rat * (d.N t (πStar c) c : ℝ) := by
    filter_upwards [hD_ev, (d.hN_top (πStar c) c).eventually_ge_atTop 1,
      hctx_top.eventually_ge_atTop L_thr] with t hDt hN1 hLt
    let L : ℝ := (contextCount (d.N t) c : ℝ); let nStar : ℝ := (d.N t (πStar c) c : ℝ)
    have hnStar_ge1 : (1 : ℝ) ≤ nStar := Nat.one_le_cast.mpr hN1
    obtain ⟨k_m, _, hk_max⟩ :=
      Finset.exists_max_image Finset.univ (fun k : K ↦ (d.N t k c : ℝ)) Finset.univ_nonempty
    have hL_le_km : L ≤ K_card * (d.N t k_m c : ℝ) := by
      calc L = ∑ k : K, (d.N t k c : ℝ) := by simp [L, contextCount_def]
        _ ≤ ∑ _k : K, (d.N t k_m c : ℝ) := Finset.sum_le_sum fun k _ ↦ hk_max k (Finset.mem_univ k)
        _ = K_card * (d.N t k_m c : ℝ) := by simp [K_card]
    by_cases hkm : k_m = πStar c
    · subst hkm; exact hL_le_km.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hkm_div : L / K_card ≤ (d.N t k_m c : ℝ) := (div_le_iff₀ hK_pos).mpr (by linarith)
      have hL_pos : 0 < L :=
        (by positivity : (0 : ℝ) < B₀ + 1).trans_le ((le_max_left _ _).trans hLt)
      have hQ_km : (L / K_card) ^ 2 / σ_max ≤ trajQuad σSq d.α d.N t k_m c :=
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkm_div 2)
          hσ_max_pos.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) (hσ k_m c)
            (Finset.le_sup' (fun k : K ↦ σSq k c) (Finset.mem_univ k_m)))).trans
          (le_add_of_nonneg_right (mul_nonneg (d.hα_nn k_m c) (Nat.cast_nonneg _)))
      have hQ_sum : trajQuad σSq d.α d.N t k_m c ≤ ∑ k ∈ S_c, trajQuad σSq d.α d.N t k c :=
        Finset.single_le_sum (f := fun k ↦ trajQuad σSq d.α d.N t k c)
          (fun k _ ↦ by rw [trajQuad]; have := hσ k c; have := d.hα_nn k c; positivity)
          (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k_m⟩)
      change L_thr ≤ L at hLt
      have hD_lin : |trajQuad σSq d.α d.N t (πStar c) c -
          ∑ k ∈ S_c, trajQuad σSq d.α d.N t k c| ≤ (C₁ + 1) * L := by
        linarith [(by linarith : B₀ ≤ B₀ + 1).trans ((le_max_left _ _).trans hLt)]
      have hhalf : (C₁ + 1) * L ≤ L ^ 2 / (2 * σ_max * K_card ^ 2) := by
        have hge := (by linarith : 2 * σ_max * K_card ^ 2 * (C₁ + 1) ≤
          2 * σ_max * K_card ^ 2 * (C₁ + 1) + 1).trans ((le_max_right _ _).trans hLt)
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hQ_lb : L ^ 2 / (2 * σ_max * K_card ^ 2) ≤ trajQuad σSq d.α d.N t (πStar c) c := by
        have hrew : (L / K_card) ^ 2 / σ_max = 2 * (L ^ 2 / (2 * σ_max * K_card ^ 2)) := by
          field_simp [hK_pos.ne', hσ_max_pos.ne']
        linarith [neg_abs_le (trajQuad σSq d.α d.N t (πStar c) c -
          ∑ k ∈ S_c, trajQuad σSq d.α d.N t k c)]
      have hQ_ub : trajQuad σSq d.α d.N t (πStar c) c ≤
          (1 / σSq (πStar c) c + d.α (πStar c) c) * nStar ^ 2 := by
        dsimp only [trajQuad, nStar]
        have hmul := mul_le_mul_of_nonneg_left (by nlinarith : nStar ≤ nStar ^ 2)
          (d.hα_nn (πStar c) c)
        linarith [show nStar ^ 2 / σSq (πStar c) c + d.α (πStar c) c * nStar ^ 2 =
          (1 / σSq (πStar c) c + d.α (πStar c) c) * nStar ^ 2 by ring]
      have hsq_le : L ^ 2 ≤ A_coef * nStar ^ 2 := by
        have h1 := hQ_lb.trans hQ_ub; rw [div_le_iff₀ (by positivity)] at h1
        dsimp only [A_coef]; linarith
      have hlin : L ≤ (A_coef + 1) * nStar := by
        by_contra hgt; push Not at hgt
        nlinarith [sq_nonneg A_coef, sq_nonneg nStar, sq_nonneg (L - (A_coef + 1) * nStar)]
      exact hlin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨⟨C_rat, hC_rat_pos, hbound⟩, ?_⟩
  have hn_top : Tendsto (fun t ↦ (d.N t (πStar c) c : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (d.hN_top (πStar c) c)
  have hinv_zero := tendsto_const_nhds (x := (1 : ℝ)).div_atTop hn_top
  have hQ_best : Tendsto (fun t ↦ trajQuad σSq d.α d.N t (πStar c) c /
      (d.N t (πStar c) c : ℝ) ^ 2) atTop (𝓝 (1 / σSq (πStar c) c)) := by
    refine (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn_top) :
      Tendsto (fun t ↦ 1 / σSq (πStar c) c + d.α (πStar c) c / (d.N t (πStar c) c : ℝ))
        atTop (𝓝 (1 / σSq (πStar c) c))).congr' ?_
    filter_upwards [(d.hN_top (πStar c) c).eventually_gt_atTop 0] with t ht
    simp only [trajQuad]; field_simp [Nat.cast_ne_zero (R := ℝ).mpr ht.ne', (hσ (πStar c) c).ne']
  have hD_div : Tendsto (fun t ↦ (trajQuad σSq d.α d.N t (πStar c) c -
      ∑ k ∈ S_c, trajQuad σSq d.α d.N t k c) / (d.N t (πStar c) c : ℝ) ^ 2) atTop (𝓝 0) := by
    have hub : Tendsto (fun t ↦ (C₁ * C_rat) * (1 / (d.N t (πStar c) c : ℝ)) +
        B₀ * (1 / (d.N t (πStar c) c : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using ((hinv_zero.const_mul (C₁ * C_rat)).add ((hinv_zero.pow 2).const_mul B₀))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hub (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hD_ev, hbound, (d.hN_top (πStar c) c).eventually_gt_atTop 0] with t hDt hbt ht
    have hNR_pos : (0 : ℝ) < (d.N t (πStar c) c : ℝ) := Nat.cast_pos.mpr ht
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (d.N t (πStar c) c : ℝ))]
    exact (div_le_div_of_nonneg_right (hDt.trans (add_le_add (mul_le_mul_of_nonneg_left hbt hC₁_nn)
      le_rfl)) (sq_nonneg _)).trans_eq (by field_simp [hNR_pos.ne'])
  have hsum_err : Tendsto (fun t ↦ ∑ k ∈ S_c, d.α k c * (d.N t k c : ℝ) /
      (d.N t (πStar c) c : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S_c fun k _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_nhds (x := d.α k c * C_rat).div_atTop hn_top)
      (Eventually.of_forall fun _ ↦ by have := d.hα_nn k c; positivity) (by
        filter_upwards [hbound, (d.hN_top (πStar c) c).eventually_gt_atTop 0] with t hbt ht
        have hNR_pos : (0 : ℝ) < (d.N t (πStar c) c : ℝ) := Nat.cast_pos.mpr ht
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr (le_contextCount (d.N t) k c)).trans hbt) (d.hα_nn k c))
          (sq_nonneg _)).trans_eq (by field_simp [hNR_pos.ne']))
  refine (by simpa using (hQ_best.sub hD_div).sub hsum_err :
    Tendsto (fun t ↦ trajQuad σSq d.α d.N t (πStar c) c / (d.N t (πStar c) c : ℝ) ^ 2 -
      (trajQuad σSq d.α d.N t (πStar c) c - ∑ k ∈ S_c, trajQuad σSq d.α d.N t k c) /
        (d.N t (πStar c) c : ℝ) ^ 2 -
      ∑ k ∈ S_c, d.α k c * (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ) ^ 2)
      atTop (𝓝 (1 / σSq (πStar c) c))).congr' ?_
  filter_upwards [(d.hN_top (πStar c) c).eventually_gt_atTop 0] with t ht
  have hNR := Nat.cast_ne_zero (R := ℝ).mpr ht.ne'
  rw [Finset.sum_congr rfl fun k _ ↦ (by
    dsimp only [q, trajQuad]; field_simp [hNR, (hσ k c).ne']; ring :
    (q t k) ^ 2 / σSq k c = trajQuad σSq d.α d.N t k c / (d.N t (πStar c) c : ℝ) ^ 2 -
      d.α k c * (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ) ^ 2),
    Finset.sum_sub_distrib, ← Finset.sum_div (f := fun k ↦ trajQuad σSq d.α d.N t k c)]; ring

private lemma tendsto_zeta_div_leader_sub_ratCurve (hF : IsUniqueBest F πStar)
    (hσ : ∀ k c, 0 < σSq k c) (d : DiagOcbaTraj F σSq πStar) {c : C} {k : K}
    {C_rat : ℝ} (hC_rat : 0 < C_rat)
    (hbound : ∀ᶠ t in atTop, (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ) ≤ C_rat) :
    Tendsto (fun t ↦ gpCOcbaZeta (d.μ t) (d.v t) k c / (d.N t (πStar c) c : ℝ) -
      ratCurve ((F (πStar c) c - F k c) ^ 2) (σSq (πStar c) c) (σSq k c)
        ((d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ))) atTop (𝓝 0) := by
  let q (t : ℕ) : ℝ := (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ)
  let Δ : ℝ := (F (πStar c) c - F k c) ^ 2; let a := σSq (πStar c) c; let b := σSq k c
  let ΔHat (t : ℕ) := (d.μ t (πStar c) c - d.μ t k c) ^ 2
  let s₁ (t : ℕ) := (d.N t (πStar c) c : ℝ) * d.v t (πStar c) c
  let s₂ (t : ℕ) := (d.N t k c : ℝ) * d.v t k c
  have hΔ_lim : Tendsto (fun t ↦ |ΔHat t - Δ|) atTop (𝓝 0) := by
    simpa [ΔHat, Δ] using (((d.hμ_lim (πStar c) c).sub (d.hμ_lim k c)).pow 2).sub_const Δ |>.abs
  have hs₁_lim : Tendsto (fun t ↦ |a - s₁ t|) atTop (𝓝 0) := by
    simpa [a, s₁] using (tendsto_const_nhds (x := a).sub (tendsto_mul_var hσ d (πStar c) c)).abs
  have hs₂_lim : Tendsto (fun t ↦ |b - s₂ t|) atTop (𝓝 0) := by
    simpa [b, s₂] using (tendsto_const_nhds (x := b).sub (tendsto_mul_var hσ d k c)).abs
  have hub_lim : Tendsto (fun t ↦ (|ΔHat t - Δ| * (a * C_rat + b) +
      Δ * (|a - s₁ t| * C_rat + |b - s₂ t|)) * C_rat / ((b / 2) * b)) atTop (𝓝 0) := by
    simpa using (((hΔ_lim.mul_const (a * C_rat + b)).add
      (tendsto_const_nhds.mul ((hs₁_lim.mul_const C_rat).add hs₂_lim))).mul_const C_rat).div_const
      ((b / 2) * b)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hub_lim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_predictedBest_eq hF d.hμ_lim,
    (d.hN_top (πStar c) c).eventually_gt_atTop 0, (d.hN_top k c).eventually_gt_atTop 0, hbound,
    (tendsto_mul_var hσ d k c).eventually (eventually_ge_nhds (half_lt_self (hσ k c)))]
    with t hpb hN1 hN2 hqt hs₂t
  have hN1R : (0 : ℝ) < (d.N t (πStar c) c : ℝ) := Nat.cast_pos.mpr hN1
  have hv1 : 0 < d.v t (πStar c) c := by
    rw [d.hv_eq t (πStar c) c hN1]; have := d.hα_nn (πStar c) c; have := hσ (πStar c) c; positivity
  have hv2 : 0 < d.v t k c := by
    rw [d.hv_eq t k c hN2]; have := d.hα_nn k c; have := hσ k c; positivity
  have hs₁_nn := mul_nonneg hN1R.le hv1.le; have hq_nn : 0 ≤ q t := by dsimp only [q]; positivity
  have hzeta_eq : gpCOcbaZeta (d.μ t) (d.v t) k c / (d.N t (πStar c) c : ℝ) =
      ΔHat t * q t / (s₁ t * q t + s₂ t) := by
    rw [gpCOcbaZeta_def, congrFun hpb c]; dsimp only [ΔHat, q, s₁, s₂]
    have hs_sum : (d.N t (πStar c) c : ℝ) * d.v t (πStar c) c *
        ((d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ)) + (d.N t k c : ℝ) * d.v t k c ≠ 0 := by
      have : 0 < b / 2 := half_pos (hσ k c); nlinarith
    field_simp [hN1R.ne', (add_pos hv1 hv2).ne', hs_sum]
  have hd_left : b / 2 ≤ s₁ t * q t + s₂ t := by nlinarith
  have hd_right : b ≤ a * q t + b := le_add_of_nonneg_left (mul_nonneg (hσ (πStar c) c).le hq_nn)
  have hden_ge := mul_le_mul hd_left hd_right (hσ k c).le ((half_pos (hσ k c)).le.trans hd_left)
  have hb2_pos := mul_pos (half_pos (hσ k c)) (hσ k c); have hden_pos := hb2_pos.trans_le hden_ge
  have hdiff : ΔHat t * q t / (s₁ t * q t + s₂ t) - ratCurve Δ a b (q t) =
      ((ΔHat t - Δ) * (a * q t + b) + Δ * ((a - s₁ t) * q t + (b - s₂ t))) * q t /
        ((s₁ t * q t + s₂ t) * (a * q t + b)) := by
    rw [ratCurve, div_sub_div _ _ (lt_of_lt_of_le (half_pos (hσ k c)) hd_left).ne'
      (lt_of_lt_of_le (hσ k c) hd_right).ne']; congr 1; ring
  rw [Real.norm_eq_abs, hzeta_eq, hdiff, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_nonneg hq_nn]
  have ha_pos := hσ (πStar c) c; have hb_pos := hσ k c; have hΔ_nn : 0 ≤ Δ := sq_nonneg _
  have h1_nn : 0 ≤ |ΔHat t - Δ| * (a * C_rat + b) + Δ * (|a - s₁ t| * C_rat + |b - s₂ t|) := by
    positivity
  have h1 : |(ΔHat t - Δ) * (a * q t + b) + Δ * ((a - s₁ t) * q t + (b - s₂ t))| ≤
      |ΔHat t - Δ| * (a * C_rat + b) + Δ * (|a - s₁ t| * C_rat + |b - s₂ t|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hb_pos hd_right), abs_mul, abs_of_nonneg hΔ_nn]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hqt
      ha_pos.le) le_rfl) (abs_nonneg _)) (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_)
      hΔ_nn)
    rw [abs_mul, abs_of_nonneg hq_nn]
    exact add_le_add (mul_le_mul_of_nonneg_left hqt (abs_nonneg _)) le_rfl
  exact (div_le_div_of_nonneg_right (mul_le_mul h1 hqt hq_nn h1_nn) hden_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg h1_nn hC_rat.le) hb2_pos hden_ge)

private lemma within_context_ratio_tendsto (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    (d : DiagOcbaTraj F σSq πStar) (c : C) :
    let pStar := optimalAllocation F σSq πStar hF hσ
    let ηStar := optimalEta F σSq πStar hF hσ
    (∀ k : K, Tendsto (fun t ↦ (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ))
      atTop (𝓝 (pStar k c / pStar (πStar c) c))) ∧
      (∀ k : K, k ≠ πStar c →
        Tendsto (fun t ↦ gpCOcbaZeta (d.μ t) (d.v t) k c / (d.N t (πStar c) c : ℝ))
          atTop (𝓝 (ηStar / pStar (πStar c) c))) := by
  intro pStar ηStar
  have hpStar := isPositiveAllocation_optimalAllocation F σSq πStar hF hσ
  have hkkt := isKKTAllocation_optimalAllocation F σSq πStar hF hσ
  let S_c := Finset.univ.erase (πStar c)
  obtain ⟨k₀_sub, hk₀_sub⟩ := exists_ne (πStar c)
  have hk₀_mem := Finset.mem_erase.mpr ⟨hk₀_sub, Finset.mem_univ _⟩
  let q (t : ℕ) (k : K) : ℝ := (d.N t k c : ℝ) / (d.N t (πStar c) c : ℝ)
  let qStar (k : K) : ℝ := pStar k c / pStar (πStar c) c
  let cStar : ℝ := ηStar / pStar (πStar c) c
  let g (k : K) (x : ℝ) : ℝ := ratCurve ((F (πStar c) c - F k c) ^ 2) (σSq (πStar c) c) (σSq k c) x
  obtain ⟨⟨C_rat, hC_rat_pos, hctx_bound⟩, hbal_q⟩ :=
    context_ratio_bounded_and_balance_tendsto hF hσ d c
  have hqStar_pos : ∀ k : K, 0 < qStar k := fun k ↦ div_pos (hpStar.pos k c) (hpStar.pos _ c)
  have hqStar_bal : ∑ k ∈ S_c, (qStar k) ^ 2 / σSq k c = 1 / σSq (πStar c) c := by
    have hp0_ne := (hpStar.pos (πStar c) c).ne'
    have hsum : ∑ k ∈ S_c, (qStar k) ^ 2 / σSq k c =
        (∑ k ∈ S_c, (pStar k c) ^ 2 / σSq k c) / (pStar (πStar c) c) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [qStar]; field_simp [hp0_ne, (hσ k c).ne']
    have hbal := hkkt.balance c
    dsimp only [pStar] at hsum ⊢; rw [hsum, ← hbal]; field_simp [hp0_ne, (hσ (πStar c) c).ne']
  have hg_qStar : ∀ k : K, k ≠ πStar c → g k (qStar k) = cStar := fun k hk ↦ by
    have heta := etaRatio_optimalAllocation_eq_optimalEta F σSq πStar hF hσ hk
    dsimp only [cStar, ηStar]; rw [← heta]; dsimp only [g, ratCurve, qStar]; rw [etaRatio_apply]
    have hp0 := hpStar.pos (πStar c) c; have hpk := hpStar.pos k c
    have h1 := hσ (πStar c) c; have h2 := hσ k c
    have hd1 : σSq (πStar c) c / optimalAllocation F σSq πStar hF hσ (πStar c) c +
        σSq k c / optimalAllocation F σSq πStar hF hσ k c ≠ 0 := by positivity
    have hd2 : σSq (πStar c) c * (optimalAllocation F σSq πStar hF hσ k c /
        optimalAllocation F σSq πStar hF hσ (πStar c) c) + σSq k c ≠ 0 := by positivity
    dsimp only [pStar, ηStar]; field_simp [hp0.ne', hpk.ne', h1.ne', h2.ne', hd1, hd2]
  have hq_bound : ∀ k : K, ∀ᶠ t in atTop, q t k ≤ C_rat := fun k ↦ by
    filter_upwards [hctx_bound, (d.hN_top (πStar c) c).eventually_gt_atTop 0] with t hbt ht
    rw [div_le_iff₀ (Nat.cast_pos.mpr ht), mul_comm C_rat]
    exact (Nat.cast_le.mpr (le_contextCount (d.N t) k c)).trans (by linarith)
  have hzeta_approx : ∀ k : {k : K // k ≠ πStar c},
      Tendsto (fun t ↦ gpCOcbaZeta (d.μ t) (d.v t) k.1 c / (d.N t (πStar c) c : ℝ) -
        g k.1 (q t k.1)) atTop (𝓝 0) :=
    fun k ↦ tendsto_zeta_div_leader_sub_ratCurve hF hσ d hC_rat_pos (hq_bound k.1)
  let L_lip : ℝ := (∑ k ∈ S_c, (F (πStar c) c - F k c) ^ 2 / σSq k c) + 1
  have hL_lip_pos : 0 < L_lip := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hσ k c).le) one_pos
  have hg_lip : ∀ k ∈ S_c, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |g k x - g k y| ≤ L_lip * |x - y| :=
    fun k hk x y hx hy ↦ (ratCurve_lipschitz (sq_nonneg _) (hσ (πStar c) c) (hσ k c) hy hx).trans
      (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun j ↦ (F (πStar c) c - F j c) ^ 2 /
        σSq j c) (fun j _ ↦ div_nonneg (sq_nonneg _) (hσ j c).le) hk).trans
        (by dsimp only [L_lip]; linarith)) (abs_nonneg _))
  have hex_min : ∀ ε > 0, ∀ᶠ t in atTop, ∃ k' ∈ S_c, g k' (q t k') ≤ cStar + ε / 3 := by
    intro ε hε; let δ : ℝ := (ε / 3) / L_lip
    have hδ_pos : 0 < δ := div_pos (by positivity) hL_lip_pos
    filter_upwards [(hqStar_bal ▸ hbal_q).eventually (eventually_lt_nhds (by
      have : 0 < δ ^ 2 / σSq k₀_sub c := div_pos (sq_pos_of_pos hδ_pos) (hσ k₀_sub c)
      linarith : ∑ k ∈ S_c, (qStar k) ^ 2 / σSq k c <
        (∑ k ∈ S_c, (qStar k) ^ 2 / σSq k c) + δ ^ 2 / σSq k₀_sub c))] with t hlt
    by_contra hnone; push Not at hnone
    have hq_gt : ∀ k ∈ S_c, qStar k + δ < q t k := fun k hk ↦ by
      have hgt := hg_qStar k (Finset.mem_erase.mp hk).1 ▸ hnone k hk
      have hq_nn : 0 ≤ q t k := by dsimp only [q]; positivity
      have hqs_lt_q : qStar k < q t k := by
        by_contra hle; push Not at hle
        exact hgt.not_ge ((ratCurve_mono (sq_nonneg _) (hσ _ c) (hσ k c) hq_nn hle).trans
          (by linarith))
      have hlip := hg_lip k hk (q t k) (qStar k) hq_nn (hqStar_pos k).le
      rw [abs_of_pos (by linarith), abs_of_pos (sub_pos.mpr hqs_lt_q)] at hlip
      have hLδ : L_lip * δ = ε / 3 := mul_div_cancel₀ _ hL_lip_pos.ne'
      linarith [lt_of_mul_lt_mul_left (by linarith : L_lip * δ < L_lip * (q t k - qStar k))
        hL_lip_pos.le]
    have hterm_ge : ∀ k ∈ S_c, (qStar k + δ) ^ 2 / σSq k c ≤ (q t k) ^ 2 / σSq k c := fun k hk ↦
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by have := hqStar_pos k; positivity) (hq_gt k hk).le 2) (hσ k c).le
    have hk₀_strict : (qStar k₀_sub) ^ 2 / σSq k₀_sub c + δ ^ 2 / σSq k₀_sub c <
        (qStar k₀_sub + δ) ^ 2 / σSq k₀_sub c := by
      rw [← add_div]; exact div_lt_div_of_pos_right (by nlinarith [hqStar_pos k₀_sub, hδ_pos])
        (hσ k₀_sub c)
    have herase_ge : ∑ k ∈ S_c.erase k₀_sub, (qStar k) ^ 2 / σSq k c ≤
        ∑ k ∈ S_c.erase k₀_sub, (q t k) ^ 2 / σSq k c :=
      Finset.sum_le_sum fun k hk ↦ (div_le_div_of_nonneg_right
        (by nlinarith [hqStar_pos k, hδ_pos] : (qStar k) ^ 2 ≤ (qStar k + δ) ^ 2) (hσ k c).le).trans
        (hterm_ge k (Finset.mem_of_mem_erase hk))
    linarith [Finset.add_sum_erase S_c (fun k ↦ (q t k) ^ 2 / σSq k c) hk₀_mem,
      Finset.add_sum_erase S_c (fun k ↦ (qStar k) ^ 2 / σSq k c) hk₀_mem, hterm_ge k₀_sub hk₀_mem]
  have hg_cap : ∀ ε > 0, ∀ᶠ t in atTop,
      ∀ k : {k : K // k ≠ πStar c}, g k.1 (q t k.1) ≤ cStar + ε := by
    refine eventually_le_of_frequently_active (active := fun t (k : {k : K // k ≠ πStar c}) ↦
        gpCOcbaChoice (d.μ t) (d.v t) (d.N t) = (k.1, c))
      (fun k ↦ frequently_choice_eq d.hstep (d.hN_top k.1 c)) fun ε hε ↦ ?_
    have hz_small : ∀ k : {k : K // k ≠ πStar c}, ∀ᶠ t in atTop,
        |gpCOcbaZeta (d.μ t) (d.v t) k.1 c / (d.N t (πStar c) c : ℝ) - g k.1 (q t k.1)| ≤ ε / 6 :=
      fun k ↦ (tendsto_zero_iff_norm_tendsto_zero.mp (hzeta_approx k)).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 6))
    have hL_div : ∀ᶠ t in atTop, L_lip / (d.N t (πStar c) c : ℝ) ≤ ε / 3 :=
      ((tendsto_const_nhds (x := L_lip)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (d.hN_top (πStar c) c))).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 3))
    filter_upwards [eventually_predictedBest_eq hF d.hμ_lim,
      (d.hN_top (πStar c) c).eventually_gt_atTop 0, hex_min ε hε, hL_div,
      Filter.eventually_all.mpr hz_small] with t hpb hN1 ⟨k', hk'_mem, hk'_le⟩ hsm hzs k
    have hpb_c := congrFun hpb c
    have hN1R : (0 : ℝ) < (d.N t (πStar c) c : ℝ) := Nat.cast_pos.mpr hN1
    refine ⟨fun hnact ↦ ?_, fun hact ↦ ?_⟩
    · have hsame_k : d.N (t + 1) k.1 c = d.N t k.1 c := by
        rw [d.hstep t, incrementCount_of_ne _ (Ne.symm hnact)]
      exact ratCurve_mono (sq_nonneg _) (hσ (πStar c) c) (hσ k.1 c) (by dsimp only [q]; positivity)
        (by
          dsimp only [q]; rw [hsame_k]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN1R
            (by
              rw [d.hstep t]
              exact Nat.cast_le.mpr (le_incrementCount _ _ _ _) :
              (d.N t (πStar c) c : ℝ) ≤ (d.N (t + 1) (πStar c) c : ℝ)))
    · have hmin_eq : gpCOcbaMinPair (d.μ t) (d.v t) = (k.1, c) := by
        have hch := hact; rw [gpCOcbaChoice_def] at hch; dsimp only at hch
        split_ifs at hch with hpsi
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hch; rw [h2, hpb_c] at h1; exact (k.2 h1.symm).elim
        · exact hch
      have hk'_ne := (Finset.mem_erase.mp hk'_mem).1
      have hz_le : gpCOcbaZeta (d.μ t) (d.v t) k.1 c / (d.N t (πStar c) c : ℝ) ≤
          gpCOcbaZeta (d.μ t) (d.v t) k' c / (d.N t (πStar c) c : ℝ) :=
        div_le_div_of_nonneg_right (by
          simpa [hmin_eq] using
            gpCOcbaZeta_gpCOcbaMinPair_le (d.μ t) (d.v t) (c := c) (k := k') (hpb_c.symm ▸ hk'_ne))
          hN1R.le
      have hgk_le : g k.1 (q t k.1) ≤ cStar + 2 * ε / 3 := by
        linarith [(abs_le.mp (hzs k)).1, (abs_le.mp (hzs ⟨k', hk'_ne⟩)).2]
      have hinc_k : d.N (t + 1) k.1 c = d.N t k.1 c + 1 := by rw [d.hstep t, hact]; simp
      have hsame_best : d.N (t + 1) (πStar c) c = d.N t (πStar c) c := by
        rw [d.hstep t, hact, incrementCount_of_ne _ fun h ↦ k.2 (Prod.mk.inj h).1.symm]
      have hq_diff : |q (t + 1) k.1 - q t k.1| = 1 / (d.N t (πStar c) c : ℝ) := by
        rw [show q (t + 1) k.1 - q t k.1 = 1 / (d.N t (πStar c) c : ℝ) by
          dsimp only [q]; rw [hinc_k, hsame_best, Nat.cast_add, Nat.cast_one]; ring,
          abs_of_pos (by positivity)]
      have hlip := hg_lip k.1 (Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩) (q (t + 1) k.1)
        (q t k.1) (by dsimp only [q]; positivity) (by dsimp only [q]; positivity)
      rw [hq_diff, mul_one_div] at hlip; linarith [(abs_le.mp hlip).2]
  have hq_upper : ∀ k ∈ S_c, ∀ δ > 0, ∀ᶠ t in atTop, q t k ≤ qStar k + δ := fun k hk δ hδ ↦ by
    have hk_ne := (Finset.mem_erase.mp hk).1
    have hstrict : cStar < g k (qStar k + δ) := hg_qStar k hk_ne ▸
      ratCurve_strictMono (sq_pos_of_pos (sub_pos.mpr (hF.lt hk_ne)))
        (hσ (πStar c) c) (hσ k c) (hqStar_pos k).le (by linarith)
    filter_upwards [hg_cap ((g k (qStar k + δ) - cStar) / 2) (by linarith)] with t ht
    have hlt : g k (q t k) < g k (qStar k + δ) := by linarith [ht ⟨k, hk_ne⟩]
    by_contra hnot; push Not at hnot
    exact hlt.not_ge (ratCurve_mono (sq_nonneg _) (hσ (πStar c) c) (hσ k c)
      (by have := hqStar_pos k; positivity) hnot.le)
  have hP_upper : ∀ k ∈ S_c, ∀ ε > 0, ∀ᶠ t in atTop,
      (q t k) ^ 2 / σSq k c ≤ (qStar k) ^ 2 / σSq k c + ε := fun k hk ε hε ↦ by
    let δ : ℝ := min 1 (ε * σSq k c / (2 * qStar k + 1))
    have hδ : 0 < δ := lt_min one_pos
      (div_pos (mul_pos hε (hσ k c)) (by have := hqStar_pos k; positivity))
    filter_upwards [hq_upper k hk δ hδ] with t hqt
    have hq_nn : 0 ≤ q t k := by dsimp only [q]; positivity
    have hδ_le2 : (2 * qStar k + 1) * δ ≤ ε * σSq k c :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by have := hqStar_pos k; positivity)).trans_eq
        (mul_div_cancel₀ _ (by have := hqStar_pos k; positivity))
    have hsq : (q t k) ^ 2 ≤ (qStar k) ^ 2 + ε * σSq k c := by
      have hle : (q t k) ^ 2 ≤ (qStar k + δ) ^ 2 := pow_le_pow_left₀ hq_nn hqt 2
      nlinarith [hδ, min_le_left 1 (ε * σSq k c / (2 * qStar k + 1)), hδ_le2]
    exact (div_le_div_of_nonneg_right hsq (hσ k c).le).trans_eq (by field_simp [(hσ k c).ne'])
  have hq_tendsto_all : ∀ k : K, Tendsto (fun t ↦ q t k) atTop (𝓝 (qStar k)) := fun k ↦ by
    by_cases hk : k = πStar c
    · subst hk; rw [show qStar (πStar c) = 1 from div_self (hpStar.pos (πStar c) c).ne']
      exact tendsto_const_nhds.congr' ((d.hN_top (πStar c) c).eventually_gt_atTop 0 |>.mono
        fun t ht ↦ (div_self (Nat.cast_ne_zero.mpr ht.ne')).symm)
    · have hlim_P := tendsto_of_eventually_le_and_tendsto_sum S_c hP_upper (hqStar_bal ▸ hbal_q)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      have hlim_sq : Tendsto (fun t ↦ (q t k) ^ 2) atTop (𝓝 ((qStar k) ^ 2)) := by
        simpa [(hσ k c).ne'] using hlim_P.mul_const (σSq k c)
      simpa [Real.sqrt_sq (hqStar_pos k).le] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq).congr
          fun t ↦ Real.sqrt_sq (by dsimp only [q]; positivity)
  refine ⟨hq_tendsto_all, fun k hk ↦ ?_⟩
  have hg_cont : Tendsto (fun t ↦ g k (q t k)) atTop (𝓝 cStar) := by
    rw [← hg_qStar k hk]
    have hden_ne : σSq (πStar c) c * qStar k + σSq k c ≠ 0 := by
      have := hσ (πStar c) c; have := hσ k c; have := hqStar_pos k; positivity
    exact (tendsto_const_nhds.mul (hq_tendsto_all k)).div
      ((tendsto_const_nhds.mul (hq_tendsto_all k)).add tendsto_const_nhds) hden_ne
  simpa [sub_add_cancel] using (hzeta_approx ⟨k, hk⟩).add hg_cont

private lemma within_context_convergence (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    (d : DiagOcbaTraj F σSq πStar) (c : C) :
    let pStar := optimalAllocation F σSq πStar hF hσ
    let ηStar := optimalEta F σSq πStar hF hσ
    let PStar_c := ∑ k' : K, pStar k' c
    (∀ k : K, Tendsto (fun t ↦ (d.N t k c : ℝ) / (contextCount (d.N t) c : ℝ))
      atTop (𝓝 (pStar k c / PStar_c))) ∧
      (∀ k : K, k ≠ πStar c →
        Tendsto (fun t ↦ gpCOcbaZeta (d.μ t) (d.v t) k c / (contextCount (d.N t) c : ℝ))
          atTop (𝓝 (ηStar / PStar_c))) := by
  intro pStar ηStar PStar_c
  have hpStar := isPositiveAllocation_optimalAllocation F σSq πStar hF hσ
  obtain ⟨hq_all, hz_leader⟩ := within_context_ratio_tendsto hF hσ d c
  have hPStar_pos : 0 < PStar_c := (hpStar.pos (πStar c) c).trans_le
    (Finset.single_le_sum (fun k _ ↦ (hpStar.pos k c).le) (Finset.mem_univ (πStar c)))
  have hp0_ne := (hpStar.pos (πStar c) c).ne'
  have hctx_ratio : Tendsto (fun t ↦ (contextCount (d.N t) c : ℝ) / (d.N t (πStar c) c : ℝ))
      atTop (𝓝 (PStar_c / pStar (πStar c) c)) := by
    have hsum := tendsto_finsetSum Finset.univ fun k _ ↦ hq_all k
    rw [show (∑ k : K, optimalAllocation F σSq πStar hF hσ k c /
        optimalAllocation F σSq πStar hF hσ (πStar c) c) = PStar_c / pStar (πStar c) c by
      dsimp only [PStar_c, pStar]; rw [Finset.sum_div]] at hsum
    exact hsum.congr fun t ↦ by rw [← Finset.sum_div, contextCount_def]; push_cast; rfl
  have hfrac_all : ∀ k : K, Tendsto (fun t ↦ (d.N t k c : ℝ) / (contextCount (d.N t) c : ℝ))
      atTop (𝓝 (pStar k c / PStar_c)) := fun k ↦ by
    have hdiv := (hq_all k).div hctx_ratio (div_pos hPStar_pos (hpStar.pos (πStar c) c)).ne'
    have heq : optimalAllocation F σSq πStar hF hσ k c /
        optimalAllocation F σSq πStar hF hσ (πStar c) c / (PStar_c / pStar (πStar c) c) =
        pStar k c / PStar_c := by dsimp only [pStar]; field_simp [hp0_ne, hPStar_pos.ne']
    rw [heq] at hdiv; refine hdiv.congr' ?_
    filter_upwards [(d.hN_top (πStar c) c).eventually_gt_atTop 0] with t ht
    have hctx_pos := ht.trans_le (le_contextCount (d.N t) (πStar c) c)
    dsimp only [Pi.div_apply]
    field_simp [Nat.cast_ne_zero (R := ℝ).mpr ht.ne', Nat.cast_ne_zero (R := ℝ).mpr hctx_pos.ne']
  refine ⟨hfrac_all, fun k hk ↦ ?_⟩
  have hprod := (hz_leader k hk).mul (hfrac_all (πStar c))
  have heq : optimalEta F σSq πStar hF hσ /
      optimalAllocation F σSq πStar hF hσ (πStar c) c * (pStar (πStar c) c / PStar_c) =
      ηStar / PStar_c := by dsimp only [pStar, ηStar]; field_simp [hp0_ne, hPStar_pos.ne']
  rw [heq] at hprod; refine hprod.congr' ?_
  filter_upwards [(d.hN_top (πStar c) c).eventually_gt_atTop 0] with t ht
  have hctx_pos := ht.trans_le (le_contextCount (d.N t) (πStar c) c)
  field_simp [Nat.cast_ne_zero (R := ℝ).mpr ht.ne', Nat.cast_ne_zero (R := ℝ).mpr hctx_pos.ne']

private lemma context_mass_tendsto (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    (d : DiagOcbaTraj F σSq πStar) :
    let pStar := optimalAllocation F σSq πStar hF hσ
    ∀ c : C, Tendsto (fun t ↦ (contextCount (d.N t) c : ℝ) / (totalCount (d.N t) : ℝ))
      atTop (𝓝 (∑ k : K, pStar k c)) := by
  intro pStar
  have hpStar := isPositiveAllocation_optimalAllocation F σSq πStar hF hσ
  let ηStar := optimalEta F σSq πStar hF hσ; have hη_pos := optimalEta_pos F σSq πStar hF hσ
  let PStar (c : C) : ℝ := ∑ k : K, pStar k c
  have hPStar_pos : ∀ c : C, 0 < PStar c := fun c ↦ (hpStar.pos (πStar c) c).trans_le
    (Finset.single_le_sum (fun k _ ↦ (hpStar.pos k c).le) (Finset.mem_univ (πStar c)))
  have hPStar_sum : ∑ c : C, PStar c = 1 := by
    dsimp only [PStar]; rw [Finset.sum_comm]; exact hpStar.sum_eq_one
  let β (c : C) : ℝ := ηStar / PStar c
  have hβ_pos : ∀ c : C, 0 < β c := fun c ↦ div_pos hη_pos (hPStar_pos c)
  let P (t : ℕ) (c : C) : ℝ := (contextCount (d.N t) c : ℝ) / (totalCount (d.N t) : ℝ)
  have hwithin := fun c ↦ (within_context_convergence hF hσ d c).2
  have hzeta_tot : ∀ p : {kc : K × C // kc.1 ≠ πStar kc.2},
      Tendsto (fun t ↦ gpCOcbaZeta (d.μ t) (d.v t) p.1.1 p.1.2 / (totalCount (d.N t) : ℝ) -
        β p.1.2 * P t p.1.2) atTop (𝓝 0) := fun p ↦ by
    let k := p.1.1; let c := p.1.2
    have hdiff : Tendsto (fun t ↦ |gpCOcbaZeta (d.μ t) (d.v t) k c /
        (contextCount (d.N t) c : ℝ) - β c|) atTop (𝓝 0) := by
      have h := ((hwithin c k p.2).sub_const (β c)).abs
      change Tendsto _ atTop (𝓝 |β c - β c|) at h; rwa [sub_self, abs_zero] at h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hdiff (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [(d.hN_top (πStar c) c).eventually_gt_atTop 0] with t ht
    have hctx_pos := ht.trans_le (le_contextCount (d.N t) (πStar c) c)
    have htot_pos := hctx_pos.trans_le (contextCount_le_totalCount (d.N t) c)
    have hP_le1 : P t c ≤ 1 := (div_le_one (Nat.cast_pos.mpr htot_pos)).mpr
      (Nat.cast_le.mpr (contextCount_le_totalCount (d.N t) c))
    have hP_nn : 0 ≤ P t c := by dsimp only [P]; positivity
    have heq : gpCOcbaZeta (d.μ t) (d.v t) k c / (totalCount (d.N t) : ℝ) - β c * P t c =
        (gpCOcbaZeta (d.μ t) (d.v t) k c / (contextCount (d.N t) c : ℝ) - β c) * P t c := by
      dsimp only [P]; field_simp [Nat.cast_ne_zero (R := ℝ).mpr hctx_pos.ne',
        Nat.cast_ne_zero (R := ℝ).mpr htot_pos.ne']
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_nonneg hP_nn]
    exact mul_le_of_le_one_right (abs_nonneg _) hP_le1
  let c₀ : C := Classical.arbitrary C
  have htot_top : Tendsto (fun t ↦ (totalCount (d.N t) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_atTop_mono (fun t ↦ le_totalCount (d.N t) (πStar c₀) c₀) (d.hN_top (πStar c₀) c₀))
  have hP_sum_ev : ∀ᶠ t in atTop, ∑ c : C, P t c = 1 := by
    filter_upwards [htot_top.eventually_gt_atTop 0] with t ht
    dsimp only [P]; rw [← Finset.sum_div]
    rw [show ∑ c : C, (contextCount (d.N t) c : ℝ) = (totalCount (d.N t) : ℝ) by
      rw [totalCount_eq_sum_contextCount]; push_cast; rfl, div_self ht.ne']
  have hu_cap : ∀ ε > 0, ∀ᶠ t in atTop, ∀ c : C, β c * P t c ≤ ηStar + ε := by
    refine eventually_le_of_frequently_active
      (active := fun t c ↦ (gpCOcbaChoice (d.μ t) (d.v t) (d.N t)).2 = c)
      (fun c ↦ (frequently_choice_eq d.hstep (d.hN_top (πStar c) c)).mono
        fun _ ht ↦ congrArg Prod.snd ht) fun ε hε ↦ ?_
    have hz_all : ∀ p : {kc : K × C // kc.1 ≠ πStar kc.2}, ∀ᶠ t in atTop,
        |gpCOcbaZeta (d.μ t) (d.v t) p.1.1 p.1.2 / (totalCount (d.N t) : ℝ) -
          β p.1.2 * P t p.1.2| ≤ ε / 4 := fun p ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp (hzeta_tot p)).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 4))
    have hβ_div : ∀ c : C, ∀ᶠ t in atTop, β c / (totalCount (d.N t) : ℝ) ≤ ε / 2 := fun c ↦
      ((tendsto_const_nhds (x := β c)).div_atTop htot_top).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 2))
    filter_upwards [eventually_predictedBest_eq hF d.hμ_lim, htot_top.eventually_gt_atTop 0,
      hP_sum_ev, Filter.eventually_all.mpr hz_all, Filter.eventually_all.mpr hβ_div]
      with t hpb htot_pos hP_sum hzs hβs c
    refine ⟨fun hnact ↦ ?_, fun hact ↦ ?_⟩
    · have hctx_eq : contextCount (d.N (t + 1)) c = contextCount (d.N t) c := by
        rw [d.hstep t, contextCount_incrementCount, ite_eq_right (Ne.symm hnact)]
      exact mul_le_mul_of_nonneg_left (by
        dsimp only [P]
        rw [hctx_eq, d.hstep t, totalCount_incrementCount, Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) htot_pos (by linarith)) (hβ_pos c).le
    · have hex_c' : ∃ c' : C, β c' * P t c' ≤ ηStar := by
        by_contra hnone; push Not at hnone
        have hgt : ∀ c' : C, PStar c' < P t c' := fun c' ↦ by
          have hc' := hnone c'; dsimp only [β] at hc'
          rw [div_mul_eq_mul_div, lt_div_iff₀ (hPStar_pos c')] at hc'
          exact lt_of_mul_lt_mul_left hc' hη_pos.le
        linarith [Finset.sum_lt_sum (fun c' _ ↦ (hgt c').le) ⟨c₀, Finset.mem_univ c₀, hgt c₀⟩,
          hPStar_sum, hP_sum]
      obtain ⟨c', _⟩ := hex_c'; obtain ⟨k', hk'_ne⟩ := exists_ne (πStar c')
      let qMin := gpCOcbaMinPair (d.μ t) (d.v t)
      have hqMin_snd : qMin.2 = c := by
        dsimp only [qMin]; rw [← gpCOcbaChoice_snd (d.μ t) (d.v t) (d.N t)]; exact hact
      have hqMin_ne : qMin.1 ≠ πStar c := by
        have hne := gpCOcbaMinPair_fst_ne_predictedBest (d.μ t) (d.v t)
        rwa [hqMin_snd, congrFun hpb c] at hne
      have hz_le : gpCOcbaZeta (d.μ t) (d.v t) qMin.1 c / (totalCount (d.N t) : ℝ) ≤
          gpCOcbaZeta (d.μ t) (d.v t) k' c' / (totalCount (d.N t) : ℝ) :=
        div_le_div_of_nonneg_right (by
          simpa [qMin, hqMin_snd] using gpCOcbaZeta_gpCOcbaMinPair_le
            (d.μ t) (d.v t) (c := c') (k := k') (congrFun hpb c' ▸ hk'_ne)) htot_pos.le
      have hu_t_le : β c * P t c ≤ ηStar + ε / 2 := by
        linarith [(abs_le.mp (hzs ⟨(qMin.1, c), hqMin_ne⟩)).1,
          (abs_le.mp (hzs ⟨(k', c'), hk'_ne⟩)).2]
      have hctx_succ : contextCount (d.N (t + 1)) c = contextCount (d.N t) c + 1 := by
        rw [d.hstep t, contextCount_incrementCount, ite_eq_left hact.symm]
      have hP_succ_le : P (t + 1) c ≤ P t c + 1 / (totalCount (d.N t) : ℝ) := by
        dsimp only [P]; rw [hctx_succ, d.hstep t, totalCount_incrementCount,
          Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, ← add_div]
        exact div_le_div_of_nonneg_left (by positivity) htot_pos (by linarith)
      have hmul_succ := mul_le_mul_of_nonneg_left hP_succ_le (hβ_pos c).le
      rw [mul_add, mul_one_div] at hmul_succ; linarith [hβs c]
  have hP_upper : ∀ c ∈ (Finset.univ : Finset C), ∀ δ > 0, ∀ᶠ t in atTop,
      P t c ≤ PStar c + δ := fun c _ δ hδ ↦ by
    filter_upwards [hu_cap (β c * δ) (mul_pos (hβ_pos c) hδ)] with t ht
    exact le_of_mul_le_mul_left (by
      rw [mul_add, div_mul_cancel₀ ηStar (hPStar_pos c).ne']; exact ht c) (hβ_pos c)
  exact fun c ↦ tendsto_of_eventually_le_and_tendsto_sum Finset.univ hP_upper
    ((tendsto_const_nhds (x := ∑ c : C, PStar c)).congr'
      (hP_sum_ev.mono fun _ h ↦ hPStar_sum.trans h.symm)) (Finset.mem_univ c)

private lemma traj_tendsto_optimalAllocation_and_kkt (hF : IsUniqueBest F πStar)
    (hσ : ∀ k c, 0 < σSq k c) (d : DiagOcbaTraj F σSq πStar) :
    let pStar := optimalAllocation F σSq πStar hF hσ
    let ηStar := optimalEta F σSq πStar hF hσ
    (∀ c : C, Tendsto (fun t ↦ (empFracGlobal (d.N t) (πStar c) c) ^ 2 / σSq (πStar c) c -
        ∑ k ∈ Finset.univ.erase (πStar c), (empFracGlobal (d.N t) k c) ^ 2 / σSq k c)
      atTop (𝓝 0)) ∧
      (∀ (c : C) (k k' : K), k ≠ πStar c → k' ≠ πStar c →
        Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (d.N t)) k c -
          etaRatio F σSq πStar (empFracGlobal (d.N t)) k' c) atTop (𝓝 0)) ∧
      (∀ (c c' : C) (k k' : K), c ≠ c' → k ≠ πStar c → k' ≠ πStar c' →
        Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (d.N t)) k c -
          etaRatio F σSq πStar (empFracGlobal (d.N t)) k' c') atTop (𝓝 0)) ∧
      (∀ (k : K) (c : C), Tendsto (fun t ↦ empFracGlobal (d.N t) k c) atTop (𝓝 (pStar k c))) ∧
      (∀ (c : C) (k : K), k ≠ πStar c →
        Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (d.N t)) k c) atTop (𝓝 ηStar)) := by
  intro pStar ηStar
  have hpStar := isPositiveAllocation_optimalAllocation F σSq πStar hF hσ
  have hkkt := isKKTAllocation_optimalAllocation F σSq πStar hF hσ
  let PStar (c : C) : ℝ := ∑ k : K, pStar k c
  have hPStar_pos : ∀ c : C, 0 < PStar c := fun c ↦ (hpStar.pos (πStar c) c).trans_le
    (Finset.single_le_sum (fun k _ ↦ (hpStar.pos k c).le) (Finset.mem_univ (πStar c)))
  have hP_tendsto := context_mass_tendsto hF hσ d
  have hemp_tendsto : ∀ (k : K) (c : C),
      Tendsto (fun t ↦ empFracGlobal (d.N t) k c) atTop (𝓝 (pStar k c)) := fun k c ↦ by
    have hprod := ((within_context_convergence hF hσ d c).1 k).mul (hP_tendsto c)
    have heq : optimalAllocation F σSq πStar hF hσ k c /
        (∑ k', optimalAllocation F σSq πStar hF hσ k' c) *
        (∑ k', optimalAllocation F σSq πStar hF hσ k' c) = pStar k c := by
      dsimp only [pStar] at hPStar_pos ⊢; exact div_mul_cancel₀ _ (hPStar_pos c).ne'
    rw [heq] at hprod; refine hprod.congr' ?_
    filter_upwards [(d.hN_top (πStar c) c).eventually_gt_atTop 0] with t ht
    have hctx_pos := ht.trans_le (le_contextCount (d.N t) (πStar c) c)
    have htot_pos := hctx_pos.trans_le (contextCount_le_totalCount (d.N t) c)
    rw [empFracGlobal_def]
    field_simp [Nat.cast_ne_zero (R := ℝ).mpr hctx_pos.ne',
      Nat.cast_ne_zero (R := ℝ).mpr htot_pos.ne']
  have heta_tendsto : ∀ (c : C) (k : K), k ≠ πStar c →
      Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (d.N t)) k c) atTop (𝓝 ηStar) :=
    fun c k hk ↦ by
      have hlim := tendsto_etaRatio_of_pos (F := F) (hσ (πStar c) c) (hσ k c)
        (hpStar.pos (πStar c) c) (hpStar.pos k c) (hemp_tendsto (πStar c) c) (hemp_tendsto k c)
      rwa [etaRatio_optimalAllocation_eq_optimalEta F σSq πStar hF hσ hk] at hlim
  have hbal_tendsto : ∀ c : C,
      Tendsto (fun t ↦ (empFracGlobal (d.N t) (πStar c) c) ^ 2 / σSq (πStar c) c -
        ∑ k ∈ Finset.univ.erase (πStar c), (empFracGlobal (d.N t) k c) ^ 2 / σSq k c)
        atTop (𝓝 0) := fun c ↦ by
    have hlim := (((hemp_tendsto (πStar c) c).pow 2).div_const (σSq (πStar c) c)).sub
      (tendsto_finsetSum (Finset.univ.erase (πStar c)) fun k _ ↦
        ((hemp_tendsto k c).pow 2).div_const (σSq k c))
    rwa [sub_eq_zero.mpr (hkkt.balance c)] at hlim
  exact ⟨hbal_tendsto,
    fun c k k' hk hk' ↦ by simpa using (heta_tendsto c k hk).sub (heta_tendsto c k' hk'),
    fun c c' k k' _ hk hk' ↦ by simpa using (heta_tendsto c k hk).sub (heta_tendsto c' k' hk'),
    hemp_tendsto, heta_tendsto⟩

end FixedTrajectory

end TrajectoryAnalysis

/-! ### 2. Pathwise and Almost-Sure Optimal Allocation Convergence of GP-C-OCBA -/

section OptimalAllocationConvergence

/-- Asymptotic KKT optimality and empirical allocation convergence for a sampling sequence `N`:
contextwise KKT balance residuals and within-context and across-context `etaRatio` differences
converge to `0`, empirical allocations converge coordinatewise to `optimalAllocation`, and every
suboptimal `etaRatio` converges to `optimalEta`. -/
def IsAsymptoticKKTAllocation {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c) (N : ℕ → K → C → ℕ) : Prop :=
  (∀ c : C, Tendsto (fun t ↦ (empFracGlobal (N t) (πStar c) c) ^ 2 / σSq (πStar c) c -
      ∑ k ∈ Finset.univ.erase (πStar c), (empFracGlobal (N t) k c) ^ 2 / σSq k c)
    atTop (𝓝 0)) ∧
    (∀ (c : C) (k k' : K), k ≠ πStar c → k' ≠ πStar c →
      Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c -
        etaRatio F σSq πStar (empFracGlobal (N t)) k' c) atTop (𝓝 0)) ∧
    (∀ (c c' : C) (k k' : K), c ≠ c' → k ≠ πStar c → k' ≠ πStar c' →
      Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c -
        etaRatio F σSq πStar (empFracGlobal (N t)) k' c') atTop (𝓝 0)) ∧
    (∀ (k : K) (c : C), Tendsto (fun t ↦ empFracGlobal (N t) k c) atTop
      (𝓝 (optimalAllocation F σSq πStar hF hσ k c))) ∧
    (∀ (c : C) (k : K), k ≠ πStar c →
      Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c) atTop
        (𝓝 (optimalEta F σSq πStar hF hσ)))

/-- Definitional unfolding of `IsAsymptoticKKTAllocation`. -/
theorem isAsymptoticKKTAllocation_def {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (hF : IsUniqueBest F πStar)
    (hσ : ∀ k c, 0 < σSq k c) (N : ℕ → K → C → ℕ) :
    IsAsymptoticKKTAllocation F σSq πStar hF hσ N =
      ((∀ c : C, Tendsto (fun t ↦ (empFracGlobal (N t) (πStar c) c) ^ 2 / σSq (πStar c) c -
          ∑ k ∈ Finset.univ.erase (πStar c), (empFracGlobal (N t) k c) ^ 2 / σSq k c)
        atTop (𝓝 0)) ∧
        (∀ (c : C) (k k' : K), k ≠ πStar c → k' ≠ πStar c →
          Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c -
            etaRatio F σSq πStar (empFracGlobal (N t)) k' c) atTop (𝓝 0)) ∧
        (∀ (c c' : C) (k k' : K), c ≠ c' → k ≠ πStar c → k' ≠ πStar c' →
          Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c -
            etaRatio F σSq πStar (empFracGlobal (N t)) k' c') atTop (𝓝 0)) ∧
        (∀ (k : K) (c : C), Tendsto (fun t ↦ empFracGlobal (N t) k c) atTop
          (𝓝 (optimalAllocation F σSq πStar hF hσ k c))) ∧
        (∀ (c : C) (k : K), k ≠ πStar c →
          Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c) atTop
            (𝓝 (optimalEta F σSq πStar hF hσ)))) := by rfl

/-- Characterization of `IsAsymptoticKKTAllocation`. -/
@[simp]
theorem isAsymptoticKKTAllocation_iff {K C : Type*} [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K} {hF : IsUniqueBest F πStar}
    {hσ : ∀ k c, 0 < σSq k c} {N : ℕ → K → C → ℕ} :
    IsAsymptoticKKTAllocation F σSq πStar hF hσ N ↔
      (∀ c : C, Tendsto (fun t ↦ (empFracGlobal (N t) (πStar c) c) ^ 2 / σSq (πStar c) c -
          ∑ k ∈ Finset.univ.erase (πStar c), (empFracGlobal (N t) k c) ^ 2 / σSq k c)
        atTop (𝓝 0)) ∧
        (∀ (c : C) (k k' : K), k ≠ πStar c → k' ≠ πStar c →
          Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c -
            etaRatio F σSq πStar (empFracGlobal (N t)) k' c) atTop (𝓝 0)) ∧
        (∀ (c c' : C) (k k' : K), c ≠ c' → k ≠ πStar c → k' ≠ πStar c' →
          Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c -
            etaRatio F σSq πStar (empFracGlobal (N t)) k' c') atTop (𝓝 0)) ∧
        (∀ (k : K) (c : C), Tendsto (fun t ↦ empFracGlobal (N t) k c) atTop
          (𝓝 (optimalAllocation F σSq πStar hF hσ k c))) ∧
        (∀ (c : C) (k : K), k ≠ πStar c →
          Tendsto (fun t ↦ etaRatio F σSq πStar (empFracGlobal (N t)) k c) atTop
            (𝓝 (optimalEta F σSq πStar hF hσ))) := Iff.rfl

section DiagonalGP

variable {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
  [Fintype C] [Nonempty C] [LinearOrder C]

private def diagGpOcbaTraj {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar)
    (hdiag : ∀ k, prior.cov₀ k = Matrix.diagonal (fun c ↦ prior.cov₀ k c c))
    (N₀ : K → C → ℕ) {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F prior.σSq) :
    DiagOcbaTraj F prior.σSq πStar where
  N := gpCOcbaCounts prior N₀ ω
  μ t k c := posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
    (gpCOcbaCounts prior N₀ ω t k) (sampleSum ω (gpCOcbaCounts prior N₀ ω t) k) c
  v t k c := posteriorVar prior.cov₀ prior.σSq k (gpCOcbaCounts prior N₀ ω t k) c
  α k c := 1 / prior.cov₀ k c c
  hα_nn k c := by have hpos : 0 < prior.cov₀ k c c := (hcons.prior_posDef k).diag_pos; positivity
  hstep t := gpCOcbaCounts_succ prior N₀ ω t
  hN_top k c := tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent hcons N₀ hgood k c
  hμ_lim k c := tendsto_posteriorMean_of_mem_sllnEvent (hcons.prior_posDef k)
    (hcons.noise_pos k) hgood.1 (tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent hcons N₀ hgood k c)
  hv_eq t k c _ := by
    have hloc : posteriorVar prior.cov₀ prior.σSq k (gpCOcbaCounts prior N₀ ω t k) c =
        posteriorVar (fun _ ↦ Matrix.diagonal (fun c' ↦ prior.cov₀ k c' c'))
          prior.σSq k (gpCOcbaCounts prior N₀ ω t k) c := by
      simp only [posteriorVar_def, posteriorCov_def, posteriorPrecision_def, ← hdiag k]
    rw [hloc]
    exact posteriorVar_diagonal (v₀ := fun k' c' ↦ prior.cov₀ k' c' c')
      (fun c' ↦ (hcons.prior_posDef k).diag_pos) (hcons.noise_pos k)
      (gpCOcbaCounts prior N₀ ω t k) c

/-- Pathwise KKT residual convergence and convergence to `optimalAllocation` for sequential
`gpCOcbaCounts` on `gpCOcbaGoodEvent` under `IsConsistentGPPrior` and diagonal prior covariance
matrices across contexts. -/
theorem gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal_of_mem_goodEvent
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar)
    (hdiag : ∀ k, prior.cov₀ k = Matrix.diagonal (fun c ↦ prior.cov₀ k c c))
    (N₀ : K → C → ℕ) {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F prior.σSq) :
    IsAsymptoticKKTAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos
      (gpCOcbaCounts prior N₀ ω) := by
  rw [isAsymptoticKKTAllocation_iff]
  exact traj_tendsto_optimalAllocation_and_kkt hcons.unique_best hcons.noise_pos
    (diagGpOcbaTraj hcons hdiag N₀ hgood)

/-- Pathwise KKT residual convergence and convergence to `optimalAllocation` for `gpCOcbaCounts`
expressed in terms of `Matrix.IsDiag` on each prior covariance matrix `prior.cov₀ k`. -/
theorem gpCOcba_kkt_and_tendsto_optimalAllocation_isDiag_of_mem_goodEvent
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (hdiag : ∀ k, (prior.cov₀ k).IsDiag)
    (N₀ : K → C → ℕ) {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F prior.σSq) :
    IsAsymptoticKKTAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos
      (gpCOcbaCounts prior N₀ ω) :=
  gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal_of_mem_goodEvent hcons
    (fun k ↦ (hdiag k).diagonal_diag.symm) N₀ hgood

/-- Almost-sure KKT residual convergence and empirical allocation convergence to `optimalAllocation`
for sequential `gpCOcbaCounts` under `IsConsistentGPPrior` and diagonal prior covariance matrices
across contexts. -/
theorem ae_gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar)
    (hdiag : ∀ k, prior.cov₀ k = Matrix.diagonal (fun c ↦ prior.cov₀ k c c))
    (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos,
      IsAsymptoticKKTAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos
        (gpCOcbaCounts prior N₀ ω) := by
  filter_upwards [ae_gpCOcbaGoodEvent F prior.σSq hcons.noise_pos] with ω hgood
  exact gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal_of_mem_goodEvent hcons hdiag N₀ hgood

/-- Almost-sure KKT residual convergence and empirical allocation convergence to `optimalAllocation`
for sequential `gpCOcbaCounts` under `IsConsistentGPPrior` and `(prior.cov₀ k).IsDiag`. -/
theorem ae_gpCOcba_kkt_and_tendsto_optimalAllocation_isDiag
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (hdiag : ∀ k, (prior.cov₀ k).IsDiag)
    (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos,
      IsAsymptoticKKTAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos
        (gpCOcbaCounts prior N₀ ω) :=
  ae_gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal hcons
    (fun k ↦ (hdiag k).diagonal_diag.symm) N₀

/-- Almost-sure coordinatewise convergence of `empFracGlobal (gpCOcbaCounts prior N₀ ω t)` to
`optimalAllocation` under `IsConsistentGPPrior` and diagonal prior covariance matrices. -/
theorem ae_tendsto_empFracGlobal_gpCOcba_diagonal
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar)
    (hdiag : ∀ k, prior.cov₀ k = Matrix.diagonal (fun c ↦ prior.cov₀ k c c))
    (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos, ∀ (k : K) (c : C),
      Tendsto (fun t ↦ empFracGlobal (gpCOcbaCounts prior N₀ ω t) k c) atTop
        (𝓝 (optimalAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos k c)) := by
  filter_upwards [ae_gpCOcba_kkt_and_tendsto_optimalAllocation_diagonal hcons hdiag N₀] with ω hω
  exact ((isAsymptoticKKTAllocation_iff).mp hω).2.2.2.1

end DiagonalGP

/-- Non-degenerate diagonal Gaussian-process benchmark on `Fin 3 × Fin 2` witnessing joint
satisfiability of `IsConsistentGPPrior`, `(prior.cov₀ k).IsDiag`, and almost-sure convergence of
`empFracGlobal (gpCOcbaCounts prior 0 ω t)` to `optimalAllocation` from zero initial samples. -/
theorem exists_diagonal_consistentGPPrior_allocation_convergence :
    ∃ (F : Fin 3 → Fin 2 → ℝ) (prior : GPPrior (Fin 3) (Fin 2)) (πStar : Fin 2 → Fin 3)
      (hcons : IsConsistentGPPrior F prior πStar),
      (∀ k : Fin 3, (prior.cov₀ k).IsDiag) ∧
      ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos, ∀ (k : Fin 3) (c : Fin 2),
        Tendsto (fun t ↦ empFracGlobal (gpCOcbaCounts prior 0 ω t) k c) atTop
          (𝓝 (optimalAllocation F prior.σSq πStar hcons.unique_best hcons.noise_pos k c)) := by
  let F : Fin 3 → Fin 2 → ℝ := ![![3, 1], ![2, 4], ![0, 2]]
  let πStar : Fin 2 → Fin 3 := ![0, 1]
  let prior : GPPrior (Fin 3) (Fin 2) :=
    { μ₀ := fun _ _ ↦ 0, cov₀ := fun _ ↦ Matrix.diagonal ![2, 3], σSq := fun _ _ ↦ 1 }
  have hcons : IsConsistentGPPrior F prior πStar := by
    refine ⟨fun c k hk ↦ ?_, fun _ _ ↦ one_pos, fun _ ↦ ?_⟩
    · fin_cases c <;> fin_cases k <;> simp [F, πStar] at hk ⊢ <;> norm_num
    · exact Matrix.PosDef.diagonal fun c ↦ by fin_cases c <;> norm_num
  have hdiag : ∀ k : Fin 3, (prior.cov₀ k).IsDiag := fun _ ↦ Matrix.isDiag_diagonal _
  exact ⟨F, prior, πStar, hcons, hdiag,
    ae_tendsto_empFracGlobal_gpCOcba_diagonal hcons
      (fun k ↦ (hdiag k).diagonal_diag.symm) 0⟩

section UninformativeGP

variable {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
  [Fintype C] [Nonempty C] [LinearOrder C]

private def uninfGpOcbaTraj {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c)
    {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F σSq) :
    DiagOcbaTraj F σSq πStar where
  N := uninfGpCOcbaCounts σSq N₀ ω
  μ t k c := uninformativeMean (sampleSum ω (uninfGpCOcbaCounts σSq N₀ ω t) k)
    (uninfGpCOcbaCounts σSq N₀ ω t k) c
  v t k c := uninformativeVar σSq k (uninfGpCOcbaCounts σSq N₀ ω t k) c
  α _ _ := 0
  hα_nn _ _ := le_rfl
  hstep t := uninfGpCOcbaCounts_succ σSq N₀ ω t
  hN_top k c := tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent hσ hF hN₀ hgood k c
  hμ_lim k c := ((hgood.1 k c).comp
    (tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent hσ hF hN₀ hgood k c)).congr fun t ↦ by
      simp [uninformativeMean_def, sampleSum_def]
  hv_eq t k c _ := by rw [uninformativeVar_def, zero_add, one_div_div]

/-- Pathwise KKT residual convergence and empirical allocation convergence to `optimalAllocation`
for the uninformative-prior sequential policy `uninfGpCOcbaCounts` on `gpCOcbaGoodEvent` from
positive initial sample counts `N₀`. -/
theorem uninfGpCOcba_kkt_and_tendsto_optimalAllocation_of_mem_goodEvent
    {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c)
    {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F σSq) :
    IsAsymptoticKKTAllocation F σSq πStar hF hσ (uninfGpCOcbaCounts σSq N₀ ω) := by
  rw [isAsymptoticKKTAllocation_iff]
  exact traj_tendsto_optimalAllocation_and_kkt hF hσ (uninfGpOcbaTraj hF hσ hN₀ hgood)

/-- Almost-sure KKT residual convergence and empirical allocation convergence to `optimalAllocation`
for the uninformative-prior sequential policy `uninfGpCOcbaCounts` from positive initial counts. -/
theorem ae_uninfGpCOcba_kkt_and_tendsto_optimalAllocation
    {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ,
      IsAsymptoticKKTAllocation F σSq πStar hF hσ (uninfGpCOcbaCounts σSq N₀ ω) := by
  filter_upwards [ae_gpCOcbaGoodEvent F σSq hσ] with ω hgood
  exact uninfGpCOcba_kkt_and_tendsto_optimalAllocation_of_mem_goodEvent hF hσ hN₀ hgood

/-- Almost-sure coordinatewise convergence of `empFracGlobal (uninfGpCOcbaCounts σSq N₀ ω t)` to
`optimalAllocation` from positive initial sample counts `N₀`. -/
theorem ae_tendsto_empFracGlobal_uninfGpCOcba
    {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : IsUniqueBest F πStar) (hσ : ∀ k c, 0 < σSq k c)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ, ∀ (k : K) (c : C),
      Tendsto (fun t ↦ empFracGlobal (uninfGpCOcbaCounts σSq N₀ ω t) k c) atTop
        (𝓝 (optimalAllocation F σSq πStar hF hσ k c)) := by
  filter_upwards [ae_uninfGpCOcba_kkt_and_tendsto_optimalAllocation hF hσ hN₀] with ω hω
  exact ((isAsymptoticKKTAllocation_iff).mp hω).2.2.2.1

end UninformativeGP

end OptimalAllocationConvergence

end Papers.arxiv_2201_07782
end
