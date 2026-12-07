module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.AzumaConcentration

/-!
# Markovian Stochastic Approximation Concentration (Theorem 2)

Combines the simultaneous discrete Gronwall contraction and single-horizon Azuma–Hoeffding tail
bounds from `AzumaConcentration` with a union bound across `r ∈ Finset.Ico n₀ n` and the uniform
almost-sure Poisson remainder estimate from `PoissonRemainder` to establish Theorem 2
(`\label{chandak_th}`, `main.tex:289-300`).

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.chandak_th_simultaneous_of_threshold_bound`:
  simultaneous joint iterate-bound and `‖x_m - z_m‖` concentration under any deterministic
  almost-sure bound `R_N` on `‖x_N‖`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.chandak_th`: Theorem 2 (`\label{chandak_th}`,
  `main.tex:289-300`) under `MemLp (fastIter threshold) ∞ μ`, giving both simultaneous and
  single-time concentration with explicit `0 < δ ≤ C` and `C < δ` tail bounds (`≥` for `n ≥ n₀`
  and strict `>` for `n > n₀`).
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.chandak_th_of_memLp_init`: specialization of
  Theorem 2 to `MemLp x₀ ∞ μ` and `MemLp lam₀ ∞ μ`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 4.1, Theorem 2 (`\label{chandak_th}`, lines 289–300).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section MarkovConcentration

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Simultaneous joint iterate-bound and concentration event under any deterministic almost-sure
threshold bound `‖fastIter threshold ω‖ ≤ R_N`: there exist positive constants `c₁, c₂, D > 0`
such that for `n ≥ n₀ ≥ N` and `δ > 0`, the joint event on which `‖x_k‖ ≤ R_N + K / (1 - α)` for
all `k ≥ N` and `‖x_m - z_m‖ ≤ (δ + a(n₀) c₁) / (1 - α)` for all `m ∈ Icc n₀ n` holds with
probability at least `concTailBound D C n₀ n δ` (and strictly exceeding it whenever `n₀ < n`). -/
theorem chandak_th_simultaneous_of_threshold_bound {R_N : ℝ}
    (hRN_nn : 0 ≤ R_N)
    (hRN : ∀ᵐ ω ∂sys.μ, ‖sys.fastIter sys.threshold ω‖ ≤ R_N) :
    ∃ c₁ c₂ D : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < D ∧
      ∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        let C := Real.exp (sys.kappa * (sys.K₀ * (1 + R_N + sys.K / (1 - sys.α)) + c₂))
        let E := {ω |
          (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R_N + sys.K / (1 - sys.α)) ∧
          (∀ m ∈ Finset.Icc n₀ n,
            ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α))}
        sys.concTailBound D C n₀ n δ ≤ sys.μ.real E ∧
          (n₀ < n → sys.concTailBound D C n₀ n δ < sys.μ.real E) := by
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  set R : ℝ := R_N + sys.K / (1 - sys.α)
  have hR_nn : 0 ≤ R := add_nonneg hRN_nn (div_nonneg sys.hK h1α.le)
  have hx_all : ∀ᵐ ω ∂sys.μ, ∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R :=
    sys.ae_norm_fastIter_le_of_threshold_bound hRN
  obtain ⟨M_V, _, _, _, hMV, _, _, _, hV_bd, _, _, _⟩ := sys.exists_poissonPotential_bounds hR_nn
  obtain ⟨C_rem, hC_rem_nn, hrem_ae⟩ := sys.ae_norm_poissonRem_le hRN_nn hRN
  set c₁ : ℝ := C_rem + 1
  set c₂ : ℝ := 2 * maxWeight v * M_V + 1
  set B_inc : ℝ := sys.K₀ * (1 + R) + c₂
  set γ_poly : ℝ := sys.d₃ * (2 : ℝ) ^ sys.d₁ * (2 : ℝ) ^ max sys.d₁ sys.d₂
  set D : ℝ := 1 / (4 * sys.kappa ^ 2 * B_inc ^ 2 * γ_poly)
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by have := maxWeight_pos v; positivity
  have hB_inc_pos : 0 < B_inc := by dsimp only [B_inc]; have := sys.hK₀; positivity
  have hγ_pos : 0 < γ_poly := by dsimp only [γ_poly]; have := sys.hd₃; positivity
  have hD_pos : 0 < D := by dsimp only [D]; have := sys.kappa_pos; positivity
  refine ⟨c₁, c₂, D, hc₁_pos, hc₂_pos, hD_pos, ?_⟩
  intro n₀ n hn₀N hn₀n δ hδ C E
  have hn₀1 : 1 ≤ n₀ := sys.one_le_threshold.trans hn₀N
  have hC_gt_one : 1 < C := by
    dsimp only [C]
    have hpos : 0 < sys.kappa * (sys.K₀ * (1 + R_N + sys.K / (1 - sys.α)) + c₂) := by
      have : 1 + R_N + sys.K / (1 - sys.α) = 1 + R := by dsimp only [R]; ring
      rw [this]
      exact mul_pos sys.kappa_pos hB_inc_pos
    exact Real.one_lt_exp_iff.mpr hpos
  let S_noise : ℕ → Ω → WeightedSupFun ι v := fun r ω ↦
    ∑ k ∈ Finset.Icc n₀ r,
      (saDamping sys.a r (k + 1) * sys.a k) •
        (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω)
  let B_union : Set Ω := ⋃ r ∈ Finset.Ico n₀ n, {ω | δ < ‖S_noise r ω‖}
  have h_ae_good : ∀ᵐ ω ∂sys.μ,
      (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R) ∧
      (∀ {m : ℕ}, n₀ ≤ m → ‖sys.poissonRem n₀ m ω‖ ≤ sys.a n₀ * c₁) := by
    filter_upwards [hx_all, hrem_ae] with ω hx_ω hrem_ω
    refine ⟨hx_ω, fun {m} hm ↦ ?_⟩
    calc ‖sys.poissonRem n₀ m ω‖
        ≤ C_rem * sys.a n₀ := hrem_ω hn₀N hm
      _ ≤ c₁ * sys.a n₀ := mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith) (sys.ha_nn n₀)
      _ = sys.a n₀ * c₁ := mul_comm _ _
  let N_null : Set Ω :=
    {ω | ¬ ((∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R) ∧
            (∀ {m : ℕ}, n₀ ≤ m → ‖sys.poissonRem n₀ m ω‖ ≤ sys.a n₀ * c₁))}
  have hN_zero : sys.μ.real N_null = 0 := by
    have hμ0 : sys.μ N_null = 0 := ae_iff.mp h_ae_good
    simp [Measure.real, hμ0]
  have hcompl_sub : Eᶜ ⊆ B_union ∪ N_null := by
    intro ω hω_notE
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_B, hnot_N⟩
    have hgood_N : (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R) ∧
        (∀ {m : ℕ}, n₀ ≤ m → ‖sys.poissonRem n₀ m ω‖ ≤ sys.a n₀ * c₁) :=
      not_not.mp hnot_N
    simp only [B_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot_B
    have hB_nn : 0 ≤ δ + sys.a n₀ * c₁ :=
      add_nonneg hδ.le (mul_nonneg (sys.ha_nn n₀) hc₁_pos.le)
    have hgronwall := sys.norm_fastIter_sub_detIter_le_of_noise_bound hn₀N hn₀n hB_nn
      (fun r hr ↦ add_le_add (hnot_B r hr) (hgood_N.2 (Finset.mem_Ico.mp hr).1))
    exact hω_notE ⟨hgood_N.1, hgronwall⟩
  have hprob_ge : 1 - sys.μ.real B_union ≤ sys.μ.real E := by
    have huniv : (1 : ℝ) = sys.μ.real (E ∪ Eᶜ) := by
      rw [Set.union_compl_self]
      simp
    have h1 : 1 ≤ sys.μ.real E + sys.μ.real Eᶜ := huniv ▸ measureReal_union_le E Eᶜ
    have h2 : sys.μ.real Eᶜ ≤ sys.μ.real B_union := by
      calc sys.μ.real Eᶜ
          ≤ sys.μ.real (B_union ∪ N_null) := measureReal_mono hcompl_sub
        _ ≤ sys.μ.real B_union + sys.μ.real N_null := measureReal_union_le _ _
        _ = sys.μ.real B_union := by rw [hN_zero, add_zero]
    linarith
  have hB_le :
      sys.μ.real B_union ≤
        2 * (Fintype.card ι : ℝ) *
          ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ m) := by
    calc sys.μ.real B_union
        ≤ ∑ r ∈ Finset.Ico n₀ n, sys.μ.real {ω | δ < ‖S_noise r ω‖} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ Finset.Ico n₀ n,
            2 * (Fintype.card ι : ℝ) *
              Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          exact sys.measureReal_norm_noise_sum_gt_le hR_nn hMV hV_bd hx_all
            (by dsimp only [c₂]; linarith) hB_inc_pos rfl hγ_pos rfl hn₀N
            (Finset.mem_Ico.mp hr).1 hδ
      _ = 2 * (Fintype.card ι : ℝ) *
            ∑ r ∈ Finset.Ico n₀ n, Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := by
          rw [Finset.mul_sum]
      _ = 2 * (Fintype.card ι : ℝ) *
            ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ m) := by
          congr 1
          refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
          · intro r hr
            have := Finset.mem_Ico.mp hr
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro r₁ _ r₂ _ h
            omega
          · intro m hm
            have := Finset.mem_Icc.mp hm
            exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r _
            rfl
  set exp_target : ℕ → ℝ := fun m ↦
    if δ ≤ C then Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m)
    else Real.exp (-D * δ / sys.polyScale n₀ m)
  have htail_eq :
      sys.concTailBound D C n₀ n δ =
        1 - 2 * (Fintype.card ι : ℝ) * ∑ m ∈ Finset.Icc (n₀ + 1) n, exp_target m := by
    rw [concTailBound_def]
    split_ifs with hδC <;> simp [exp_target, hδC]
  have hterm_lt : ∀ m ∈ Finset.Icc (n₀ + 1) n,
      Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ m) < exp_target m := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    have hβ_pos : 0 < sys.polyScale n₀ m := sys.polyScale_pos hn₀1 hm1
    dsimp only [exp_target]
    split_ifs with hδC
    · refine Real.exp_lt_exp.mpr ?_
      refine div_lt_div_of_pos_right ?_ hβ_pos
      have : 0 < D * δ ^ 2 := mul_pos hD_pos (sq_pos_of_pos hδ)
      linarith
    · have hCδ : C < δ := not_le.mp hδC
      have h1δ : 1 < δ := hC_gt_one.trans hCδ
      refine Real.exp_lt_exp.mpr ?_
      refine div_lt_div_of_pos_right ?_ hβ_pos
      have hsq : δ < δ ^ 2 := by nlinarith
      nlinarith [hD_pos]
  have hcard_pos : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  rw [htail_eq]
  refine ⟨?_, fun hlt ↦ ?_⟩
  · have hsum_le :
        ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ m) ≤
          ∑ m ∈ Finset.Icc (n₀ + 1) n, exp_target m :=
      Finset.sum_le_sum fun m hm ↦ (hterm_lt m hm).le
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le hcard_pos.le
    linarith
  · have hsum_lt :
        ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ m) <
          ∑ m ∈ Finset.Icc (n₀ + 1) n, exp_target m :=
      Finset.sum_lt_sum (fun m hm ↦ (hterm_lt m hm).le)
        ⟨n₀ + 1, Finset.left_mem_Icc.mpr (Nat.succ_le_of_lt hlt),
          hterm_lt (n₀ + 1) (Finset.left_mem_Icc.mpr (Nat.succ_le_of_lt hlt))⟩
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hcard_pos
    linarith

/-- **Theorem 2 (`\label{chandak_th}`, `main.tex:289-300`)**: under
`MemLp (fastIter threshold) ∞ μ`, there exist positive constants `c₁, c₂, D > 0` (depending on
`‖x_N‖_{L^∞(μ)} = normXThreshold`) such that for
`C = exp(κ(d) (K₀ (1 + ‖x_N‖ + K / (1 - α)) + c₂))`, every `n ≥ n₀ ≥ N`, and every `δ > 0`, the
concentration bound `‖x_n - z_n‖ ≤ (δ + a(n₀) c₁) / (1 - α)` (and simultaneously `∀ m ∈ Icc n₀ n`)
holds with probability at least `concTailBound D C n₀ n δ`, and strictly exceeding
`concTailBound D C n₀ n δ` whenever `n > n₀`. -/
theorem chandak_th (hxN : MemLp (sys.fastIter sys.threshold) ∞ sys.μ) :
    ∃ c₁ c₂ D : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < D ∧
      ∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        let C := Real.exp
          (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
        sys.concTailBound D C n₀ n δ ≤
            sys.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
              ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} ∧
          (n₀ < n →
            sys.concTailBound D C n₀ n δ <
              sys.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
                ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (δ ≤ C →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) ≤
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (δ ≤ C → n₀ < n →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) <
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (C < δ →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) ≤
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (C < δ → n₀ < n →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) <
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) := by
  obtain ⟨c₁, c₂, D, hc₁, hc₂, hD, hmain⟩ :=
    sys.chandak_th_simultaneous_of_threshold_bound sys.normXThreshold_nonneg
      (sys.ae_norm_fastIter_threshold_le_normXThreshold hxN)
  refine ⟨c₁, c₂, D, hc₁, hc₂, hD, ?_⟩
  intro n₀ n hn₀N hn₀n δ hδ C
  obtain ⟨hle_E, hlt_E⟩ := hmain hn₀N hn₀n hδ
  have hsub_sim :
      {ω | (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ sys.normXThreshold + sys.K / (1 - sys.α)) ∧
           (∀ m ∈ Finset.Icc n₀ n,
             ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α))} ⊆
      {ω | ∀ m ∈ Finset.Icc n₀ n,
        ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} :=
    fun _ hω ↦ hω.2
  have hsub_single :
      {ω | ∀ m ∈ Finset.Icc n₀ n,
        ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} ⊆
      {ω | ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} :=
    fun _ hω ↦ hω n (Finset.right_mem_Icc.mpr hn₀n)
  have hmono_sim := measureReal_mono (μ := sys.μ) hsub_sim
  have hmono_single := measureReal_mono (μ := sys.μ) hsub_single
  have hle_sim : sys.concTailBound D C n₀ n δ ≤
      sys.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
        ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} :=
    hle_E.trans hmono_sim
  have hlt_sim : n₀ < n → sys.concTailBound D C n₀ n δ <
      sys.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
        ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} :=
    fun hlt ↦ (hlt_E hlt).trans_le hmono_sim
  refine ⟨hle_sim, hlt_sim, ?_, ?_, ?_, ?_⟩
  · intro hδC
    simpa only [sys.concTailBound_of_le hδC] using hle_sim.trans hmono_single
  · intro hδC hlt
    simpa only [sys.concTailBound_of_le hδC] using (hlt_sim hlt).trans_le hmono_single
  · intro hCδ
    simpa only [sys.concTailBound_of_gt hCδ] using hle_sim.trans hmono_single
  · intro hCδ hlt
    simpa only [sys.concTailBound_of_gt hCδ] using (hlt_sim hlt).trans_le hmono_single

/-- **Theorem 2 under essentially bounded initial conditions**: specialization of `chandak_th`
to `MemLp x₀ ∞ μ` and `MemLp lam₀ ∞ μ`. -/
theorem chandak_th_of_memLp_init
    (hx₀ : MemLp sys.x₀ ∞ sys.μ) (hlam₀ : MemLp sys.lam₀ ∞ sys.μ) :
    ∃ c₁ c₂ D : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < D ∧
      ∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        let C := Real.exp
          (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
        sys.concTailBound D C n₀ n δ ≤
            sys.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
              ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)} ∧
          (n₀ < n →
            sys.concTailBound D C n₀ n δ <
              sys.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
                ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (δ ≤ C →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) ≤
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (δ ≤ C → n₀ < n →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) <
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (C < δ →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) ≤
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) ∧
          (C < δ → n₀ < n →
            1 - 2 * (Fintype.card ι : ℝ) *
                ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) <
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.detIter n₀ n ω‖ ≤ (δ + sys.a n₀ * c₁) / (1 - sys.α)}) :=
  sys.chandak_th (sys.memLp_top_fastIter hx₀ hlam₀ sys.threshold)

end MarkovConcentration

end CoupledMarkovSA

end Papers.arxiv_2206_03328
