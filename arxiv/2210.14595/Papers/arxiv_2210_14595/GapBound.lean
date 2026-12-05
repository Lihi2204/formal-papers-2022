module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14595.BackwardTailAndMoments

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Clock-Time Fourth-Moment Transfer and General LQ Performance Gap Bound

This module transfers the $(r, M, t)$-uniform renewal-time fourth-moment bound to every clock
index $k$ via the pairwise disjoint last-renewal partition $E_\tau$, proves the $Q_1$-induced
operator-norm summability and nominal trajectory second-moment bound, and establishes the general
infinite-horizon LQ cost performance gap bound `lq_gap_bound` (`theory.tex` Theorems 4 and 6).

## Main declarations

- `Papers.«arxiv-2210.14595».switchedState_fourth_moment_bound_of_aux`: $(k, M, t)$-free
  uniform fourth-moment bound $\mathbb{E}[\|x_k\|_{P_0}^4]$ without distributional symmetry.
- `Papers.«arxiv-2210.14595».linearFeedbackState_posDefVecNorm_sq_le`: uniform second-moment
  bound $\mathbb{E}[\|\check{x}_k\|_P^2] \le \mathrm{tr}(W P) / (1 - \rho)$ for the nominal
  linear controller $K_1$.
- `Papers.«arxiv-2210.14595».summable_inducedMatNorm_pow`: geometric summability of
  $\sum_{s=0}^\infty \|(A + B K_1)^s\|_{Q_1, \mathrm{op}}$.
- `Papers.«arxiv-2210.14595».lq_gap_bound`: general LQ performance gap bound
  $J^{K_1, M, t} - J^{K_1} \le 2 C_1 C_2 \mathcal{G} + (C_2^2 + C_3) \mathcal{G}^2$.

## Source correspondence

- `theory.tex` (`\label{thm:moment_prob}`, `\label{thm:gap}`,
  lines 130–182): `switchedState_fourth_moment_bound_of_aux`, `lq_gap_bound`.
- `extension.tex` (`\label{thm:moment_prob_heavytail}`,
  `\label{thm:gap_heavytail}`, lines 23–60): `switchedState_fourth_moment_bound_of_aux`,
  `lq_gap_bound`.

## Formalization notes

In `theory.tex` lines 139, 168, 172, $C_2$ is stated with $\|\Delta_1\| \|Q_1\|_{P_0}$ in place of
$\|\Delta_1\|_{Q_1, \mathrm{op}} \|Q_1\|_{P_0}^{1/2}$; `lq_gap_bound` states and proves the
bound with the sharp constants.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section ClockFourthMoment

variable {n m : ℕ}

private lemma posDefVecNorm_pow_mulVec_pow_four_le {P₀ M : Matrix (Fin n) (Fin n) ℝ}
    (hP₀ : P₀.PosSemidef) {ρ₀ : ℝ} (hρ₀_nn : 0 ≤ ρ₀)
    (hdec₀ : (ρ₀ • P₀ - Mᵀ * P₀ * M).PosDef) (τ : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P₀ (Matrix.toEuclideanLin (M ^ τ) v) ^ 4 ≤
      (ρ₀ ^ 2) ^ τ * posDefVecNorm P₀ v ^ 4 := by
  have h2 : posDefVecNorm P₀ (Matrix.toEuclideanLin (M ^ τ) v) ^ 2 ≤
      ρ₀ ^ τ * posDefVecNorm P₀ v ^ 2 := by
    induction τ with
    | zero =>
      simp
    | succ τ ih =>
      rw [pow_succ' M τ, toEuclideanLin_mul_apply]
      calc posDefVecNorm P₀ (Matrix.toEuclideanLin M (Matrix.toEuclideanLin (M ^ τ) v)) ^ 2
          ≤ ρ₀ * posDefVecNorm P₀ (Matrix.toEuclideanLin (M ^ τ) v) ^ 2 :=
            posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP₀ hdec₀ _
        _ ≤ ρ₀ * (ρ₀ ^ τ * posDefVecNorm P₀ v ^ 2) :=
            mul_le_mul_of_nonneg_left ih hρ₀_nn
        _ = ρ₀ ^ (τ + 1) * posDefVecNorm P₀ v ^ 2 := by rw [pow_succ']; ring
  calc posDefVecNorm P₀ (Matrix.toEuclideanLin (M ^ τ) v) ^ 4
      = (posDefVecNorm P₀ (Matrix.toEuclideanLin (M ^ τ) v) ^ 2) ^ 2 := by ring
    _ ≤ (ρ₀ ^ τ * posDefVecNorm P₀ v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = (ρ₀ ^ 2) ^ τ * posDefVecNorm P₀ v ^ 4 := by
        rw [mul_pow, ← pow_mul, mul_comm τ 2, pow_mul]
        ring

/-- Uniform $(k, M, t)$-free fourth-moment bound on the switched state $x_k$:
$$\mathbb{E}[\|x_k\|_{P_0}^4] \le
  \frac{16 \|P_0\|_P^2 c_4}{(1 - \rho_0^2)(1 - \rho^{1/2})^7} + 8 C_{\mathrm{bn}}.$$ -/
theorem switchedState_fourth_moment_bound_of_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ P : Matrix (Fin n) (Fin n) ℝ)
    (M ρ₀ ρ c₄ C_bn : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (hc₄ : 0 ≤ c₄) (hC_bn : 0 ≤ C_bn)
    (hw_four : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄)
    (hbn_four : ∀ k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4 ∂μ ≤ c₄)
    (hbn₀_four : ∀ k τ : ℕ, τ < t →
      ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k τ) ^ 4 ∂μ ≤ C_bn)
    (k : ℕ) :
    ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤
      16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
        8 * C_bn := by
  classical
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let E : ℕ → Set Ω := fun τ ↦
    match τ with
    | 0 => {ω | ∃ j ≤ k, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k}
    | τ' + 1 =>
      {ω | τ' + 1 ≤ k ∧
        (∃ j ≤ k - (τ' + 1), renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - (τ' + 1)) ∧
        M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))‖}
  have hE_meas : ∀ τ, MeasurableSet (E τ) := fun τ ↦ by
    cases τ with
    | zero => exact (measurableSet_exists_renewalIndex A B K₁ K₀ M t k).preimage hw_path
    | succ τ' =>
      by_cases hk : τ' + 1 ≤ k
      · have hset : E (τ' + 1) =
            {ω | ∃ j ≤ k - (τ' + 1),
              renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - (τ' + 1)} ∩
            {ω | M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
              (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))‖} := by
          ext ω
          exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hk, h.1, h.2⟩⟩
        rw [hset]
        exact ((measurableSet_exists_renewalIndex A B K₁ K₀ M t (k - (τ' + 1))).preimage
          hw_path).inter (measurableSet_le measurable_const
            (((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
              (measurable_switchedState A B K₁ K₀ M t (k - (τ' + 1)))).comp hw_path))
      · have hempty : E (τ' + 1) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦ hk h.1
        rw [hempty]
        exact MeasurableSet.empty
  have hE_cover : ∀ ω, ∃ τ ∈ Finset.range t, ω ∈ E τ := by
    intro ω
    obtain ⟨j, hjk, hle, hlt⟩ :=
      exists_renewal_block A B K₁ K₀ M ht (fun s ↦ w s ω) k
    rcases state_in_renewal_block A B K₁ K₀ M ht (fun s ↦ w s ω) hle hlt with heq | hfb
    · refine ⟨0, Finset.mem_range.mpr ht, ⟨j, ?_, heq.symm⟩⟩
      exact hjk
    · obtain ⟨hτ_lt, hge, _⟩ := hfb
      rw [transformedState_def] at hge
      by_cases heq0 : k = renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j
      · exact ⟨0, Finset.mem_range.mpr ht, ⟨j, hjk, heq0.symm⟩⟩
      · have hpos : 0 < k - renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j := by omega
        obtain ⟨τ', hτ_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        refine ⟨τ' + 1, Finset.mem_range.mpr (by omega), by omega, ⟨j, ?_, by omega⟩, ?_⟩
        · have h1 := le_renewalIndex A B K₁ K₀ M ht (fun s ↦ w s ω) j
          omega
        · rwa [show k - (τ' + 1) = renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j by omega]
  have hE_disj_aux : ∀ τ₁ τ₂ : ℕ, τ₁ < t → τ₂ < t → τ₁ < τ₂ → Disjoint (E τ₁) (E τ₂) := by
    intro τ₁ τ₂ _ hτ₂_lt hlt_τ
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    obtain ⟨τ₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ₂ ≠ 0)
    rcases hω₂ with ⟨hk₂, ⟨j₂, _, hr₂⟩, hge₂⟩
    have hsucc₂ : renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) (j₂ + 1) = k - (τ₂' + 1) + t := by
      rw [renewalIndex_succ, hr₂, ite_eq_right (not_lt.mpr hge₂)]
    have hlt_j₁ : ∃ j₁, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j₁ = k - τ₁ := by
      cases τ₁ with
      | zero => rcases hω₁ with ⟨j₁, _, hr₁⟩; exact ⟨j₁, by simpa using hr₁⟩
      | succ τ₁' => rcases hω₁ with ⟨_, ⟨j₁, _, hr₁⟩, _⟩; exact ⟨j₁, hr₁⟩
    obtain ⟨j₁, hr₁⟩ := hlt_j₁
    have hlt_idx : renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j₂ <
        renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j₁ := by
      rw [hr₂, hr₁]; omega
    have hj_lt : j₂ < j₁ := by
      by_contra hle
      exact (not_le.mpr hlt_idx)
        ((renewalIndex_strictMono A B K₁ K₀ M ht _).monotone (not_lt.mp hle))
    have hle_succ : renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) (j₂ + 1) ≤
        renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j₁ :=
      (renewalIndex_strictMono A B K₁ K₀ M ht _).monotone hj_lt
    rw [hsucc₂, hr₁] at hle_succ
    omega
  have hE_disj : ∀ τ₁ ∈ Finset.range t, ∀ τ₂ ∈ Finset.range t, τ₁ ≠ τ₂ →
      Disjoint (E τ₁) (E τ₂) := by
    intro τ₁ h₁ τ₂ h₂ hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hE_disj_aux τ₁ τ₂ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) hlt
    · exact (hE_disj_aux τ₂ τ₁ (Finset.mem_range.mp h₂) (Finset.mem_range.mp h₁) hlt).symm
  have hE_sum_ind : ∀ ω, ∑ τ ∈ Finset.range t, (E τ).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
    intro ω
    obtain ⟨τ₀, hτ₀_mem, hω_τ₀⟩ := hE_cover ω
    rw [Finset.sum_eq_single τ₀]
    · simp [hω_τ₀]
    · intro τ hτ_mem hne
      have hnot : ω ∉ E τ := fun h ↦ (Set.disjoint_left.mp (hE_disj τ₀ hτ₀_mem τ hτ_mem hne.symm))
        hω_τ₀ h
      simp [hnot]
    · intro hnot; exact (hnot hτ₀_mem).elim
  have hE_prob_sum : ∑ τ ∈ Finset.range t, μ.real (E τ) ≤ 1 := by
    have hint_ind : ∀ τ ∈ Finset.range t, Integrable ((E τ).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun τ _ ↦ (integrable_const 1).indicator (hE_meas τ)
    have hle := integral_mono (integrable_finsetSum _ hint_ind) (integrable_const 1) hE_sum_ind
    rw [integral_finsetSum _ hint_ind, integral_const, probReal_univ, one_smul] at hle
    have hterm : ∀ τ ∈ Finset.range t, ∫ ω, (E τ).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (E τ) :=
      fun τ hτ ↦ integral_indicator_one (hE_meas τ)
    rwa [Finset.sum_congr rfl hterm] at hle
  let G_st : ℕ → Ω → ℝ := fun τ ω ↦
    8 * (ρ₀ ^ 2) ^ τ * posDefMatNorm P P₀ ^ 2 *
      (if ∃ j ≤ k - τ, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - τ then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - τ)) ^ 4 else 0)
  let G_bn : ℕ → Ω → ℝ := fun τ ω ↦
    if τ = 0 then 0
    else 8 * (E τ).indicator (fun _ ↦ (1 : ℝ)) ω *
      posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) (k - τ) τ) ^ 4
  have hG_st_int : ∀ τ, Integrable (G_st τ) μ := by
    intro τ
    have hmeas_set : MeasurableSet {ω : Ω |
        ∃ j ≤ k - τ, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - τ} :=
      (measurableSet_exists_renewalIndex A B K₁ K₀ M t (k - τ)).preimage hw_path
    have hx4 : Integrable (fun ω ↦
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - τ)) ^ 4) μ := by
      have h4 : MemLp (fun ω ↦
          posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - τ))) 4 μ :=
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp'
          (memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 (k - τ))).norm
      have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
        abs_of_nonneg (posDefVecNorm_nonneg P _)] using hr
    exact (hx4.indicator hmeas_set |>.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [Set.indicator_apply])).const_mul _
  have hG_bn_int_and_le : ∀ τ ∈ Finset.range t,
      Integrable (G_bn τ) μ ∧ ∫ ω, G_bn τ ω ∂μ ≤ 8 * μ.real (E τ) * C_bn := by
    intro τ hτ
    cases τ with
    | zero =>
      simp only [G_bn, ↓reduceIte, integral_zero]
      exact ⟨integrable_zero _ _ _,
        mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hC_bn⟩
    | succ τ' =>
      have hτ_lt : τ' + 1 < t := Finset.mem_range.mp hτ
      have hnorm_p : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ v) :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).continuous.norm.measurable
      have hbn4 : Integrable (fun ω ↦
          posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) (k - (τ' + 1)) (τ' + 1)) ^ 4) μ := by
        have h4 : MemLp (fun ω ↦
            posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) (k - (τ' + 1)) (τ' + 1))) 4 μ :=
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).comp_memLp'
            (memLp_blockNoise A B K₀ hw_mem4 (k - (τ' + 1)) (τ' + 1))).norm
        have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
        simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
          abs_of_nonneg (posDefVecNorm_nonneg P₀ _)] using hr
      by_cases hk : τ' + 1 ≤ k
      · have hind : IndepFun ((E (τ' + 1)).indicator (fun _ ↦ (1 : ℝ)))
            (fun ω ↦ posDefVecNorm P₀
              (blockNoise A B K₀ (fun s ↦ w s ω) (k - (τ' + 1)) (τ' + 1)) ^ 4) μ := by
          let P_pref : (ℕ → EuclideanSpace ℝ (Fin n)) → Prop := fun v ↦
            (∃ j ≤ k - (τ' + 1), renewalIndex A B K₁ K₀ M t v j = k - (τ' + 1)) ∧
              M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
                (switchedState A B K₁ K₀ M t v (k - (τ' + 1)))‖
          have hP_meas : MeasurableSet {v : ℕ → EuclideanSpace ℝ (Fin n) | P_pref v} :=
            (measurableSet_exists_renewalIndex A B K₁ K₀ M t (k - (τ' + 1))).inter
              (measurableSet_le measurable_const
                ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
                  (measurable_switchedState A B K₁ K₀ M t (k - (τ' + 1)))))
          have hP_congr : ∀ v₁ v₂ : ℕ → EuclideanSpace ℝ (Fin n),
              (∀ s < k - (τ' + 1), v₁ s = v₂ s) → (P_pref v₁ ↔ P_pref v₂) := fun v₁ v₂ hv ↦ by
            dsimp only [P_pref]
            rw [exists_renewalIndex_iff_of_eq_lt A B K₁ K₀ M ht _ hv,
              switchedState_congr_of_lt A B K₁ K₀ M t hv]
          have hEq : (E (τ' + 1)).indicator (fun _ ↦ (1 : ℝ)) =
              fun ω ↦ {v | P_pref v}.indicator (fun _ ↦ (1 : ℝ)) (fun s ↦ w s ω) := by
            ext ω
            have hiff : ω ∈ E (τ' + 1) ↔ (fun s ↦ w s ω) ∈ {v | P_pref v} :=
              ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hk, h.1, h.2⟩⟩
            by_cases hω : ω ∈ E (τ' + 1)
            · simp [hω, hiff.mp hω]
            · have hnot : (fun s ↦ w s ω) ∉ {v | P_pref v} := fun h ↦ hω (hiff.mpr h)
              simp [hω, hnot]
          rw [hEq]
          exact indepFun_of_factors_range_Ico hw_meas hw_indep
            (k - (τ' + 1)) (k - (τ' + 1) + (τ' + 1))
            (f := fun v ↦ {v' | P_pref v'}.indicator (fun _ ↦ (1 : ℝ)) v)
            (measurable_const.indicator hP_meas)
            (fun v₁ v₂ hv ↦ by
              have hiff := hP_congr v₁ v₂ hv
              by_cases h : P_pref v₁
              · have h' := hiff.mp h; simp [h, h']
              · have h' : ¬P_pref v₂ := fun x ↦ h (hiff.mpr x)
                simp [h, h'])
            (g := fun v ↦ posDefVecNorm P₀ (blockNoise A B K₀ v (k - (τ' + 1)) (τ' + 1)) ^ 4)
            ((hnorm_p.comp (measurable_blockNoise A B K₀ (k - (τ' + 1)) (τ' + 1))).pow_const 4)
            (fun _ _ hv ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hv])
        have hint_mul := hind.integrable_mul
          ((integrable_const 1).indicator (hE_meas (τ' + 1))) hbn4
        have hint_G : Integrable (G_bn (τ' + 1)) μ :=
          (hint_mul.const_mul 8).congr (Filter.Eventually.of_forall fun ω ↦ by
            simp [G_bn, mul_assoc])
        refine ⟨hint_G, ?_⟩
        have heq_mul : G_bn (τ' + 1) = fun ω ↦
            8 * ((E (τ' + 1)).indicator (fun _ ↦ (1 : ℝ)) ω *
              posDefVecNorm P₀
                (blockNoise A B K₀ (fun s ↦ w s ω) (k - (τ' + 1)) (τ' + 1)) ^ 4) := by
          ext ω; simp [G_bn, mul_assoc]
        rw [heq_mul, integral_const_mul,
          hind.integral_fun_mul_eq_mul_integral
            ((integrable_const 1).indicator (hE_meas (τ' + 1))).aestronglyMeasurable
            hbn4.aestronglyMeasurable,
          show ∫ ω, (E (τ' + 1)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (E (τ' + 1)) from
            integral_indicator_one (hE_meas (τ' + 1))]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbn₀_four (k - (τ' + 1)) (τ' + 1) hτ_lt)
            ENNReal.toReal_nonneg)
          (by norm_num)
      · have hempty : E (τ' + 1) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦ hk h.1
        have hzero : G_bn (τ' + 1) = 0 := by ext ω; simp [G_bn, hempty]
        rw [hzero, hempty]
        simp
  have hpt : ∀ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ≤
      ∑ τ ∈ Finset.range t, (G_st τ ω + G_bn τ ω) := by
    intro ω
    obtain ⟨τ, hτ_mem, hω_E⟩ := hE_cover ω
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ ?_) hτ_mem)
    · cases τ with
      | zero =>
        obtain ⟨j, hj, hr⟩ := hω_E
        have hhex : ∃ j ≤ k - 0, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - 0 :=
          ⟨j, by simpa using hj, by simpa using hr⟩
        have hcomp := posDefVecNorm_pow_four_le hP hP₀.posSemidef
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        dsimp only [G_st, G_bn]
        rw [ite_eq_left hhex, ite_eq_left rfl, add_zero, Nat.sub_zero, pow_zero, mul_one]
        nlinarith [pow_nonneg (posDefVecNorm_nonneg P
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) 4,
          sq_nonneg (posDefMatNorm P P₀)]
      | succ τ' =>
        obtain ⟨hk, ⟨j, hj, hr⟩, hge⟩ := hω_E
        have hξ := switchedCounter_renewalIndex_eq_zero A B K₁ K₀ M t (fun s ↦ w s ω) j
        rw [hr] at hξ
        have hfb := (fallback_block_evolution A B K₁ K₀ M (fun s ↦ w s ω) hξ hge (τ' + 1)
          (Finset.mem_range.mp hτ_mem).le).2.1
        rw [Nat.sub_add_cancel hk] at hfb
        have hnorm_sum : posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ≤
            posDefVecNorm P₀ (Matrix.toEuclideanLin ((A + B * K₀) ^ (τ' + 1))
              (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))) +
              posDefVecNorm P₀
                (blockNoise A B K₀ (fun s ↦ w s ω) (k - (τ' + 1)) (τ' + 1)) := by
          rw [hfb]; exact posDefVecNorm_add_le P₀ _ _
        have hpow4_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
          intro a b ha hb
          have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
          have h4 : (2 * (a ^ 2 + b ^ 2)) ^ 2 ≤ 8 * (a ^ 4 + b ^ 4) := by
            nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
          calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
            _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
            _ ≤ 8 * (a ^ 4 + b ^ 4) := h4
        have hx4_le : posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ≤
            8 * (posDefVecNorm P₀ (Matrix.toEuclideanLin ((A + B * K₀) ^ (τ' + 1))
                (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))) ^ 4 +
              posDefVecNorm P₀
                (blockNoise A B K₀ (fun s ↦ w s ω) (k - (τ' + 1)) (τ' + 1)) ^ 4) :=
          (pow_le_pow_left₀ (posDefVecNorm_nonneg P₀ _) hnorm_sum 4).trans
            (hpow4_add _ _ (posDefVecNorm_nonneg P₀ _) (posDefVecNorm_nonneg P₀ _))
        have hcontr := posDefVecNorm_pow_mulVec_pow_four_le hP₀.posSemidef hρ₀.1.le hdec₀
          (τ' + 1) (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))
        have hcomp := posDefVecNorm_pow_four_le hP hP₀.posSemidef
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))
        have hterm1 : posDefVecNorm P₀ (Matrix.toEuclideanLin ((A + B * K₀) ^ (τ' + 1))
              (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1)))) ^ 4 ≤
            (ρ₀ ^ 2) ^ (τ' + 1) * posDefMatNorm P P₀ ^ 2 *
              posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - (τ' + 1))) ^ 4 :=
          hcontr.trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hcomp (pow_nonneg (sq_nonneg ρ₀) _))
        have hhex : ∃ j ≤ k - (τ' + 1),
            renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - (τ' + 1) := ⟨j, hj, hr⟩
        have hω_in : ω ∈ E (τ' + 1) := ⟨hk, ⟨j, hj, hr⟩, hge⟩
        dsimp only [G_st, G_bn]
        rw [ite_eq_left hhex, ite_eq_right (Nat.succ_ne_zero τ'), Set.indicator_of_mem hω_in,
          mul_one]
        linarith
    · dsimp only [G_st, G_bn]
      have h1 : 0 ≤ 8 * (ρ₀ ^ 2) ^ i * posDefMatNorm P P₀ ^ 2 *
          (if ∃ j ≤ k - i, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - i then
            posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - i)) ^ 4 else 0) := by
        refine mul_nonneg (by positivity) ?_
        split_ifs <;> positivity
      have h2 : 0 ≤ if i = 0 then (0 : ℝ) else 8 * (E i).indicator (fun _ ↦ (1 : ℝ)) ω *
          posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) (k - i) i) ^ 4 := by
        split_ifs
        · exact le_rfl
        · refine mul_nonneg (mul_nonneg (by norm_num) ?_) (pow_nonneg (posDefVecNorm_nonneg P₀ _) 4)
          by_cases hmem : ω ∈ E i <;> simp [hmem]
      exact add_nonneg h1 h2
  have hint_lhs : Integrable (fun ω ↦
      posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4) μ := by
    have h4 : MemLp (fun ω ↦
        posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) 4 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).comp_memLp'
        (memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 k)).norm
    have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      abs_of_nonneg (posDefVecNorm_nonneg P₀ _)] using hr
  have hint_rhs : Integrable (fun ω ↦ ∑ τ ∈ Finset.range t, (G_st τ ω + G_bn τ ω)) μ :=
    integrable_finsetSum _ fun τ hτ ↦ (hG_st_int τ).add (hG_bn_int_and_le τ hτ).1
  have hst_bound : ∀ τ, ∫ ω, G_st τ ω ∂μ ≤
      8 * (ρ₀ ^ 2) ^ τ * posDefMatNorm P P₀ ^ 2 * (2 * c₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) := by
    intro τ
    dsimp only [G_st]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (renewal_state_fourth_moment_le_of_aux A B K₁ K₀ hP.posSemidef hρ hdec_K₁ ht hdec_K₀t
        M hw_meas hw_indep hw_mem4 hc₄ hw_four hbn_four (k - τ))
      (by positivity)
  have hgeom_ρ₀ : ∑ τ ∈ Finset.range t, (ρ₀ ^ 2) ^ τ ≤ (1 - ρ₀ ^ 2)⁻¹ := by
    have hlt : ρ₀ ^ 2 < 1 := by nlinarith [hρ₀.1, hρ₀.2]
    rw [geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg ρ₀) t])
      (sub_pos.mpr hlt).le
  have hsum_st : ∑ τ ∈ Finset.range t, ∫ ω, G_st τ ω ∂μ ≤
      16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) := by
    have h1mσ : 0 < 1 - ρ ^ (1 / 2 : ℝ) :=
      sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
    have h1mρ0 : 0 < 1 - ρ₀ ^ 2 := sub_pos.mpr (by nlinarith [hρ₀.1, hρ₀.2])
    calc ∑ τ ∈ Finset.range t, ∫ ω, G_st τ ω ∂μ
        ≤ ∑ τ ∈ Finset.range t,
            8 * (ρ₀ ^ 2) ^ τ * posDefMatNorm P P₀ ^ 2 * (2 * c₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) :=
          Finset.sum_le_sum fun τ _ ↦ hst_bound τ
      _ = (8 * posDefMatNorm P P₀ ^ 2 * (2 * c₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7)) *
            ∑ τ ∈ Finset.range t, (ρ₀ ^ 2) ^ τ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
      _ ≤ (8 * posDefMatNorm P P₀ ^ 2 * (2 * c₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7)) *
            (1 - ρ₀ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom_ρ₀ (by positivity)
      _ = 16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) := by
          field_simp [h1mσ.ne', h1mρ0.ne']
          ring
  have hsum_bn : ∑ τ ∈ Finset.range t, ∫ ω, G_bn τ ω ∂μ ≤ 8 * C_bn := by
    calc ∑ τ ∈ Finset.range t, ∫ ω, G_bn τ ω ∂μ
        ≤ ∑ τ ∈ Finset.range t, 8 * μ.real (E τ) * C_bn :=
          Finset.sum_le_sum fun τ hτ ↦ (hG_bn_int_and_le τ hτ).2
      _ = (8 * C_bn) * ∑ τ ∈ Finset.range t, μ.real (E τ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ by ring
      _ ≤ (8 * C_bn) * 1 := mul_le_mul_of_nonneg_left hE_prob_sum (by positivity)
      _ = 8 * C_bn := mul_one _
  calc ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ
      ≤ ∫ ω, ∑ τ ∈ Finset.range t, (G_st τ ω + G_bn τ ω) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ∑ τ ∈ Finset.range t, ∫ ω, (G_st τ ω + G_bn τ ω) ∂μ :=
        integral_finsetSum _ fun τ hτ ↦ (hG_st_int τ).add (hG_bn_int_and_le τ hτ).1
    _ = (∑ τ ∈ Finset.range t, ∫ ω, G_st τ ω ∂μ) +
          ∑ τ ∈ Finset.range t, ∫ ω, G_bn τ ω ∂μ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        exact integral_add (hG_st_int τ) (hG_bn_int_and_le τ hτ).1
    _ ≤ 16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
          8 * C_bn := add_le_add hsum_st hsum_bn

end ClockFourthMoment

section PerformanceGap

variable {n m : ℕ}

private lemma linearFeedbackState_congr_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hw : ∀ s < k, w₁ s = w₂ s) :
    linearFeedbackState A B K w₁ k = linearFeedbackState A B K w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [linearFeedbackState_succ]
    rw [ih (fun s hs ↦ hw s (Nat.lt_succ_of_lt hs)), hw k (Nat.lt_succ_self k)]

private lemma memLp_linearFeedbackState {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_mem : ∀ k, MemLp (w k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ linearFeedbackState A B K (fun s ↦ w s ω) k) 2 μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K)
        (linearFeedbackState A B K (fun s ↦ w s ω) k)) 2 μ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K)).comp_memLp' ih
    have heq : (fun ω ↦ linearFeedbackState A B K (fun s ↦ w s ω) (k + 1)) =
        fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K)
          (linearFeedbackState A B K (fun s ↦ w s ω) k) + w k ω := by
      ext ω; simp [linearFeedbackState_succ, Matrix.toEuclideanCLM_apply]
    rw [heq]
    exact h1.add (hw_mem k)

/-- Uniform second-moment bound for the nominal linear feedback trajectory $\check{x}_k$:
$$\mathbb{E}[\|\check{x}_k\|_P^2] \le \frac{\mathrm{tr}(W P)}{1 - \rho}.$$ -/
theorem linearFeedbackState_posDefVecNorm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ : Matrix (Fin m) (Fin n) ℝ) {P W : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_mem : ∀ k, MemLp (w k) 2 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W) (k : ℕ) :
    ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ ≤
      (W * P).trace / (1 - ρ) := by
  let L_P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
  have hw_tr : ∀ j, ∫ ω, posDefVecNorm P (w j ω) ^ 2 ∂μ = (W * P).trace := by
    intro j
    have hbn := integral_posDefVecNorm_blockNoise_sq A B 0 hP.posSemidef hw_indep
      hw_mem hw_mean hw_cov j 1
    simpa [blockNoise_def, blockNoiseCov_def] using hbn
  have htr_nn : 0 ≤ (W * P).trace := by
    rw [← hw_tr 0]; exact integral_nonneg fun ω ↦ sq_nonneg _
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  induction k with
  | zero =>
    simp only [linearFeedbackState_zero, posDefVecNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
    exact div_nonneg htr_nn h1mρ.le
  | succ k ih =>
    let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      L_P (Matrix.toEuclideanLin (A + B * K₁) (linearFeedbackState A B K₁ (fun s ↦ w s ω) k))
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L_P (w k ω)
    have hxk_mem := memLp_linearFeedbackState A B K₁ hw_mem k
    have hX_mem : MemLp X 2 μ :=
      (L_P.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₁))).comp_memLp' hxk_mem
    have hY_mem : MemLp Y 2 μ := L_P.comp_memLp' (hw_mem k)
    have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
      dsimp [Y]
      rw [ContinuousLinearMap.integral_comp_comm L_P ((hw_mem k).integrable one_le_two),
        hw_mean k, map_zero]
    have hind : IndepFun X Y μ := by
      refine indepFun_of_factors_range_Ico hw_meas hw_indep k (k + 1)
        (f := fun v ↦ L_P (Matrix.toEuclideanLin (A + B * K₁) (linearFeedbackState A B K₁ v k)))
        (L_P.continuous.measurable.comp ((measurable_toEuclideanLin (A + B * K₁)).comp
          (measurable_linearFeedbackState A B K₁ k)))
        (fun v₁ v₂ hv ↦ by rw [linearFeedbackState_congr_of_lt A B K₁ hv])
        (g := fun v ↦ L_P (v k))
        (L_P.continuous.measurable.comp (measurable_pi_apply k))
        (fun v₁ v₂ hv ↦ by
          rw [hv k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)])
    have hbil_zero : ∫ ω, (innerSL ℝ) (X ω) (Y ω) ∂μ = 0 := by
      rw [hind.integral_bilin (hX_mem.integrable one_le_two) (hY_mem.integrable one_le_two)
        (innerSL ℝ), hY_mean, map_zero]
    have hint_bil : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ :=
      hind.integrable_bilin (hX_mem.integrable one_le_two) (hY_mem.integrable one_le_two)
        (innerSL ℝ)
    have hint_X2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hX_mem.norm.integrable_sq
    have hint_Y2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY_mem.norm.integrable_sq
    have hpt_eq : ∀ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) (k + 1)) ^ 2 =
        ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ + ‖Y ω‖ ^ 2 := by
      intro ω
      rw [posDefVecNorm_def, linearFeedbackState_succ, map_add]
      exact norm_add_sq_real (X ω) (Y ω)
    have hX2_le : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤
        ρ * ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ := by
      have hx_int : Integrable (fun ω ↦
          posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2) μ :=
        (L_P.comp_memLp' hxk_mem).norm.integrable_sq
      calc ∫ ω, ‖X ω‖ ^ 2 ∂μ
          ≤ ∫ ω, ρ * posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ :=
            integral_mono hint_X2 (hx_int.const_mul ρ) fun ω ↦
              posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP.posSemidef hdec_K₁ _
        _ = ρ * ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ :=
            integral_const_mul _ _
    have hY2_eq : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = (W * P).trace := by
      simpa [Y, L_P, posDefVecNorm_def] using hw_tr k
    calc ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) (k + 1)) ^ 2 ∂μ
        = ∫ ω, (‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ + ‖Y ω‖ ^ 2) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt_eq)
      _ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
          have hadd1 := integral_add (hint_X2.add (hint_bil.const_mul 2)) hint_Y2
          have hadd2 := integral_add hint_X2 (hint_bil.const_mul 2)
          simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
          rw [hadd1, hadd2]
      _ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) + (W * P).trace := by
          change _ + 2 * ∫ ω, (innerSL ℝ) (X ω) (Y ω) ∂μ + _ = _
          rw [hbil_zero, mul_zero, add_zero, hY2_eq]
      _ ≤ ρ * (∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ) +
            (W * P).trace := by linarith
      _ ≤ ρ * ((W * P).trace / (1 - ρ)) + (W * P).trace := by
          gcongr
          exact hρ.1.le
      _ = (W * P).trace / (1 - ρ) := by field_simp [h1mρ.ne']; ring

private lemma inducedMatNorm_le_rpow_half_of_posDef_sub {P M : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {ρ : ℝ} (hρ_pos : 0 < ρ) (hdec : (ρ • P - Mᵀ * P * M).PosDef) :
    inducedMatNorm P M ≤ ρ ^ (1 / 2 : ℝ) := by
  have hunit : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt P)).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  rw [inducedMatNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hρ_pos.le _) fun y ↦ ?_
  set v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹ y
  have hv_norm : posDefVecNorm P v = ‖y‖ := by
    rw [posDefVecNorm_def, Matrix.toEuclideanCLM_apply]
    dsimp [v]
    rw [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hunit,
      toEuclideanLin_one_apply]
  have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P * M * (CFC.sqrt P)⁻¹) y =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) (Matrix.toEuclideanLin M v) := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    dsimp [v]
    rw [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc]
  rw [hmap, ← posDefVecNorm_def]
  have hsq : posDefVecNorm P (Matrix.toEuclideanLin M v) ^ 2 ≤
      (ρ ^ (1 / 2 : ℝ) * ‖y‖) ^ 2 := by
    have hσ_sq : (ρ ^ (1 / 2 : ℝ)) ^ 2 = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; norm_num
    rw [mul_pow, hσ_sq, ← hv_norm]
    exact posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP.posSemidef hdec v
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (norm_nonneg y))

/-- Geometric summability of $\sum_{s=0}^\infty \|M^s\|_{Q_1, \mathrm{op}}$ when $M$ satisfies
$M^\top P M \prec \rho P$ for $P \succ 0$ and $0 < \rho < 1$. -/
theorem summable_inducedMatNorm_pow {P Q₁ M : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ₁ : Q₁.PosDef) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hdec : (ρ • P - Mᵀ * P * M).PosDef) :
    Summable (fun s : ℕ ↦ inducedMatNorm Q₁ (M ^ s)) := by
  have hunit_P : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt P)).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hunit_Q : IsUnit (CFC.sqrt Q₁).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt Q₁)).mp (hQ₁.isStrictlyPositive.isUnit_cfcSqrt Q₁)
  set C : ℝ := ‖CFC.sqrt Q₁ * (CFC.sqrt P)⁻¹‖ * ‖CFC.sqrt P * (CFC.sqrt Q₁)⁻¹‖
  set σ : ℝ := ρ ^ (1 / 2 : ℝ)
  have hσ_nn : 0 ≤ σ := Real.rpow_nonneg hρ.1.le _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num)
  have hM_P : inducedMatNorm P M ≤ σ :=
    inducedMatNorm_le_rpow_half_of_posDef_sub hP hρ.1 hdec
  refine Summable.of_nonneg_of_le (fun s ↦ inducedMatNorm_nonneg Q₁ (M ^ s)) (fun s ↦ ?_)
    ((summable_geometric_of_lt_one hσ_nn hσ_lt).mul_left C)
  have hconj : CFC.sqrt Q₁ * (M ^ s) * (CFC.sqrt Q₁)⁻¹ =
      (CFC.sqrt Q₁ * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * (M ^ s) * (CFC.sqrt P)⁻¹) *
        (CFC.sqrt P * (CFC.sqrt Q₁)⁻¹) := by
    calc CFC.sqrt Q₁ * (M ^ s) * (CFC.sqrt Q₁)⁻¹
        = CFC.sqrt Q₁ * 1 * (M ^ s) * 1 * (CFC.sqrt Q₁)⁻¹ := by simp [Matrix.mul_assoc]
      _ = CFC.sqrt Q₁ * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * (M ^ s) *
            ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * (CFC.sqrt Q₁)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hunit_P]
      _ = (CFC.sqrt Q₁ * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * (M ^ s) * (CFC.sqrt P)⁻¹) *
            (CFC.sqrt P * (CFC.sqrt Q₁)⁻¹) := by
          simp only [Matrix.mul_assoc]
  have hP_pow : inducedMatNorm P (M ^ s) ≤ σ ^ s := by
    cases s with
    | zero => simpa using inducedMatNorm_one_le hP
    | succ s =>
      exact (inducedMatNorm_pow_le hP M (Nat.succ_pos s)).trans
        (pow_le_pow_left₀ (inducedMatNorm_nonneg P M) hM_P (s + 1))
  calc inducedMatNorm Q₁ (M ^ s)
      = ‖CFC.sqrt Q₁ * (M ^ s) * (CFC.sqrt Q₁)⁻¹‖ := inducedMatNorm_def Q₁ (M ^ s)
    _ = ‖(CFC.sqrt Q₁ * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * (M ^ s) * (CFC.sqrt P)⁻¹) *
          (CFC.sqrt P * (CFC.sqrt Q₁)⁻¹)‖ := by rw [hconj]
    _ ≤ ‖(CFC.sqrt Q₁ * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * (M ^ s) * (CFC.sqrt P)⁻¹)‖ *
          ‖CFC.sqrt P * (CFC.sqrt Q₁)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖CFC.sqrt Q₁ * (CFC.sqrt P)⁻¹‖ * inducedMatNorm P (M ^ s)) *
          ‖CFC.sqrt P * (CFC.sqrt Q₁)⁻¹‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ = C * inducedMatNorm P (M ^ s) := by dsimp [C]; ring
    _ ≤ C * σ ^ s := mul_le_mul_of_nonneg_left hP_pow (by dsimp [C]; positivity)

private lemma switchedState_sub_linearFeedbackState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    switchedState A B K₁ K₀ M t w k - linearFeedbackState A B K₁ w k =
      ∑ s ∈ Finset.range k, Matrix.toEuclideanLin ((A + B * K₁) ^ (k - 1 - s))
        (if switchedInput A B K₁ K₀ M t w s =
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t w s) then 0
          else Matrix.toEuclideanLin (B * (K₀ - K₁)) (switchedState A B K₁ K₀ M t w s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [switchedState_succ_eq_K₁_add, linearFeedbackState_succ]
    have hdiff : Matrix.toEuclideanLin (A + B * K₁) (switchedState A B K₁ K₀ M t w k) +
          (if switchedInput A B K₁ K₀ M t w k =
              Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t w k) then 0
            else Matrix.toEuclideanLin (B * (K₀ - K₁)) (switchedState A B K₁ K₀ M t w k)) +
          w k -
        (Matrix.toEuclideanLin (A + B * K₁) (linearFeedbackState A B K₁ w k) + w k) =
        Matrix.toEuclideanLin (A + B * K₁)
          (switchedState A B K₁ K₀ M t w k - linearFeedbackState A B K₁ w k) +
          (if switchedInput A B K₁ K₀ M t w k =
              Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t w k) then 0
            else Matrix.toEuclideanLin (B * (K₀ - K₁)) (switchedState A B K₁ K₀ M t w k)) := by
      rw [map_sub]; abel
    rw [hdiff, ih, map_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, toEuclideanLin_one_apply]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < k := Finset.mem_range.mp hs
    rw [← toEuclideanLin_mul_apply, ← pow_succ', show k - 1 - s + 1 = k - s by omega]

private lemma quad_toEuclideanLin_eq_dotProduct {R : Matrix (Fin m) (Fin m) ℝ}
    (K : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin K x).ofLp ⬝ᵥ (R *ᵥ (Matrix.toEuclideanLin K x).ofLp) =
      x.ofLp ⬝ᵥ ((Kᵀ * R * K) *ᵥ x.ofLp) := by
  change (K *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ (K *ᵥ x.ofLp)) = x.ofLp ⬝ᵥ ((Kᵀ * R * K) *ᵥ x.ofLp)
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

private lemma stageCost_eq_Q₁_add_fallback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stageCost Q R (switchedState A B K₁ K₀ M t w k) (switchedInput A B K₁ K₀ M t w k) =
      posDefVecNorm (Q + K₁ᵀ * R * K₁) (switchedState A B K₁ K₀ M t w k) ^ 2 +
        if switchedInput A B K₁ K₀ M t w k =
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t w k) then 0
        else (switchedState A B K₁ K₀ M t w k).ofLp ⬝ᵥ
          ((K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁) *ᵥ (switchedState A B K₁ K₀ M t w k).ofLp) := by
  let x := switchedState A B K₁ K₀ M t w k
  have hQ₁ : (Q + K₁ᵀ * R * K₁).PosSemidef := by
    refine hQ.add ?_
    have heq : K₁ᵀ * R * K₁ = K₁ᴴ * R * K₁ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]; exact hR.conjTranspose_mul_mul_same K₁
  rw [stageCost_eq_dotProduct hQ hR, posDefVecNorm_sq_eq_dotProduct hQ₁,
    Matrix.add_mulVec, dotProduct_add]
  split_ifs with heq
  · rw [heq, quad_toEuclideanLin_eq_dotProduct K₁ x, add_zero]
  · have hK₀ := (eq_K₀_of_switchStep_ne_K₁ K₁ K₀ M t _ _ heq).1
    change x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + (switchStep K₁ K₀ M t _ _).1.ofLp ⬝ᵥ
        (R *ᵥ (switchStep K₁ K₀ M t _ _).1.ofLp) = _
    rw [hK₀, quad_toEuclideanLin_eq_dotProduct K₀ x, Matrix.sub_mulVec, dotProduct_sub]
    ring

private lemma lq_gap_z_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (F : ℕ → Set Ω) (hF_meas : ∀ s, MeasurableSet (F s))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hx_mem4 : ∀ s, MemLp (x s) 4 μ)
    {B₄ B_esc : ℝ} (hB₄_nn : 0 ≤ B₄) (hB_esc_nn : 0 ≤ B_esc)
    (hx_four : ∀ s, ∫ ω, posDefVecNorm P₀ (x s ω) ^ 4 ∂μ ≤ B₄)
    (hF_prob : ∀ s, μ.real (F s) ≤ B_esc) (s : ℕ) :
    ∫ ω, ((F s).indicator (fun _ ↦ (1 : ℝ)) ω * posDefVecNorm P₀ (x s ω)) ^ 2 ∂μ ≤
      ((B₄ * B_esc) ^ (1 / 4 : ℝ)) ^ 2 := by
  have hhc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hF_mem2 : MemLp ((F s).indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 from by norm_num]
    exact (memLp_const (1 : ℝ)).indicator (hF_meas s).nullMeasurableSet
  have hx2_mem2 : MemLp (fun ω ↦ posDefVecNorm P₀ (x s ω) ^ 2) (ENNReal.ofReal 2) μ := by
    have h4 : MemLp (fun ω ↦ posDefVecNorm P₀ (x s ω)) 4 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).comp_memLp' (hx_mem4 s)).norm
    have hr := h4.norm_rpow_div 2
    have hdiv : (4 : ℝ≥0∞) / 2 = ENNReal.ofReal 2 := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
        ← ENNReal.ofReal_div_of_pos zero_lt_two]
      norm_num
    rw [hdiv] at hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (posDefVecNorm_nonneg P₀ _),
      ENNReal.toReal_ofNat, Real.rpow_ofNat] using hr
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hhc
    (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hF_mem2 hx2_mem2
  have hsq_eq :
      (fun ω ↦ ((F s).indicator (fun _ ↦ (1 : ℝ)) ω * posDefVecNorm P₀ (x s ω)) ^ 2) =
      fun ω ↦ (F s).indicator (fun _ ↦ (1 : ℝ)) ω * posDefVecNorm P₀ (x s ω) ^ 2 := by
    ext ω; by_cases hω : ω ∈ F s <;> simp [hω]
  have hF_int : ∫ ω, (F s).indicator (fun _ ↦ (1 : ℝ)) ω ^ (2 : ℝ) ∂μ = μ.real (F s) := by
    have hsq1 : (fun ω ↦ (F s).indicator (fun _ ↦ (1 : ℝ)) ω ^ (2 : ℝ)) =
        (F s).indicator 1 := by
      ext ω; by_cases hω : ω ∈ F s <;> simp [hω]
    rw [hsq1, integral_indicator_one (hF_meas s)]
  have hx_p4 : (fun ω ↦ (posDefVecNorm P₀ (x s ω) ^ 2) ^ (2 : ℝ)) =
      fun ω ↦ posDefVecNorm P₀ (x s ω) ^ 4 := by
    ext ω; rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (posDefVecNorm_nonneg P₀ _)]; norm_num
  rw [hsq_eq]
  have hcs' : ∫ ω, (F s).indicator (fun _ ↦ (1 : ℝ)) ω * posDefVecNorm P₀ (x s ω) ^ 2 ∂μ ≤
      (μ.real (F s)) ^ (1 / 2 : ℝ) * B₄ ^ (1 / 2 : ℝ) := by
    refine hcs.trans ?_
    rw [hF_int, hx_p4]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (posDefVecNorm_nonneg P₀ _) 4)
        (hx_four s) (by norm_num))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hG_eq : ((B₄ * B_esc) ^ (1 / 4 : ℝ)) ^ 2 = B_esc ^ (1 / 2 : ℝ) * B₄ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hB₄_nn hB_esc_nn),
      Real.mul_rpow hB₄_nn hB_esc_nn, mul_comm]
    norm_num
  calc ∫ ω, (F s).indicator (fun _ ↦ (1 : ℝ)) ω * posDefVecNorm P₀ (x s ω) ^ 2 ∂μ
      ≤ (μ.real (F s)) ^ (1 / 2 : ℝ) * B₄ ^ (1 / 2 : ℝ) := hcs'
    _ ≤ B_esc ^ (1 / 2 : ℝ) * B₄ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg (hF_prob s)
          (by norm_num)) (Real.rpow_nonneg hB₄_nn _)
    _ = ((B₄ * B_esc) ^ (1 / 4 : ℝ)) ^ 2 := hG_eq.symm

private lemma lq_gap_cross_sum_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ℕ → ℝ) (y : Ω → ℝ) (z : ℕ → Ω → ℝ) (C₁ C₂ G : ℝ) (k : ℕ)
    (ha_nn : ∀ s, 0 ≤ a s) (ha_sum : ∑ s ∈ Finset.range k, a s ≤ C₂)
    (hy_nn : ∀ ω, 0 ≤ y ω) (hy_mem : MemLp y 2 μ) (hC₁_nn : 0 ≤ C₁)
    (hy_sq : ∫ ω, y ω ^ 2 ∂μ ≤ C₁ ^ 2)
    (hz_nn : ∀ s ω, 0 ≤ z s ω) (hz_mem : ∀ s, MemLp (z s) 2 μ) (hG_nn : 0 ≤ G)
    (hz_sq : ∀ s, ∫ ω, z s ω ^ 2 ∂μ ≤ G ^ 2) :
    ∫ ω, y ω * (∑ s ∈ Finset.range k, a s * z s ω) ∂μ ≤ C₁ * C₂ * G := by
  have hhc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hy_mem' : MemLp y (ENNReal.ofReal 2) μ := by
    rwa [show ENNReal.ofReal 2 = 2 from by norm_num]
  have hz_mem' : ∀ s, MemLp (z s) (ENNReal.ofReal 2) μ := fun s ↦ by
    have := hz_mem s
    rwa [show ENNReal.ofReal 2 = 2 from by norm_num]
  have hint_term : ∀ s ∈ Finset.range k, Integrable (fun ω ↦ a s * (y ω * z s ω)) μ :=
    fun s _ ↦ (hy_mem.integrable_mul (hz_mem s)).const_mul _
  have heq_sum : (fun ω ↦ y ω * (∑ s ∈ Finset.range k, a s * z s ω)) =
      fun ω ↦ ∑ s ∈ Finset.range k, a s * (y ω * z s ω) := by
    ext ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [heq_sum, integral_finsetSum _ hint_term]
  have hterm_le : ∀ s ∈ Finset.range k, ∫ ω, a s * (y ω * z s ω) ∂μ ≤ a s * (C₁ * G) := by
    intro s _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (ha_nn s)
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hhc
      (Filter.Eventually.of_forall hy_nn) (Filter.Eventually.of_forall (hz_nn s))
      hy_mem' (hz_mem' s)
    have hr1 : (∫ ω, y ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ C₁ := by
      have hy2 : (∫ ω, y ω ^ (2 : ℝ) ∂μ) = ∫ ω, y ω ^ 2 ∂μ := by simp only [Real.rpow_ofNat]
      rw [hy2, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨hC₁_nn, hy_sq⟩
    have hr2 : (∫ ω, z s ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ G := by
      have hz2 : (∫ ω, z s ω ^ (2 : ℝ) ∂μ) = ∫ ω, z s ω ^ 2 ∂μ := by simp only [Real.rpow_ofNat]
      rw [hz2, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨hG_nn, hz_sq s⟩
    exact hcs.trans (mul_le_mul hr1 hr2
      (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hz_nn s ω) _) _) hC₁_nn)
  calc ∑ s ∈ Finset.range k, ∫ ω, a s * (y ω * z s ω) ∂μ
      ≤ ∑ s ∈ Finset.range k, a s * (C₁ * G) := Finset.sum_le_sum hterm_le
    _ = (∑ s ∈ Finset.range k, a s) * (C₁ * G) := (Finset.sum_mul _ _ _).symm
    _ ≤ C₂ * (C₁ * G) := mul_le_mul_of_nonneg_right ha_sum (mul_nonneg hC₁_nn hG_nn)
    _ = C₁ * C₂ * G := by ring

private lemma lq_gap_double_sum_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ℕ → ℝ) (z : ℕ → Ω → ℝ) (G C₂ : ℝ) (k : ℕ)
    (ha_nn : ∀ s, 0 ≤ a s) (ha_sum : ∑ s ∈ Finset.range k, a s ≤ C₂)
    (hz_nn : ∀ s ω, 0 ≤ z s ω) (hz_mem : ∀ s, MemLp (z s) 2 μ) (hG_nn : 0 ≤ G)
    (hz_sq : ∀ s, ∫ ω, z s ω ^ 2 ∂μ ≤ G ^ 2) :
    ∫ ω, (∑ s ∈ Finset.range k, a s * z s ω) ^ 2 ∂μ ≤ (C₂ * G) ^ 2 := by
  have hhc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hz_mem' : ∀ s, MemLp (z s) (ENNReal.ofReal 2) μ := fun s ↦ by
    have := hz_mem s
    rwa [show ENNReal.ofReal 2 = 2 from by norm_num]
  have hint_pair : ∀ s ∈ Finset.range k, ∀ q ∈ Finset.range k,
      Integrable (fun ω ↦ (a s * a q) * (z s ω * z q ω)) μ :=
    fun s _ q _ ↦ ((hz_mem s).integrable_mul (hz_mem q)).const_mul _
  have heq_dbl : (fun ω ↦ (∑ s ∈ Finset.range k, a s * z s ω) ^ 2) = fun ω ↦
      ∑ s ∈ Finset.range k, ∑ q ∈ Finset.range k, (a s * a q) * (z s ω * z q ω) := by
    ext ω; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [heq_dbl, integral_finsetSum _ fun s hs ↦ integrable_finsetSum _ (hint_pair s hs)]
  have hpair_le : ∀ s ∈ Finset.range k, ∀ q ∈ Finset.range k,
      ∫ ω, (a s * a q) * (z s ω * z q ω) ∂μ ≤ (a s * G) * (a q * G) := by
    intro s _ q _
    rw [integral_const_mul]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hhc
      (Filter.Eventually.of_forall (hz_nn s)) (Filter.Eventually.of_forall (hz_nn q))
      (hz_mem' s) (hz_mem' q)
    have hzz : ∀ r, (∫ ω, z r ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ G := fun r ↦ by
      have hz2 : (∫ ω, z r ω ^ (2 : ℝ) ∂μ) = ∫ ω, z r ω ^ 2 ∂μ := by simp only [Real.rpow_ofNat]
      rw [hz2, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨hG_nn, hz_sq r⟩
    have hle := hcs.trans (mul_le_mul (hzz s) (hzz q)
      (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hz_nn q ω) _) _) hG_nn)
    calc (a s * a q) * ∫ ω, z s ω * z q ω ∂μ
        ≤ (a s * a q) * (G * G) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (ha_nn s) (ha_nn q))
      _ = (a s * G) * (a q * G) := by ring
  calc ∑ s ∈ Finset.range k, ∫ ω, ∑ q ∈ Finset.range k, (a s * a q) * (z s ω * z q ω) ∂μ
      = ∑ s ∈ Finset.range k, ∑ q ∈ Finset.range k,
          ∫ ω, (a s * a q) * (z s ω * z q ω) ∂μ :=
        Finset.sum_congr rfl fun s hs ↦ integral_finsetSum _ (hint_pair s hs)
    _ ≤ ∑ s ∈ Finset.range k, ∑ q ∈ Finset.range k, (a s * G) * (a q * G) :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun q hq ↦ hpair_le s hs q hq
    _ = (∑ s ∈ Finset.range k, a s * G) * (∑ q ∈ Finset.range k, a q * G) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ((∑ s ∈ Finset.range k, a s) * G) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ (C₂ * G) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun s _ ↦ ha_nn s) hG_nn)
          (mul_le_mul_of_nonneg_right ha_sum hG_nn) 2

private noncomputable abbrev gapStageC₁ (K₁ : Matrix (Fin m) (Fin n) ℝ)
    (Q P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : ℝ :=
  Real.sqrt ((W * P).trace * posDefMatNorm P (Q + K₁ᵀ * R * K₁) / (1 - ρ))

private noncomputable abbrev gapStageC₂ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  inducedMatNorm (Q + K₁ᵀ * R * K₁) (B * (K₀ - K₁)) *
    Real.sqrt (posDefMatNorm P₀ (Q + K₁ᵀ * R * K₁)) *
    ∑' s : ℕ, inducedMatNorm (Q + K₁ᵀ * R * K₁) ((A + B * K₁) ^ s)

private noncomputable abbrev gapStageC₃ (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁‖ * ‖P₀⁻¹‖

private lemma integral_switched_stageCost_sub_linearFeedback_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ B₄ B_esc : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef)
    (hρ : 0 < ρ ∧ ρ < 1) (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hM : 0 ≤ M) (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W)
    (hB₄_nn : 0 ≤ B₄) (hB_esc_nn : 0 ≤ B_esc)
    (hx_four : ∀ k,
      ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄)
    (hF_prob : ∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤ B_esc) :
    (∀ k, Integrable (fun ω ↦ stageCost Q R
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k)) μ) ∧
      (∀ k, Integrable (fun ω ↦ stageCost Q R
        (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k))) μ) ∧
      (∀ k, ∫ ω, stageCost Q R
        (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ∂μ ≤
        gapStageC₁ K₁ Q P W R ρ ^ 2) ∧
      (∀ k, |∫ ω, stageCost Q R
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
          (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) ∂μ -
        ∫ ω, stageCost Q R
          (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
          (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ∂μ| ≤
        2 * gapStageC₁ K₁ Q P W R ρ * gapStageC₂ A B K₁ K₀ Q P₀ R * (B₄ * B_esc) ^ (1 / 4 : ℝ) +
          (gapStageC₂ A B K₁ K₀ Q P₀ R ^ 2 + gapStageC₃ K₁ K₀ P₀ R) *
            ((B₄ * B_esc) ^ (1 / 4 : ℝ)) ^ 2) := by
  let Q₁ := Q + K₁ᵀ * R * K₁; let A₁ := A + B * K₁
  let Δ₁ := B * (K₀ - K₁); let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
  let C₁ := gapStageC₁ K₁ Q P W R ρ; let C₂ := gapStageC₂ A B K₁ K₀ Q P₀ R
  let C₃ := gapStageC₃ K₁ K₀ P₀ R; let G := (B₄ * B_esc) ^ (1 / 4 : ℝ)
  have hQ₁_psd : Q₁.PosSemidef := by
    refine hQ.posSemidef.add ?_
    have heq : K₁ᵀ * R * K₁ = K₁ᴴ * R * K₁ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]; exact hR.posSemidef.conjTranspose_mul_mul_same K₁
  have hQ₁ : Q₁.PosDef := by
    refine Matrix.PosDef.add_posSemidef hQ ?_
    have heq : K₁ᵀ * R * K₁ = K₁ᴴ * R * K₁ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]; exact hR.posSemidef.conjTranspose_mul_mul_same K₁
  have hw_mem2 : ∀ k, MemLp (w k) 2 μ := fun k ↦ (hw_mem4 k).mono_exponent (by norm_num)
  have hcheck_mem2 : ∀ k, MemLp (fun ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k) 2 μ :=
    fun k ↦ memLp_linearFeedbackState A B K₁ hw_mem2 k
  have hx_mem4 : ∀ k, MemLp (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) 4 μ :=
    fun k ↦ memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 k
  have hx_mem2 : ∀ k, MemLp (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) 2 μ :=
    fun k ↦ (hx_mem4 k).mono_exponent (by norm_num)
  have hcheck_norm_sq : ∀ k,
      ∫ ω, posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ ≤ C₁ ^ 2 := by
    intro k
    have hP_le := linearFeedbackState_posDefVecNorm_sq_le A B K₁ hP hρ hdec_K₁ hw_meas hw_indep
      hw_mem2 hw_mean hw_cov k
    have hcheck_int_P : Integrable (fun ω ↦
        posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2) μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' (hcheck_mem2 k)).norm.integrable_sq
    have hcheck_int_Q₁ : Integrable (fun ω ↦
        posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2) μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q₁)).comp_memLp'
        (hcheck_mem2 k)).norm.integrable_sq
    have hcomp : ∫ ω, posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ ≤
        posDefMatNorm P Q₁ *
          ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ := by
      calc ∫ ω, posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ
          ≤ ∫ ω, posDefMatNorm P Q₁ *
              posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ :=
            integral_mono hcheck_int_Q₁ (hcheck_int_P.const_mul _) fun ω ↦
              posDefVecNorm_sq_le_posDefMatNorm_mul hP hQ₁_psd _
        _ = posDefMatNorm P Q₁ *
              ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ :=
            integral_const_mul _ _
    have htr_nn : 0 ≤ (W * P).trace := by
      have h0 := linearFeedbackState_posDefVecNorm_sq_le A B K₁ hP hρ hdec_K₁ hw_meas hw_indep
        hw_mem2 hw_mean hw_cov 0
      simp only [linearFeedbackState_zero, posDefVecNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero] at h0
      have h1m : 0 < 1 - ρ := sub_pos.mpr hρ.2
      exact (div_nonneg_iff.mp h0).resolve_right (fun h ↦ by linarith) |>.1
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hsq_eq : (W * P).trace * posDefMatNorm P Q₁ / (1 - ρ) = C₁ ^ 2 := by
      dsimp [C₁]
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg htr_nn (posDefMatNorm_nonneg P Q₁)) h1m.le)]
    rw [← hsq_eq]
    calc ∫ ω, posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ
        ≤ posDefMatNorm P Q₁ *
            ∫ ω, posDefVecNorm P (linearFeedbackState A B K₁ (fun s ↦ w s ω) k) ^ 2 ∂μ := hcomp
      _ ≤ posDefMatNorm P Q₁ * ((W * P).trace / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hP_le (posDefMatNorm_nonneg P Q₁)
      _ = (W * P).trace * posDefMatNorm P Q₁ / (1 - ρ) := by ring
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hG_nn : 0 ≤ G := Real.rpow_nonneg (mul_nonneg hB₄_nn hB_esc_nn) _
  have hsumm : Summable (fun s : ℕ ↦ inducedMatNorm Q₁ (A₁ ^ s)) :=
    summable_inducedMatNorm_pow hP hQ₁ hρ hdec_K₁
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let F : ℕ → Set Ω := fun s ↦
    {ω | switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) s ≠
      Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)}
  have hF_meas : ∀ s, MeasurableSet (F s) := fun s ↦
    (measurableSet_eq_fun ((measurable_switchedInput A B K₁ K₀ M t s).comp hw_path)
      ((measurable_toEuclideanLin K₁).comp
        ((measurable_switchedState A B K₁ K₀ M t s).comp hw_path))).compl
  let z : ℕ → Ω → ℝ := fun s ω ↦
    (F s).indicator (fun _ ↦ (1 : ℝ)) ω *
      posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)
  have hz_nn : ∀ s ω, 0 ≤ z s ω := fun s ω ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (posDefVecNorm_nonneg P₀ _)
  have hz_mem2 : ∀ s, MemLp (z s) 2 μ := by
    intro s
    have hnorm_p : MemLp (fun ω ↦
        posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)) 2 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).comp_memLp' (hx_mem2 s)).norm
    refine hnorm_p.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (((measurable_const.indicator (hF_meas s)).mul
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).continuous.norm.measurable.comp
          ((measurable_switchedState A B K₁ K₀ M t s).comp hw_path))).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hz_nn s ω)]
      by_cases hω : ω ∈ F s <;> simp [z, hω, posDefVecNorm_nonneg]
  have hz_sq_bound : ∀ s, ∫ ω, z s ω ^ 2 ∂μ ≤ G ^ 2 := fun s ↦
    lq_gap_z_sq_bound P₀ F hF_meas (fun k ω ↦ switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
      hx_mem4 hB₄_nn hB_esc_nn hx_four hF_prob s
  have hint_sw : ∀ k, Integrable (fun ω ↦
      stageCost Q R (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
        (switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k)) μ := by
    intro k
    have hdiff_mem : MemLp (fun ω ↦
        switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k -
          Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)) 2 μ :=
      MemLp.of_bound
        (((measurable_switchedInput A B K₁ K₀ M t k).comp hw_path).sub
          ((measurable_toEuclideanLin K₀).comp
            ((measurable_switchedState A B K₁ K₀ M t k).comp hw_path))).aestronglyMeasurable
        M (Filter.Eventually.of_forall fun ω ↦ switchStep_diff_norm_le K₁ K₀ hM t _ _)
    have hu_mem : MemLp (fun ω ↦ switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k) 2 μ := by
      have hK₀ := (Matrix.toEuclideanLin K₀).toContinuousLinearMap.comp_memLp' (hx_mem2 k)
      have heq : (fun ω ↦ switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k) =
          (fun ω ↦ (Matrix.toEuclideanLin K₀).toContinuousLinearMap
            (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)) +
          (fun ω ↦ switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k -
            Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)) := by
        ext ω; simp [LinearMap.toContinuousLinearMap]
      rw [heq]; exact hK₀.add hdiff_mem
    have h1 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)).comp_memLp'
      (hx_mem2 k)).norm.integrable_sq
    have h2 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)).comp_memLp'
      hu_mem).norm.integrable_sq
    have heq : (fun ω ↦ stageCost Q R (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
        (switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k)) =
        (fun ω ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q))
          (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)‖ ^ 2) +
        (fun ω ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R))
          (switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k)‖ ^ 2) := by
      ext ω; simp [stageCost_def, posDefVecNorm_def]
    rw [heq]; exact h1.add h2
  have hint_nom : ∀ k, Integrable (fun ω ↦
      stageCost Q R (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)
        (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k))) μ := by
    intro k
    have h1 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)).comp_memLp'
      (hcheck_mem2 k)).norm.integrable_sq
    have h2 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)).comp_memLp'
      ((K₁.toEuclideanLin.toContinuousLinearMap).comp_memLp' (hcheck_mem2 k))).norm.integrable_sq
    have heq : (fun ω ↦ stageCost Q R (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)
          (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k))) =
        (fun ω ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q))
          (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)‖ ^ 2) +
        (fun ω ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R))
          ((K₁.toEuclideanLin.toContinuousLinearMap)
            (linearFeedbackState A B K₁ (fun q ↦ w q ω) k))‖ ^ 2) := by
      ext ω; simp [stageCost_def, posDefVecNorm_def]
    rw [heq]; exact h1.add h2
  have hnom_eq : ∀ k ω,
      stageCost Q R (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)
        (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)) =
        posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k) ^ 2 := by
    intro k ω
    rw [stageCost_eq_dotProduct hQ.posSemidef hR.posSemidef, posDefVecNorm_sq_eq_dotProduct hQ₁_psd,
      Matrix.add_mulVec, dotProduct_add,
      quad_toEuclideanLin_eq_dotProduct K₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)]
  have hnom_bdd : ∀ k, ∫ ω, stageCost Q R (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)
      (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)) ∂μ ≤ C₁ ^ 2 := by
    intro k
    simp_rw [hnom_eq k]
    exact hcheck_norm_sq k
  have hdiff_bdd : ∀ k,
      |∫ ω, stageCost Q R (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
            (switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k) ∂μ -
          ∫ ω, stageCost Q R (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)
            (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)) ∂μ| ≤
        2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 := by
    intro k
    let a : ℕ → ℝ := fun s ↦ inducedMatNorm Q₁ (A₁ ^ (k - 1 - s)) *
      (inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁))
    have ha_nn : ∀ s, 0 ≤ a s := fun s ↦
      mul_nonneg (inducedMatNorm_nonneg Q₁ _)
        (mul_nonneg (inducedMatNorm_nonneg Q₁ _) (Real.sqrt_nonneg _))
    have ha_sum : ∑ s ∈ Finset.range k, a s ≤ C₂ := by
      have hrefl : ∑ s ∈ Finset.range k, inducedMatNorm Q₁ (A₁ ^ (k - 1 - s)) =
          ∑ u ∈ Finset.range k, inducedMatNorm Q₁ (A₁ ^ u) := by
        simpa using Finset.sum_range_reflect (fun u ↦ inducedMatNorm Q₁ (A₁ ^ u)) k
      calc ∑ s ∈ Finset.range k, a s
          = (inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁)) *
              ∑ s ∈ Finset.range k, inducedMatNorm Q₁ (A₁ ^ (k - 1 - s)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by dsimp [a]; ring
        _ = (inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁)) *
              ∑ u ∈ Finset.range k, inducedMatNorm Q₁ (A₁ ^ u) := by rw [hrefl]
        _ ≤ (inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁)) *
              ∑' u : ℕ, inducedMatNorm Q₁ (A₁ ^ u) :=
            mul_le_mul_of_nonneg_left
              (hsumm.sum_le_tsum (Finset.range k) fun u _ ↦ inducedMatNorm_nonneg Q₁ _)
              (mul_nonneg (inducedMatNorm_nonneg Q₁ _) (Real.sqrt_nonneg _))
        _ = C₂ := rfl
    let y : Ω → ℝ := fun ω ↦ posDefVecNorm Q₁ (linearFeedbackState A B K₁ (fun q ↦ w q ω) k)
    let S_z : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range k, a s * z s ω
    have hy_mem2 : MemLp y 2 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q₁)).comp_memLp' (hcheck_mem2 k)).norm
    have hSz_mem2 : MemLp S_z 2 μ :=
      memLp_finsetSum _ fun s _ ↦ (hz_mem2 s).const_mul _
    have hdiff_norm_le : ∀ ω,
        posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k -
          linearFeedbackState A B K₁ (fun q ↦ w q ω) k) ≤ S_z ω := by
      intro ω
      rw [switchedState_sub_linearFeedbackState]
      have hsum_tri : ∀ S : Finset ℕ,
          posDefVecNorm Q₁ (∑ s ∈ S, Matrix.toEuclideanLin (A₁ ^ (k - 1 - s))
            (if switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) s =
                Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)
              then 0
              else Matrix.toEuclideanLin Δ₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s))) ≤
          ∑ s ∈ S, posDefVecNorm Q₁ (Matrix.toEuclideanLin (A₁ ^ (k - 1 - s))
            (if switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) s =
                Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)
              then 0
              else Matrix.toEuclideanLin Δ₁
                (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert s S hs ih =>
          rw [Finset.sum_insert hs, Finset.sum_insert hs]
          exact (posDefVecNorm_add_le Q₁ _ _).trans (add_le_add le_rfl ih)
      refine (hsum_tri (Finset.range k)).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      by_cases hω : ω ∈ F s
      · have hne : switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) s ≠
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s) := hω
        rw [ite_eq_right hne]
        have h1 := posDefVecNorm_toEuclideanLin_le hQ₁ (A₁ ^ (k - 1 - s))
          (Matrix.toEuclideanLin Δ₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s))
        have h2 := posDefVecNorm_toEuclideanLin_le hQ₁ Δ₁
          (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)
        have h3 := posDefVecNorm_le_sqrt_posDefMatNorm_mul hP₀ hQ₁_psd
          (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)
        have hz_eq : z s ω =
            posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s) := by
          simp [z, hω]
        calc posDefVecNorm Q₁ (Matrix.toEuclideanLin (A₁ ^ (k - 1 - s))
              (Matrix.toEuclideanLin Δ₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)))
            ≤ inducedMatNorm Q₁ (A₁ ^ (k - 1 - s)) *
                posDefVecNorm Q₁ (Matrix.toEuclideanLin Δ₁
                  (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)) := h1
          _ ≤ inducedMatNorm Q₁ (A₁ ^ (k - 1 - s)) *
                (inducedMatNorm Q₁ Δ₁ *
                  posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s)) :=
              mul_le_mul_of_nonneg_left h2 (inducedMatNorm_nonneg Q₁ _)
          _ ≤ inducedMatNorm Q₁ (A₁ ^ (k - 1 - s)) *
                (inducedMatNorm Q₁ Δ₁ * (Real.sqrt (posDefMatNorm P₀ Q₁) *
                  posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 (inducedMatNorm_nonneg Q₁ _))
                (inducedMatNorm_nonneg Q₁ _)
          _ = a s * z s ω := by dsimp [a]; rw [hz_eq]; ring
      · have heq : switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) s =
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) s) := by
          simpa [F] using hω
        rw [ite_eq_left heq, map_zero, posDefVecNorm_zero]
        exact mul_nonneg (ha_nn s) (hz_nn s ω)
    have hnorm_pt : ∀ ω,
        posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ≤ y ω + S_z ω := by
      intro ω
      have hsplit : switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k =
          linearFeedbackState A B K₁ (fun q ↦ w q ω) k +
            (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k -
              linearFeedbackState A B K₁ (fun q ↦ w q ω) k) := by abel
      have htri : posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ≤
          y ω + posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k -
            linearFeedbackState A B K₁ (fun q ↦ w q ω) k) := by
        conv_lhs => rw [hsplit]
        exact posDefVecNorm_add_le Q₁ _ _
      exact htri.trans (add_le_add le_rfl (hdiff_norm_le ω))
    have hnorm_rev : ∀ ω,
        y ω ≤ posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) + S_z ω := by
      intro ω
      have hsplit : linearFeedbackState A B K₁ (fun q ↦ w q ω) k =
          switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k -
            (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k -
              linearFeedbackState A B K₁ (fun q ↦ w q ω) k) := by abel
      have htri : y ω ≤ posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) +
          posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k -
            linearFeedbackState A B K₁ (fun q ↦ w q ω) k) := by
        dsimp [y]
        conv_lhs => rw [hsplit]
        exact posDefVecNorm_sub_le Q₁ _ _
      exact htri.trans (add_le_add le_rfl (hdiff_norm_le ω))
    have hy_Sz_le : ∫ ω, y ω * S_z ω ∂μ ≤ C₁ * C₂ * G :=
      lq_gap_cross_sum_bound a y z C₁ C₂ G k ha_nn ha_sum (fun _ ↦ posDefVecNorm_nonneg Q₁ _)
        hy_mem2 hC₁_nn (hcheck_norm_sq k) hz_nn hz_mem2 hG_nn hz_sq_bound
    have hSz_sq_le : ∫ ω, S_z ω ^ 2 ∂μ ≤ (C₂ * G) ^ 2 :=
      lq_gap_double_sum_bound a z G C₂ k ha_nn ha_sum hz_nn hz_mem2 hG_nn hz_sq_bound
    let fb : Ω → ℝ := fun ω ↦
      if switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k =
          Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) then 0
      else (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k).ofLp ⬝ᵥ
        (Δ₂ *ᵥ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k).ofLp)
    have hfb_abs_le : ∀ ω, |fb ω| ≤ C₃ * z k ω ^ 2 := by
      intro ω
      dsimp [fb]
      by_cases hω : ω ∈ F k
      · have hne : switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k ≠
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) := hω
        rw [ite_eq_right hne]
        set xk := switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k
        have hdot : |xk.ofLp ⬝ᵥ (Δ₂ *ᵥ xk.ofLp)| ≤ ‖Δ₂‖ * ‖xk‖ ^ 2 := by
          have h1 : xk.ofLp ⬝ᵥ (Δ₂ *ᵥ xk.ofLp) =
              ⟪xk, Matrix.toEuclideanLin Δ₂ xk⟫_ℝ := by
            rw [← Matrix.inner_toEuclideanCLM]; rfl
          rw [h1]
          calc |⟪xk, Matrix.toEuclideanLin Δ₂ xk⟫_ℝ|
              ≤ ‖xk‖ * ‖Matrix.toEuclideanLin Δ₂ xk‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖xk‖ * (‖Δ₂‖ * ‖xk‖) :=
                mul_le_mul_of_nonneg_left (Δ₂.l2_opNorm_mulVec xk) (norm_nonneg xk)
            _ = ‖Δ₂‖ * ‖xk‖ ^ 2 := by ring
        have hnorm_P₀ := norm_sq_le_inv_opNorm_mul_posDefVecNorm_sq hP₀ xk
        have hz_sq : z k ω ^ 2 = posDefVecNorm P₀ xk ^ 2 := by simp [z, hω, xk]
        calc |xk.ofLp ⬝ᵥ (Δ₂ *ᵥ xk.ofLp)|
            ≤ ‖Δ₂‖ * ‖xk‖ ^ 2 := hdot
          _ ≤ ‖Δ₂‖ * (‖P₀⁻¹‖ * posDefVecNorm P₀ xk ^ 2) :=
              mul_le_mul_of_nonneg_left hnorm_P₀ (norm_nonneg _)
          _ = C₃ * z k ω ^ 2 := by dsimp [C₃]; rw [hz_sq]; ring
      · have heq : switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k =
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) := by
          simpa [F] using hω
        rw [ite_eq_left heq, abs_zero]
        exact mul_nonneg hC₃_nn (sq_nonneg _)
    have hfb_int : Integrable fb μ := by
      have hfb_eq : fb = fun ω ↦
          stageCost Q R (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
            (switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k) -
          posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 := by
        ext ω; dsimp [fb, Δ₂]
        linarith [stageCost_eq_Q₁_add_fallback A B Q R K₁ K₀ hQ.posSemidef hR.posSemidef M t
          (fun q ↦ w q ω) k]
      rw [hfb_eq]
      exact (hint_sw k).sub
        (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q₁)).comp_memLp'
          (hx_mem2 k)).norm.integrable_sq)
    have hfb_int_abs_le : |∫ ω, fb ω ∂μ| ≤ C₃ * G ^ 2 := by
      calc |∫ ω, fb ω ∂μ|
          ≤ ∫ ω, |fb ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, C₃ * z k ω ^ 2 ∂μ :=
            integral_mono hfb_int.abs ((hz_mem2 k).integrable_sq.const_mul C₃) hfb_abs_le
        _ = C₃ * ∫ ω, z k ω ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ C₃ * G ^ 2 := mul_le_mul_of_nonneg_left (hz_sq_bound k) hC₃_nn
    have hxQ₁_int : Integrable (fun ω ↦
        posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2) μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q₁)).comp_memLp' (hx_mem2 k)).norm.integrable_sq
    have hsum_sq_int : Integrable (fun ω ↦ 2 * (y ω * S_z ω) + S_z ω ^ 2) μ :=
      ((hy_mem2.integrable_mul hSz_mem2).const_mul 2).add hSz_mem2.integrable_sq
    have hsq_abs : ∀ ω,
        |posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 - y ω ^ 2| ≤
          2 * (y ω * S_z ω) + S_z ω ^ 2 := by
      intro ω
      set u := posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
      have hu_nn : 0 ≤ u := posDefVecNorm_nonneg Q₁ _
      have hy_nn : 0 ≤ y ω := posDefVecNorm_nonneg Q₁ _
      have hSz_nn : 0 ≤ S_z ω := Finset.sum_nonneg fun s _ ↦ mul_nonneg (ha_nn s) (hz_nn s ω)
      have hle1 : u ≤ y ω + S_z ω := hnorm_pt ω
      have hle2 : y ω ≤ u + S_z ω := hnorm_rev ω
      have habs : |u - y ω| ≤ S_z ω := abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod : |u ^ 2 - y ω ^ 2| = |u - y ω| * (u + y ω) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hu_nn hy_nn), mul_comm]
      calc |u ^ 2 - y ω ^ 2|
          = |u - y ω| * (u + y ω) := hprod
        _ ≤ S_z ω * (2 * y ω + S_z ω) :=
            mul_le_mul habs (by linarith) (add_nonneg hu_nn hy_nn) hSz_nn
        _ = 2 * (y ω * S_z ω) + S_z ω ^ 2 := by ring
    have hxQ₁_abs_le :
        |(∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) -
            ∫ ω, y ω ^ 2 ∂μ| ≤
          2 * C₁ * C₂ * G + C₂ ^ 2 * G ^ 2 := by
      calc |(∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) -
              ∫ ω, y ω ^ 2 ∂μ|
          = |∫ ω, (posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 -
              y ω ^ 2) ∂μ| := by
            rw [integral_sub hxQ₁_int hy_mem2.integrable_sq]
        _ ≤ ∫ ω, |posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 -
              y ω ^ 2| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (2 * (y ω * S_z ω) + S_z ω ^ 2) ∂μ :=
            integral_mono (hxQ₁_int.sub hy_mem2.integrable_sq).abs hsum_sq_int hsq_abs
        _ = 2 * (∫ ω, y ω * S_z ω ∂μ) + ∫ ω, S_z ω ^ 2 ∂μ := by
            have hadd := integral_add ((hy_mem2.integrable_mul hSz_mem2).const_mul 2)
              hSz_mem2.integrable_sq
            simp only [integral_const_mul] at hadd
            exact hadd
        _ ≤ 2 * (C₁ * C₂ * G) + (C₂ * G) ^ 2 := by linarith
        _ = 2 * C₁ * C₂ * G + C₂ ^ 2 * G ^ 2 := by ring
    have hsplit_stage : (fun ω ↦ stageCost Q R (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k)
          (switchedInput A B K₁ K₀ M t (fun q ↦ w q ω) k)) =
        fun ω ↦ posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 + fb ω := by
      ext ω
      exact stageCost_eq_Q₁_add_fallback A B Q R K₁ K₀ hQ.posSemidef hR.posSemidef M t
        (fun q ↦ w q ω) k
    rw [hsplit_stage, integral_add hxQ₁_int hfb_int]
    simp_rw [hnom_eq k]
    have hsplit_diff :
        ((∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) +
            ∫ ω, fb ω ∂μ) - ∫ ω, y ω ^ 2 ∂μ =
          ((∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) -
            ∫ ω, y ω ^ 2 ∂μ) + ∫ ω, fb ω ∂μ := by ring
    change |((∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) +
        ∫ ω, fb ω ∂μ) - ∫ ω, y ω ^ 2 ∂μ| ≤ 2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2
    rw [hsplit_diff]
    calc |((∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) -
            ∫ ω, y ω ^ 2 ∂μ) + ∫ ω, fb ω ∂μ|
        ≤ |(∫ ω, posDefVecNorm Q₁ (switchedState A B K₁ K₀ M t (fun q ↦ w q ω) k) ^ 2 ∂μ) -
            ∫ ω, y ω ^ 2 ∂μ| + |∫ ω, fb ω ∂μ| := abs_add_le _ _
      _ ≤ (2 * C₁ * C₂ * G + C₂ ^ 2 * G ^ 2) + C₃ * G ^ 2 :=
          add_le_add hxQ₁_abs_le hfb_int_abs_le
      _ = 2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 := by ring
  exact ⟨hint_sw, hint_nom, hnom_bdd, hdiff_bdd⟩

/-- **Two-Sided Infinite-Horizon LQ Cost Performance Gap Bound** (`\label{thm:gap}`,
`\label{cor:superexponential}`, `\label{thm:gap_heavytail}`, `\label{cor:heavy}`): under the
same assumptions as `lq_gap_bound`,
$$\lvert J^{K_1, M, t} - J^{K_1} \rvert \le
  2 C_1 C_2 \mathcal{G} + (C_2^2 + C_3) \mathcal{G}^2.$$ -/
theorem lq_abs_gap_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ B₄ B_esc : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef)
    (hρ : 0 < ρ ∧ ρ < 1) (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hM : 0 ≤ M) (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W)
    (hB₄_nn : 0 ≤ B₄) (hB_esc_nn : 0 ≤ B_esc)
    (hx_four : ∀ k,
      ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄)
    (hF_prob : ∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤ B_esc) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let G := (B₄ * B_esc) ^ (1 / 4 : ℝ)
    |lqCost μ Q R
        (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
      lqCost μ Q R
        (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁
          (linearFeedbackState A B K₁ (fun s ↦ w s ω) k))| ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 := by
  intro Q₁ A₁ Δ₁ Δ₂ C₁ C₂ C₃ G
  obtain ⟨hint_sw, hint_nom, hnom_bdd, hdiff_abs⟩ :=
    integral_switched_stageCost_sub_linearFeedback_abs_le A B K₁ K₀ Q P₀ P W R M ρ B₄ B_esc t w
      hQ hR hP₀ hP hρ hdec_K₁ hM hw_meas hw_indep hw_mem4 hw_mean hw_cov hB₄_nn hB_esc_nn
      hx_four hF_prob
  have hB_nn : 0 ≤ 2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 :=
    (abs_nonneg _).trans (hdiff_abs 0)
  have hsw_bdd : ∀ k, ∫ ω, stageCost Q R
      (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
      (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) ∂μ ≤
      C₁ ^ 2 + (2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2) := fun k ↦ by
    have h1 := (abs_le.mp (hdiff_abs k)).2
    have h2 := hnom_bdd k
    linarith
  have hupper : lqCost μ Q R
        (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
      lqCost μ Q R
        (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁
          (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 :=
    lqCost_sub_le_of_forall_integral_sub_le μ Q R _ _ _ _ hB_nn (sq_nonneg C₁)
      hint_sw hint_nom hnom_bdd fun k ↦ (abs_le.mp (hdiff_abs k)).2
  have hlower : lqCost μ Q R
        (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁
          (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) -
      lqCost μ Q R
        (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 :=
    lqCost_sub_le_of_forall_integral_sub_le μ Q R _ _ _ _ hB_nn (add_nonneg (sq_nonneg C₁) hB_nn)
      hint_nom hint_sw hsw_bdd fun k ↦ by linarith [(abs_le.mp (hdiff_abs k)).1]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- **General Infinite-Horizon LQ Cost Performance Gap Bound** (`\label{thm:gap}`,
`\label{thm:gap_heavytail}`): given uniform bounds $\mathbb{E}[\|x_k\|_{P_0}^4] \le B_4$ and
$\mathbb{P}(u_k \neq K_1 x_k) \le B_{\mathrm{esc}}$, with
$\mathcal{G} = (B_4 B_{\mathrm{esc}})^{1/4}$,
$$J^{K_1, M, t} - J^{K_1} \le 2 C_1 C_2 \mathcal{G} + (C_2^2 + C_3) \mathcal{G}^2.$$ -/
theorem lq_gap_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ B₄ B_esc : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef)
    (hρ : 0 < ρ ∧ ρ < 1) (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hM : 0 ≤ M) (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W)
    (hB₄_nn : 0 ≤ B₄) (hB_esc_nn : 0 ≤ B_esc)
    (hx_four : ∀ k,
      ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄)
    (hF_prob : ∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤ B_esc) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let G := (B₄ * B_esc) ^ (1 / 4 : ℝ)
    lqCost μ Q R
        (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
      lqCost μ Q R
        (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁
          (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 :=
  (abs_le.mp (lq_abs_gap_bound A B K₁ K₀ Q P₀ P W R M ρ B₄ B_esc t w hQ hR hP₀ hP hρ hdec_K₁
    hM hw_meas hw_indep hw_mem4 hw_mean hw_cov hB₄_nn hB_esc_nn hx_four hF_prob)).2

end PerformanceGap

end Papers.arxiv_2210_14595
