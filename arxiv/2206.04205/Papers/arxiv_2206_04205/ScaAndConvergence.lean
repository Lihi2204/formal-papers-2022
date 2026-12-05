module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi
   Yang, Naofal Al-Dhahir, "Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge
   Computing Systems", arXiv:2206.04205 (v1), https://arxiv.org/abs/2206.04205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04205.BeamformingSdrSca

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Successive Convex Approximation and Outer BCD Convergence

This module formalizes the successive convex approximation (SCA) majorization-minimization
algorithm (`Algorithm 3`, Section III-B2) and the outer block coordinate descent (BCD)
monotonicity and objective convergence (`Algorithm 4`, Section III-C) of *Min-Max Latency
Optimization for IRS-aided Cell-Free Mobile Edge Computing Systems* (`arXiv:2206.04205v1`),
establishing:
1. The SCA auxiliary function `F_k(v, {w_k}, t)` (`eq5`) and its equivalence with the edge
   latency bound `D_k^e(w_k, θ) ≤ t` (`scaAuxFun_le_zero_iff`, `scaAuxFun_max_eq_zero`).
2. Strict latency descent when `F_k(v(θ_next), {w_k}, t) < 0` for all `k`
   (`scaAuxFun_strict_descent`).
3. Global upper-bound majorization, tangency, and convexity of the first-order Taylor surrogate
   `F_k^{up}(v, {w_k}, t, v_0)` (`Eq. (29)`, `main.tex` lines 487–495, `scaAuxFun_le_majorizer`,
   `scaMajorizerFun_self_eq`, `convexOn_scaMajorizerFun`), feasibility of `P3.9`
   (`p3_9_feasible_exists`), convexity of the disk-relaxed `P3.9` (`isConvex_feasibleP3_9_relaxed`),
   and monotonicity of Algorithm 3 (`alg3_sca_monotone`).
4. Monotonic non-increase of the overall maximum latency under Algorithm 4 Step 2, Step 3, and
   each outer BCD iteration, together with convergence of the latency sequence to its infimum
   (`alg4_step2_monotone`, `alg4_step3_monotone`, `alg4_outer_bcd_monotone`,
   `alg4_objective_converges`).

## Main declarations
- `scaAuxFun`, `scaMajorizerFun`, `scaAuxFun_le_zero_iff`, `scaAuxFun_max_eq_zero`,
  `scaAuxFun_strict_descent`, `scaAuxFun_le_majorizer`, `scaMajorizerFun_self_eq`,
  `convexOn_scaMajorizerFun`, `IsFeasibleP3_9`, `p3_9_feasible_exists`,
  `isConvex_feasibleP3_9_relaxed`, `alg3_sca_monotone`: SCA majorization-minimization
  (Algorithm 3).
- `alg4_step2_monotone`, `alg4_step3_monotone`, `alg4_outer_bcd_monotone`,
  `alg4_objective_converges`: outer BCD monotonicity and convergence (Algorithm 4).

## Source correspondence
- `main.tex` Section III-B2 SCA (`eq5`, `P3.8`, `Eq. (29)`, `P3.9`, Algorithm 3,
  lines 463–519): SCA majorization and descent.
- `main.tex` Section III-C (Algorithm 4, lines 522–549): outer BCD monotonicity and convergence.

## Formalization Notes
- `main.tex` line 492 omits `\mathrm{Re}\{\cdot\}` around the complex linear Taylor term;
  `scaMajorizerFun` takes the real part.
- `main.tex` line 505 describes `P3.9` as convex while retaining the non-convex unit-modulus
  equality constraint `|v_n|^2 = 1` (`OptI2`); `convexOn_scaMajorizerFun` proves convexity of the
  majorizer itself and `isConvex_feasibleP3_9_relaxed` proves convexity under the disk relaxation
  `|v_n|^2 ≤ 1`.
-/

public section

namespace Papers.arxiv_2206_04205

open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

section ScaMajorization

/-- SCA auxiliary function `F_k(v, {w_k}, t)` (`eq5`, `main.tex` lines 468–474). -/
noncomputable def scaAuxFun {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (v : Fin I × Fin N → ℂ) (t : ℝ) (k : Fin K) : ℝ :=
  ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
    ((∑ j ∈ Finset.univ.erase k,
      quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
        (directChannelCoeff P_t h_d w k j) v) + σ_sq) -
    quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
      (directChannelCoeff P_t h_d w k k) v

theorem scaAuxFun_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (v : Fin I × Fin N → ℂ) (t : ℝ) (k : Fin K) :
    scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t k =
      ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
        ((∑ j ∈ Finset.univ.erase k,
          quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
            (directChannelCoeff P_t h_d w k j) v) + σ_sq) -
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
          (directChannelCoeff P_t h_d w k k) v := by
  unfold scaAuxFun
  rfl

private lemma scaAuxFun_irsPhaseVec_eq {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ} (hP : 0 ≤ P_t)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) (k : Fin K) :
    scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ) t k =
      ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
        interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k -
        receivedSignalPower P_t h_d G_bs h_r θ w k k := by
  rw [scaAuxFun_def, interferenceNoisePower_def]
  have hterm : ∀ j : Fin K,
      quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
        (directChannelCoeff P_t h_d w k j) (irsPhaseVec θ) =
      receivedSignalPower P_t h_d G_bs h_r θ w k j := by
    intro j
    rw [quadLinearSignalTerm_def, ← receivedSignalPower_eq_quad_linear hP]
  simp only [hterm]

/-- Equivalence `F_k(v(θ), {w_k}, t) ≤ 0 ↔ 0 < R_k ∧ D_k^e(w_k, θ) ≤ t` (`main.tex` line 476). -/
theorem scaAuxFun_le_zero_iff {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) {t : ℝ} (k : Fin K)
    (hℓ : 0 < ℓ k)
    (ht : (ℓ k : ℝ) * c k / f_e k < t) :
    scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ) t k ≤ 0 ↔
      0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧
        edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) ≤ t := by
  rw [scaAuxFun_irsPhaseVec_eq hP.le, edgeLatency_le_iff_quad_sinr hB hP hσ
    h_d G_bs h_r θ w c ℓ f_e k hℓ ht]
  set τ := (ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))
  have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr hℓ) (mul_pos hB (sub_pos.mpr ht))
  have hα_pos : 0 < (2 : ℝ) ^ τ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hτ_pos)
  set S_k := receivedSignalPower P_t h_d G_bs h_r θ w k k
  set I_k := interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k
  have hS_def :
      S_k = P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2 :=
    receivedSignalPower_def P_t h_d G_bs h_r θ w k k
  have hI_def :
      I_k = (∑ j ∈ Finset.univ.erase k,
        receivedSignalPower P_t h_d G_bs h_r θ w k j) + σ_sq :=
    interferenceNoisePower_def P_t σ_sq h_d G_bs h_r θ w k
  have hsum :
      P_t * ∑ j : Fin K,
        ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ_sq =
      S_k + I_k := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hI_def, hS_def]
    simp only [receivedSignalPower_def]
    ring
  rw [hsum, ← hS_def]
  constructor
  · intro hle
    have h1 : I_k ≤ S_k / ((2 : ℝ) ^ τ - 1) := (le_div_iff₀' hα_pos).mpr (by linarith)
    have hsplit : (1 + 1 / ((2 : ℝ) ^ τ - 1)) * S_k = S_k + S_k / ((2 : ℝ) ^ τ - 1) := by ring
    linarith
  · intro hge
    have hsplit : (1 + 1 / ((2 : ℝ) ^ τ - 1)) * S_k = S_k + S_k / ((2 : ℝ) ^ τ - 1) := by ring
    have h1 : I_k ≤ S_k / ((2 : ℝ) ^ τ - 1) := by linarith
    have h2 : ((2 : ℝ) ^ τ - 1) * I_k ≤ S_k := (le_div_iff₀' hα_pos).mp h1
    linarith

/-- At `t = max_{k ∈ K} D_k^e(w_k, θ)`, the maximum SCA auxiliary value vanishes:
`max_{k ∈ K} F_k(v(θ), {w_k}, t) = 0` (`main.tex` line 476). -/
theorem scaAuxFun_max_eq_zero {K B I M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ)
    (hℓ : ∀ k, 0 < ℓ k)
    (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k <
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ)
    (hR_pos : ∀ k, 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k) :
    Finset.sup' Finset.univ Finset.univ_nonempty
      (fun k => scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ)
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ) k) = 0 := by
  set t := maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ
  have h_le : ∀ k : Fin K,
      scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ) t k ≤ 0 := by
    intro k
    exact (scaAuxFun_le_zero_iff hB hP hσ h_d G_bs h_r c ℓ f_e w θ k
      (hℓ k) (ht k)).mpr
      ⟨hR_pos k, (maxEdgeLatency_le_iff B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ t).mp le_rfl k⟩
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k => edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (c k) (f_e k) (ℓ k)) with ⟨k₀, _, hk₀⟩
  have hk₀_eq :
      edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k₀)
        (c k₀) (f_e k₀) (ℓ k₀) = t := by
    dsimp only [t]
    rw [maxEdgeLatency_def]
    exact hk₀.symm
  have hk₀_zero :
      scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ) t k₀ = 0 := by
    rw [scaAuxFun_irsPhaseVec_eq hP.le]
    set τ := (ℓ k₀ : ℝ) / (B_bw * (t - (ℓ k₀ : ℝ) * c k₀ / f_e k₀))
    have hI_pos : 0 < interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k₀ :=
      interferenceNoisePower_pos hP.le hσ h_d G_bs h_r θ w k₀
    have hγ_nonneg : 0 ≤ sinr P_t σ_sq h_d G_bs h_r θ w k₀ :=
      sinr_nonneg hP.le hσ h_d G_bs h_r θ w k₀
    have hR_k₀ : 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k₀ := hR_pos k₀
    have hlat_eq := hk₀_eq
    rw [edgeLatency_def] at hlat_eq
    have hdiv_eq :
        (ℓ k₀ : ℝ) / achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k₀ =
          t - (ℓ k₀ : ℝ) * c k₀ / f_e k₀ := by linarith
    have hR_eq :
        achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k₀ =
          (ℓ k₀ : ℝ) / (t - (ℓ k₀ : ℝ) * c k₀ / f_e k₀) := by
      rw [div_eq_iff hR_k₀.ne'] at hdiv_eq
      rw [eq_div_iff (sub_pos.mpr (ht k₀)).ne']
      linarith
    have hlog_eq : Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ w k₀) = τ := by
      rw [achievableRate_def] at hR_eq
      dsimp only [τ]
      rw [eq_div_iff (mul_pos hB (sub_pos.mpr (ht k₀))).ne']
      have hmul_sub :
          B_bw * Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ w k₀) *
            (t - (ℓ k₀ : ℝ) * c k₀ / f_e k₀) = (ℓ k₀ : ℝ) := by
        rw [hR_eq, div_mul_cancel₀ _ (sub_pos.mpr (ht k₀)).ne']
      linarith
    have hrpow_eq : (2 : ℝ) ^ τ = 1 + sinr P_t σ_sq h_d G_bs h_r θ w k₀ := by
      rw [← hlog_eq, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    rw [sinr_def] at hrpow_eq
    have hsinr_eq :
        ((2 : ℝ) ^ τ - 1) * interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k₀ =
          receivedSignalPower P_t h_d G_bs h_r θ w k₀ k₀ := by
      have hsub : (2 : ℝ) ^ τ - 1 =
          receivedSignalPower P_t h_d G_bs h_r θ w k₀ k₀ /
            interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k₀ := by linarith
      rw [hsub, div_mul_cancel₀ _ hI_pos.ne']
    linarith
  refine le_antisymm ?_ ?_
  · simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
    exact h_le
  · rw [← hk₀_zero]
    exact Finset.le_sup' _ (Finset.mem_univ k₀)

/-- Strict descent criterion (`main.tex` line 483): if `F_k(v(θ_next), {w_k}, t) < 0` for all `k`
at `t = max_{k ∈ K} D_k^e(w_k, θ_prev)`, then `max_{k ∈ K} D_k^e(w_k, θ_next) < t`. -/
theorem scaAuxFun_strict_descent {K B I M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ_prev θ_next : Fin I → Fin N → ℝ)
    (hℓ : ∀ k, 0 < ℓ k)
    (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k <
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ_prev)
    (h_neg : ∀ k : Fin K,
      scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ_next)
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ_prev) k < 0) :
    (∀ k, 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w k) ∧
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ_next <
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ_prev := by
  set t := maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ_prev
  have hk_prop : ∀ k : Fin K,
      0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w k ∧
        edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w k)
          (c k) (f_e k) (ℓ k) < t := by
    intro k
    have hk := h_neg k
    rw [scaAuxFun_irsPhaseVec_eq hP.le] at hk
    set τ := (ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))
    have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr (hℓ k)) (mul_pos hB (sub_pos.mpr (ht k)))
    have hI_pos : 0 < interferenceNoisePower P_t σ_sq h_d G_bs h_r θ_next w k :=
      interferenceNoisePower_pos hP.le hσ h_d G_bs h_r θ_next w k
    have hS_gt :
        ((2 : ℝ) ^ τ - 1) * interferenceNoisePower P_t σ_sq h_d G_bs h_r θ_next w k <
          receivedSignalPower P_t h_d G_bs h_r θ_next w k k := by linarith
    have hγ_gt : (2 : ℝ) ^ τ - 1 < sinr P_t σ_sq h_d G_bs h_r θ_next w k := by
      rw [sinr_def]
      exact (lt_div_iff₀ hI_pos).mpr hS_gt
    have hγ_nonneg : 0 ≤ sinr P_t σ_sq h_d G_bs h_r θ_next w k :=
      sinr_nonneg hP.le hσ h_d G_bs h_r θ_next w k
    have h2τ_lt : (2 : ℝ) ^ τ < 1 + sinr P_t σ_sq h_d G_bs h_r θ_next w k := by linarith
    have hlog_gt : τ < Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ_next w k) := by
      have hpow_eq :
          (2 : ℝ) ^ Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ_next w k) =
            1 + sinr P_t σ_sq h_d G_bs h_r θ_next w k :=
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      rw [← hpow_eq] at h2τ_lt
      exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2τ_lt
    have hR_pos : 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w k := by
      rw [achievableRate_def]
      exact mul_pos hB (lt_trans hτ_pos hlog_gt)
    refine ⟨hR_pos, ?_⟩
    rw [edgeLatency_def]
    have hdiv_lt :
        (ℓ k : ℝ) / achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w k <
          t - (ℓ k : ℝ) * c k / f_e k := by
      rw [div_lt_iff₀ hR_pos, achievableRate_def]
      have hmul := mul_lt_mul_of_pos_left hlog_gt (mul_pos hB (sub_pos.mpr (ht k)))
      have hsimp : B_bw * (t - (ℓ k : ℝ) * c k / f_e k) * τ = (ℓ k : ℝ) := by
        dsimp only [τ]
        field_simp [hB.ne', (sub_pos.mpr (ht k)).ne']
      linarith
    linarith
  refine ⟨fun k => (hk_prop k).1, ?_⟩
  rw [maxEdgeLatency_def, Finset.sup'_lt_iff]
  exact fun k _ => (hk_prop k).2

/-- Convex first-order Taylor upper-bound majorizer `F_k^{up}(v, {w_k}, t, v_0)`
(`Eq. (29)`, `main.tex` lines 487–495, using the real part of the complex inner product). -/
noncomputable def scaMajorizerFun {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (v : Fin I × Fin N → ℂ) (t : ℝ) (v₀ : Fin I × Fin N → ℂ) (k : Fin K) : ℝ :=
  ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
    ((∑ j ∈ Finset.univ.erase k,
      quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
        (directChannelCoeff P_t h_d w k j) v) + σ_sq) -
    quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
      (directChannelCoeff P_t h_d w k k) v₀ -
    2 * ((star ((quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k)).conjTranspose.mulVec v₀ +
      linearCrossVec (directChannelCoeff P_t h_d w k k)
        (steeringCrossVec P_t G_bs h_r w k k))) ⬝ᵥ (v - v₀)).re

theorem scaMajorizerFun_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (v : Fin I × Fin N → ℂ) (t : ℝ) (v₀ : Fin I × Fin N → ℂ) (k : Fin K) :
    scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t v₀ k =
      ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
        ((∑ j ∈ Finset.univ.erase k,
          quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
            (directChannelCoeff P_t h_d w k j) v) + σ_sq) -
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
          (directChannelCoeff P_t h_d w k k) v₀ -
        2 * ((star ((quadChannelMatrix
          (steeringCrossVec P_t G_bs h_r w k k)).conjTranspose.mulVec v₀ +
          linearCrossVec (directChannelCoeff P_t h_d w k k)
            (steeringCrossVec P_t G_bs h_r w k k))) ⬝ᵥ (v - v₀)).re := by
  unfold scaMajorizerFun
  rfl

/-- Tangency property `F_k^{up}(v_0, {w_k}, t, v_0) = F_k(v_0, {w_k}, t)`. -/
theorem scaMajorizerFun_self_eq {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (v₀ : Fin I × Fin N → ℂ) (t : ℝ) (k : Fin K) :
    scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v₀ t v₀ k =
      scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v₀ t k := by
  rw [scaMajorizerFun_def, scaAuxFun_def, sub_self, dotProduct_zero, Complex.zero_re]
  ring

/-- Global upper-bound majorization `F_k(v, {w_k}, t) ≤ F_k^{up}(v, {w_k}, t, v_0)`
(`Eq. (29)`, `main.tex` lines 487–495). -/
theorem scaAuxFun_le_majorizer {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (v v₀ : Fin I × Fin N → ℂ) (t : ℝ) (k : Fin K) :
    scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t k ≤
      scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t v₀ k := by
  rw [scaAuxFun_def, scaMajorizerFun_def]
  set a := steeringCrossVec P_t G_bs h_r w k k
  set d := directChannelCoeff P_t h_d w k k
  suffices h_taylor :
      quadLinearSignalTerm a d v₀ +
        2 * ((star ((quadChannelMatrix a).conjTranspose.mulVec v₀ +
          linearCrossVec d a)) ⬝ᵥ (v - v₀)).re ≤
      quadLinearSignalTerm a d v by
    linarith
  rw [quadLinearSignalTerm_eq_norm_sq, quadLinearSignalTerm_eq_norm_sq]
  set z₀ : ℂ := d + (star a) ⬝ᵥ v₀
  set δ : ℂ := (star a) ⬝ᵥ (v - v₀)
  have hz : d + (star a) ⬝ᵥ v = z₀ + δ := by
    dsimp only [z₀, δ]
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hgrad :
      (star ((quadChannelMatrix a).conjTranspose.mulVec v₀ + linearCrossVec d a)) ⬝ᵥ (v - v₀) =
        star z₀ * δ := by
    rw [quadChannelMatrix_isHermitian a]
    dsimp only [z₀, δ]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.add_apply, Pi.sub_apply,
      quadChannelMatrix_apply, linearCrossVec_apply, star_add, star_sum, star_mul, star_star]
    rw [add_mul, Finset.sum_mul, Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [hz, hgrad]
  have hre : 2 * ((star z₀ * δ).re : ℂ) = star z₀ * δ + z₀ * star δ := by
    have hconj := Complex.add_conj (star z₀ * δ)
    simp only [starRingEnd_apply, star_mul, star_star] at hconj
    push_cast at hconj
    calc 2 * ((star z₀ * δ).re : ℂ) = star z₀ * δ + star δ * z₀ := hconj.symm
      _ = star z₀ * δ + z₀ * star δ := by ring
  have hcast :
      ((‖z₀ + δ‖ ^ 2 : ℝ) : ℂ) =
      ((‖z₀‖ ^ 2 + 2 * (star z₀ * δ).re + ‖δ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm (z₀ + δ), Complex.sq_norm z₀, Complex.sq_norm δ]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self, hre]
    simp only [starRingEnd_apply, map_add]
    ring
  have hnorm_expand : ‖z₀ + δ‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * (star z₀ * δ).re + ‖δ‖ ^ 2 :=
    Complex.ofReal_injective hcast
  linarith [sq_nonneg ‖δ‖]

private lemma quadLinearSignalTerm_convex {ι : Type*} [Fintype ι]
    (a_vec : ι → ℂ) (d : ℂ) (v₁ v₂ : ι → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    quadLinearSignalTerm a_vec d (a • v₁ + b • v₂) ≤
      a * quadLinearSignalTerm a_vec d v₁ + b * quadLinearSignalTerm a_vec d v₂ := by
  rw [quadLinearSignalTerm_eq_norm_sq, quadLinearSignalTerm_eq_norm_sq,
    quadLinearSignalTerm_eq_norm_sq]
  set z₁ : ℂ := d + (star a_vec) ⬝ᵥ v₁
  set z₂ : ℂ := d + (star a_vec) ⬝ᵥ v₂
  have hz : d + (star a_vec) ⬝ᵥ (a • v₁ + b • v₂) = (a : ℂ) * z₁ + (b : ℂ) * z₂ := by
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hdot :
        (star a_vec) ⬝ᵥ (a • v₁ + b • v₂) =
          (a : ℂ) * ((star a_vec) ⬝ᵥ v₁) + (b : ℂ) * ((star a_vec) ⬝ᵥ v₂) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [z₁, z₂]
    rw [hdot]
    calc d + ((a : ℂ) * ((star a_vec) ⬝ᵥ v₁) + (b : ℂ) * ((star a_vec) ⬝ᵥ v₂))
        = ((a : ℂ) + (b : ℂ)) * d +
            ((a : ℂ) * ((star a_vec) ⬝ᵥ v₁) + (b : ℂ) * ((star a_vec) ⬝ᵥ v₂)) := by
          rw [hab_c, one_mul]
      _ = (a : ℂ) * (d + (star a_vec) ⬝ᵥ v₁) + (b : ℂ) * (d + (star a_vec) ⬝ᵥ v₂) := by ring
  rw [hz]
  have htri : ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ := by
    calc ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖
        ≤ ‖(a : ℂ) * z₁‖ + ‖(b : ℂ) * z₂‖ := norm_add_le _ _
      _ = a * ‖z₁‖ + b * ‖z₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  have hsq : ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ^ 2 ≤ (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hgap :
      a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
        a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by
    linear_combination -(a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2) * hab
  have hgap_nonneg : 0 ≤ a * b * (‖z₁‖ - ‖z₂‖) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Convexity of the SCA majorizer `F_k^{up}(·, {w_k}, t, v_0)` in the phase vector `v`
(`main.tex` lines 485–495) whenever `0 < B_bw`, `0 < ℓ k`, and `t_{c,k} < t`. -/
theorem convexOn_scaMajorizerFun {K B I M N : ℕ}
    {B_bw : ℝ} (P_t σ_sq : ℝ) (hB : 0 < B_bw)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    {t : ℝ} (v₀ : Fin I × Fin N → ℂ) (k : Fin K)
    (hℓ : 0 < ℓ k) (ht : (ℓ k : ℝ) * c k / f_e k < t) :
    ConvexOn ℝ Set.univ (fun v : Fin I × Fin N → ℂ =>
      scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t v₀ k) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, scaMajorizerFun_def]
  set α := (2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1
  have hτ_pos : 0 < (ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k)) :=
    div_pos (Nat.cast_pos.mpr hℓ) (mul_pos hB (sub_pos.mpr ht))
  have hα_pos : 0 < α := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hτ_pos)
  have hsum_le :
      (∑ j ∈ Finset.univ.erase k,
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
          (directChannelCoeff P_t h_d w k j) (a • v₁ + b • v₂)) + σ_sq ≤
      a * ((∑ j ∈ Finset.univ.erase k,
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
          (directChannelCoeff P_t h_d w k j) v₁) + σ_sq) +
      b * ((∑ j ∈ Finset.univ.erase k,
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
          (directChannelCoeff P_t h_d w k j) v₂) + σ_sq) := by
    have hsum_step :
        ∑ j ∈ Finset.univ.erase k,
          quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
            (directChannelCoeff P_t h_d w k j) (a • v₁ + b • v₂) ≤
        ∑ j ∈ Finset.univ.erase k,
          (a * quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
              (directChannelCoeff P_t h_d w k j) v₁ +
            b * quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
              (directChannelCoeff P_t h_d w k j) v₂) :=
      Finset.sum_le_sum fun j _ =>
        quadLinearSignalTerm_convex _ _ v₁ v₂ ha hb hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_step
    have hσ_eq : σ_sq = a * σ_sq + b * σ_sq := by linear_combination -σ_sq * hab
    linarith
  have hfirst_le := mul_le_mul_of_nonneg_left hsum_le hα_pos.le
  set g := (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k)).conjTranspose.mulVec v₀ +
    linearCrossVec (directChannelCoeff P_t h_d w k k)
      (steeringCrossVec P_t G_bs h_r w k k)
  have hlin_eq :
      ((star g) ⬝ᵥ ((a • v₁ + b • v₂) - v₀)).re =
        a * ((star g) ⬝ᵥ (v₁ - v₀)).re + b * ((star g) ⬝ᵥ (v₂ - v₀)).re := by
    have hdiff : (a • v₁ + b • v₂) - v₀ = a • (v₁ - v₀) + b • (v₂ - v₀) := by
      ext p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
      have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      calc (a : ℂ) * v₁ p + (b : ℂ) * v₂ p - v₀ p
          = (a : ℂ) * v₁ p + (b : ℂ) * v₂ p - ((a : ℂ) + (b : ℂ)) * v₀ p := by
            rw [hab_c, one_mul]
        _ = (a : ℂ) * (v₁ p - v₀ p) + (b : ℂ) * (v₂ p - v₀ p) := by ring
    have hdot :
        (star g) ⬝ᵥ (a • (v₁ - v₀) + b • (v₂ - v₀)) =
          (a : ℂ) * ((star g) ⬝ᵥ (v₁ - v₀)) + (b : ℂ) * ((star g) ⬝ᵥ (v₂ - v₀)) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff, hdot]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  set q₀ := quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
    (directChannelCoeff P_t h_d w k k) v₀
  have hq₀_eq : q₀ = a * q₀ + b * q₀ := by linear_combination -q₀ * hab
  rw [hlin_eq]
  linarith

/-- Feasibility set of the SCA subproblem `P3.9` (`main.tex` lines 498–504). -/
def IsFeasibleP3_9 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) (v₀ : Fin I × Fin N → ℂ)
    (v : Fin I × Fin N → ℂ) (z : ℝ) : Prop :=
  IsUnitModulusVec v ∧
    ∀ k : Fin K,
      scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t v₀ k ≤ z

theorem isFeasibleP3_9_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) (v₀ : Fin I × Fin N → ℂ)
    (v : Fin I × Fin N → ℂ) (z : ℝ) :
    IsFeasibleP3_9 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v₀ v z ↔
      IsUnitModulusVec v ∧
        ∀ k : Fin K,
          scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v t v₀ k ≤ z := by
  unfold IsFeasibleP3_9
  rfl

/-- Convexity of the disk-relaxed SCA subproblem `P3.9` (`|v_n|^2 ≤ 1` in place of the
non-convex equality constraint `|v_n|^2 = 1` in `main.tex` line 502). -/
theorem isConvex_feasibleP3_9_relaxed {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    {t : ℝ} (v₀ : Fin I × Fin N → ℂ)
    (hℓ : ∀ k, 0 < ℓ k) (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k < t) :
    Convex ℝ {p : (Fin I × Fin N → ℂ) × ℝ |
      (∀ q, ‖p.1 q‖ ^ 2 ≤ 1) ∧
      ∀ k : Fin K,
        scaMajorizerFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w p.1 t v₀ k ≤ p.2} := by
  rintro ⟨v₁, z₁⟩ ⟨hdisk₁, hmaj₁⟩ ⟨v₂, z₂⟩ ⟨hdisk₂, hmaj₂⟩ a b ha hb hab
  refine ⟨fun q => ?_, fun k => ?_⟩
  · have hn₁ : ‖v₁ q‖ ≤ 1 := by nlinarith [hdisk₁ q, norm_nonneg (v₁ q)]
    have hn₂ : ‖v₂ q‖ ≤ 1 := by nlinarith [hdisk₂ q, norm_nonneg (v₂ q)]
    have hcomb : ‖(a • v₁ + b • v₂) q‖ ≤ 1 := by
      calc ‖(a • v₁ + b • v₂) q‖
          = ‖(a : ℂ) * v₁ q + (b : ℂ) * v₂ q‖ := by
            simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        _ ≤ ‖(a : ℂ) * v₁ q‖ + ‖(b : ℂ) * v₂ q‖ := norm_add_le _ _
        _ = a * ‖v₁ q‖ + b * ‖v₂ q‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hn₁ ha)
            (mul_le_mul_of_nonneg_left hn₂ hb)
        _ = 1 := by linarith
    simp only [Prod.fst_add, Prod.smul_fst]
    nlinarith [norm_nonneg ((a • v₁ + b • v₂) q)]
  · have hconv := (convexOn_scaMajorizerFun P_t σ_sq hB h_d G_bs h_r c ℓ f_e w v₀ k
      (hℓ k) (ht k)).2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hconv ⊢
    exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (hmaj₁ k) ha)
      (mul_le_mul_of_nonneg_left (hmaj₂ k) hb))

/-- Feasibility of `P3.9` (`main.tex` line 505): `(v₀, max_k F_k(v₀, {w_k}, t))` is always
feasible for `P3.9` whenever `v₀` is unit-modulus. -/
theorem p3_9_feasible_exists {K B I M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) {v₀ : Fin I × Fin N → ℂ} (hv₀ : IsUnitModulusVec v₀) :
    IsFeasibleP3_9 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v₀ v₀
      (Finset.sup' Finset.univ Finset.univ_nonempty
        (fun k => scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w v₀ t k)) := by
  rw [isFeasibleP3_9_def]
  refine ⟨hv₀, fun k => ?_⟩
  rw [scaMajorizerFun_self_eq]
  exact Finset.le_sup' _ (Finset.mem_univ k)

/-- Monotonicity of Algorithm 3 (`main.tex` lines 505–519): if `(w_curr, θ_prev)` is feasible for
`P3` at `t = maxEdgeLatency ... w_curr θ_prev`, `(θ_next, z)` is feasible for `P3.9` around
`θ_prev` with `z ≤ max_k F_k(v(θ_prev), {w_curr}, t)`, and `w_next` minimizes `P3.1` over
`P3.1`-feasible MUD matrices at `θ_next`, then `maxEdgeLatency ... w_next θ_next ≤ t`. -/
theorem alg3_sca_monotone {K B I M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    {w_curr w_next : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    {θ_prev θ_next : Fin I → Fin N → ℝ}
    (h_curr_p3 :
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev))
    (hℓ : ∀ k, 0 < ℓ k) (hfe : ∀ k, 0 < f_e k)
    (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k <
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev)
    {z : ℝ}
    (h_p3_9 : IsFeasibleP3_9 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr
      (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev)
      (irsPhaseVec θ_prev) (irsPhaseVec θ_next) z)
    (hz_le : z ≤ Finset.sup' Finset.univ Finset.univ_nonempty
      (fun k => scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr (irsPhaseVec θ_prev)
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev) k))
    (h_w_opt : ∀ w',
      IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ_next w'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' θ_next) →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_next θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' θ_next) :
    maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_next θ_next ≤
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev := by
  set t := maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_prev
  have h_curr_prop := (isFeasibleP3_def ..).mp h_curr_p3
  have hmax_zero := scaAuxFun_max_eq_zero hB hP hσ h_d G_bs h_r c ℓ f_e w_curr θ_prev
    hℓ ht (fun k => (h_curr_prop.2.2.1 k (hℓ k)).1)
  rw [isFeasibleP3_9_def] at h_p3_9
  have h_k_prop : ∀ k : Fin K,
      0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w_curr k ∧
        edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ_next w_curr k)
          (c k) (f_e k) (ℓ k) ≤ t := by
    intro k
    have h1 := scaAuxFun_le_majorizer B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr
      (irsPhaseVec θ_next) (irsPhaseVec θ_prev) t k
    have h2 := h_p3_9.2 k
    have h3 : scaAuxFun B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr (irsPhaseVec θ_next) t k ≤ 0 := by
      linarith
    exact (scaAuxFun_le_zero_iff hB hP hσ h_d G_bs h_r c ℓ f_e w_curr θ_next k
      (hℓ k) (ht k)).mp h3
  have h_theta_step :
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next ≤ t := by
    rw [maxEdgeLatency_le_iff]
    exact fun k => (h_k_prop k).2
  have h_mid_p3_1 :
      IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ_next w_curr
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next) := by
    rw [isFeasibleP3_1_def]
    refine ⟨h_curr_prop.2.1, fun k _ => ⟨(h_k_prop k).1, hfe k⟩, ?_⟩
    exact (maxEdgeLatency_le_iff ..).mp le_rfl
  exact le_trans (h_w_opt w_curr h_mid_p3_1) h_theta_step

end ScaMajorization

section AlgorithmFourConvergence

/-- **Algorithm 4 Step 2 monotonicity** (`main.tex` line 523, repaired `≤` inequality):
updating `(ℓ, f^e)` via Algorithm 1 under fixed `(W, θ)` does not increase the overall maximum
latency `g(ℓ, f^e, W, θ)`. -/
theorem alg4_step2_monotone {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    {ℓ_prev ℓ_next : Fin K → ℕ} {f_e_prev f_e_next : Fin K → ℝ}
    {w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    {θ : Fin I → Fin N → ℝ}
    (h_prev_feas : IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ_prev f_e_prev w θ)
    (h_step2_opt : ∀ ℓ' f_e',
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ' f_e' w θ →
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next w θ ≤
        maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ' f_e' w θ) :
    maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next w θ ≤
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_prev f_e_prev w θ :=
  h_step2_opt ℓ_prev f_e_prev h_prev_feas

/-- **Algorithm 4 Step 3 monotonicity** (`main.tex` line 523): updating `(W, θ)` via Algorithm 2
or Algorithm 3 under fixed `(ℓ, f^e)` does not increase the maximum edge latency
`max_{k ∈ K} D_k^e`, and because local computation latencies `D_k^l(ℓ_k)` do not depend on
`(W, θ)`, the overall maximum latency `g(ℓ, f^e, W, θ) = max(max_k D_k^l, max_k D_k^e)`
is also non-increasing. -/
theorem alg4_step3_monotone {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    {w_prev w_next : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    {θ_prev θ_next : Fin I → Fin N → ℝ}
    (h_edge_step :
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_next θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_prev θ_prev) :
    maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w_next θ_next ≤
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w_prev θ_prev := by
  rw [maxOverallLatency_eq_max_local_edge, maxOverallLatency_eq_max_local_edge,
    ← maxEdgeLatency_def, ← maxEdgeLatency_def]
  exact max_le_max le_rfl h_edge_step

/-- **Algorithm 4 outer BCD single-iteration monotonicity** (`main.tex` line 523):
`g(ℓ^{(l_4)}, f^{e(l_4)}, W^{(l_4)}, θ^{(l_4)}) ≤
 g(ℓ^{(l_4-1)}, f^{e(l_4-1)}, W^{(l_4-1)}, θ^{(l_4-1)})`. -/
theorem alg4_outer_bcd_monotone {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    {ℓ_prev ℓ_next : Fin K → ℕ} {f_e_prev f_e_next : Fin K → ℝ}
    {w_prev w_next : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    {θ_prev θ_next : Fin I → Fin N → ℝ}
    (h_prev_feas :
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ_prev f_e_prev w_prev θ_prev)
    (h_step2_opt : ∀ ℓ' f_e',
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ' f_e' w_prev θ_prev →
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next w_prev θ_prev ≤
        maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ' f_e' w_prev θ_prev)
    (h_step3_edge :
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ_next f_e_next w_next θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ_next f_e_next w_prev θ_prev) :
    maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next w_next θ_next ≤
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_prev f_e_prev w_prev θ_prev :=
  le_trans
    (alg4_step3_monotone B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next h_step3_edge)
    (alg4_step2_monotone B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e h_prev_feas h_step2_opt)

/-- **Algorithm 4 objective convergence** (`main.tex` lines 522–549): every feasible iterate
sequence produced by Algorithm 4 generates a monotonically non-increasing, non-negative
sequence of maximum latencies that converges to its infimum. -/
theorem alg4_objective_converges {K I B M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ}
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) {c f_l : Fin K → ℝ} (f_total_e : ℝ)
    (hc : ∀ k, 0 ≤ c k) (hfl : ∀ k, 0 < f_l k)
    (ℓ_seq : ℕ → Fin K → ℕ)
    (f_e_seq : ℕ → Fin K → ℝ)
    (w_seq : ℕ → Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ_seq : ℕ → Fin I → Fin N → ℝ)
    (h_feas : ∀ n,
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e (ℓ_seq n) (f_e_seq n) (w_seq n) (θ_seq n))
    (h_step2 : ∀ n ℓ' f_e',
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ' f_e' (w_seq n) (θ_seq n) →
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l
        (ℓ_seq (n + 1)) (f_e_seq (n + 1)) (w_seq n) (θ_seq n) ≤
      maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l
        ℓ' f_e' (w_seq n) (θ_seq n))
    (h_step3_edge : ∀ n,
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c (ℓ_seq (n + 1)) (f_e_seq (n + 1))
        (w_seq (n + 1)) (θ_seq (n + 1)) ≤
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c (ℓ_seq (n + 1)) (f_e_seq (n + 1))
        (w_seq n) (θ_seq n)) :
    Filter.Tendsto
      (fun n => maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l
        (ℓ_seq n) (f_e_seq n) (w_seq n) (θ_seq n))
      Filter.atTop
      (nhds (⨅ n, maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l
        (ℓ_seq n) (f_e_seq n) (w_seq n) (θ_seq n))) := by
  have h_anti : Antitone (fun n => maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l
      (ℓ_seq n) (f_e_seq n) (w_seq n) (θ_seq n)) :=
    antitone_nat_of_succ_le fun n =>
      alg4_outer_bcd_monotone B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e
        (h_feas n) (h_step2 n) (h_step3_edge n)
  have h_bdd : BddBelow (Set.range (fun n => maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l
      (ℓ_seq n) (f_e_seq n) (w_seq n) (θ_seq n))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact maxOverallLatency_nonneg B_bw P_t σ_sq h_d G_bs h_r L hc hfl
      ((isFeasibleP0_def ..).mp (h_feas n)).2.1 (f_e_seq n) (w_seq n) (θ_seq n)
  exact tendsto_atTop_ciInf h_anti h_bdd

end AlgorithmFourConvergence

end Papers.arxiv_2206_04205
