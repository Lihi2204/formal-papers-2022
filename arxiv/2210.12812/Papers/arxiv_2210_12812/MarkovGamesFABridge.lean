module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v2, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesConv

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Inner-Loop Function-Approximation Bridge for Markov Games

Heterogeneous action-space range bounds, shifted half-width stepsize admissibility, uniform
inner-loop FA ONPG convergence, and empty active-action reductions supporting two-timescale FA ONPG
for Markov games in Appendix E.2 of Pattathil, Zhang, and Ozdaglar, *Symmetric (Optimistic) Natural
Policy Gradient for Multi-agent Learning with Parameter Convergence* (`arXiv:2210.12812v2`).

## Main declarations

* `entrRegMatrixValue_mem_Icc_het`: regularized matrix-game value sandwich for heterogeneous finite
  action spaces `A, B`.
* `mgHetShift_bounds`, `mgONPGStepsize_valid_shift`, `mgQMat_mem_shifted_box`: asymmetric
  entropy-shift interval bounds and stepsize admissibility for `mgONPGStepsize`.
* `fa_inner_value_and_param_uniform_bound`: uniform inner-loop value, KL, and `ℓ²` parameter
  convergence guarantees for `onpgFAIter` over any stage matrix in a bounded half-width box.
* `logLinearPolicy_empty`, `mgFAProjQ_empty_spec`: exact uniform-policy collapse when active action
  sets are empty.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff l2Dist l2Dist_nonneg)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

section InnerFABridge

/-- Upper fixed-point comparison for monotone contracting operators on `S → ℝ`. -/
theorem mgFixedPoint_le_of_mono {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)} {k : ℝ≥0}
    (hf : ContractingWith k T) (hmono : Monotone T) {V : S → ℝ} (hV : T V ≤ V) (s : S) :
    hf.fixedPoint T s ≤ V s :=
  le_of_tendsto' ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V)) fun n ↦
    (Nat.rec le_rfl (fun m ih ↦ Function.iterate_succ_apply' T m V ▸ (hmono ih).trans hV) n :
      T^[n] V ≤ V) s

/-- Lower fixed-point comparison for monotone contracting operators on `S → ℝ`. -/
theorem mgLe_fixedPoint_of_mono {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)} {k : ℝ≥0}
    (hf : ContractingWith k T) (hmono : Monotone T) {V : S → ℝ} (hV : V ≤ T V) (s : S) :
    V s ≤ hf.fixedPoint T s :=
  ge_of_tendsto' ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V)) fun n ↦
    (Nat.rec le_rfl (fun m ih ↦ Function.iterate_succ_apply' T m V ▸ hV.trans (hmono ih)) n :
      V ≤ T^[n] V) s

private lemma entrReg_saddle_val_eq_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixPayoff Q τ (entrRegMatrixSaddle Q τ).1 (entrRegMatrixSaddle Q τ).2 =
      entrRegMatrixValue Q τ := by
  rw [entrRegMatrixPayoff_eq_regMatrixPayoff, entrRegMatrixSaddle_def, entrRegMatrixValue_def]
  exact regMatrixSaddle_payoff_eq_regMatrixValue hτ Q continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn
    (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
    (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)

private lemma matrixPayoff_mem_Icc {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) {m M : ℝ} (hm : ∀ a b, m ≤ Q a b) (hM : ∀ a b, Q a b ≤ M)
    {p : A → ℝ} {q : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    m ≤ matrixPayoff Q p q ∧ matrixPayoff Q p q ≤ M := by
  rw [matrixPayoff_def]
  constructor
  · calc m = ∑ a, ∑ b, p a * m * q b := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one,
            mul_one, one_mul]
      _ ≤ ∑ a, ∑ b, p a * Q a b * q b := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm a b) (hp.nonneg a))
            (hq.nonneg b)
  · calc ∑ a, ∑ b, p a * Q a b * q b ≤ ∑ a, ∑ b, p a * M * q b :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM a b) (hp.nonneg a))
              (hq.nonneg b)
      _ = M := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one,
            mul_one, one_mul]

/-- Entropy-regularized matrix game value range for arbitrary finite nonempty action spaces
`A, B`: `m + τ (log |B| - log |A|) ≤ val(Q, τ) ≤ M + τ (log |B| - log |A|)`. -/
theorem entrRegMatrixValue_mem_Icc_het {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {τ m M : ℝ} (hτ : 0 ≤ τ)
    (hm : ∀ a b, m ≤ Q a b) (hM : ∀ a b, Q a b ≤ M) :
    m + τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A)) ≤ entrRegMatrixValue Q τ ∧
      entrRegMatrixValue Q τ ≤
        M + τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A)) := by
  let uA : A → ℝ := fun _ ↦ (Fintype.card A : ℝ)⁻¹
  let uB : B → ℝ := fun _ ↦ (Fintype.card B : ℝ)⁻¹
  have huA : IsProbDist uA := GameTheory.isProbDist_uniform
  have huB : IsProbDist uB := GameTheory.isProbDist_uniform
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec Q hτ
  rw [← entrReg_saddle_val_eq_loc Q hτ]
  have hlo := hs _ hg uB huB
  have hhi := hs uA huA _ hh
  have hm_lo := (matrixPayoff_mem_Icc Q hm hM hg huB).1
  have hM_hi := (matrixPayoff_mem_Icc Q hm hM huA hh).2
  have hHA : shannonEntropy (entrRegMatrixSaddle Q τ).1 ≤ Real.log (Fintype.card A) :=
    shannonEntropy_le_log_card hg
  have hHB : shannonEntropy (entrRegMatrixSaddle Q τ).2 ≤ Real.log (Fintype.card B) :=
    shannonEntropy_le_log_card hh
  have hHuA : shannonEntropy uA = Real.log (Fintype.card A) := shannonEntropy_uniform
  have hHuB : shannonEntropy uB = Real.log (Fintype.card B) := shannonEntropy_uniform
  simp only [entrRegMatrixPayoff_def] at hlo hhi ⊢
  constructor
  · rw [hHuB] at hlo; nlinarith only [hτ, hlo, hm_lo, hHA]
  · rw [hHuA] at hhi; nlinarith only [hτ, hhi, hM_hi, hHB]

private lemma mgExpDecay_of_ge_log {α B ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hB : 0 ≤ B) (hε : 0 < ε) {k : ℕ}
    (hk : (1 / α) * Real.log (max 1 (B / ε)) ≤ (k : ℝ)) :
    (1 - α) ^ k * B ≤ ε := by
  have h1m : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
  have hpow : (1 - α) ^ k ≤ Real.exp (-(α * (k : ℝ))) := by
    calc (1 - α) ^ k ≤ Real.exp (-α) ^ k := pow_le_pow_left₀ (by linarith) h1m k
      _ = Real.exp ((k : ℝ) * (-α)) := (Real.exp_nat_mul (-α) k).symm
      _ = Real.exp (-(α * (k : ℝ))) := by ring_nf
  have hlog : Real.log (max 1 (B / ε)) ≤ α * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk hα0.le
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hmul
    exact hmul
  have hexp : max 1 (B / ε) ≤ Real.exp (α * (k : ℝ)) := by
    have hpos : (0 : ℝ) < max 1 (B / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog
  have hBe : B ≤ Real.exp (α * (k : ℝ)) * ε :=
    (div_le_iff₀ hε).mp ((le_max_right _ _).trans hexp)
  have hprod : Real.exp (-(α * (k : ℝ))) * B ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hBe (Real.exp_pos (-(α * (k : ℝ)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    exact h1
  exact (mul_le_mul_of_nonneg_right hpow hB).trans hprod

/-- Ceiling plus one upper bound `(Nat.ceil x + 1 : ℝ) ≤ x + 2` for `x ≥ 0`. -/
theorem mgNatCeil_add_one_le {x : ℝ} (hx : 0 ≤ x) :
    ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ x + 2 := by
  push_cast; linarith [Nat.ceil_lt_add_one hx]

/-- Unpacks `Nat.ceil x + 1 ≤ t` into `1 ≤ t` and `x ≤ (t - 1 : ℝ)`. -/
theorem mgGe_of_ge_nat_ceil_add_one {x : ℝ} {t : ℕ} (ht : Nat.ceil x + 1 ≤ t) :
    1 ≤ t ∧ x ≤ ((t - 1 : ℕ) : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  have hsub : Nat.ceil x ≤ t - 1 := by omega
  refine ⟨ht1, (Nat.le_ceil x).trans (by exact_mod_cast hsub)⟩

/-- Extracts `B * √r ≤ ε` from `r * B² ≤ ε²` under nonnegativity. -/
theorem mgSqrt_mul_le_of_sq {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hsq : r * B ^ 2 ≤ ε ^ 2) : B * Real.sqrt r ≤ ε := by
  have h : (B * Real.sqrt r) ^ 2 ≤ ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hr]; linarith
  have hs := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (mul_nonneg hB (Real.sqrt_nonneg _)), Real.sqrt_sq hε] at hs

/-- Exponential decay `(1 - η τ / 2)^k * B ≤ ε` from the left branch of `max 1 (max (B/ε) R₂)`. -/
theorem mgDecay_of_ge_max_log_left {η τ B ε R₂ : ℝ} (hητ0 : 0 < η * τ)
    (hητ1 : η * τ / 2 ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) {k : ℕ}
    (hk : (2 / (η * τ)) * Real.log (max 1 (max (B / ε) R₂)) ≤ (k : ℝ)) :
    (1 - η * τ / 2) ^ k * B ≤ ε := by
  refine mgExpDecay_of_ge_log (half_pos hητ0) hητ1 hB hε ?_
  have hlog : Real.log (max 1 (B / ε)) ≤ Real.log (max 1 (max (B / ε) R₂)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
  calc (1 / (η * τ / 2)) * Real.log (max 1 (B / ε))
      = (2 / (η * τ)) * Real.log (max 1 (B / ε)) := by ring
    _ ≤ (2 / (η * τ)) * Real.log (max 1 (max (B / ε) R₂)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (k : ℝ) := hk

/-- Exponential decay `(1 - η τ / 2)^k * B ≤ ε` from the right branch of `max 1 (max R₁ (B/ε))`. -/
theorem mgDecay_of_ge_max_log_right {η τ B ε R₁ : ℝ} (hητ0 : 0 < η * τ)
    (hητ1 : η * τ / 2 ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) {k : ℕ}
    (hk : (2 / (η * τ)) * Real.log (max 1 (max R₁ (B / ε))) ≤ (k : ℝ)) :
    (1 - η * τ / 2) ^ k * B ≤ ε := by
  refine mgExpDecay_of_ge_log (half_pos hητ0) hητ1 hB hε ?_
  have hlog : Real.log (max 1 (B / ε)) ≤ Real.log (max 1 (max R₁ (B / ε))) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
  calc (1 / (η * τ / 2)) * Real.log (max 1 (B / ε))
      = (2 / (η * τ)) * Real.log (max 1 (B / ε)) := by ring
    _ ≤ (2 / (η * τ)) * Real.log (max 1 (max R₁ (B / ε))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (k : ℝ) := hk

/-- Outer-loop Q-error bound `err ≤ ε_Q` from `err ≤ γ^t_out * U_opt + γ * ε_v / (1 - γ)`. -/
theorem mgQErr_le_of_iter_bound {γ U_opt ε_Q ε_v err : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hU : 0 ≤ U_opt) (hεQ : 0 < ε_Q) (hεv0 : 0 < ε_v) (hεv : ε_v ≤ (1 - γ) * ε_Q / 2)
    {t_out : ℕ} (ht : (1 / (1 - γ)) * Real.log (max 1 (2 * U_opt / ε_Q)) ≤ (t_out : ℝ))
    (herr : err ≤ γ ^ t_out * U_opt + γ * ε_v / (1 - γ)) : err ≤ ε_Q := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hγ_dec : γ ^ t_out * U_opt ≤ ε_Q / 2 := by
    have hrew : U_opt / (ε_Q / 2) = 2 * U_opt / ε_Q := by field_simp [hεQ.ne']
    have h := mgExpDecay_of_ge_log h1γ (by linarith only [hγ0]) hU (half_pos hεQ)
      (k := t_out) (by rw [hrew]; exact ht)
    simpa [sub_sub_cancel] using h
  have hεv_term : γ * ε_v / (1 - γ) ≤ ε_Q / 2 := by
    have h2 : γ * ε_v ≤ 1 * ((1 - γ) * ε_Q / 2) := mul_le_mul hγ1.le hεv hεv0.le zero_le_one
    exact (div_le_iff₀ h1γ).mpr (by linarith only [h2])
  linarith only [herr, hγ_dec, hεv_term]

/-- Exploitability budget arithmetic under `τ ≤ (1 - γ) * ε / (4 * logn)`. -/
theorem mgUnregEps_budget_le {γ τ logn ε : ℝ} (h1γ : 0 < 1 - γ) (hlog : 0 < logn)
    (hτ : τ ≤ (1 - γ) * ε / (4 * logn)) :
    (2 * ((1 - γ) ^ 2 * ε / 6) + (1 - γ) ^ 2 * ε / 6) / (1 - γ) ^ 2 +
        τ * (logn + logn) / (1 - γ) ≤ ε ∧
      ((1 - γ) ^ 2 * ε / 6 + 2 * ((1 - γ) ^ 2 * ε / 6)) / (1 - γ) ^ 2 +
        τ * (logn + logn) / (1 - γ) ≤ ε := by
  have hp1 : (2 * ((1 - γ) ^ 2 * ε / 6) + (1 - γ) ^ 2 * ε / 6) / (1 - γ) ^ 2 = ε / 2 := by
    field_simp [h1γ.ne']; ring
  have hp1' : ((1 - γ) ^ 2 * ε / 6 + 2 * ((1 - γ) ^ 2 * ε / 6)) / (1 - γ) ^ 2 = ε / 2 := by
    field_simp [h1γ.ne']; ring
  have hp2 : τ * (logn + logn) / (1 - γ) ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ logn + logn)
    exact (div_le_div_of_nonneg_right h1 h1γ.le).trans_eq
      (by field_simp [h1γ.ne', hlog.ne']; ring)
  exact ⟨by linarith only [hp1, hp2], by linarith only [hp1', hp2]⟩

private lemma lyapunov_C_div_le_fa {η τ K K' kl L : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hητ : η * τ ≤ 1 / 2) (hK : 0 ≤ K) (hKK' : K ≤ K') (hkl0 : 0 ≤ kl) (hklL : kl ≤ L) :
    2 * ((1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K * kl)) / (η * τ) ≤
      16 * K' * L / τ ^ 2 := by
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hfac : 1 + (1 - η * τ) ^ 2 / (η * τ) ≤ 2 / (η * τ) := by
    have h1 : (1 - η * τ) ^ 2 ≤ 1 := by nlinarith only [hητ_pos, hητ]
    have h2 : (1 : ℝ) ≤ 1 / (η * τ) := (le_div_iff₀ hητ_pos).mpr (by linarith only [hητ])
    have h3 := div_le_div_of_nonneg_right h1 hητ_pos.le
    linarith only [h2, h3, show 1 / (η * τ) + 1 / (η * τ) = 2 / (η * τ) by ring]
  have hK' : 0 ≤ K' := hK.trans hKK'
  have hprod : 4 * η ^ 2 * K * kl ≤ 4 * η ^ 2 * K' * L :=
    mul_le_mul (mul_le_mul_of_nonneg_left hKK' (by positivity)) hklL hkl0 (by positivity)
  have h1 := mul_le_mul hfac hprod (by positivity) (by positivity)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
    hητ_pos.le).trans_eq (by field_simp [hη.ne', hτ.ne']; ring)

/-- Sensitivity-constant calibration bounding the `Q`-approximation term in the FA parameter
error decomposition by `ε² / (2 * D_card)`. -/
theorem mgSens_term_le_fa {D_card n U_opt τ F ε : ℝ} (hD1 : 1 ≤ D_card) (hn1 : 1 ≤ n)
    (hU0 : 0 ≤ U_opt) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hF1 : 1 ≤ F) (hε : 0 < ε) :
    let M_sens := 3 * D_card * n * F / τ * (1 + 2 * n * U_opt / τ)
    let ε_Q := ε / M_sens
    1 ≤ M_sens ∧
      (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * (n ^ 2 * U_opt ^ 2)) * (n ^ 2 * ε_Q ^ 2) ≤
        ε ^ 2 / (2 * D_card) := by
  intro M_sens ε_Q
  have hMs1 : 1 ≤ M_sens := by
    have h1 : 1 ≤ 3 * D_card * n * F / τ := by
      rw [le_div_iff₀ hτ0]
      nlinarith only [hD1, hn1, hF1, hτ1, mul_le_mul hD1 hn1 zero_le_one (by linarith only [hD1])]
    have h2 : 1 ≤ 1 + 2 * n * U_opt / τ := le_add_of_nonneg_right (by positivity)
    dsimp only [M_sens]; nlinarith only [h1, h2]
  have hMs_pos : 0 < M_sens := lt_of_lt_of_le zero_lt_one hMs1
  refine ⟨hMs1, ?_⟩
  have hfac : 1 + (2 * n * U_opt / τ) ^ 2 ≤ (1 + 2 * n * U_opt / τ) ^ 2 := by
    have hnn : 0 ≤ 2 * n * U_opt / τ := by positivity
    nlinarith only [hnn]
  have hL_eq : F + (4 / τ ^ 2) * F * (n ^ 2 * U_opt ^ 2) =
      F * (1 + (2 * n * U_opt / τ) ^ 2) := by field_simp [hτ0.ne']; ring
  have h89 : 8 * D_card * F ≤ 9 * D_card ^ 2 * F ^ 2 := by
    have hDF : 1 ≤ D_card * F := by nlinarith only [hD1, hF1]
    nlinarith only [hDF]
  have hM2 : 2 * D_card * ((4 / τ ^ 2) * (F * (1 + (2 * n * U_opt / τ) ^ 2)) * n ^ 2) ≤
      M_sens ^ 2 := by
    have h1 := mul_le_mul h89 hfac (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n / τ) ^ 2)
    have hLHS : 2 * D_card * ((4 / τ ^ 2) * (F * (1 + (2 * n * U_opt / τ) ^ 2)) * n ^ 2) =
        8 * D_card * F * (1 + (2 * n * U_opt / τ) ^ 2) * (n / τ) ^ 2 := by
      field_simp [hτ0.ne']; ring
    have hRHS : M_sens ^ 2 =
        9 * D_card ^ 2 * F ^ 2 * (1 + 2 * n * U_opt / τ) ^ 2 * (n / τ) ^ 2 := by
      dsimp only [M_sens]; field_simp [hτ0.ne']; ring
    linarith only [h2, hLHS, hRHS]
  rw [hL_eq, le_div_iff₀ (by positivity : 0 < 2 * D_card)]
  have hmul := mul_le_mul_of_nonneg_right hM2 (sq_nonneg ε_Q)
  have hR : M_sens ^ 2 * ε_Q ^ 2 = ε ^ 2 := by dsimp only [ε_Q]; field_simp [hMs_pos.ne']
  linarith only [hmul, hR]

/-- Shifted entropy interval bounds for unequal action cardinalities `|A| ≤ n` and `|B| ≤ n`. -/
theorem mgHetShift_bounds {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {γ τ : ℝ} (hγ1 : γ < 1) (hτ0 : 0 ≤ τ) (n : ℕ)
    (hAn : Fintype.card A ≤ n) (hBn : Fintype.card B ≤ n) :
    let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
    let shift := shiftAB / (1 - γ)
    let a0 := min 0 shift
    let b0 := max 0 shift
    a0 ≤ 0 ∧ 0 ≤ b0 ∧ -((τ * Real.log (n : ℝ)) / (1 - γ)) ≤ a0 ∧
      b0 ≤ (τ * Real.log (n : ℝ)) / (1 - γ) ∧
      a0 ≤ γ * a0 + shiftAB ∧ γ * b0 + shiftAB ≤ b0 ∧
      b0 - a0 ≤ (τ * Real.log (n : ℝ)) / (1 - γ) := by
  intro shiftAB shift a0 b0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hA1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hB1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) := Real.log_nonneg hA1
  have hlogB_nn : 0 ≤ Real.log (Fintype.card B) := Real.log_nonneg hB1
  have hlogA_le : Real.log (Fintype.card A) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hAn)
  have hlogB_le : Real.log (Fintype.card B) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hBn)
  have habs_sAB : |shiftAB| ≤ τ * Real.log (n : ℝ) := by
    have hdiff : |Real.log (Fintype.card B) - Real.log (Fintype.card A)| ≤ Real.log (n : ℝ) :=
      abs_le.mpr ⟨by linarith only [hlogB_nn, hlogA_le], by linarith only [hlogA_nn, hlogB_le]⟩
    simpa only [shiftAB, abs_mul, abs_of_nonneg hτ0] using
      mul_le_mul_of_nonneg_left hdiff hτ0
  have habs_s : |shift| ≤ (τ * Real.log (n : ℝ)) / (1 - γ) := by
    dsimp only [shift]
    rw [abs_div, abs_of_pos h1γ]
    exact div_le_div_of_nonneg_right habs_sAB h1γ.le
  have hlo : -((τ * Real.log (n : ℝ)) / (1 - γ)) ≤ shift := (abs_le.mp habs_s).1
  have hhi : shift ≤ (τ * Real.log (n : ℝ)) / (1 - γ) := (abs_le.mp habs_s).2
  have ha0 : a0 ≤ 0 := min_le_left _ _
  have hb0 : 0 ≤ b0 := le_max_left _ _
  have h_eq : (1 - γ) * shift = shiftAB := by dsimp only [shift]; field_simp [h1γ.ne']
  have ha_step : a0 ≤ γ * a0 + shiftAB := by
    rcases le_total 0 shift with hs | hs
    · rw [show a0 = 0 from min_eq_left hs, mul_zero, zero_add]
      have : 0 ≤ shiftAB := by
        have := mul_nonneg h1γ.le hs; linarith only [this, h_eq]
      exact this
    · rw [show a0 = shift from min_eq_right hs]
      linarith only [h_eq]
  have hb_step : γ * b0 + shiftAB ≤ b0 := by
    rcases le_total 0 shift with hs | hs
    · rw [show b0 = shift from max_eq_right hs]
      linarith only [h_eq]
    · rw [show b0 = 0 from max_eq_left hs, mul_zero, zero_add]
      have : shiftAB ≤ 0 := by nlinarith only [h1γ, hs, h_eq]
      exact this
  have hdiff_ab : b0 - a0 ≤ (τ * Real.log (n : ℝ)) / (1 - γ) := by
    rcases le_total 0 shift with hs | hs
    · rw [show a0 = 0 from min_eq_left hs, show b0 = shift from max_eq_right hs, sub_zero]
      exact hhi
    · rw [show a0 = shift from min_eq_right hs, show b0 = 0 from max_eq_left hs, zero_sub]
      linarith only [hlo]
  exact ⟨ha0, hb0,
    le_min (neg_nonpos.mpr (div_nonneg (mul_nonneg hτ0 (hlogA_nn.trans hlogA_le)) h1γ.le)) hlo,
    max_le (by positivity) hhi, ha_step, hb_step, hdiff_ab⟩

/-- Pointwise shifted heterogeneous Q-box preservation: if at every next state `s'`,
`V s' ∈ [G.γ * a0_lo - δ + shift_lo - ε_v, 1 / (1 - G.γ) + G.γ * b0_hi + δ + shift_hi + ε_v]`,
where `a0_lo ≤ G.γ * a0_lo + shift_lo` and `G.γ * b0_hi + shift_hi ≤ b0_hi` and
`ε_v ≤ (1 - G.γ) * δ`, then `mgQMat G V s a b ∈ [G.γ * a0_lo - δ, 1 / (1 - G.γ) + G.γ * b0_hi + δ]`.
-/
theorem mgQMat_mem_shifted_box {S A B : Type*} [Fintype S]
    (G : ZeroSumMarkovGame S A B) {V : S → ℝ} {a0_lo b0_hi shift_lo shift_hi δ ε_v : ℝ}
    (hεv0 : 0 ≤ ε_v) (hεv_le : ε_v ≤ (1 - G.γ) * δ)
    (ha_step : a0_lo ≤ G.γ * a0_lo + shift_lo) (hb_step : G.γ * b0_hi + shift_hi ≤ b0_hi)
    (hV : ∀ s', G.γ * a0_lo - δ + shift_lo - ε_v ≤ V s' ∧
      V s' ≤ 1 / (1 - G.γ) + G.γ * b0_hi + δ + shift_hi + ε_v)
    (s : S) (a : A) (b : B) :
    G.γ * a0_lo - δ ≤ mgQMat G V s a b ∧
      mgQMat G V s a b ≤ 1 / (1 - G.γ) + G.γ * b0_hi + δ := by
  have h1γ := G.one_sub_gamma_pos
  have hγ_nn := G.hγ_nonneg
  have hsum_lo : G.γ * a0_lo - δ + shift_lo - ε_v ≤
      ∑ s' : S, (G.trans s a b s').toReal * V s' :=
    calc G.γ * a0_lo - δ + shift_lo - ε_v
        = ∑ s' : S, (G.trans s a b s').toReal * (G.γ * a0_lo - δ + shift_lo - ε_v) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ s' : S, (G.trans s a b s').toReal * V s' := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hV s').1 ENNReal.toReal_nonneg
  have hsum_hi : ∑ s' : S, (G.trans s a b s').toReal * V s' ≤
      1 / (1 - G.γ) + G.γ * b0_hi + δ + shift_hi + ε_v :=
    calc ∑ s' : S, (G.trans s a b s').toReal * V s'
        ≤ ∑ s' : S, (G.trans s a b s').toReal *
            (1 / (1 - G.γ) + G.γ * b0_hi + δ + shift_hi + ε_v) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s').2 ENNReal.toReal_nonneg
      _ = 1 / (1 - G.γ) + G.γ * b0_hi + δ + shift_hi + ε_v := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hγ_prod : G.γ * ε_v ≤ (1 - G.γ) * δ := by
    nlinarith only [G.hγ_lt_one, hεv0, hεv_le]
  have hγ_a : 0 ≤ G.γ * (G.γ * a0_lo + shift_lo - a0_lo) :=
    mul_nonneg hγ_nn (by linarith only [ha_step])
  have hγ_b : G.γ * (G.γ * b0_hi + shift_hi - b0_hi) ≤ 0 := by
    nlinarith only [hγ_nn, hb_step]
  have h1_id : 1 + G.γ * (1 / (1 - G.γ)) = 1 / (1 - G.γ) := by field_simp [h1γ.ne']; ring
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo hγ_nn
  have hmul_hi := mul_le_mul_of_nonneg_left hsum_hi hγ_nn
  rw [mgQMat_apply]
  exact ⟨by linarith only [G.reward_nonneg s a b, hmul_lo, hγ_prod, hγ_a],
    by linarith only [G.reward_le_one s a b, hmul_hi, hγ_prod, hγ_b, h1_id]⟩

/-- Exact stepsize admissibility for `mgONPGStepsize γ τ n` under the shifted half-width
`M_half = 1 / (2 * (1 - γ)) + (γ / 2) * (τ * log n / (1 - γ)) + δ` for `0 ≤ γ < 1`,
`0 < τ ≤ 1`, `1 ≤ n`, and `0 ≤ δ ≤ τ / 2` (covers unequal action counts `|A| ≠ |B|`). -/
theorem mgONPGStepsize_valid_shift {γ τ δ : ℝ} {n : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ τ / 2) :
    let M_half := 1 / (2 * (1 - γ)) + (γ / 2) * (τ * Real.log (n : ℝ) / (1 - γ)) + δ
    let η := mgONPGStepsize γ τ n
    0 < η ∧ 2 * η * (τ + M_half) ≤ 1 ∧ 4 * η * M_half ≤ 1 := by
  intro M_half η
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hD : 0 < 1 + τ * (Real.log (n : ℝ) + 1 - γ) := by nlinarith
  have hη : 0 < η := mgONPGStepsize_pos hγ1 hτ0.le hn
  refine ⟨hη, ?_, ?_⟩
  · have h1 : 2 * η * (τ + M_half) = (1 / 2 + (γ / 2) * τ * Real.log (n : ℝ) +
        (1 - γ) * (τ + δ)) / (1 + τ * (Real.log (n : ℝ) + 1 - γ)) := by
      dsimp only [η, M_half]; rw [mgONPGStepsize_def]; field_simp [h1γ.ne', hD.ne']; ring
    rw [h1, div_le_one hD]
    have hτlog : (γ / 2) * τ * Real.log (n : ℝ) ≤ τ * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hτ0.le (by linarith only [hγ1])) hlog
    have hτ1γ : τ * (1 - γ) ≤ 1 := by nlinarith only [hτ0, hτ1, hγ0, hγ1]
    nlinarith only [h1γ, hτ0, hτ1, hδ1, hτlog, hτ1γ]
  · have h2 : 4 * η * M_half = (1 + γ * τ * Real.log (n : ℝ) + 2 * (1 - γ) * δ) /
        (1 + τ * (Real.log (n : ℝ) + 1 - γ)) := by
      dsimp only [η, M_half]; rw [mgONPGStepsize_def]; field_simp [h1γ.ne', hD.ne']; ring
    rw [h2, div_le_one hD]
    have hτlog : γ * τ * Real.log (n : ℝ) ≤ τ * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hτ0.le hγ1.le) hlog
    nlinarith only [h1γ, hδ1, hτlog]

/-- When `R` is empty, `psiMatrix D R` is the identity matrix. -/
theorem psiMatrix_eq_one_of_isEmpty {D R : Type*} [Finite D] [Fintype R] [DecidableEq D]
    [IsEmpty R] : psiMatrix D R = (1 : Matrix (D ⊕ R) (D ⊕ R) ℝ) := by
  classical
  cases nonempty_fintype D
  ext a b
  rcases a with i | r
  · rcases b with j | r'
    · have hrow : (psiMatrix D R *ᵥ Pi.single (Sum.inl j : D ⊕ R) (1 : ℝ)) (Sum.inl i) =
          psiMatrix D R (Sum.inl i) (Sum.inl j) := by
        rw [Matrix.mulVec_single]; simp [Matrix.col_apply]
      rw [← hrow, psiMatrix_mulVec_inl, Pi.single_apply, Matrix.one_apply]
    · exact IsEmpty.elim ‹IsEmpty R› r'
  · exact IsEmpty.elim ‹IsEmpty R› r

/-- Every row of `psiMatrix D R` is a probability distribution whenever `D ⊕ R` is nonempty. -/
theorem isProbDist_psiMatrix_row_gen {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D]
    (a : D ⊕ R) : IsProbDist (psiMatrix D R a) := by
  classical
  by_cases hR : Nonempty R
  · exact isProbDist_psiMatrix_row a
  · have : IsEmpty R := not_nonempty_iff.mp hR
    rw [psiMatrix_eq_one_of_isEmpty]
    exact isProbDist_iff.mpr ⟨fun b ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num,
      by simp [Matrix.one_apply]⟩

/-- `psiMatrix D R` fixes every distribution `μ ∈ tildeDelta D R`, including `IsEmpty R`. -/
theorem psiMatrix_mulVec_of_mem_tildeDelta_gen {D R : Type*} [Fintype D] [Fintype R]
    [DecidableEq D] {μ : D ⊕ R → ℝ} (hμ : μ ∈ tildeDelta D R) : psiMatrix D R *ᵥ μ = μ := by
  by_cases hR : Nonempty R
  · exact psiMatrix_mulVec_of_mem_tildeDelta hμ
  · have : IsEmpty R := not_nonempty_iff.mp hR
    rw [psiMatrix_eq_one_of_isEmpty, Matrix.one_mulVec]

/-- Applying `psiMatrix D R` maps any probability distribution into `tildeDelta D R`, including
`IsEmpty R`. -/
theorem psiMatrix_mulVec_mem_tildeDelta_gen {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D]
    {p : D ⊕ R → ℝ} (hp : IsProbDist p) : psiMatrix D R *ᵥ p ∈ tildeDelta D R := by
  by_cases hR : Nonempty R
  · exact psiMatrix_mulVec_mem_tildeDelta hp
  · have : IsEmpty R := not_nonempty_iff.mp hR
    rw [psiMatrix_eq_one_of_isEmpty, Matrix.one_mulVec]
    exact ⟨hp, fun r₁ _ ↦ IsEmpty.elim ‹IsEmpty R› r₁⟩

/-- Every log-linear policy lies in `tildeDeltaPos D R` whenever `D ⊕ R` is nonempty. -/
theorem logLinearPolicy_mem_tildeDeltaPos_gen {D R : Type*} [Fintype D] [Fintype R]
    [Nonempty (D ⊕ R)] (M : Matrix D D ℝ) (θ : D → ℝ) :
    logLinearPolicy (R := R) M θ ∈ tildeDeltaPos D R := by
  by_cases hR : Nonempty R
  · exact logLinearPolicy_mem_tildeDeltaPos M θ
  · have : IsEmpty R := not_nonempty_iff.mp hR
    rw [logLinearPolicy_def]
    exact ⟨⟨isProbDist_softmax _, fun r₁ _ ↦ IsEmpty.elim ‹IsEmpty R› r₁⟩, softmax_pos _⟩

/-- Entrywise monotonicity of `mgFAProjQ` without requiring `[Nonempty R₁] [Nonempty R₂]`. -/
theorem mgFAProjQ_mono_gen {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    {Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ} (hQ : ∀ a b, Q₁ a b ≤ Q₂ a b)
    (a : D₁ ⊕ R₁) (b : D₂ ⊕ R₂) : mgFAProjQ Q₁ a b ≤ mgFAProjQ Q₂ a b := by
  have heq : ∀ Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ, mgFAProjQ Q a b =
      ∑ a', ∑ b', psiMatrix D₁ R₁ a a' * Q a' b' * psiMatrix D₂ R₂ b b' := fun Q ↦ by
    rw [mgFAProjQ_def, psiMatrix_transpose]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hsym : psiMatrix D₂ R₂ b' b = psiMatrix D₂ R₂ b b' := by
      simpa using congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) b'
    rw [hsym]
  rw [heq Q₁, heq Q₂]
  exact Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hQ a' b') ((isProbDist_psiMatrix_row_gen a).nonneg a'))
    ((isProbDist_psiMatrix_row_gen b).nonneg b')

/-- Range preservation of `mgFAProjQ` without requiring `[Nonempty R₁] [Nonempty R₂]`. -/
theorem mgFAProjQ_mem_Icc_gen {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    {Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ} {m M : ℝ}
    (hm : ∀ a b, m ≤ Q a b) (hM : ∀ a b, Q a b ≤ M) (a : D₁ ⊕ R₁) (b : D₂ ⊕ R₂) :
    m ≤ mgFAProjQ Q a b ∧ mgFAProjQ Q a b ≤ M := by
  have hc : ∀ c : ℝ, mgFAProjQ (Matrix.of fun _ _ ↦ c) a b = c := fun c ↦ by
    rw [mgFAProjQ_def, psiMatrix_transpose]
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hs : (∑ a', ∑ b', psiMatrix D₁ R₁ a a' * c * psiMatrix D₂ R₂ b' b) =
        ∑ a', ∑ b', psiMatrix D₁ R₁ a a' * c * psiMatrix D₂ R₂ b b' := by
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      have hsym : psiMatrix D₂ R₂ b' b = psiMatrix D₂ R₂ b b' := by
        simpa using congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) b'
      rw [hsym]
    rw [hs]
    simp only [← Finset.sum_mul, ← Finset.mul_sum,
      (isProbDist_psiMatrix_row_gen a).sum_eq_one, (isProbDist_psiMatrix_row_gen b).sum_eq_one,
      one_mul, mul_one]
  exact ⟨hc m ▸ mgFAProjQ_mono_gen hm a b, hc M ▸ mgFAProjQ_mono_gen hM a b⟩

/-- Entrywise max-norm contraction `‖mgFAProjQ Q‖ ≤ ‖Q‖` without `[Nonempty R₁] [Nonempty R₂]`. -/
theorem norm_mgFAProjQ_le_gen {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) : ‖mgFAProjQ Q‖ ≤ ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun b ↦ ?_
  rw [Real.norm_eq_abs, mgFAProjQ_def, psiMatrix_transpose]
  have hentry : (psiMatrix D₁ R₁ * Q * psiMatrix D₂ R₂) a b =
      ∑ a' : D₁ ⊕ R₁, ∑ b' : D₂ ⊕ R₂,
        psiMatrix D₁ R₁ a a' * Q a' b' * psiMatrix D₂ R₂ b b' := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hsym : psiMatrix D₂ R₂ b' b = psiMatrix D₂ R₂ b b' := by
      simpa using congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) b'
    rw [hsym]
  rw [hentry]
  exact GameTheory.abs_bilin_le_norm Q (isProbDist_psiMatrix_row_gen a)
    (isProbDist_psiMatrix_row_gen b)

/-- On `tildeDelta D₁ R₁ × tildeDelta D₂ R₂`, the payoffs of `Q` and `mgFAProjQ Q` coincide. -/
theorem matrixPayoff_psi_eq_of_mem_tildeDelta_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {g : D₁ ⊕ R₁ → ℝ} {h : D₂ ⊕ R₂ → ℝ}
    (hg : g ∈ tildeDelta D₁ R₁) (hh : h ∈ tildeDelta D₂ R₂) :
    matrixPayoff (mgFAProjQ Q) g h = matrixPayoff Q g h := by
  rw [mgFAProjQ_def, matrixPayoff_psi_mul_eq, psiMatrix_mulVec_of_mem_tildeDelta_gen hg,
    psiMatrix_mulVec_of_mem_tildeDelta_gen hh]

/-- Exact finite-parameter log-linear image `Set.range (logLinearPolicy M) = tildeDeltaPos D R`
whenever `D ⊕ R` is nonempty (including `IsEmpty R`). -/
theorem lemma_char_func_approx_range_gen {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D]
    [Nonempty (D ⊕ R)] {M : Matrix D D ℝ} (hM : IsUnit M.det) :
    Set.range (logLinearPolicy (R := R) M) = tildeDeltaPos D R := by
  by_cases hR : Nonempty R
  · exact lemma_char_func_approx_range hM
  · have : IsEmpty R := not_nonempty_iff.mp hR
    ext μ
    constructor
    · rintro ⟨θ, rfl⟩
      exact logLinearPolicy_mem_tildeDeltaPos_gen M θ
    · rintro ⟨⟨hprob, _⟩, hpos⟩
      have hMT : IsUnit (Mᵀ).det := by rwa [Matrix.det_transpose]
      let θ : D → ℝ := (Mᵀ)⁻¹ *ᵥ (fun j ↦ Real.log (μ (Sum.inl j)))
      refine ⟨θ, ?_⟩
      have hvec : (featureMatrix (R := R) M)ᵀ *ᵥ θ = fun a ↦ Real.log (μ a) := by
        ext a
        cases a with
        | inl j =>
          simp only [featureMatrix_transpose_mulVec_inl, θ, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ hMT, Matrix.one_mulVec]
        | inr r => exact IsEmpty.elim ‹IsEmpty R› r
      rw [logLinearPolicy_def, hvec, softmax_log_eq hprob hpos]

/-- Closure `closure (Set.range (logLinearPolicy M)) = tildeDelta D R` whenever `D ⊕ R` is
nonempty (including `IsEmpty R`). -/
theorem lemma_char_func_approx_closure_gen {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D]
    [Nonempty (D ⊕ R)] {M : Matrix D D ℝ} (hM : IsUnit M.det) :
    closure (Set.range (logLinearPolicy (R := R) M)) = tildeDelta D R := by
  by_cases hR : Nonempty R
  · exact lemma_char_func_approx_closure hM
  · rw [lemma_char_func_approx_range_gen hM]
    refine subset_antisymm (isClosed_tildeDelta.closure_subset_iff.mpr fun _ h ↦ h.1) ?_
    intro μ hμ
    let u : D ⊕ R → ℝ := fun _ ↦ (Fintype.card (D ⊕ R) : ℝ)⁻¹
    have hu_prob : IsProbDist u := GameTheory.isProbDist_uniform
    have hu_pos : ∀ a : D ⊕ R, 0 < u a := fun _ ↦
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hu_mem : u ∈ tildeDelta D R := ⟨hu_prob, fun _ _ ↦ rfl⟩
    let seq : ℕ → D ⊕ R → ℝ := fun k ↦
      (1 - ((k : ℝ) + 2)⁻¹) • μ + ((k : ℝ) + 2)⁻¹ • u
    have hmem : ∀ k, seq k ∈ tildeDeltaPos D R := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have hk_lt1 : ((k : ℝ) + 2)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨convex_tildeDelta hμ hu_mem (by linarith) hk_pos.le (by ring), fun a ↦ ?_⟩
      simp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ (1 - ((k : ℝ) + 2)⁻¹) * μ a := mul_nonneg (by linarith) (hμ.1.nonneg a)
      have h2 : 0 < ((k : ℝ) + 2)⁻¹ * u a := mul_pos hk_pos (hu_pos a)
      linarith
    have hlim_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto seq atTop (𝓝 μ) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • μ) atTop
          (𝓝 (((1 : ℝ) - 0) • μ)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_inv).smul_const μ
      have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ • u) atTop (𝓝 ((0 : ℝ) • u)) :=
        hlim_inv.smul_const u
      simpa [seq] using h1.add h2
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private lemma continuous_sum_real_gen {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr fun x ↦ by simp [Finset.sum_insert ha]

private lemma continuous_entrRegPayoff_left_gen {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) (τ : ℝ) (h : B → ℝ) :
    Continuous (fun g : A → ℝ ↦ entrRegMatrixPayoff Q τ g h) := by
  have h1 : Continuous (fun g : A → ℝ ↦ ∑ a : A, ∑ b : B, g a * Q a b * h b) :=
    continuous_sum_real_gen Finset.univ (f := fun a (g : A → ℝ) ↦ ∑ b : B, g a * Q a b * h b)
      fun a _ ↦ continuous_sum_real_gen Finset.univ (f := fun b (g : A → ℝ) ↦ g a * Q a b * h b)
        fun b _ ↦ ((continuous_apply a).mul (continuous_const (y := Q a b))).mul
          (continuous_const (y := h b))
  exact ((h1.sub ((continuous_const (y := τ)).mul continuous_shannonEntropy)).add
    (continuous_const (y := τ * shannonEntropy h))).congr fun g ↦ by
    simp only [entrRegMatrixPayoff_def, matrixPayoff_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]

private lemma continuous_entrRegPayoff_right_gen {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) (τ : ℝ) (g : A → ℝ) :
    Continuous (fun h : B → ℝ ↦ entrRegMatrixPayoff Q τ g h) := by
  have h1 : Continuous (fun h : B → ℝ ↦ ∑ a : A, ∑ b : B, g a * Q a b * h b) :=
    continuous_sum_real_gen Finset.univ (f := fun a (h : B → ℝ) ↦ ∑ b : B, g a * Q a b * h b)
      fun a _ ↦ continuous_sum_real_gen Finset.univ (f := fun b (h : B → ℝ) ↦ g a * Q a b * h b)
        fun b _ ↦ (continuous_const (y := g a * Q a b)).mul (continuous_apply b)
  exact ((h1.sub (continuous_const (y := τ * shannonEntropy g))).add
    ((continuous_const (y := τ)).mul continuous_shannonEntropy)).congr fun h ↦ by
    simp only [entrRegMatrixPayoff_def, matrixPayoff_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]

/-- Saddle-point equivalence for `IsRegInClassMatrixNE` without `[Nonempty R₁] [Nonempty R₂]`. -/
theorem lemma_char_func_approx_saddle_equiv_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    [Nonempty (D₁ ⊕ R₁)] [Nonempty (D₂ ⊕ R₂)] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (θStar : D₁ → ℝ) (νStar : D₂ → ℝ) :
    IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θStar νStar ↔
      IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂) (entrRegMatrixPayoff Q τ)
        (logLinearPolicy (R := R₁) M₁ θStar) (logLinearPolicy (R := R₂) M₂ νStar) := by
  set gStar := logLinearPolicy (R := R₁) M₁ θStar
  set hStar := logLinearPolicy (R := R₂) M₂ νStar
  constructor
  · intro hne g hg h hh
    have hupper : entrRegMatrixPayoff Q τ gStar h ≤ entrRegMatrixPayoff Q τ gStar hStar := by
      have hsub : Set.range (logLinearPolicy (R := R₂) M₂) ⊆
          {q | entrRegMatrixPayoff Q τ gStar q ≤ entrRegMatrixPayoff Q τ gStar hStar} := by
        rintro _ ⟨ν, rfl⟩; exact (hne θStar ν).1
      have hcl : IsClosed
          {q | entrRegMatrixPayoff Q τ gStar q ≤ entrRegMatrixPayoff Q τ gStar hStar} :=
        isClosed_le (continuous_entrRegPayoff_right_gen Q τ gStar) continuous_const
      have hmem : h ∈ closure (Set.range (logLinearPolicy (R := R₂) M₂)) := by
        rwa [lemma_char_func_approx_closure_gen hM₂]
      exact hcl.closure_subset_iff.mpr hsub hmem
    have hlower : entrRegMatrixPayoff Q τ gStar hStar ≤ entrRegMatrixPayoff Q τ g hStar := by
      have hsub : Set.range (logLinearPolicy (R := R₁) M₁) ⊆
          {p | entrRegMatrixPayoff Q τ gStar hStar ≤ entrRegMatrixPayoff Q τ p hStar} := by
        rintro _ ⟨θ, rfl⟩; exact (hne θ νStar).2
      have hcl : IsClosed
          {p | entrRegMatrixPayoff Q τ gStar hStar ≤ entrRegMatrixPayoff Q τ p hStar} :=
        isClosed_le continuous_const (continuous_entrRegPayoff_left_gen Q τ hStar)
      have hmem : g ∈ closure (Set.range (logLinearPolicy (R := R₁) M₁)) := by
        rwa [lemma_char_func_approx_closure_gen hM₁]
      exact hcl.closure_subset_iff.mpr hsub hmem
    exact hupper.trans hlower
  · intro hs θ ν
    exact ⟨hs gStar (logLinearPolicy_mem_tildeDeltaPos_gen M₁ θStar).1 _
        (logLinearPolicy_mem_tildeDeltaPos_gen M₂ ν).1,
      hs _ (logLinearPolicy_mem_tildeDeltaPos_gen M₁ θ).1 hStar
        (logLinearPolicy_mem_tildeDeltaPos_gen M₂ νStar).1⟩

/-- In-class matrix Nash characterization without `[Nonempty R₁] [Nonempty R₂]`. -/
theorem thm_Nash_char_func_approx_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    [Nonempty (D₁ ⊕ R₁)] [Nonempty (D₂ ⊕ R₂)] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let Qtilde := mgFAProjQ Q
    let zStar := entrRegMatrixSaddle Qtilde τ
    (zStar.1 ∈ tildeDeltaPos D₁ R₁ ∧ zStar.2 ∈ tildeDeltaPos D₂ R₂) ∧
    (∃ θStar νStar, IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θStar νStar) ∧
    (∀ θ ν, IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θ ν →
      logLinearPolicy (R := R₁) M₁ θ = zStar.1 ∧
      logLinearPolicy (R := R₂) M₂ ν = zStar.2 ∧
      logLinearPolicy (R := R₁) M₁ θ =
        softmax (fun a ↦ -(Qtilde *ᵥ logLinearPolicy (R := R₂) M₂ ν) a / τ) ∧
      logLinearPolicy (R := R₂) M₂ ν =
        softmax (fun b ↦ (Qtildeᵀ *ᵥ logLinearPolicy (R := R₁) M₁ θ) b / τ) ∧
      entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ θ) (logLinearPolicy (R := R₂) M₂ ν) =
        entrRegMatrixValue Qtilde τ) := by
  intro Qtilde zStar
  obtain ⟨hgS_prob, hhS_prob, hs_full⟩ := entrRegMatrixSaddle_spec Qtilde hτ.le
  obtain ⟨hgS_sm, hhS_sm⟩ :=
    (entrRegMatrixPayoff_saddle_iff_softmax Qtilde hτ hgS_prob hhS_prob).mp hs_full
  have hgS_mem : zStar.1 ∈ tildeDeltaPos D₁ R₁ := by
    refine ⟨⟨hgS_prob, fun r₁ r₂ ↦ ?_⟩, fun a ↦ by rw [hgS_sm]; exact softmax_pos _ a⟩
    by_cases hR₁ : Nonempty R₁
    · rw [hgS_sm, softmax_apply, softmax_apply]
      have hmul : (Qtilde *ᵥ zStar.2) (Sum.inr r₁) = (Qtilde *ᵥ zStar.2) (Sum.inr r₂) := by
        simp only [Qtilde, mgFAProjQ_def, psiMatrix_transpose, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, psiMatrix_mulVec_inr]
      rw [hmul]
    · exact False.elim (hR₁ ⟨r₁⟩)
  have hhS_mem : zStar.2 ∈ tildeDeltaPos D₂ R₂ := by
    refine ⟨⟨hhS_prob, fun r₁ r₂ ↦ ?_⟩, fun b ↦ by rw [hhS_sm]; exact softmax_pos _ b⟩
    by_cases hR₂ : Nonempty R₂
    · rw [hhS_sm, softmax_apply, softmax_apply]
      have hQT : Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * Qᵀ * psiMatrix D₁ R₁ := by
        simp [Qtilde, mgFAProjQ_def, Matrix.mul_assoc]
      have hmul : (Qtildeᵀ *ᵥ zStar.1) (Sum.inr r₁) = (Qtildeᵀ *ᵥ zStar.1) (Sum.inr r₂) := by
        simp only [hQT, psiMatrix_transpose, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          psiMatrix_mulVec_inr]
      rw [hmul]
    · exact False.elim (hR₂ ⟨r₁⟩)
  have hpayoff_eq : ∀ g ∈ tildeDelta D₁ R₁, ∀ h ∈ tildeDelta D₂ R₂,
      entrRegMatrixPayoff Q τ g h = entrRegMatrixPayoff Qtilde τ g h := fun g hg h hh ↦ by
    simp only [entrRegMatrixPayoff_def, Qtilde, matrixPayoff_psi_eq_of_mem_tildeDelta_gen Q hg hh]
  have hs_tilde : IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂)
      (entrRegMatrixPayoff Q τ) zStar.1 zStar.2 := by
    intro g hg h hh
    rw [hpayoff_eq zStar.1 hgS_mem.1 h hh, hpayoff_eq g hg zStar.2 hhS_mem.1]
    exact hs_full g hg.1 h hh.1
  obtain ⟨θStar, hθStar⟩ : ∃ θStar, logLinearPolicy (R := R₁) M₁ θStar = zStar.1 := by
    rwa [← lemma_char_func_approx_range_gen hM₁] at hgS_mem
  obtain ⟨νStar, hνStar⟩ : ∃ νStar, logLinearPolicy (R := R₂) M₂ νStar = zStar.2 := by
    rwa [← lemma_char_func_approx_range_gen hM₂] at hhS_mem
  have hex_ne : ∃ θ ν, IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θ ν := by
    refine ⟨θStar, νStar, ?_⟩
    rw [lemma_char_func_approx_saddle_equiv_gen hM₁ hM₂, hθStar, hνStar]
    exact hs_tilde
  refine ⟨⟨hgS_mem, hhS_mem⟩, hex_ne, fun θ ν hne ↦ ?_⟩
  set g := logLinearPolicy (R := R₁) M₁ θ
  set h := logLinearPolicy (R := R₂) M₂ ν
  have hg_mem : g ∈ tildeDelta D₁ R₁ := (logLinearPolicy_mem_tildeDeltaPos_gen M₁ θ).1
  have hh_mem : h ∈ tildeDelta D₂ R₂ := (logLinearPolicy_mem_tildeDeltaPos_gen M₂ ν).1
  have hs_gh : IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂)
      (entrRegMatrixPayoff Q τ) g h :=
    (lemma_char_func_approx_saddle_equiv_gen hM₁ hM₂ Q τ θ ν).mp hne
  have h2 : entrRegMatrixPayoff Qtilde τ g zStar.2 ≤ entrRegMatrixPayoff Qtilde τ g h := by
    rw [← hpayoff_eq g hg_mem zStar.2 hhS_mem.1, ← hpayoff_eq g hg_mem h hh_mem]
    exact hs_gh g hg_mem zStar.2 hhS_mem.1
  have h3 : entrRegMatrixPayoff Qtilde τ g h ≤ entrRegMatrixPayoff Qtilde τ zStar.1 h := by
    rw [← hpayoff_eq g hg_mem h hh_mem, ← hpayoff_eq zStar.1 hgS_mem.1 h hh_mem]
    exact hs_gh zStar.1 hgS_mem.1 h hh_mem
  have h4 : entrRegMatrixPayoff Qtilde τ zStar.1 zStar.2 ≤ entrRegMatrixPayoff Qtilde τ g zStar.2 :=
    hs_full g hg_mem.1 zStar.2 hhS_prob
  have h5 : entrRegMatrixPayoff Qtilde τ zStar.1 h ≤ entrRegMatrixPayoff Qtilde τ zStar.1 zStar.2 :=
    hs_full zStar.1 hgS_prob h hh_mem.1
  have hgap_g := entrRegMatrixPayoff_sub_saddle_eq Qtilde hτ hgS_prob hhS_prob
    hg_mem.1 hhS_prob hs_full
  have hgap_h := entrRegMatrixPayoff_sub_saddle_eq Qtilde hτ hgS_prob hhS_prob
    hgS_prob hh_mem.1 hs_full
  have hz1 : matrixPayoff Qtilde (g - zStar.1) (zStar.2 - zStar.2) = 0 := by
    simp [matrixPayoff_def]
  have hz2 : matrixPayoff Qtilde (zStar.1 - zStar.1) (h - zStar.2) = 0 := by
    simp [matrixPayoff_def]
  rw [hz1, discreteKLDiv_self, mul_zero, sub_zero, zero_add] at hgap_g
  rw [hz2, discreteKLDiv_self, mul_zero, zero_add, zero_sub] at hgap_h
  have hkl_g_nn : 0 ≤ discreteKLDiv g zStar.1 :=
    discreteKLDiv_nonneg hg_mem.1.nonneg hgS_prob.nonneg hg_mem.1.sum_eq_one hgS_prob.sum_eq_one
      (fun a ha ↦ absurd ha (hgS_mem.2 a).ne')
  have hkl_h_nn : 0 ≤ discreteKLDiv h zStar.2 :=
    discreteKLDiv_nonneg hh_mem.1.nonneg hhS_prob.nonneg hh_mem.1.sum_eq_one hhS_prob.sum_eq_one
      (fun b hb ↦ absurd hb (hhS_mem.2 b).ne')
  have hkl_sum0 : τ * discreteKLDiv g zStar.1 + τ * discreteKLDiv h zStar.2 ≤ 0 := by linarith
  have hkl_g0 : discreteKLDiv g zStar.1 = 0 := by nlinarith
  have hkl_h0 : discreteKLDiv h zStar.2 = 0 := by nlinarith
  have hg_eq : g = zStar.1 :=
    (discreteKLDiv_eq_zero_iff hg_mem.1 hgS_prob hgS_mem.2).mp hkl_g0
  have hh_eq : h = zStar.2 :=
    (discreteKLDiv_eq_zero_iff hh_mem.1 hhS_prob hhS_mem.2).mp hkl_h0
  have hval : entrRegMatrixPayoff Q τ g h = entrRegMatrixValue Qtilde τ := by
    rw [hpayoff_eq g hg_mem h hh_mem, hg_eq, hh_eq]
    dsimp only [zStar]
    rw [entrRegMatrixPayoff_eq_regMatrixPayoff]
    exact GameTheory.regMatrixSaddle_payoff_eq_regMatrixValue hτ.le Qtilde
      continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
      (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
      (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
  refine ⟨hg_eq, hh_eq, ?_, ?_, hval⟩
  · rw [hg_eq, hh_eq]; exact hgS_sm
  · rw [hg_eq, hh_eq]; exact hhS_sm

/-- FA `Q`-smoothness (`lemma:smooth_wrtQ`) without `[Nonempty R₁] [Nonempty R₂]`. -/
theorem lemma_smooth_wrtQ_FA_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    [Nonempty (D₁ ⊕ R₁)] [Nonempty (D₂ ⊕ R₂)]
    (Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    l1NormVec ((entrRegMatrixSaddle (mgFAProjQ Q₁) τ).1 -
          (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).1) +
        l1NormVec ((entrRegMatrixSaddle (mgFAProjQ Q₁) τ).2 -
          (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).2) ≤ (2 / τ) * ‖Q₁ - Q₂‖ ∧
      max (l2Dist (entrRegMatrixSaddle (mgFAProjQ Q₁) τ).1
            (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).1)
          (l2Dist (entrRegMatrixSaddle (mgFAProjQ Q₁) τ).2
            (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).2) ≤ (2 / τ) * matrixFrobNorm (Q₁ - Q₂) := by
  have hQle : ‖mgFAProjQ Q₁ - mgFAProjQ Q₂‖ ≤ ‖Q₁ - Q₂‖ :=
    mgFAProjQ_sub Q₁ Q₂ ▸ norm_mgFAProjQ_le_gen (Q₁ - Q₂)
  exact ⟨(lemma_smooth_wrtQ_l1 _ _ hτ).trans
      (mul_le_mul_of_nonneg_left hQle (div_nonneg zero_le_two hτ.le)),
    (lemma_smooth_wrtQ_l2 _ _ hτ).1.trans (mul_le_mul_of_nonneg_left
      (hQle.trans (matrixMaxNorm_le_frobNorm _)) (div_nonneg zero_le_two hτ.le))⟩

/-- Exact trajectory coupling between Algorithm 2 and tabular Algorithm 1 on `mgFAProjQ Q`
without requiring `[Nonempty R₁] [Nonempty R₂]`. -/
theorem onpgFA_policy_eq_tabular_psi_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    [Nonempty (D₁ ⊕ R₁)] [Nonempty (D₂ ⊕ R₂)] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (t : ℕ) :
    let Qtilde := mgFAProjQ Q
    let sFA := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ t
    let sTab := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
        ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) t
    onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sFA = onpgPolicy sTab ∧
      onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sFA = onpgBarPolicy sTab := by
  set Qtilde := mgFAProjQ Q
  have hshift : ∀ k : ℕ,
      let sFA := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k
      let sTab := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) k
      (∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA.θ) a = sTab.θ a + c) ∧
      (∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA.θBar) a = sTab.θBar a + c) ∧
      (∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA.ν) b = sTab.ν b + c) ∧
      (∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA.νBar) b = sTab.νBar b + c) := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨0, fun a ↦ by simp⟩, ⟨0, fun a ↦ by simp⟩,
        ⟨0, fun b ↦ by simp⟩, ⟨0, fun b ↦ by simp⟩⟩
    | succ k ih =>
      obtain ⟨⟨cθ, hcθ⟩, ⟨cθB, hcθB⟩, ⟨cν, hcν⟩, ⟨cνB, hcνB⟩⟩ := ih
      set sFA := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k
      set sTab := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) k
      set sFA' := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (k + 1)
      set sTab' := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) (k + 1)
      have hQT_eq : Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * Qᵀ * psiMatrix D₁ R₁ := by
        simp [Qtilde, mgFAProjQ_def, Matrix.mul_assoc]
      have hsm_νB : logLinearPolicy (R := R₂) M₂ sFA.νBar = softmax sTab.νBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact ⟨cνB, hcνB⟩
      have hsm_θB : logLinearPolicy (R := R₁) M₁ sFA.θBar = softmax sTab.θBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact ⟨cθB, hcθB⟩
      have hlift1 : ∀ (v : D₂ ⊕ R₂ → ℝ), v ∈ tildeDelta D₂ R₂ →
          ∃ d : ℝ, ∀ a : D₁ ⊕ R₁,
            ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ
              ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ v)) a =
            (Qtilde *ᵥ v) a - d := fun v hv ↦ by
        refine ⟨(Fintype.card R₁ : ℝ)⁻¹ * ∑ r : R₁, (Q *ᵥ v) (Sum.inr r), fun a ↦ ?_⟩
        have h1 := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₁) hM₁ (Q *ᵥ v) a
        have h2 : (psiMatrix D₁ R₁)ᵀ *ᵥ (Q *ᵥ v) = Qtilde *ᵥ v := by
          rw [show Qtilde = (psiMatrix D₁ R₁)ᵀ * (Q * psiMatrix D₂ R₂) by
              simp [Qtilde, mgFAProjQ_def, Matrix.mul_assoc],
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            psiMatrix_mulVec_of_mem_tildeDelta_gen hv]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [h1, h2]
      have hlift2 : ∀ (u : D₁ ⊕ R₁ → ℝ), u ∈ tildeDelta D₁ R₁ →
          ∃ d : ℝ, ∀ b : D₂ ⊕ R₂,
            ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ
              ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ u)) b =
            (Qtildeᵀ *ᵥ u) b - d := fun u hu ↦ by
        refine ⟨(Fintype.card R₂ : ℝ)⁻¹ * ∑ r : R₂, (Qᵀ *ᵥ u) (Sum.inr r), fun b ↦ ?_⟩
        have h1 := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₂) hM₂ (Qᵀ *ᵥ u) b
        have h2 : (psiMatrix D₂ R₂)ᵀ *ᵥ (Qᵀ *ᵥ u) = Qtildeᵀ *ᵥ u := by
          rw [show Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * (Qᵀ * psiMatrix D₁ R₁) by
              simp [hQT_eq, Matrix.mul_assoc],
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            psiMatrix_mulVec_of_mem_tildeDelta_gen hu]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [h1, h2]
      obtain ⟨d1, hd1⟩ := hlift1 _ (logLinearPolicy_mem_tildeDeltaPos_gen M₂ sFA.νBar).1
      obtain ⟨d2, hd2⟩ := hlift2 _ (logLinearPolicy_mem_tildeDeltaPos_gen M₁ sFA.θBar).1
      have hcθB' : ∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA'.θBar) a = sTab'.θBar a + c := by
        refine ⟨(1 - η * τ) * cθ + η * d1, fun a ↦ ?_⟩
        have hstep_fa : sFA'.θBar = (1 - η * τ) • sFA.θ -
            η • ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ
              logLinearPolicy (R := R₂) M₂ sFA.νBar) := rfl
        rw [hstep_fa, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcθ a, hd1 a, hsm_νB]
        dsimp only [sTab', sTab]
        rw [onpgIter_thetaBar_succ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hcνB' : ∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA'.νBar) b = sTab'.νBar b + c := by
        refine ⟨(1 - η * τ) * cν - η * d2, fun b ↦ ?_⟩
        have hstep_fa : sFA'.νBar = (1 - η * τ) • sFA.ν +
            η • ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ
              logLinearPolicy (R := R₁) M₁ sFA.θBar) := rfl
        rw [hstep_fa, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcν b, hd2 b, hsm_θB]
        dsimp only [sTab', sTab]
        rw [onpgIter_nuBar_succ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hsm_νB' : logLinearPolicy (R := R₂) M₂ sFA'.νBar = softmax sTab'.νBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact hcνB'
      have hsm_θB' : logLinearPolicy (R := R₁) M₁ sFA'.θBar = softmax sTab'.θBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact hcθB'
      obtain ⟨d3, hd3⟩ := hlift1 _ (logLinearPolicy_mem_tildeDeltaPos_gen M₂ sFA'.νBar).1
      obtain ⟨d4, hd4⟩ := hlift2 _ (logLinearPolicy_mem_tildeDeltaPos_gen M₁ sFA'.θBar).1
      have hcθ' : ∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA'.θ) a = sTab'.θ a + c := by
        refine ⟨(1 - η * τ) * cθ + η * d3, fun a ↦ ?_⟩
        have hstep_fa : sFA'.θ = (1 - η * τ) • sFA.θ -
            η • ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ
              logLinearPolicy (R := R₂) M₂ sFA'.νBar) := rfl
        rw [hstep_fa, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcθ a, hd3 a, hsm_νB']
        dsimp only [sTab', sTab]
        rw [onpgIter_theta_succ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hcν' : ∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA'.ν) b = sTab'.ν b + c := by
        refine ⟨(1 - η * τ) * cν - η * d4, fun b ↦ ?_⟩
        have hstep_fa : sFA'.ν = (1 - η * τ) • sFA.ν +
            η • ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ
              logLinearPolicy (R := R₁) M₁ sFA'.θBar) := rfl
        rw [hstep_fa, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcν b, hd4 b, hsm_θB']
        dsimp only [sTab', sTab]
        rw [onpgIter_nu_succ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact ⟨hcθ', hcθB', hcν', hcνB'⟩
  obtain ⟨h1, h2, h3, h4⟩ := hshift t
  constructor
  · ext a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h1) a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h3) a
  · ext a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h2) a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h4) a

/-- Canonical limit parameters `(θ*, ν*)` realize `entrRegMatrixSaddle (mgFAProjQ Q) τ` without
requiring `[Nonempty R₁] [Nonempty R₂]`. -/
theorem logLinearPolicy_onpgFALimit_eq_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    [Nonempty (D₁ ⊕ R₁)] [Nonempty (D₂ ⊕ R₂)] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let Qtilde := mgFAProjQ Q
    let zStar := entrRegMatrixSaddle Qtilde τ
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ zStar.1
    logLinearPolicy (R := R₁) M₁ θStar = zStar.1 ∧
      logLinearPolicy (R := R₂) M₂ νStar = zStar.2 ∧
      IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θStar νStar := by
  intro Qtilde zStar θStar νStar
  obtain ⟨⟨hgS_mem, hhS_mem⟩, ⟨θ₀, ν₀, hne₀⟩, hchar⟩ :=
    thm_Nash_char_func_approx_gen (R₁ := R₁) (R₂ := R₂) hM₁ hM₂ Q hτ
  obtain ⟨hg0, hh0, hg_sm, hh_sm, _⟩ := hchar θ₀ ν₀ hne₀
  rw [hg0, hh0] at hg_sm hh_sm
  have hθ_eq : logLinearPolicy (R := R₁) M₁ θStar = zStar.1 := by
    rw [hg_sm, logLinearPolicy_def, softmax_eq_iff_exists_const]
    let c := (Fintype.card R₁ : ℝ)⁻¹ * ∑ r : R₁, (Q *ᵥ zStar.2) (Sum.inr r)
    refine ⟨c / τ, fun a ↦ ?_⟩
    have hθ_smul : θStar =
        (-τ⁻¹) • ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ zStar.2) := by
      ext i; simp [θStar, onpgFALimitTheta_apply, div_eq_inv_mul]
    rw [hθ_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hlift := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₁) hM₁ (Q *ᵥ zStar.2) a
    have hQeq : (psiMatrix D₁ R₁)ᵀ *ᵥ (Q *ᵥ zStar.2) = Qtilde *ᵥ zStar.2 := by
      rw [show Qtilde = (psiMatrix D₁ R₁)ᵀ * (Q * psiMatrix D₂ R₂) by
          simp [Qtilde, mgFAProjQ_def, Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        psiMatrix_mulVec_of_mem_tildeDelta_gen hhS_mem.1]
    have hlift' : ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ
        ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ zStar.2)) a =
        (Qtilde *ᵥ zStar.2) a - c := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hlift, hQeq]
    rw [hlift']
    field_simp [hτ.ne']
    ring
  have hν_eq : logLinearPolicy (R := R₂) M₂ νStar = zStar.2 := by
    rw [hh_sm, logLinearPolicy_def, softmax_eq_iff_exists_const]
    let c := (Fintype.card R₂ : ℝ)⁻¹ * ∑ r : R₂, (Qᵀ *ᵥ zStar.1) (Sum.inr r)
    refine ⟨-(c / τ), fun b ↦ ?_⟩
    have hν_smul : νStar =
        (τ⁻¹) • ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ zStar.1) := by
      ext j; simp [νStar, onpgFALimitNu_apply, div_eq_inv_mul]
    rw [hν_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hlift := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₂) hM₂ (Qᵀ *ᵥ zStar.1) b
    have hQT : Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * Qᵀ * psiMatrix D₁ R₁ := by
      simp [Qtilde, mgFAProjQ_def, Matrix.mul_assoc]
    have hQeq : (psiMatrix D₂ R₂)ᵀ *ᵥ (Qᵀ *ᵥ zStar.1) = Qtildeᵀ *ᵥ zStar.1 := by
      rw [show Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * (Qᵀ * psiMatrix D₁ R₁) by
          simp [hQT, Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        psiMatrix_mulVec_of_mem_tildeDelta_gen hgS_mem.1]
    have hlift' : ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ
        ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ zStar.1)) b =
        (Qtildeᵀ *ᵥ zStar.1) b - c := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hlift, hQeq]
    rw [hlift']
    field_simp [hτ.ne']
    ring
  refine ⟨hθ_eq, hν_eq, ?_⟩
  rw [lemma_char_func_approx_saddle_equiv_gen hM₁ hM₂, hθ_eq, hν_eq]
  have hne' := (lemma_char_func_approx_saddle_equiv_gen hM₁ hM₂ Q τ θ₀ ν₀).mp hne₀
  rwa [hg0, hh0] at hne'

/-- Uniform inner-loop value, KL, and `ℓ²` parameter convergence bounds for Algorithm 2
(`onpgFAIter`) initialized at `(0, 0)` over any matrix `Q` in `[m_Q, M_Q]` without requiring
`[Nonempty R₁] [Nonempty R₂]`. -/
theorem fa_inner_value_and_param_uniform_bound_gen {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [DecidableEq D₁] [Fintype R₁] [Nonempty (D₁ ⊕ R₁)]
    [Fintype D₂] [DecidableEq D₂] [Fintype R₂] [Nonempty (D₂ ⊕ R₂)]
    {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ} (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ η m_Q M_Q M_half U F : ℝ}
    (hτ0 : 0 < τ) (hη0 : 0 < η) (hM : 0 ≤ M_half) (hMU : M_half ≤ U) (hF : 0 ≤ F)
    (hQ_Icc : ∀ a b, m_Q ≤ Q a b ∧ Q a b ≤ M_Q)
    (hhalf : (M_Q - m_Q) / 2 ≤ M_half) (hQ_norm : ‖Q‖ ≤ U)
    (hF₁ : matrixFrobSq (leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁) ≤ F)
    (hF₂ : matrixFrobSq (leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂) ≤ F)
    (hstep1 : 2 * η * (τ + M_half) ≤ 1) (hstep2 : 4 * η * M_half ≤ 1) (t : ℕ) :
    let Qtilde := mgFAProjQ Q
    let zStar := entrRegMatrixSaddle Qtilde τ
    let L := Real.log (Fintype.card (D₁ ⊕ R₁)) + Real.log (Fintype.card (D₂ ⊕ R₂))
    let B_val := U * (4 + 17 * L)
    let B_param := F * (Fintype.card (D₁ ⊕ R₁) : ℝ) * (Fintype.card (D₂ ⊕ R₂) : ℝ) *
      ((2 + 16 * L) * U ^ 2 / τ ^ 2)
    let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 (t + 1)
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ zStar.1
    |entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ sT.θ)
        (logLinearPolicy (R := R₂) M₂ sT.ν) - entrRegMatrixValue Qtilde τ| ≤
        B_val * Real.sqrt ((1 - η * τ / 2) ^ t) ∧
      pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sT) ≤
        (1 - η * τ / 2) ^ t * L ∧
      l2NormSq (sT.θ - θStar) + l2NormSq (sT.ν - νStar) ≤
        (1 - η * τ / 2) ^ t * B_param := by
  intro Qtilde zStar L B_val B_param sT θStar νStar
  have hU : 0 ≤ U := hM.trans hMU
  have hQtilde_Icc : ∀ a b, m_Q ≤ Qtilde a b ∧ Qtilde a b ≤ M_Q := fun a b ↦
    mgFAProjQ_mem_Icc_gen (fun a' b' ↦ (hQ_Icc a' b').1) (fun a' b' ↦ (hQ_Icc a' b').2) a b
  obtain ⟨_, hQb_raw, hQa_raw⟩ := halfWidth_mulVec_le Qtilde hQtilde_Icc
  have hQb : ∀ p q : D₂ ⊕ R₂ → ℝ, IsProbDist p → IsProbDist q →
      ‖Qtilde *ᵥ (p - q)‖ ≤ M_half * l1NormVec (p - q) := fun p q hp hq ↦
    (hQb_raw p q hp hq).trans (mul_le_mul_of_nonneg_right hhalf (l1NormVec_nonneg _))
  have hQa : ∀ p q : D₁ ⊕ R₁ → ℝ, IsProbDist p → IsProbDist q →
      ‖Qtildeᵀ *ᵥ (p - q)‖ ≤ M_half * l1NormVec (p - q) := fun p q hp hq ↦
    (hQa_raw p q hp hq).trans (mul_le_mul_of_nonneg_right hhalf (l1NormVec_nonneg _))
  have hQtilde_norm : ‖Qtilde‖ ≤ U := (norm_mgFAProjQ_le_gen Q).trans hQ_norm
  have hL_nn : 0 ≤ L := add_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D₁ ⊕ R₁)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D₂ ⊕ R₂)))
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith only [hstep1, hM, hη0]
  have hr_nn : 0 ≤ (1 - η * τ / 2) ^ t := pow_nonneg (by linarith only [hητ_le]) t
  have hr_le1 : (1 - η * τ / 2) ^ t ≤ 1 :=
    pow_le_one₀ (by linarith only [hητ_le]) (by linarith only [hητ_pos])
  obtain ⟨hgS, hhS, hs⟩ := entrRegMatrixSaddle_spec Qtilde hτ0.le
  have hinit1 : (featureMatrix (R := R₁) M₁)ᵀ *ᵥ (0 : D₁ → ℝ) = 0 := by simp
  have hinit2 : (featureMatrix (R := R₂) M₂)ᵀ *ᵥ (0 : D₂ → ℝ) = 0 := by simp
  have hFA_pol_t1 := onpgFA_policy_eq_tabular_psi_gen hM₁ hM₂ Q η τ 0 0 (t + 1)
  rw [hinit1, hinit2] at hFA_pol_t1
  let sTab := onpgIter Qtilde η τ 0 0 (t + 1)
  have hFA_pol_t1' : onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sT = onpgPolicy sTab ∧
      onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sT = onpgBarPolicy sTab := by
    simpa only [sT, sTab, Qtilde] using hFA_pol_t1
  have hFA_pol_0 := (onpgFA_policy_eq_tabular_psi_gen hM₁ hM₂ Q η τ 0 0 0).1
  rw [hinit1, hinit2] at hFA_pol_0
  have hFA_pol_0' : onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
      (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0) =
      onpgPolicy (onpgIter Qtilde η τ 0 0 0) := by
    simpa only [Qtilde] using hFA_pol_0
  have hcen_all := lemma_distribution_con_cen_bound Qtilde hτ0 hη0 hM hstep1 hstep2 hQb hQa
    0 0 hgS hhS hs
  have hkl0_le : pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
      (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0)) ≤ L := by
    rw [hFA_pol_0']
    exact pairKL_le_log_card_zero_init hgS hhS
  have hkl0_nn : 0 ≤ pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
      (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0)) := by
    rw [hFA_pol_0']
    exact pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hkl_t1 : pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sT) ≤
      (1 - η * τ / 2) ^ t * L := by
    have h1 := (hcen_all (t + 1)).2.1
    change pairKL zStar (onpgPolicy sTab) ≤ (1 - η * τ) ^ (t + 1) *
      pairKL zStar (onpgPolicy (onpgIter Qtilde η τ 0 0 0)) at h1
    rw [← hFA_pol_t1'.1, ← hFA_pol_0'] at h1
    have hpow_le : (1 - η * τ) ^ (t + 1) ≤ (1 - η * τ / 2) ^ t := by
      have hsub : (1 - η * τ) ^ (t + 1) ≤ (1 - η * τ) ^ t := by
        rw [pow_succ]
        nlinarith only [hητ_pos, pow_nonneg (show 0 ≤ 1 - η * τ by linarith only [hητ_le]) t]
      exact hsub.trans (pow_le_pow_left₀ (by linarith only [hητ_le]) (by linarith only [hητ_pos]) t)
    exact h1.trans (mul_le_mul hpow_le hkl0_le hkl0_nn hr_nn)
  let A₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q
  let A₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ
  have hFQ : matrixFrobSq Q ≤ (Fintype.card (D₁ ⊕ R₁) : ℝ) *
      (Fintype.card (D₂ ⊕ R₂) : ℝ) * U ^ 2 :=
    (matrixFrobSq_le_card_mul_norm_sq Q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Q) hQ_norm 2) (by positivity))
  let K : ℝ := F * (Fintype.card (D₁ ⊕ R₁) : ℝ) * (Fintype.card (D₂ ⊕ R₂) : ℝ) * U ^ 2
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hA₁_le : matrixFrobSq A₁ ≤ K := by
    have h1 : matrixFrobSq A₁ ≤ matrixFrobSq (leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁) *
        matrixFrobSq Q := matrixFrobSq_mul_le _ Q
    exact (h1.trans (mul_le_mul hF₁ hFQ (matrixFrobSq_nonneg Q) hF)).trans_eq
      (by dsimp only [K]; ring)
  have hA₂_le : matrixFrobSq A₂ ≤ K := by
    have h1 : matrixFrobSq A₂ ≤ matrixFrobSq (leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂) *
        matrixFrobSq Qᵀ := matrixFrobSq_mul_le _ Qᵀ
    rw [matrixFrobSq_transpose] at h1
    exact (h1.trans (mul_le_mul hF₂ hFQ (matrixFrobSq_nonneg Q) hF)).trans_eq
      (by dsimp only [K]; ring)
  have hl2 : l2NormSq (sT.θ - θStar) + l2NormSq (sT.ν - νStar) ≤
      (1 - η * τ / 2) ^ t * B_param := by
    have hl2_raw := onpg_lyapunov_l2_aux
      (u := fun k ↦ (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 k).θ - θStar)
      (v := fun k ↦ (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 k).ν - νStar)
      hη0 hτ0 hητ_le hK_nn hkl0_nn (fun k ↦ by
        set sk := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 k
        set sk' := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 (k + 1)
        obtain ⟨hrec_θ, hrec_ν⟩ :=
          onpgFA_param_error_recursion (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q hτ0.ne' η 0 0
            zStar.1 zStar.2 k
        refine ⟨η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ sk'.νBar)),
          η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ sk'.θBar - zStar.1)),
          hrec_θ, hrec_ν, ?_⟩
        have herr_θ : l2NormSq (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ sk'.νBar))) ≤
            2 * η ^ 2 * K * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ sk'.νBar) := by
          rw [l2NormSq_smul]
          have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 A₁
            (zStar.2 - logLinearPolicy (R := R₂) M₂ sk'.νBar)
          have h2 : l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ sk'.νBar) ^ 2 ≤
              2 * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ sk'.νBar) :=
            l1NormVec_sq_le_two_mul_discreteKLDiv hhS
              (logLinearPolicy_mem_tildeDeltaPos_gen M₂ sk'.νBar).1.1
              (fun b hb ↦ absurd hb (by rw [logLinearPolicy_def]; exact (softmax_pos _ b).ne'))
          exact (mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul hA₁_le h2 (sq_nonneg _) hK_nn))
            (sq_nonneg η)).trans_eq (by ring)
        have herr_ν : l2NormSq (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ sk'.θBar - zStar.1))) ≤
            2 * η ^ 2 * K * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ sk'.θBar) := by
          rw [l2NormSq_smul]
          have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 A₂
            (logLinearPolicy (R := R₁) M₁ sk'.θBar - zStar.1)
          rw [GameTheory.l1NormVec_sub_comm] at h1
          have h2 : l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ sk'.θBar) ^ 2 ≤
              2 * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ sk'.θBar) :=
            l1NormVec_sq_le_two_mul_discreteKLDiv hgS
              (logLinearPolicy_mem_tildeDeltaPos_gen M₁ sk'.θBar).1.1
              (fun a ha ↦ absurd ha (by rw [logLinearPolicy_def]; exact (softmax_pos _ a).ne'))
          exact (mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul hA₂_le h2 (sq_nonneg _) hK_nn))
            (sq_nonneg η)).trans_eq (by ring)
        have hbar_kl : pairKL zStar (onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sk') ≤
            2 * (1 - η * τ) ^ k * pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
              (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0)) := by
          have hc := (hcen_all k).2.2
          have hcb := (onpgFA_policy_eq_tabular_psi_gen hM₁ hM₂ Q η τ 0 0 (k + 1)).2
          rw [hinit1, hinit2] at hcb
          have hcb' : onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sk' =
              onpgBarPolicy (onpgIter Qtilde η τ 0 0 (k + 1)) := by
            simpa only [Qtilde] using hcb
          rw [hcb', hFA_pol_0']
          linarith only [hc]
        have hpair : discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ sk'.νBar) +
            discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ sk'.θBar) =
            pairKL zStar (onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sk') := by
          rw [pairKL_def, add_comm]; rfl
        have hmul := mul_le_mul_of_nonneg_left hbar_kl (by positivity : 0 ≤ 2 * η ^ 2 * K)
        exact ((add_le_add herr_θ herr_ν).trans_eq (by rw [← mul_add, hpair])).trans
          (hmul.trans_eq (by ring))) t
    have h0θ : l2NormSq ((onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0).θ - θStar) ≤
        K / τ ^ 2 := by
      have hneg : (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0).θ - θStar =
          τ⁻¹ • (A₁ *ᵥ zStar.2) := by
        ext i
        rw [onpgFAIter_zero]
        change (0 : D₁ → ℝ) i - θStar i = _
        rw [Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul,
          show θStar i = -(A₁ *ᵥ zStar.2) i / τ from onpgFALimitTheta_apply M₁ Q τ zStar.2 i]
        ring
      rw [hneg, l2NormSq_smul, inv_pow]
      have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 A₁ zStar.2
      rw [l1NormVec_of_isProbDist hhS, one_pow, mul_one] at h1
      exact (mul_le_mul_of_nonneg_left (h1.trans hA₁_le) (by positivity)).trans_eq (by ring)
    have h0ν : l2NormSq ((onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0).ν - νStar) ≤
        K / τ ^ 2 := by
      have hneg : (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 0).ν - νStar =
          (-τ⁻¹) • (A₂ *ᵥ zStar.1) := by
        ext j
        rw [onpgFAIter_zero]
        change (0 : D₂ → ℝ) j - νStar j = _
        rw [Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul,
          show νStar j = (A₂ *ᵥ zStar.1) j / τ from onpgFALimitNu_apply M₂ Q τ zStar.1 j]
        ring
      rw [hneg, l2NormSq_smul, neg_sq, inv_pow]
      have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 A₂ zStar.1
      rw [l1NormVec_of_isProbDist hgS, one_pow, mul_one] at h1
      exact (mul_le_mul_of_nonneg_left (h1.trans hA₂_le) (by positivity)).trans_eq (by ring)
    have hC_le := lyapunov_C_div_le_fa hη0 hτ0 hητ_le hK_nn le_rfl hkl0_nn hkl0_le
    have hB_eq : K / τ ^ 2 + K / τ ^ 2 + 16 * K * L / τ ^ 2 = B_param := by
      dsimp only [B_param, K]; ring
    exact hl2_raw.trans
      (mul_le_mul_of_nonneg_left (by linarith only [h0θ, h0ν, hC_le, hB_eq]) hr_nn)
  refine ⟨?_, hkl_t1, hl2⟩
  have hpay_eq : entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ sT.θ)
      (logLinearPolicy (R := R₂) M₂ sT.ν) =
      entrRegMatrixPayoff Qtilde τ (softmax sTab.θ) (softmax sTab.ν) := by
    have h1 := congrArg Prod.fst hFA_pol_t1'.1
    have h2 := congrArg Prod.snd hFA_pol_t1'.1
    change logLinearPolicy (R := R₁) M₁ sT.θ = softmax sTab.θ at h1
    change logLinearPolicy (R := R₂) M₂ sT.ν = softmax sTab.ν at h2
    simp only [entrRegMatrixPayoff_def, Qtilde]
    rw [← matrixPayoff_psi_eq_of_mem_tildeDelta_gen Q
      (logLinearPolicy_mem_tildeDeltaPos_gen M₁ sT.θ).1
      (logLinearPolicy_mem_tildeDeltaPos_gen M₂ sT.ν).1, h1, h2]
  rw [hpay_eq]
  have hval := abs_entrRegMatrixPayoff_sub_value_le Qtilde hτ0 hM hQb sTab.θ sTab.ν
  obtain ⟨hinf_raw, _⟩ := onpg_param_con_of_halfWidth Qtilde hτ0 hη0 hM hstep1 hstep2 hQb hQa
    0 0 hgS hhS hs t
  rw [← mgMatrixOptTheta_eq_onpgLimit, ← mgMatrixOptNu_eq_onpgLimit] at hinf_raw
  have hθS_sq : ‖(0 : D₁ ⊕ R₁ → ℝ) - mgMatrixOptTheta Qtilde τ‖ ^ 2 ≤ U ^ 2 / τ ^ 2 := by
    have hnorm : ‖(0 : D₁ ⊕ R₁ → ℝ) - mgMatrixOptTheta Qtilde τ‖ ≤ U / τ := by
      rw [zero_sub, norm_neg]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hU hτ0.le)).mpr fun a ↦ ?_
      change |-(Qtilde *ᵥ zStar.2) a / τ| ≤ U / τ
      rw [abs_div, abs_neg, abs_of_pos hτ0]
      exact div_le_div_of_nonneg_right ((abs_mulVec_apply_le Qtilde zStar.2 a).trans
        (by rw [l1NormVec_of_isProbDist hhS, mul_one]; exact hQtilde_norm)) hτ0.le
    simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hνS_sq : ‖(0 : D₂ ⊕ R₂ → ℝ) - mgMatrixOptNu Qtilde τ‖ ^ 2 ≤ U ^ 2 / τ ^ 2 := by
    have hnorm : ‖(0 : D₂ ⊕ R₂ → ℝ) - mgMatrixOptNu Qtilde τ‖ ≤ U / τ := by
      rw [zero_sub, norm_neg]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hU hτ0.le)).mpr fun b ↦ ?_
      change |(Qtildeᵀ *ᵥ zStar.1) b / τ| ≤ U / τ
      rw [abs_div, abs_of_pos hτ0]
      exact div_le_div_of_nonneg_right ((abs_mulVec_apply_le Qtildeᵀ zStar.1 b).trans
        (by rw [matrixMaxNorm_transpose, l1NormVec_of_isProbDist hgS, mul_one]; exact hQtilde_norm))
        hτ0.le
    simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hkl_tab_le : pairKL zStar (onpgPolicy (onpgIter Qtilde η τ 0 0 0)) ≤ L := by
    rw [← hFA_pol_0']; exact hkl0_le
  have hkl_tab_nn : 0 ≤ pairKL zStar (onpgPolicy (onpgIter Qtilde η τ 0 0 0)) := by
    rw [← hFA_pol_0']; exact hkl0_nn
  have hC_inf := lyapunov_C_div_le_fa hη0 hτ0 hητ_le (sq_nonneg M_half)
    (pow_le_pow_left₀ hM hMU 2) hkl_tab_nn hkl_tab_le
  let B_inf := (2 + 16 * L) * U ^ 2 / τ ^ 2
  have hV0_inf : ‖(0 : D₁ ⊕ R₁ → ℝ) - mgMatrixOptTheta Qtilde τ‖ ^ 2 +
      ‖(0 : D₂ ⊕ R₂ → ℝ) - mgMatrixOptNu Qtilde τ‖ ^ 2 +
      2 * ((1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * M_half ^ 2 *
        pairKL zStar (onpgPolicy (onpgIter Qtilde η τ 0 0 0)))) / (η * τ) ≤ B_inf := by
    have heq : B_inf = U ^ 2 / τ ^ 2 + U ^ 2 / τ ^ 2 + 16 * U ^ 2 * L / τ ^ 2 := by
      dsimp only [B_inf]; ring
    linarith only [hθS_sq, hνS_sq, hC_inf, heq]
  have hinf : ‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ ^ 2 +
      ‖sTab.ν - mgMatrixOptNu Qtilde τ‖ ^ 2 ≤ (1 - η * τ / 2) ^ t * B_inf :=
    hinf_raw.trans (mul_le_mul_of_nonneg_left hV0_inf hr_nn)
  have hrt_ge : (1 - η * τ / 2) ^ t ≤ Real.sqrt ((1 - η * τ / 2) ^ t) := by
    have hsq : ((1 - η * τ / 2) ^ t) ^ 2 ≤ Real.sqrt ((1 - η * τ / 2) ^ t) ^ 2 := by
      rw [Real.sq_sqrt hr_nn]; nlinarith only [hr_nn, hr_le1]
    simpa [Real.sqrt_sq hr_nn, Real.sqrt_sq (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hkl_tab_t1 : pairKL zStar (softmax sTab.θ, softmax sTab.ν) ≤
      (1 - η * τ / 2) ^ t * L := by
    have h1 := hFA_pol_t1'.1
    change onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sT = (softmax sTab.θ, softmax sTab.ν) at h1
    rwa [← h1]
  have hterm1 : M_half * pairKL zStar (softmax sTab.θ, softmax sTab.ν) ≤
      U * L * Real.sqrt ((1 - η * τ / 2) ^ t) := by
    have hkl_nn : 0 ≤ pairKL zStar (softmax sTab.θ, softmax sTab.ν) :=
      pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne') (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    exact ((mul_le_mul hMU hkl_tab_t1 hkl_nn hU).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hrt_ge (mul_nonneg hU hL_nn))
  have hterm2 : 2 * τ * (‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ +
      ‖sTab.ν - mgMatrixOptNu Qtilde τ‖) ≤ U * (4 + 16 * L) * Real.sqrt ((1 - η * τ / 2) ^ t) := by
    have hcs : (‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ +
        ‖sTab.ν - mgMatrixOptNu Qtilde τ‖) ^ 2 ≤ 2 * ((1 - η * τ / 2) ^ t * B_inf) :=
      by nlinarith only [hinf,
        sq_nonneg (‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ - ‖sTab.ν - mgMatrixOptNu Qtilde τ‖)]
    have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * τ ^ 2)
    have h2 : 4 * τ ^ 2 * (2 * ((1 - η * τ / 2) ^ t * B_inf)) =
        (16 + 128 * L) * U ^ 2 * (1 - η * τ / 2) ^ t := by
      dsimp only [B_inf]; field_simp [hτ0.ne']; ring
    have h3 : 16 + 128 * L ≤ (4 + 16 * L) ^ 2 := by nlinarith only [hL_nn]
    have hsq : (2 * τ * (‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ +
        ‖sTab.ν - mgMatrixOptNu Qtilde τ‖)) ^ 2 ≤
        (U * (4 + 16 * L) * Real.sqrt ((1 - η * τ / 2) ^ t)) ^ 2 := by
      rw [mul_pow (U * (4 + 16 * L)), Real.sq_sqrt hr_nn]
      calc (2 * τ * (‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ +
              ‖sTab.ν - mgMatrixOptNu Qtilde τ‖)) ^ 2
          = 4 * τ ^ 2 * (‖sTab.θ - mgMatrixOptTheta Qtilde τ‖ +
              ‖sTab.ν - mgMatrixOptNu Qtilde τ‖) ^ 2 := by ring
        _ ≤ (16 + 128 * L) * U ^ 2 * (1 - η * τ / 2) ^ t := h1.trans_eq h2
        _ ≤ (4 + 16 * L) ^ 2 * U ^ 2 * (1 - η * τ / 2) ^ t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg U)) hr_nn
        _ = (U * (4 + 16 * L)) ^ 2 * (1 - η * τ / 2) ^ t := by ring
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs
  have hsum_eq : B_val * Real.sqrt ((1 - η * τ / 2) ^ t) =
      U * L * Real.sqrt ((1 - η * τ / 2) ^ t) +
        U * (4 + 16 * L) * Real.sqrt ((1 - η * τ / 2) ^ t) := by
    dsimp only [B_val]; ring
  linarith only [hval, hterm1, hterm2, hsum_eq]

/-- Uniform inner-loop value, KL, and `ℓ²` parameter convergence bounds for Algorithm 2
(`onpgFAIter`) initialized at `(0, 0)` over any matrix `Q` in `[m_Q, M_Q]` with half-width
`(M_Q - m_Q) / 2 ≤ M_half ≤ U`, `‖Q‖ ≤ U`, and feature left-inverse bound
`max ‖[(M₁ᵀ)⁻¹ | 0] P̃₁‖_F² ‖[(M₂ᵀ)⁻¹ | 0] P̃₂‖_F² ≤ F`. -/
theorem fa_inner_value_and_param_uniform_bound {D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [DecidableEq D₁] [Fintype R₁] [Nonempty R₁]
    [Fintype D₂] [DecidableEq D₂] [Fintype R₂] [Nonempty R₂]
    {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ} (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ η m_Q M_Q M_half U F : ℝ}
    (hτ0 : 0 < τ) (hη0 : 0 < η) (hM : 0 ≤ M_half) (hMU : M_half ≤ U) (hF : 0 ≤ F)
    (hQ_Icc : ∀ a b, m_Q ≤ Q a b ∧ Q a b ≤ M_Q)
    (hhalf : (M_Q - m_Q) / 2 ≤ M_half) (hQ_norm : ‖Q‖ ≤ U)
    (hF₁ : matrixFrobSq (leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁) ≤ F)
    (hF₂ : matrixFrobSq (leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂) ≤ F)
    (hstep1 : 2 * η * (τ + M_half) ≤ 1) (hstep2 : 4 * η * M_half ≤ 1) (t : ℕ) :
    let Qtilde := mgFAProjQ Q
    let zStar := entrRegMatrixSaddle Qtilde τ
    let L := Real.log (Fintype.card (D₁ ⊕ R₁)) + Real.log (Fintype.card (D₂ ⊕ R₂))
    let B_val := U * (4 + 17 * L)
    let B_param := F * (Fintype.card (D₁ ⊕ R₁) : ℝ) * (Fintype.card (D₂ ⊕ R₂) : ℝ) *
      ((2 + 16 * L) * U ^ 2 / τ ^ 2)
    let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ 0 0 (t + 1)
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ zStar.1
    |entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ sT.θ)
        (logLinearPolicy (R := R₂) M₂ sT.ν) - entrRegMatrixValue Qtilde τ| ≤
        B_val * Real.sqrt ((1 - η * τ / 2) ^ t) ∧
      pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sT) ≤
        (1 - η * τ / 2) ^ t * L ∧
      l2NormSq (sT.θ - θStar) + l2NormSq (sT.ν - νStar) ≤
        (1 - η * τ / 2) ^ t * B_param := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  exact fa_inner_value_and_param_uniform_bound_gen hM₁ hM₂ Q hτ0 hη0 hM hMU hF hQ_Icc hhalf
    hQ_norm hF₁ hF₂ hstep1 hstep2 t

/-- When `D` is empty (`|A_s| = 0`), every log-linear policy equals the uniform distribution. -/
theorem logLinearPolicy_empty {D R : Type*} [Fintype D] [Fintype R] [IsEmpty D]
    (M : Matrix D D ℝ) (θ : D → ℝ) :
    logLinearPolicy (R := R) M θ = fun _ ↦ (Fintype.card (D ⊕ R) : ℝ)⁻¹ := by
  ext a
  rw [logLinearPolicy_def]
  have hzero : (featureMatrix (R := R) M)ᵀ *ᵥ θ = 0 := by
    ext x
    rcases x with i | r
    · exact IsEmpty.elim ‹IsEmpty D› i
    · simp
  rw [hzero, softmax_zero]

/-- When both active action sets `D₁` and `D₂` are empty, `mgFAProjQ Q` is constant equal to the
uniform payoff, its regularized minimax value equals the uniform payoff, and its unique saddle point
is the uniform policy pair. -/
theorem mgFAProjQ_empty_spec {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Nonempty R₁] [IsEmpty D₁] [Fintype D₂] [DecidableEq D₂]
    [Fintype R₂] [Nonempty R₂] [IsEmpty D₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let u₁ : D₁ ⊕ R₁ → ℝ := fun _ ↦ (Fintype.card (D₁ ⊕ R₁) : ℝ)⁻¹
    let u₂ : D₂ ⊕ R₂ → ℝ := fun _ ↦ (Fintype.card (D₂ ⊕ R₂) : ℝ)⁻¹
    (∀ g : D₁ ⊕ R₁ → ℝ, g ∈ tildeDelta D₁ R₁ → g = u₁) ∧
      (∀ h : D₂ ⊕ R₂ → ℝ, h ∈ tildeDelta D₂ R₂ → h = u₂) ∧
      entrRegMatrixValue (mgFAProjQ Q) τ = entrRegMatrixPayoff Q τ u₁ u₂ ∧
      psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Q) τ).1 = u₁ ∧
      psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Q) τ).2 = u₂ ∧
      (0 < τ → entrRegMatrixSaddle (mgFAProjQ Q) τ = (u₁, u₂)) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro u₁ u₂
  have huniq1 : ∀ g : D₁ ⊕ R₁ → ℝ, g ∈ tildeDelta D₁ R₁ → g = u₁ := fun g hg ↦ by
    have hr := psiMatrix_mulVec_of_mem_tildeDelta hg
    ext x
    rcases x with i | r
    · exact IsEmpty.elim ‹IsEmpty D₁› i
    · rw [← hr, psiMatrix_mulVec_inr]
      have hsum : ∑ r' : R₁, g (Sum.inr r') = 1 := by
        simpa [Fintype.sum_sum_type] using hg.1.sum_eq_one
      have hcard : Fintype.card (D₁ ⊕ R₁) = Fintype.card R₁ := by simp
      simp only [hsum, mul_one, u₁, hcard]
  have huniq2 : ∀ h : D₂ ⊕ R₂ → ℝ, h ∈ tildeDelta D₂ R₂ → h = u₂ := fun h hh ↦ by
    have hr := psiMatrix_mulVec_of_mem_tildeDelta hh
    ext y
    rcases y with j | r
    · exact IsEmpty.elim ‹IsEmpty D₂› j
    · rw [← hr, psiMatrix_mulVec_inr]
      have hsum : ∑ r' : R₂, h (Sum.inr r') = 1 := by
        simpa [Fintype.sum_sum_type] using hh.1.sum_eq_one
      have hcard : Fintype.card (D₂ ⊕ R₂) = Fintype.card R₂ := by simp
      simp only [hsum, mul_one, u₂, hcard]
  have hQconst : ∀ a b, mgFAProjQ Q a b = matrixPayoff Q u₁ u₂ := fun a b ↦ by
    classical
    have ha : psiMatrix D₁ R₁ a = u₁ := by
      have hrow : psiMatrix D₁ R₁ a = psiMatrix D₁ R₁ *ᵥ Pi.single a (1 : ℝ) := by
        ext x
        have hs := congrFun (congrFun (psiMatrix_transpose (D := D₁) (R := R₁)) a) x
        simpa [Matrix.mulVec_single, Matrix.col_apply] using hs.symm
      have hpi : IsProbDist (Pi.single a (1 : ℝ)) :=
        isProbDist_iff.mpr ⟨fun y ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
      rw [hrow]
      exact huniq1 _ (psiMatrix_mulVec_mem_tildeDelta hpi)
    have hb : psiMatrix D₂ R₂ b = u₂ := by
      have hrow : psiMatrix D₂ R₂ b = psiMatrix D₂ R₂ *ᵥ Pi.single b (1 : ℝ) := by
        ext y
        have hs := congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) y
        simpa [Matrix.mulVec_single, Matrix.col_apply] using hs.symm
      have hpi : IsProbDist (Pi.single b (1 : ℝ)) :=
        isProbDist_iff.mpr ⟨fun y ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
      rw [hrow]
      exact huniq2 _ (psiMatrix_mulVec_mem_tildeDelta hpi)
    rw [mgFAProjQ_def, psiMatrix_transpose]
    simp only [Matrix.mul_apply, ha, matrixPayoff_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hsym : psiMatrix D₂ R₂ b' b = psiMatrix D₂ R₂ b b' := by
      simpa using congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) b'
    rw [hsym, hb]
  have hpay_const : ∀ p q, IsProbDist p → IsProbDist q →
      matrixPayoff (mgFAProjQ Q) p q = matrixPayoff Q u₁ u₂ := fun p q hp hq ↦ by
    rw [matrixPayoff_def]
    calc ∑ a, ∑ b, p a * mgFAProjQ Q a b * q b
        = ∑ a, ∑ b, p a * matrixPayoff Q u₁ u₂ * q b :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hQconst a b]
      _ = matrixPayoff Q u₁ u₂ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one,
            mul_one, one_mul]
  have hsad : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff (mgFAProjQ Q) τ) u₁ u₂ := fun p hp q hq ↦ by
    simp only [entrRegMatrixPayoff_def, hpay_const p u₂ hp GameTheory.isProbDist_uniform,
      hpay_const u₁ q GameTheory.isProbDist_uniform hq]
    have h1 := mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card hq) hτ
    have h2 := mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card hp) hτ
    rw [← shannonEntropy_uniform (A := D₂ ⊕ R₂)] at h1
    rw [← shannonEntropy_uniform (A := D₁ ⊕ R₁)] at h2
    linarith only [h1, h2]
  have hval : entrRegMatrixValue (mgFAProjQ Q) τ = entrRegMatrixPayoff Q τ u₁ u₂ := by
    have h := (GameTheory.maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
      continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
      GameTheory.isProbDist_uniform GameTheory.isProbDist_uniform
      (by simpa only [entrRegMatrixPayoff_eq_regMatrixPayoff] using hsad)).2
    rw [← entrRegMatrixPayoff_eq_regMatrixPayoff, ← entrRegMatrixValue_def] at h
    rw [← h, entrRegMatrixPayoff_def, entrRegMatrixPayoff_def,
      hpay_const u₁ u₂ GameTheory.isProbDist_uniform GameTheory.isProbDist_uniform]
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec (mgFAProjQ Q) hτ
  refine ⟨huniq1, huniq2, hval,
    huniq1 _ (psiMatrix_mulVec_mem_tildeDelta hgS),
    huniq2 _ (psiMatrix_mulVec_mem_tildeDelta hhS), fun hτ_pos ↦ ?_⟩
  rw [entrRegMatrixSaddle_def]
  exact GameTheory.regMatrixSaddle_eq_of_isSaddlePointOn one_pos hτ_pos
    isStronglyConvexWrt_l1NormVec_negShannonEntropy isStronglyConvexWrt_l1NormVec_negShannonEntropy
    continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
    GameTheory.isProbDist_uniform GameTheory.isProbDist_uniform
    (by simpa only [entrRegMatrixPayoff_eq_regMatrixPayoff] using hsad)

end InnerFABridge

end Papers.arxiv_2210_12812
