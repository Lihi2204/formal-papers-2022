module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2205_14996.RecurrentBlocks

/-!
# Almost Sure Recurrence of Polylogarithmic Floor Rademacher Walks (Remark 3)

This module formalizes Remark 3 (Section 3) and the integer ceiling-logarithm classification
(Abstract & Section 4) of Bhattacharya and Volkov (`arXiv:2205.14996`), deducing from Theorem 5
(`th:logint`, `ae_isRecurrentAt_int_eventually_blockWalk`) that for any $\gamma > 1$ and
$\beta \in (0, 1]$, the $\mathbf{a}$-walks with 0-based step sizes
$$a_i = \lfloor (\log_\gamma (i + 1))^\beta \rfloor, \qquad
  a_i = \lfloor (\log_\gamma (i + 2))^\beta \rfloor, \qquad
  a_i = \lceil \log_\gamma (i + 1) \rceil$$
are almost surely recurrent ($S(n) = 0$ i.o.).

## Main declarations

- `Papers.arxiv_2205_14996.ae_isRecurrentAt_floor_log_rpow`: Remark 3 (`i + 2` indexing).
- `Papers.arxiv_2205_14996.ae_isRecurrentAt_floor_log_rpow_succ`: Remark 3 (`i + 1` exact 0-based
  indexing corresponding to 1-based $a_k = \lfloor (\log_\gamma k)^\beta \rfloor$).
- `Papers.arxiv_2205_14996.ae_isRecurrentAt_ceil_log`: almost sure recurrence for
  $a_k = \lceil \log_\gamma k \rceil$ (`i ↦ ⌈log_γ (i + 1)⌉`).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`):
  - Abstract & Section 4: `ae_isRecurrentAt_ceil_log`.
  - Section 3, Remark 3: `ae_isRecurrentAt_floor_log_rpow`,
    `ae_isRecurrentAt_floor_log_rpow_succ`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2205_14996

section Remark3

private noncomputable def logPowerIdx (γ β : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) - 2

private noncomputable def logPowerBlockLen (γ β : ℝ) (K₁ k : ℕ) : ℕ :=
  if k < K₁ then 1
  else if k = K₁ then logPowerIdx γ β (K₁ + 1) - (K₁ - 1)
  else logPowerIdx γ β (k + 1) - logPowerIdx γ β k

private lemma logPowerIdx_le_iff {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β)
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    logPowerIdx γ β k ≤ i ↔ k ≤ Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β) := by
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ0
  have hlogi_pos : 0 < Real.log (i + 2) :=
    Real.log_pos (by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i])
  have hbase_nonneg : 0 ≤ Real.log (i + 2) / Real.log γ := div_nonneg hlogi_pos.le hlogγ_pos.le
  rw [Nat.le_floor_iff (Real.rpow_nonneg hbase_nonneg β)]
  have h_iff1 : logPowerIdx γ β k ≤ i ↔
      Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) ≤ (i : ℝ) + 2 := by
    dsimp [logPowerIdx]
    have hsub_iff : Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) - 2 ≤ i ↔
        Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) ≤ i + 2 := by omega
    rw [hsub_iff, Nat.ceil_le]
    push_cast
    rfl
  rw [h_iff1]
  constructor
  · intro hexp
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    have hdiv : (k : ℝ) ^ (1 / β) ≤ Real.log (i + 2) / Real.log γ :=
      (le_div_iff₀' hlogγ_pos).mpr hlog
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) hdiv hβ0.le
    rw [← Real.rpow_mul hk_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at hrpow
    exact hrpow
  · intro hrpow
    have hrpow' := Real.rpow_le_rpow hk_pos.le hrpow hinv_pos.le
    rw [← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hβ0.ne', Real.rpow_one] at hrpow'
    have hmul : Real.log γ * (k : ℝ) ^ (1 / β) ≤ Real.log (i + 2) :=
      (le_div_iff₀' hlogγ_pos).mp hrpow'
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i])] at hexp

private lemma rpow_succ_sub_ge_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / β) - (k : ℝ) ^ (1 / β) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinv_ge1 : 1 ≤ 1 / β := one_le_one_div hβ0 hβ1
  have h1 : ((k : ℝ) + 1) ^ (1 / β) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / β - 1) := by
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < (k : ℝ) + 1), Real.rpow_one]; field_simp
  have h2 : (k : ℝ) ^ (1 / β - 1) ≤ ((k : ℝ) + 1) ^ (1 / β - 1) :=
    Real.rpow_le_rpow hk_pos.le (by linarith) (by linarith)
  have h3 : (k : ℝ) * (k : ℝ) ^ (1 / β - 1) = (k : ℝ) ^ (1 / β) := by
    rw [Real.rpow_sub hk_pos, Real.rpow_one]; field_simp
  have h4 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / β - 1) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hk) (by linarith)
  push_cast
  nlinarith

private lemma exp_rpow_succ_sub_ge {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * ((Real.exp (Real.log γ) - 1) / 2) * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) ≤
      Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β)) -
        Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hstep := rpow_succ_sub_ge_one hβ0 hβ1 hk
  have hexp_mul : Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β)) =
      Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) *
        Real.exp (Real.log γ * (((k + 1 : ℕ) : ℝ) ^ (1 / β) - (k : ℝ) ^ (1 / β))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_sub_ge : Real.exp (Real.log γ) ≤
      Real.exp (Real.log γ * (((k + 1 : ℕ) : ℝ) ^ (1 / β) - (k : ℝ) ^ (1 / β))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [hexp_mul]
  nlinarith [Real.exp_pos (Real.log γ * (k : ℝ) ^ (1 / β))]

private lemma logPowerIdx_ge_self {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_idx : (4 / (Real.log γ) ^ 2) + 4 ≤ (k : ℝ)) :
    k ≤ logPowerIdx γ β k := by
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hinv_ge1 : 1 ≤ 1 / β := one_le_one_div hβ0 hβ1
  have hrp_ge : (k : ℝ) ≤ (k : ℝ) ^ (1 / β) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk1) hinv_ge1
  have hexp_ge_add : (k : ℝ) + 2 ≤ Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
    have hexp_half : (Real.log γ / 2) * (k : ℝ) ≤ Real.exp ((Real.log γ / 2) * (k : ℝ)) := by
      linarith [Real.add_one_le_exp ((Real.log γ / 2) * (k : ℝ))]
    have hexp_sq : ((Real.log γ / 2) * (k : ℝ)) ^ 2 ≤ Real.exp (Real.log γ * (k : ℝ)) := by
      have heq : Real.exp (Real.log γ * (k : ℝ)) =
          (Real.exp ((Real.log γ / 2) * (k : ℝ))) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hexp_half 2
    have hquad : (k : ℝ) + 2 ≤ ((Real.log γ / 2) * (k : ℝ)) ^ 2 := by
      have h1 : 4 ≤ (Real.log γ) ^ 2 * ((k : ℝ) - 4) := by
        have hsub : 4 / (Real.log γ) ^ 2 ≤ (k : ℝ) - 4 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg (Real.log γ))
        have hlog_sq_ne : (Real.log γ) ^ 2 ≠ 0 := pow_ne_zero 2 hlogγ_pos.ne'
        rw [mul_div_cancel₀ _ hlog_sq_ne] at hmul
        exact hmul
      have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by
        linarith [show (0 : ℝ) ≤ 4 / (Real.log γ) ^ 2 by positivity]
      nlinarith
    have hmono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrp_ge hlogγ_pos.le)
    linarith
  dsimp [logPowerIdx]
  have hceil := Nat.le_ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)))
  have : ((k + 2 : ℕ) : ℝ) ≤ (Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) : ℝ) := by
    push_cast; linarith
  have : k + 2 ≤ Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) := by exact_mod_cast this
  omega

private lemma logPowerIdx_le_exp {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_idx : (4 / (Real.log γ) ^ 2) + 4 ≤ (k : ℝ)) :
    (logPowerIdx γ β k : ℝ) ≤ Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
  have hceil := (Nat.ceil_lt_add_one
    (Real.exp_nonneg (Real.log γ * (k : ℝ) ^ (1 / β)))).le
  have hge2 := logPowerIdx_ge_self hγ hβ0 hβ1 hk1 hk_idx
  dsimp [logPowerIdx] at hge2 ⊢
  have hcast : ((Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) - 2 : ℕ) : ℝ) =
      (Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [hcast]
  linarith

private lemma logPowerIdx_succ_sub_ge {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hexp_k : (4 + 1 / ((Real.exp (Real.log γ) - 1) / 2)) + 1 ≤
      Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) :
    ((Real.exp (Real.log γ) - 1) / 2) * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) ≤
      ((logPowerIdx γ β (k + 1) - logPowerIdx γ β k : ℕ) : ℝ) := by
  set δ₀ : ℝ := (Real.exp (Real.log γ) - 1) / 2
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith [Real.one_lt_exp_iff.mpr hlogγ_pos]
  have hdiff : 2 * δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) ≤
      Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β)) -
        Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) :=
    exp_rpow_succ_sub_ge hγ hβ0 hβ1 hk
  have hceil1 := Nat.le_ceil (Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β)))
  have hceil0_hi := (Nat.ceil_lt_add_one
    (Real.exp_nonneg (Real.log γ * (k : ℝ) ^ (1 / β)))).le
  have hceil0_lo := Nat.le_ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)))
  have h1_le_δ : 1 ≤ δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
    have : 1 / δ₀ ≤ Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by linarith
    exact (div_le_iff₀' hδ₀_pos).mp this
  have h2_le_δ : 2 ≤ 2 * δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
    linarith [show 2 * δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) =
      2 * (δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) by ring]
  have hceil0_ge2 : 2 ≤ Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) := by
    have : (2 : ℝ) ≤ (Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) : ℝ) := by
      linarith [show (0 : ℝ) ≤ 1 / δ₀ by positivity]
    exact_mod_cast this
  have hsub_ge_nat : Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) + 1 ≤
      Nat.ceil (Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β))) := by
    have hcast : ((Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) + 1 : ℕ) : ℝ) ≤
        (Nat.ceil (Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β))) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    exact_mod_cast hcast
  have hcast_sub : ((logPowerIdx γ β (k + 1) - logPowerIdx γ β k : ℕ) : ℝ) =
      (logPowerIdx γ β (k + 1) : ℝ) - (logPowerIdx γ β k : ℝ) :=
    Nat.cast_sub (by dsimp [logPowerIdx]; omega)
  have hidx_k1 : (logPowerIdx γ β (k + 1) : ℝ) =
      (Nat.ceil (Real.exp (Real.log γ * ((k + 1 : ℕ) : ℝ) ^ (1 / β))) : ℝ) - 2 := by
    dsimp [logPowerIdx]; exact Nat.cast_sub (by omega)
  have hidx_k : (logPowerIdx γ β k : ℝ) =
      (Nat.ceil (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) : ℝ) - 2 := by
    dsimp [logPowerIdx]; exact Nat.cast_sub (by omega)
  rw [hcast_sub, hidx_k1, hidx_k]
  linarith

private lemma six_le_log_of_ge_404 {k : ℕ} (hk : 404 ≤ k) : (6 : ℝ) ≤ Real.log k := by
  have hk_r : (404 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp6 : Real.exp 6 ≤ (404 : ℝ) := by
    have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he6]
    have : (2.7182818286 : ℝ) ^ 6 ≤ 404 := by norm_num
    exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg 1) he1 6) this
  exact le_trans (by simpa using Real.log_le_log (Real.exp_pos 6) hexp6)
    (Real.log_le_log (by norm_num) hk_r)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Remark 3** (Section 3): for any $\gamma > 1$ and $\beta \in (0, 1]$, the $\mathbf{a}$-walk
with step sizes $a_i = \lfloor (\log_\gamma (i + 2))^\beta \rfloor$ is almost surely recurrent. -/
theorem ae_isRecurrentAt_floor_log_rpow {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∀ᵐ ω ∂P, IsRecurrentAt
      (fun i : ℕ ↦ (Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β) : ℝ)) X ω := by
  let aZ : ℕ → ℤ := fun i ↦ (Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β) : ℤ)
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hinv_ge1 : 1 ≤ 1 / β := one_le_one_div hβ0 hβ1
  let δ₀ : ℝ := (Real.exp (Real.log γ) - 1) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith [Real.one_lt_exp_iff.mpr hlogγ_pos]
  have h_tendsto_exp :
      Tendsto (fun k : ℕ ↦ Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hlogγ_pos
      ((tendsto_rpow_atTop (one_div_pos.mpr hβ0)).comp tendsto_natCast_atTop_atTop))
  obtain ⟨K_init, hK_init⟩ :=
    eventually_atTop.mp ((tendsto_atTop.mp h_tendsto_exp) ((4 + (1 / δ₀)) + 1))
  let K_idx : ℕ := Nat.ceil (4 / (Real.log γ) ^ 2) + 4
  let K₁ : ℕ := max (max K_init K_idx) 2
  have hk_ge_idx_of_K1 : ∀ k ≥ K₁, (4 / (Real.log γ) ^ 2) + 4 ≤ (k : ℝ) := by
    intro k hk
    have hle_nat : K_idx ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
    have h1 : ((K_idx : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle_nat
    have hceil := Nat.le_ceil (4 / (Real.log γ) ^ 2)
    dsimp [K_idx] at h1
    push_cast at h1
    linarith
  have h_idx_ge_self : ∀ k ≥ K₁, k ≤ logPowerIdx γ β k := fun k hk ↦
    logPowerIdx_ge_self hγ hβ0 hβ1 (by omega) (hk_ge_idx_of_K1 k hk)
  have h_diff_k_ge : ∀ k ≥ K₁,
      δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) ≤
        ((logPowerIdx γ β (k + 1) - logPowerIdx γ β k : ℕ) : ℝ) := by
    intro k hk
    have hk_Kinit : K_init ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    exact logPowerIdx_succ_sub_ge hγ hβ0 hβ1 (by omega) (hK_init k hk_Kinit)
  let L : ℕ → ℕ := logPowerBlockLen γ β K₁
  have hL_pos : ∀ k ≥ 1, 1 ≤ L k := by
    intro k hk
    dsimp [L, logPowerBlockLen]
    split_ifs with hlt heq
    · exact le_rfl
    · have := h_idx_ge_self (K₁ + 1) (by omega); omega
    · have hd := h_diff_k_ge k (by omega)
      have hpos : (0 : ℝ) < ((logPowerIdx γ β (k + 1) - logPowerIdx γ β k : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_pos hδ₀_pos (Real.exp_pos _)) hd
      exact_mod_cast hpos
  have hblockStart_eq_idx : ∀ k ≥ K₁ + 1, blockStart L k = logPowerIdx γ β k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        have hsplit : blockStart L (K₁ + 1) = blockStart L K₁ + L K₁ :=
          blockStart_succ L (by omega : 1 ≤ K₁)
        have hbefore : blockStart L K₁ = K₁ - 1 := by
          calc blockStart L K₁ = ∑ _j ∈ Finset.Ico 1 K₁, 1 := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hj_lt : j < K₁ := (Finset.mem_Ico.mp hj).2
                simp [L, logPowerBlockLen, hj_lt]
            _ = K₁ - 1 := by simp
        have hLK₁ : L K₁ = logPowerIdx γ β (K₁ + 1) - (K₁ - 1) := by
          dsimp [L, logPowerBlockLen]; split_ifs <;> omega
        have hidx_ge : K₁ - 1 ≤ logPowerIdx γ β (K₁ + 1) := by
          have := h_idx_ge_self (K₁ + 1) (by omega); omega
        rw [hsplit, hbefore, hLK₁]
        omega
    | succ k hk ih =>
        rw [blockStart_succ L (by omega), ih]
        have hLk : L k = logPowerIdx γ β (k + 1) - logPowerIdx γ β k := by
          dsimp [L, logPowerBlockLen]; split_ifs <;> omega
        have hidx_le : logPowerIdx γ β k ≤ logPowerIdx γ β (k + 1) := by
          have hd := h_diff_k_ge k (by omega)
          have hpos : (0 : ℝ) < ((logPowerIdx γ β (k + 1) - logPowerIdx γ β k : ℕ) : ℝ) :=
            lt_of_lt_of_le (mul_pos hδ₀_pos (Real.exp_pos _)) hd
          have : 1 ≤ logPowerIdx γ β (k + 1) - logPowerIdx γ β k := by exact_mod_cast hpos
          omega
        rw [hLk]
        omega
  have ha_eq : ∀ i ≥ blockStart L (K₁ + 1), aZ i = (blockIndex L i : ℤ) := by
    intro i hi
    obtain ⟨hk1, hstart1, hstart2⟩ := blockIndex_spec hL_pos i
    have hk_ge : K₁ + 1 ≤ blockIndex L i := by
      by_contra hlt
      have := blockStart_mono L (by omega : blockIndex L i + 1 ≤ K₁ + 1)
      omega
    rw [hblockStart_eq_idx _ hk_ge] at hstart1
    rw [hblockStart_eq_idx _ (by omega : K₁ + 1 ≤ blockIndex L i + 1)] at hstart2
    have hge : blockIndex L i ≤ Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β) :=
      (logPowerIdx_le_iff hγ hβ0 hk1 i).mp hstart1
    have hlt : ¬ (blockIndex L i + 1 ≤ Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β)) := by
      rw [← logPowerIdx_le_iff hγ hβ0 (by omega) i]
      omega
    have heq_nat : Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β) = blockIndex L i := by omega
    dsimp [aZ]
    exact_mod_cast heq_nat
  let C_past : ℝ := δ₀ * Real.exp (-Real.log γ) * (Real.log γ / 6) ^ 2
  have hC_past_pos : 0 < C_past := by dsimp [C_past]; positivity
  let C_pow : ℝ := δ₀ * (Real.log γ / 5) ^ 5
  have hC_pow_pos : 0 < C_pow := by dsimp [C_pow]; positivity
  let k₀ : ℕ := max (K₁ + 2) (max 404 (max (Nat.ceil (Real.exp (3 / C_past)) + 1)
    (Nat.ceil (1 / C_pow) + 1)))
  have hL_ge_exp : ∀ k ≥ k₀, δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) ≤ (L k : ℝ) := by
    intro k hk
    have hk_gt : K₁ < k := by dsimp [k₀] at hk; omega
    have hLk : L k = logPowerIdx γ β (k + 1) - logPowerIdx γ β k := by
      dsimp [L, logPowerBlockLen]; split_ifs <;> omega
    rw [hLk]
    exact h_diff_k_ge k (by omega)
  have h_idx_le_exp : ∀ k ≥ K₁ + 1,
      (logPowerIdx γ β k : ℝ) ≤ Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := fun k hk ↦
    logPowerIdx_le_exp hγ hβ0 hβ1 (by omega) (hk_ge_idx_of_K1 k (by omega))
  have hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + 1) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)) := by
    intro k k' hk'0 hk'k hgap
    have hsum_eq : ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) = (logPowerIdx γ β (k' + 1) : ℝ) := by
      rw [← Nat.cast_sum, ← blockStart_eq_sum_Icc,
        hblockStart_eq_idx (k' + 1) (by dsimp [k₀] at hk'0; omega)]
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) := by
      rw [hsum_eq]
      have : 1 ≤ logPowerIdx γ β (k' + 1) := le_trans (by omega : 1 ≤ k' + 1)
        (h_idx_ge_self (k' + 1) (by dsimp [k₀] at hk'0; omega))
      positivity
    have hsum_le := h_idx_le_exp (k' + 1) (by dsimp [k₀] at hk'0; omega)
    rw [← hsum_eq] at hsum_le
    have hLk_ge := hL_ge_exp k (by omega)
    have hpow_diff_ge : (k : ℝ) - ((k' + 1 : ℕ) : ℝ) ≤
        (k : ℝ) ^ (1 / β) - ((k' + 1 : ℕ) : ℝ) ^ (1 / β) := by
      have hk_ge404 : 404 ≤ k := by dsimp [k₀] at hk'0; omega
      have hlog_ge6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_404 hk_ge404
      have hk_diff2 : k' + 1 ≤ k := by
        have h2 : (2 : ℝ) ≤ (k : ℝ) - (k' : ℝ) := by linarith
        have hnat : k' + 2 ≤ k := by
          exact_mod_cast (show ((k' + 2 : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
        omega
      clear hk'k hgap hLk_ge hk_ge404 hlog_ge6
      induction k, hk_diff2 using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
          have hstep := rpow_succ_sub_ge_one hβ0 hβ1 (by omega : 1 ≤ n)
          push_cast at hstep ih ⊢
          linarith
    have hexp_ratio : Real.exp (Real.log γ * (Real.log k / 3 - 1)) ≤
        Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) /
          Real.exp (Real.log γ * ((k' + 1 : ℕ) : ℝ) ^ (1 / β)) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log γ * (Real.log k / 3 - 1) ≤
          Real.log γ * ((k : ℝ) - ((k' + 1 : ℕ) : ℝ)) := by
        push_cast; nlinarith
      nlinarith
    have hexp_quad : C_past * (Real.log k) ^ 2 ≤
        δ₀ * Real.exp (Real.log γ * (Real.log k / 3 - 1)) := by
      have hsplit : Real.exp (Real.log γ * (Real.log k / 3 - 1)) =
          Real.exp (-Real.log γ) * (Real.exp ((Real.log γ / 6) * Real.log k)) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hlogk_nonneg : 0 ≤ Real.log k := Real.log_nonneg (by
        have : 1 ≤ k := by dsimp [k₀] at hk'0; omega
        exact_mod_cast this)
      have hlin : (Real.log γ / 6) * Real.log k ≤ Real.exp ((Real.log γ / 6) * Real.log k) := by
        linarith [Real.add_one_le_exp ((Real.log γ / 6) * Real.log k)]
      have hsq : ((Real.log γ / 6) * Real.log k) ^ 2 ≤
          (Real.exp ((Real.log γ / 6) * Real.log k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      dsimp [C_past]
      have hmul := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg hδ₀_pos.le (Real.exp_pos (-Real.log γ)).le)
      linarith [show δ₀ * Real.exp (-Real.log γ) * ((Real.log γ / 6) * Real.log k) ^ 2 =
        δ₀ * Real.exp (-Real.log γ) * (Real.log γ / 6) ^ 2 * Real.log k ^ 2 by ring]
    have hlogk_ge_thr : 3 / C_past ≤ Real.log k := by
      have hk_ge : Nat.ceil (Real.exp (3 / C_past)) + 1 ≤ k := by dsimp [k₀] at hk'0; omega
      have hexp_le : Real.exp (3 / C_past) ≤ (k : ℝ) := by
        have h1 := Nat.le_ceil (Real.exp (3 / C_past))
        have h2 : (Nat.ceil (Real.exp (3 / C_past)) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil _ ≤ k)
        linarith
      simpa using Real.log_le_log (Real.exp_pos _) hexp_le
    calc (2 + 1) * Real.log k
        = 3 * Real.log k := by ring
      _ ≤ C_past * (Real.log k) ^ 2 := by
          have : 3 ≤ C_past * Real.log k := (div_le_iff₀' hC_past_pos).mp hlogk_ge_thr
          nlinarith [show 0 ≤ Real.log k by positivity]
      _ ≤ δ₀ * Real.exp (Real.log γ * (Real.log k / 3 - 1)) := hexp_quad
      _ ≤ δ₀ * (Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) /
            Real.exp (Real.log γ * ((k' + 1 : ℕ) : ℝ) ^ (1 / β))) := by gcongr
      _ = (δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) /
            Real.exp (Real.log γ * ((k' + 1 : ℕ) : ℝ) ^ (1 / β)) := by ring
      _ ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)) :=
          div_le_div₀ (by positivity) hLk_ge hsum_pos hsum_le
  have hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      2 * (δ₀ / 2) ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)) := by
    intro k k' hk'0 hk'k hgap
    have hk_ge404 : 404 ≤ k := by dsimp [k₀] at hk'0; omega
    have hlog_ge6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_404 hk_ge404
    have hk_diff2 : k' + 2 ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) - (k' : ℝ) := by linarith
      exact_mod_cast (show ((k' + 2 : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
    have hsum_pos : 0 < ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L (k' + 1) : ℝ) := by exact_mod_cast hL_pos (k' + 1) (by omega)
      have hle : (L (k' + 1) : ℝ) ≤ ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      linarith
    have hsum_le : ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) ≤
        Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
      have hsub : ∑ j ∈ Finset.Ico (k' + 1) k, L j ≤ blockStart L k := by
        rw [blockStart_def]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
      rw [hblockStart_eq_idx k (by dsimp [k₀] at hk'0; omega)] at hsub
      have hsub_r : ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) ≤ (logPowerIdx γ β k : ℝ) := by
        exact_mod_cast hsub
      exact le_trans hsub_r (h_idx_le_exp k (by dsimp [k₀] at hk'0; omega))
    have hLk_ge := hL_ge_exp k (by omega)
    calc 2 * (δ₀ / 2) = δ₀ := by ring
      _ = (δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β))) /
            Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by field_simp
      _ ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)) :=
          div_le_div₀ (by positivity) hLk_ge hsum_pos hsum_le
  have hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k := by
    intro k hk
    have hk_ge1 : 1 ≤ k := by dsimp [k₀] at hk; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have hrp_ge : (k : ℝ) ≤ (k : ℝ) ^ (1 / β) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk_ge1) hinv_ge1
    have hexp_ge : C_pow * (k : ℝ) ^ 5 ≤ δ₀ * Real.exp (Real.log γ * (k : ℝ) ^ (1 / β)) := by
      have hlin : (Real.log γ / 5) * (k : ℝ) ≤ Real.exp ((Real.log γ / 5) * (k : ℝ)) := by
        linarith [Real.add_one_le_exp ((Real.log γ / 5) * (k : ℝ))]
      have hpow5 : ((Real.log γ / 5) * (k : ℝ)) ^ 5 ≤ Real.exp (Real.log γ * (k : ℝ)) := by
        have heq : Real.exp (Real.log γ * (k : ℝ)) =
            (Real.exp ((Real.log γ / 5) * (k : ℝ))) ^ 5 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [heq]
        exact pow_le_pow_left₀ (by positivity) hlin 5
      have hmono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrp_ge hlogγ_pos.le)
      dsimp [C_pow]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hpow5 hmono) hδ₀_pos.le
      linarith [show δ₀ * ((Real.log γ / 5) * (k : ℝ)) ^ 5 =
        δ₀ * (Real.log γ / 5) ^ 5 * (k : ℝ) ^ 5 by ring]
    have hk_ge_thr : 1 / C_pow ≤ (k : ℝ) := by
      have hk_nat : Nat.ceil (1 / C_pow) + 1 ≤ k := by dsimp [k₀] at hk; omega
      have h1 := Nat.le_ceil (1 / C_pow)
      have h2 : (Nat.ceil (1 / C_pow) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ ≤ k)
      linarith
    have hLk_ge := hL_ge_exp k hk
    have hreal : ((k ^ 4 : ℕ) : ℝ) ≤ (L k : ℝ) := by
      push_cast
      have : 1 ≤ C_pow * (k : ℝ) := (div_le_iff₀' hC_pow_pos).mp hk_ge_thr
      nlinarith [pow_pos hk_pos 4]
    exact_mod_cast hreal
  exact ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three hX hL_pos zero_lt_one
    (half_pos hδ₀_pos) k₀ hL_past hL_mid hL_pow aZ (K₁ + 1) (by omega) ha_eq

/-- **Remark 3 (exact 0-based indexing)** (Section 3): for any $\gamma > 1$ and
$\beta \in (0, 1]$, the $\mathbf{a}$-walk with 0-based step sizes
$a_i = \lfloor (\log_\gamma (i + 1))^\beta \rfloor$ (corresponding to 1-based
$a_k = \lfloor (\log_\gamma k)^\beta \rfloor$, $k \ge 1$) is almost surely recurrent. -/
theorem ae_isRecurrentAt_floor_log_rpow_succ {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {γ β : ℝ} (hγ : 1 < γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∀ᵐ ω ∂P, IsRecurrentAt
      (fun i : ℕ ↦ (Nat.floor ((Real.log (i + 1) / Real.log γ) ^ β) : ℝ)) X ω := by
  let a : ℕ → ℝ := fun i ↦ (Nat.floor ((Real.log (i + 1) / Real.log γ) ^ β) : ℝ)
  have ha0 : a 0 = 0 := by
    dsimp [a]
    simp [Real.zero_rpow hβ0.ne']
  have harg : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := fun i ↦ by push_cast; ring
  have hsucc : (fun i : ℕ ↦ a (i + 1)) =
      fun i : ℕ ↦ (Nat.floor ((Real.log (i + 2) / Real.log γ) ^ β) : ℝ) := by
    ext i
    simp only [a, harg]
  change ∀ᵐ ω ∂P, IsRecurrentAt a X ω
  rw [← ae_isRecurrentAt_succ_iff hX ha0, hsucc]
  exact ae_isRecurrentAt_floor_log_rpow hX hγ hβ0 hβ1

private noncomputable def ceilLogIdx (γ : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (γ ^ (k - 1))

private noncomputable def ceilLogBlockLen (γ : ℝ) (K₁ k : ℕ) : ℕ :=
  if k < K₁ then 1
  else if k = K₁ then ceilLogIdx γ (K₁ + 1) - (K₁ - 1)
  else ceilLogIdx γ (k + 1) - ceilLogIdx γ k

private lemma ceilLogIdx_le_iff {γ : ℝ} (hγ : 1 < γ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ceilLogIdx γ k ≤ i ↔ k ≤ Nat.ceil (Real.log (i + 1) / Real.log γ) := by
  have hγ0 : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  dsimp [ceilLogIdx]
  have hlhs : Nat.floor (γ ^ (k - 1)) ≤ i ↔ γ ^ (k - 1) < ((i + 1 : ℕ) : ℝ) := by
    have h1 : Nat.floor (γ ^ (k - 1)) ≤ i ↔ Nat.floor (γ ^ (k - 1)) < i + 1 := by omega
    rw [h1, Nat.floor_lt (pow_nonneg hγ0.le _)]
  have hrhs : k ≤ Nat.ceil (Real.log (i + 1) / Real.log γ) ↔
      ((k - 1 : ℕ) : ℝ) < Real.log (i + 1) / Real.log γ := by
    have h1 : k ≤ Nat.ceil (Real.log (i + 1) / Real.log γ) ↔
        ¬ (Nat.ceil (Real.log (i + 1) / Real.log γ) ≤ k - 1) := by omega
    rw [h1, Nat.ceil_le, not_le]
  rw [hlhs, hrhs, lt_div_iff₀ hlogγ_pos]
  have hpow : γ ^ (k - 1) = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log γ) := by
    rw [Real.exp_nat_mul, Real.exp_log hγ0]
  have hi_exp : ((i + 1 : ℕ) : ℝ) = Real.exp (Real.log (i + 1)) := by
    push_cast
    rw [Real.exp_log hi1_pos]
  rw [hpow, hi_exp, Real.exp_lt_exp]

private lemma ceilLogIdx_ge_self {γ : ℝ} (hγ : 1 < γ) {k : ℕ} (hk2 : 2 ≤ k)
    (hk_idx : (4 / (Real.log γ) ^ 2) + 5 ≤ (k : ℝ)) :
    k ≤ ceilLogIdx γ k := by
  have hγ0 : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  let m : ℕ := k - 1
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpow_ge : (k : ℝ) ≤ γ ^ m := by
    have hexp_eq : γ ^ m = (Real.exp ((Real.log γ / 2) * (m : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((Real.log γ / 2) * (m : ℝ)) =
        (m : ℝ) * Real.log γ by push_cast; ring, Real.exp_nat_mul, Real.exp_log hγ0]
    have hlin : (Real.log γ / 2) * (m : ℝ) ≤ Real.exp ((Real.log γ / 2) * (m : ℝ)) := by
      linarith [Real.add_one_le_exp ((Real.log γ / 2) * (m : ℝ))]
    have hsq : ((Real.log γ / 2) * (m : ℝ)) ^ 2 ≤ γ ^ m := by
      rw [hexp_eq]
      exact pow_le_pow_left₀ (by positivity) hlin 2
    have hquad : (k : ℝ) ≤ ((Real.log γ / 2) * (m : ℝ)) ^ 2 := by
      have hsub : 4 / (Real.log γ) ^ 2 ≤ (m : ℝ) - 4 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg (Real.log γ))
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hlogγ_pos.ne')] at hmul
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
        linarith [show (0 : ℝ) ≤ 4 / (Real.log γ) ^ 2 by positivity]
      nlinarith
    exact le_trans hquad hsq
  dsimp [ceilLogIdx]
  exact (Nat.le_floor_iff (pow_nonneg hγ0.le _)).mpr hpow_ge

private lemma log_div_three_le_div_log_sub_two {k : ℕ} (hk : 404 ≤ k) :
    Real.log k / 3 ≤ (k : ℝ) / Real.log k - 2 := by
  have hlog6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_404 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let u : ℝ := Real.log k / 3
  have hu2 : (2 : ℝ) ≤ u := by dsimp [u]; linarith
  have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hcube : (1 + u) ^ 3 ≤ (k : ℝ) := by
    calc (1 + u) ^ 3 ≤ (Real.exp u) ^ 3 := pow_le_pow_left₀ (by positivity) h1u 3
      _ = Real.exp (Real.log k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [u]
          ring
      _ = (k : ℝ) := Real.exp_log hk_pos
  rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
  have hpoly : (Real.log k / 3 + 2) * Real.log k = 3 * u ^ 2 + 6 * u := by dsimp [u]; ring
  rw [hpoly]
  have hu_sq : 2 * u ≤ u ^ 2 := by nlinarith
  nlinarith

/-- **Recurrence for integer ceiling-logarithm step sizes** (Abstract & Section 4): for any
$\gamma > 1$, the $\mathbf{a}$-walk with 0-based step sizes
$a_i = \lceil \log_\gamma (i + 1) \rceil$ (corresponding to 1-based
$a_k = \lceil \log_\gamma k \rceil$, $k \ge 1$) is almost surely recurrent. -/
theorem ae_isRecurrentAt_ceil_log {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {γ : ℝ} (hγ : 1 < γ) :
    ∀ᵐ ω ∂P, IsRecurrentAt
      (fun i : ℕ ↦ (Nat.ceil (Real.log (i + 1) / Real.log γ) : ℝ)) X ω := by
  let aZ : ℕ → ℤ := fun i ↦ (Nat.ceil (Real.log (i + 1) / Real.log γ) : ℤ)
  have hγ0 : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  let δ₁ : ℝ := (γ - 1) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
  obtain ⟨K_init, hK_init⟩ :=
    eventually_atTop.mp ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hγ))
      ((1 / δ₁) + 2))
  let K_idx : ℕ := Nat.ceil (4 / (Real.log γ) ^ 2) + 5
  let K₁ : ℕ := max (max (K_init + 1) K_idx) 2
  have h_idx_ge_self : ∀ k ≥ K₁, k ≤ ceilLogIdx γ k := fun k hk ↦ by
    have hle : K_idx ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
    have h1 : (K_idx : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
    have hceil := Nat.le_ceil (4 / (Real.log γ) ^ 2)
    dsimp [K_idx] at h1; push_cast at h1
    exact ceilLogIdx_ge_self hγ (by omega) (by linarith)
  have h_diff_k_ge : ∀ k ≥ K₁,
      δ₁ * γ ^ (k - 1) ≤ ((ceilLogIdx γ (k + 1) - ceilLogIdx γ k : ℕ) : ℝ) := by
    intro k hk
    have hk_init : K_init ≤ k - 1 := by
      have : K_init + 1 ≤ k :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      omega
    have hpow_big : (1 / δ₁) + 2 ≤ γ ^ (k - 1) := hK_init (k - 1) hk_init
    have h1_le_δ : 1 ≤ δ₁ * γ ^ (k - 1) :=
      (div_le_iff₀' hδ₁_pos).mp (by linarith)
    have hpow_succ : γ ^ k = γ * γ ^ (k - 1) := by
      have hk1 : 1 ≤ k := by omega
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hfl_hi := Nat.sub_one_lt_floor (γ ^ k)
    have hfl_lo := Nat.floor_le (pow_nonneg hγ0.le (k - 1))
    have hsub_r : δ₁ * γ ^ (k - 1) ≤
        (Nat.floor (γ ^ k) : ℝ) - (Nat.floor (γ ^ (k - 1)) : ℝ) := by
      dsimp [δ₁] at h1_le_δ ⊢
      nlinarith
    have hle_fl : ceilLogIdx γ k ≤ ceilLogIdx γ (k + 1) :=
      Nat.floor_mono (pow_le_pow_right₀ hγ.le (by omega))
    rw [Nat.cast_sub hle_fl]
    dsimp [ceilLogIdx]
    simpa using hsub_r
  let L : ℕ → ℕ := ceilLogBlockLen γ K₁
  have hL_pos : ∀ k ≥ 1, 1 ≤ L k := by
    intro k hk
    dsimp [L, ceilLogBlockLen]
    split_ifs with hlt heq
    · exact le_rfl
    · have := h_idx_ge_self (K₁ + 1) (by omega); omega
    · have hd := h_diff_k_ge k (by omega)
      have hpos : (0 : ℝ) < ((ceilLogIdx γ (k + 1) - ceilLogIdx γ k : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hd
      exact_mod_cast hpos
  have hblockStart_eq_idx : ∀ k ≥ K₁ + 1, blockStart L k = ceilLogIdx γ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        rw [blockStart_succ L (by omega : 1 ≤ K₁)]
        have hbefore : blockStart L K₁ = K₁ - 1 := by
          calc blockStart L K₁ = ∑ _j ∈ Finset.Ico 1 K₁, 1 := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                simp [L, ceilLogBlockLen, (Finset.mem_Ico.mp hj).2]
            _ = K₁ - 1 := by simp
        have hLK₁ : L K₁ = ceilLogIdx γ (K₁ + 1) - (K₁ - 1) := by
          dsimp [L, ceilLogBlockLen]; split_ifs <;> omega
        have := h_idx_ge_self (K₁ + 1) (by omega)
        rw [hbefore, hLK₁]; omega
    | succ k hk ih =>
        rw [blockStart_succ L (by omega), ih]
        have hLk : L k = ceilLogIdx γ (k + 1) - ceilLogIdx γ k := by
          dsimp [L, ceilLogBlockLen]; split_ifs <;> omega
        have hd := h_diff_k_ge k (by omega)
        have hpos_r : (0 : ℝ) < ((ceilLogIdx γ (k + 1) - ceilLogIdx γ k : ℕ) : ℝ) :=
          lt_of_lt_of_le (by positivity) hd
        have hpos : 1 ≤ ceilLogIdx γ (k + 1) - ceilLogIdx γ k := by exact_mod_cast hpos_r
        rw [hLk]; omega
  have ha_eq : ∀ i ≥ blockStart L (K₁ + 1), aZ i = (blockIndex L i : ℤ) := by
    intro i hi
    obtain ⟨hk1, hstart1, hstart2⟩ := blockIndex_spec hL_pos i
    have hk_ge : K₁ + 1 ≤ blockIndex L i := by
      by_contra hlt
      have := blockStart_mono L (by omega : blockIndex L i + 1 ≤ K₁ + 1)
      omega
    rw [hblockStart_eq_idx _ hk_ge] at hstart1
    rw [hblockStart_eq_idx _ (by omega : K₁ + 1 ≤ blockIndex L i + 1)] at hstart2
    have hge : blockIndex L i ≤ Nat.ceil (Real.log (i + 1) / Real.log γ) :=
      (ceilLogIdx_le_iff hγ hk1 i).mp hstart1
    have hlt : ¬ (blockIndex L i + 1 ≤ Nat.ceil (Real.log (i + 1) / Real.log γ)) := by
      rw [← ceilLogIdx_le_iff hγ (by omega) i]; omega
    dsimp [aZ]; exact_mod_cast (show Nat.ceil (Real.log (i + 1) / Real.log γ) = blockIndex L i
      by omega)
  let C_past : ℝ := δ₁ * Real.exp (-Real.log γ) * (Real.log γ / 6) ^ 2
  have hC_past_pos : 0 < C_past := by dsimp [C_past]; positivity
  let C_pow : ℝ := δ₁ * Real.exp (-Real.log γ) * (Real.log γ / 5) ^ 5
  have hC_pow_pos : 0 < C_pow := by dsimp [C_pow]; positivity
  let k₀ : ℕ := max (K₁ + 2) (max 404 (max (Nat.ceil (Real.exp (3 / C_past)) + 1)
    (Nat.ceil (1 / C_pow) + 1)))
  have hL_ge_pow : ∀ k ≥ k₀, δ₁ * γ ^ (k - 1) ≤ (L k : ℝ) := fun k hk ↦ by
    have hLk : L k = ceilLogIdx γ (k + 1) - ceilLogIdx γ k := by
      dsimp [L, ceilLogBlockLen]; split_ifs <;> (dsimp [k₀] at hk; omega)
    rw [hLk]; exact h_diff_k_ge k (by dsimp [k₀] at hk; omega)
  have hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + 1) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)) := by
    intro k k' hk'0 hk'k hgap_full
    have hk_404 : 404 ≤ k := by dsimp [k₀] at hk'0; omega
    have hgap : Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) :=
      le_trans (log_div_three_le_div_log_sub_two hk_404) hgap_full
    have hlog6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_404 hk_404
    have hk_diff2 : k' + 1 ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) - (k' : ℝ) := by linarith
      have : k' + 2 ≤ k := by
        exact_mod_cast (show ((k' + 2 : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
      omega
    have hsum_eq : ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) = (ceilLogIdx γ (k' + 1) : ℝ) := by
      rw [← Nat.cast_sum, ← blockStart_eq_sum_Icc,
        hblockStart_eq_idx (k' + 1) (by dsimp [k₀] at hk'0; omega)]
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) := by
      rw [hsum_eq]
      have : 1 ≤ ceilLogIdx γ (k' + 1) :=
        le_trans (by omega : 1 ≤ k' + 1) (h_idx_ge_self (k' + 1) (by dsimp [k₀] at hk'0; omega))
      positivity
    have hsum_le : ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) ≤ γ ^ k' := by
      rw [hsum_eq]; dsimp [ceilLogIdx]; simpa using Nat.floor_le (pow_nonneg hγ0.le k')
    have hexp_ratio : Real.exp (Real.log γ * (Real.log k / 3 - 1)) ≤ γ ^ (k - 1) / γ ^ k' := by
      have hnum : γ ^ (k - 1) = Real.exp (Real.log γ * ((k - 1 : ℕ) : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hγ0]
      have hden : γ ^ k' = Real.exp (Real.log γ * (k' : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hγ0]
      rw [hnum, hden, ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; nlinarith
    have hexp_quad : C_past * (Real.log k) ^ 2 ≤
        δ₁ * Real.exp (Real.log γ * (Real.log k / 3 - 1)) := by
      have hsplit : Real.exp (Real.log γ * (Real.log k / 3 - 1)) =
          Real.exp (-Real.log γ) * (Real.exp ((Real.log γ / 6) * Real.log k)) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hlin : (Real.log γ / 6) * Real.log k ≤ Real.exp ((Real.log γ / 6) * Real.log k) := by
        linarith [Real.add_one_le_exp ((Real.log γ / 6) * Real.log k)]
      have hsq : ((Real.log γ / 6) * Real.log k) ^ 2 ≤
          (Real.exp ((Real.log γ / 6) * Real.log k)) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) hlin 2
      dsimp [C_past]
      have hmul :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hδ₁_pos.le (Real.exp_pos (-Real.log γ)).le)
      linarith [show δ₁ * Real.exp (-Real.log γ) * ((Real.log γ / 6) * Real.log k) ^ 2 =
        δ₁ * Real.exp (-Real.log γ) * (Real.log γ / 6) ^ 2 * (Real.log k) ^ 2 by ring]
    have hlog_thr : 3 / C_past ≤ Real.log k := by
      have hk_ge : Nat.ceil (Real.exp (3 / C_past)) + 1 ≤ k := by dsimp [k₀] at hk'0; omega
      have hexp_le : Real.exp (3 / C_past) ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ k))
      simpa using Real.log_le_log (Real.exp_pos _) hexp_le
    calc (2 + 1) * Real.log k ≤ C_past * (Real.log k) ^ 2 := by
          have : 3 ≤ C_past * Real.log k := (div_le_iff₀' hC_past_pos).mp hlog_thr
          nlinarith
      _ ≤ δ₁ * Real.exp (Real.log γ * (Real.log k / 3 - 1)) := hexp_quad
      _ ≤ δ₁ * (γ ^ (k - 1) / γ ^ k') := mul_le_mul_of_nonneg_left hexp_ratio hδ₁_pos.le
      _ = (δ₁ * γ ^ (k - 1)) / γ ^ k' := by ring
      _ ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)) :=
          div_le_div₀ (by positivity) (hL_ge_pow k (by omega)) hsum_pos hsum_le
  have hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      2 * (δ₁ / 2) ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)) := by
    intro k k' hk'0 hk'k hgap_full
    have hk_404 : 404 ≤ k := by dsimp [k₀] at hk'0; omega
    have hgap : Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) :=
      le_trans (log_div_three_le_div_log_sub_two hk_404) hgap_full
    have hlog6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_404 hk_404
    have hk_diff2 : k' + 2 ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) - (k' : ℝ) := by linarith
      exact_mod_cast (show ((k' + 2 : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
    have hsum_pos : 0 < ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L (k' + 1) : ℝ) := by exact_mod_cast hL_pos (k' + 1) (by omega)
      have hle : (L (k' + 1) : ℝ) ≤ ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      linarith
    have hsum_le : ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) ≤ γ ^ (k - 1) := by
      have hsub : ∑ j ∈ Finset.Ico (k' + 1) k, L j ≤ blockStart L k := by
        rw [blockStart_def]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
      rw [hblockStart_eq_idx k (by dsimp [k₀] at hk'0; omega)] at hsub
      have hsub_r : ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ) ≤ (ceilLogIdx γ k : ℝ) := by
        exact_mod_cast hsub
      exact le_trans hsub_r (Nat.floor_le (pow_nonneg hγ0.le (k - 1)))
    calc 2 * (δ₁ / 2) = (δ₁ * γ ^ (k - 1)) / γ ^ (k - 1) := by
          have : γ ^ (k - 1) ≠ 0 := pow_ne_zero _ hγ0.ne'
          field_simp
      _ ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)) :=
          div_le_div₀ (by positivity) (hL_ge_pow k (by omega)) hsum_pos hsum_le
  have hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k := by
    intro k hk
    have hk_ge1 : 1 ≤ k := by dsimp [k₀] at hk; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have hexp_ge : C_pow * (k : ℝ) ^ 5 ≤ δ₁ * γ ^ (k - 1) := by
      have hpow_eq : γ ^ (k - 1) = Real.exp (-Real.log γ) *
          (Real.exp ((Real.log γ / 5) * (k : ℝ))) ^ 5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have h1 : γ ^ (k - 1) = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log γ) := by
          rw [Real.exp_nat_mul, Real.exp_log hγ0]
        rw [h1]; congr 1
        rw [Nat.cast_sub hk_ge1, Nat.cast_one]; push_cast; ring
      rw [hpow_eq]
      have hlin : (Real.log γ / 5) * (k : ℝ) ≤ Real.exp ((Real.log γ / 5) * (k : ℝ)) := by
        linarith [Real.add_one_le_exp ((Real.log γ / 5) * (k : ℝ))]
      have h5 : ((Real.log γ / 5) * (k : ℝ)) ^ 5 ≤ (Real.exp ((Real.log γ / 5) * (k : ℝ))) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hlin 5
      dsimp [C_pow]
      have hmul :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hδ₁_pos.le (Real.exp_pos (-Real.log γ)).le)
      linarith [show δ₁ * Real.exp (-Real.log γ) * ((Real.log γ / 5) * (k : ℝ)) ^ 5 =
        δ₁ * Real.exp (-Real.log γ) * (Real.log γ / 5) ^ 5 * (k : ℝ) ^ 5 by ring]
    have hk_thr : 1 / C_pow ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil _ ≤ k by dsimp [k₀] at hk; omega))
    have h1 : 1 ≤ C_pow * (k : ℝ) := (div_le_iff₀' hC_pow_pos).mp hk_thr
    have hLk := hL_ge_pow k hk
    have hreal : ((k ^ 4 : ℕ) : ℝ) ≤ (L k : ℝ) := by
      push_cast; nlinarith [pow_pos hk_pos 4]
    exact_mod_cast hreal
  exact ae_isRecurrentAt_int_eventually_blockWalk hX hL_pos zero_lt_one (half_pos hδ₁_pos) k₀
    hL_past hL_mid hL_pow aZ (K₁ + 1) (by omega) ha_eq

end Remark3

end Papers.arxiv_2205_14996
