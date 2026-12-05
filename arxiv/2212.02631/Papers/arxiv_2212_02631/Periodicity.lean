module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02631.NuAndRecursion

/-!
# Exponential Lookback Bounds, Periodicity, and Non-Uniqueness

This module formalizes the deterministic exponential lookback estimates (`Lem:xl`), the eventual
`timeLag α`-periodicity of the normalized recursion sequence `normalizedChi` (`Prop:periodic`),
and the construction and classification of admissible periodic multiplier profiles
(`Eq:restrictphi`, `Eq:ctex`, and `Eq:indu`) from `arXiv:2212.02631` (`fre_arxiv.tex`) under
standard Lean axioms.

## Main declarations

* `exp_nu_add_mul_le`, `exp_nu_sub_add_delta_le`, `lem_xl`: exponential lookback inequalities.
* `normalizedChi`, `monotone_normalizedChi_step`, `eventually_periodic_normalizedChi`: eventual
  periodicity of `χ_t exp (-ν t)` with period `timeLag α`.
* `AdmissibleMultipliers`, `homogeneousMultipliers_admissible`,
  `eq_exp_nu_of_admissible_of_eq_alphaBoundary`: characterization of admissible periodic
  multiplier sequences and uniqueness at the boundary `α = alphaBoundary (timeLag α)`.
* `multiplierProd`, `realizationSeq`, `realizationSeq_pos`,
  `tendsto_realizationSeq_mul_exp_neg_nu`, `chi_realizationSeq_eq`,
  `normalizedChi_realizationSeq_periodic`: explicit realization of arbitrary admissible periodic
  solutions.
-/

public section

namespace Papers.arxiv_2212_02631

open Filter Topology

section ExponentialLookbackBounds

private lemma exp_neg_nu_timeLag_div_alpha {α : ℝ} (hα : 0 < α) :
    Real.exp (-nu α * (timeLag α : ℝ)) / α = 1 / (timeLag α : ℝ) := by
  rw [neg_mul, Real.exp_neg, show (Real.exp (nu α * (timeLag α : ℝ)))⁻¹ / α =
      1 / (α * Real.exp (nu α * (timeLag α : ℝ))) by field_simp [hα.ne'],
    ← timeLag_eq_mul_exp_nu hα]

/-- Exponential lookback inequality `exp (ν m) + ((t - m) / α) * exp (ν (m - T)) ≤ exp (ν t)`
for `0 < α` and `m < t`. -/
theorem exp_nu_add_mul_le {α : ℝ} (hα : 0 < α) {m t : ℕ} (hmt : m < t) :
    Real.exp (nu α * (m : ℝ)) +
        (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * ((m : ℝ) - (timeLag α : ℝ))) ≤
      Real.exp (nu α * (t : ℝ)) := by
  let T := timeLag α; have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
  have h_le_mul := le_mul_exp_nu hα (by omega : 1 ≤ T + (t - m))
  rw [Nat.cast_add, Nat.cast_sub hmt.le, mul_add, Real.exp_add, ← mul_assoc,
    ← timeLag_eq_mul_exp_nu hα] at h_le_mul
  have h_fac : 1 + (((t : ℝ) - (m : ℝ)) / α) * Real.exp (-nu α * (T : ℝ)) ≤
      Real.exp (nu α * ((t : ℝ) - (m : ℝ))) := by
    rw [show 1 + (((t : ℝ) - (m : ℝ)) / α) * Real.exp (-nu α * (T : ℝ)) =
        ((T : ℝ) + ((t : ℝ) - (m : ℝ))) / (T : ℝ) by
      rw [show (((t : ℝ) - (m : ℝ)) / α) * Real.exp (-nu α * (T : ℝ)) =
          ((t : ℝ) - (m : ℝ)) * (Real.exp (-nu α * (T : ℝ)) / α) by ring,
        exp_neg_nu_timeLag_div_alpha hα]
      dsimp only [T] at hT_r ⊢; field_simp [hT_r.ne']]
    exact (div_le_iff₀ hT_r).mpr (by linarith)
  have h_mul := mul_le_mul_of_nonneg_left h_fac (Real.exp_pos (nu α * (m : ℝ))).le
  rwa [show Real.exp (nu α * (m : ℝ)) * (1 + (((t : ℝ) - (m : ℝ)) / α) *
      Real.exp (-nu α * (T : ℝ))) = Real.exp (nu α * (m : ℝ)) +
      (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * ((m : ℝ) - (T : ℝ))) by
      rw [show Real.exp (nu α * ((m : ℝ) - (T : ℝ))) = Real.exp (nu α * (m : ℝ)) *
        Real.exp (-nu α * (T : ℝ)) by rw [← Real.exp_add]; congr 1; ring]; ring,
    show Real.exp (nu α * (m : ℝ)) * Real.exp (nu α * ((t : ℝ) - (m : ℝ))) =
      Real.exp (nu α * (t : ℝ)) by rw [← Real.exp_add]; congr 1; ring] at h_mul

/-- Exponential difference lookback inequality without a lower bound on `x`. -/
theorem exp_nu_sub_add_delta_le {α Δ δ x : ℝ} (hα : 0 < α) (_hΔ : 0 < Δ) (hδ : 0 < δ)
    (h_cond : nu α * Δ + δ ≤ 1) {m t : ℕ} (hxm : x ≤ (m : ℝ)) (hmt : m < t) :
    Real.exp (nu α * (m : ℝ)) - Real.exp (nu α * (x - Δ)) +
        δ * (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * x) ≤
      Real.exp (nu α * (t : ℝ)) := by
  have hnu_pos : 0 < nu α := nu_pos hα
  let C : ℝ := δ * (((t : ℝ) - (m : ℝ)) / α) - Real.exp (-nu α * Δ)
  have h_exp_mt : Real.exp (nu α * (m : ℝ)) ≤ Real.exp (nu α * (t : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmt.le) hnu_pos.le)
  rw [show Real.exp (nu α * (m : ℝ)) - Real.exp (nu α * (x - Δ)) +
      δ * (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * x) =
      Real.exp (nu α * (m : ℝ)) + C * Real.exp (nu α * x) by
    rw [show Real.exp (nu α * (x - Δ)) = Real.exp (-nu α * Δ) * Real.exp (nu α * x) by
      rw [← Real.exp_add]; congr 1; ring]
    dsimp only [C]; ring]
  rcases le_or_gt C 0 with hC | hC
  · linarith [mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos (nu α * x)).le]
  · have h_step_le :
        (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * (m : ℝ)) ≤ Real.exp (nu α * (t : ℝ)) := by
      have h_le_nu := le_mul_exp_nu hα (by omega : 1 ≤ t - m); rw [Nat.cast_sub hmt.le] at h_le_nu
      have h_div : ((t : ℝ) - (m : ℝ)) / α ≤ Real.exp (nu α * ((t : ℝ) - (m : ℝ))) :=
        (div_le_iff₀ hα).mpr (by linarith)
      have h_mul := mul_le_mul_of_nonneg_right h_div (Real.exp_pos (nu α * (m : ℝ))).le
      rwa [← Real.exp_add, show nu α * ((t : ℝ) - (m : ℝ)) + nu α * (m : ℝ) =
        nu α * (t : ℝ) by ring] at h_mul
    have h1 : Real.exp (nu α * (m : ℝ)) + C * Real.exp (nu α * x) ≤
        Real.exp (nu α * (m : ℝ)) + C * Real.exp (nu α * (m : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxm hnu_pos.le)) hC.le)
    have h2 : Real.exp (nu α * (m : ℝ)) + C * Real.exp (nu α * (m : ℝ)) =
        (1 - Real.exp (-nu α * Δ)) * Real.exp (nu α * (m : ℝ)) +
          δ * ((((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * (m : ℝ))) := by
      dsimp only [C]; ring
    have h3 : (1 - Real.exp (-nu α * Δ)) * Real.exp (nu α * (m : ℝ)) ≤
        (nu α * Δ) * Real.exp (nu α * (t : ℝ)) :=
      mul_le_mul (by linarith [Real.add_one_le_exp (-nu α * Δ)]) h_exp_mt
        (Real.exp_pos _).le (mul_nonneg hnu_pos.le _hΔ.le)
    have h4 := mul_le_mul_of_nonneg_left h_step_le hδ.le
    nlinarith [(Real.exp_pos (nu α * (t : ℝ))).le]

/-- Combined exponential lookback estimates for `T ≤ x ≤ m < t`. -/
theorem lem_xl {α Δ δ x : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (h_cond : nu α * Δ + δ ≤ 1) {m t : ℕ}
    (_hT : (timeLag α : ℝ) ≤ x) (hxm : x ≤ (m : ℝ)) (hmt : m < t) :
    (Real.exp (nu α * (m : ℝ)) +
        (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * ((m : ℝ) - (timeLag α : ℝ))) ≤
      Real.exp (nu α * (t : ℝ))) ∧
      (Real.exp (nu α * (m : ℝ)) - Real.exp (nu α * (x - Δ)) +
          δ * (((t : ℝ) - (m : ℝ)) / α) * Real.exp (nu α * x) ≤
        Real.exp (nu α * (t : ℝ))) :=
  ⟨exp_nu_add_mul_le hα hmt, exp_nu_sub_add_delta_le hα hΔ hδ h_cond hxm hmt⟩

end ExponentialLookbackBounds

section Periodicity

/-- Normalized recursion sequence `c_t = χ_t * exp (-ν t)`. -/
noncomputable def normalizedChi (α : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  chi α a t * Real.exp (-nu α * (t : ℝ))

/-- Definitional equation for `normalizedChi`. -/
theorem normalizedChi_def :
    normalizedChi = fun (α : ℝ) (a : ℕ → ℝ) (t : ℕ) ↦
      chi α a t * Real.exp (-nu α * (t : ℝ)) := by rfl

/-- Evaluation lemma for `normalizedChi`. -/
@[simp]
theorem normalizedChi_apply (α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    normalizedChi α a t = chi α a t * Real.exp (-nu α * (t : ℝ)) := by rfl

/-- At `t = 0`, `normalizedChi α a 0 = 0`. -/
theorem normalizedChi_zero (α : ℝ) (a : ℕ → ℝ) : normalizedChi α a 0 = 0 := by simp

/-- Non-negativity of `normalizedChi α a t` when `a n ≥ 0` for `n ≥ 1`. -/
theorem normalizedChi_nonneg {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n) (α : ℝ) (t : ℕ) :
    0 ≤ normalizedChi α a t :=
  normalizedChi_apply α a t ▸ mul_nonneg (chi_nonneg ha α t) (Real.exp_pos _).le

/-- Strict positivity of `normalizedChi α a t` for `t ≥ 1` when `a n > 0` for `n ≥ 1`. -/
theorem normalizedChi_pos {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n) (α : ℝ) {t : ℕ}
    (ht : 1 ≤ t) : 0 < normalizedChi α a t :=
  normalizedChi_apply α a t ▸ mul_pos (chi_pos ha α ht) (Real.exp_pos _)

/-- Monotonicity of `normalizedChi` across steps of size `timeLag α` for `t ≥ 1`. -/
theorem monotone_normalizedChi_step {α : ℝ} (hα : 0 < α) (a : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    normalizedChi α a t ≤ normalizedChi α a (t + timeLag α) := by
  rw [normalizedChi_apply, normalizedChi_apply, show Real.exp (-nu α * (t : ℝ)) =
      Real.exp (nu α * (timeLag α : ℝ)) * Real.exp (-nu α * ((t + timeLag α : ℕ) : ℝ)) by
    rw [← Real.exp_add]; congr 1; push_cast; ring, ← mul_assoc, mul_comm (chi α a t)]
  exact mul_le_mul_of_nonneg_right (chi_add_timeLag_ge hα a ht) (Real.exp_pos _).le

private lemma exists_max_nat_Icc (T : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ k ∈ Finset.Icc 1 T, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P k n) :
    ∃ M : ℕ, ∀ k ∈ Finset.Icc 1 T, ∀ n : ℕ, M ≤ n → P k n := by
  classical
  choose f hf using (fun k ↦
    if hk : k ∈ Finset.Icc 1 T then let ⟨N, hN⟩ := h k hk; ⟨N, fun _ ↦ hN⟩
    else ⟨0, fun hk' ↦ absurd hk' hk⟩ :
    ∀ k, ∃ N, k ∈ Finset.Icc 1 T → ∀ n, N ≤ n → P k n)
  exact ⟨(Finset.Icc 1 T).sup f, fun k hk n hn ↦ hf k hk n (le_trans (Finset.le_sup hk) hn)⟩

private lemma normalizedChi_bounds {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ c' > 0, ∃ c₀ > 0, ∀ t : ℕ, 1 ≤ t →
      c' ≤ normalizedChi α a t ∧ normalizedChi α a t ≤ c₀ := by
  obtain ⟨c', hc', c₀, hc₀, hb⟩ := chi_bounds hα ha hlim
  refine ⟨c', hc', c₀, hc₀, fun t ht ↦ ?_⟩; rw [normalizedChi_apply]
  have h1 : Real.exp (nu α * (t : ℝ)) * Real.exp (-nu α * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hl := mul_le_mul_of_nonneg_right (hb t ht).1 (Real.exp_pos (-nu α * (t : ℝ))).le
  have hu := mul_le_mul_of_nonneg_right (hb t ht).2 (Real.exp_pos (-nu α * (t : ℝ))).le
  rw [mul_assoc, h1, mul_one] at hl hu; exact ⟨hl, hu⟩

private lemma toNat_eq_of_eq_natCast {z : ℤ} (n : ℕ) (h : z = (n : ℤ)) : z.toNat = n :=
  h ▸ Int.toNat_natCast n

private lemma prod_Icc_const (n : ℕ) (c : ℝ) : ∏ _j ∈ Finset.Icc 1 n, c = c ^ n := by
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma monotone_map_finset_sup' {ι β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {f : β → γ} (hf : Monotone f) {s : Finset ι} (hs : s.Nonempty) (g : ι → β) :
    f (s.sup' hs g) = s.sup' hs (fun i ↦ f (g i)) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun j hj ↦ hf (Finset.le_sup' g hj))
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs g
  rw [heq]; exact Finset.le_sup' (fun j ↦ f (g j)) hi

private lemma tendsto_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ s.sup' hs (fun i ↦ f i n)) atTop (𝓝 (s.sup' hs g)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf a (Finset.mem_cons_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma normalizedChi_eq_sup'_Icc_sub {α : ℝ} {a : ℕ → ℝ} {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T') {t : ℕ} (ht : T' < t) :
    normalizedChi α a t = (Finset.Icc 1 T').sup' (Finset.nonempty_Icc.mpr (by
      have := hT' 1 le_rfl; have := maxIndex_lt (α := α) (a := a) le_rfl; omega))
      (fun s : ℕ ↦ ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) *
        normalizedChi α a (t - s)) := by
  have hne : (Finset.Icc 1 T').Nonempty := Finset.nonempty_Icc.mpr (by
    have := hT' 1 le_rfl; have := maxIndex_lt (α := α) (a := a) le_rfl; omega)
  rw [normalizedChi_apply, chi_eq_sup'_Icc_sub hT' ht,
    monotone_map_finset_sup' (fun _ _ h ↦ mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hne]
  refine Finset.sup'_congr hne rfl fun s hs ↦ ?_; have hs_le : s ≤ T' := (Finset.mem_Icc.mp hs).2
  rw [normalizedChi_apply, show Real.exp (-nu α * (t : ℝ)) =
      Real.exp (-nu α * (s : ℝ)) * Real.exp (-nu α * ((t - s : ℕ) : ℝ)) by
    rw [← Real.exp_add, Nat.cast_sub (by omega : s ≤ t)]; congr 1; ring]; ring

private lemma coeff_timeLag_eq_one {α : ℝ} (hα : 0 < α) :
    ((timeLag α : ℝ) / α) * Real.exp (-nu α * (timeLag α : ℝ)) = 1 := by
  rw [div_mul_eq_mul_div, mul_div_assoc, exp_neg_nu_timeLag_div_alpha hα,
    mul_one_div_cancel (Nat.cast_pos.mpr (timeLag_pos α)).ne']

private lemma exp_nu_pow_timeLag {α : ℝ} (hα : 0 < α) :
    (Real.exp (nu α)) ^ timeLag α = (timeLag α : ℝ) / α := by
  rw [← Real.exp_nat_mul, mul_comm (timeLag α : ℝ)]
  exact (eq_div_iff hα.ne').mpr (by linarith [timeLag_eq_mul_exp_nu hα])

private lemma coeff_timeLag_add_one {α : ℝ} (hα : 0 < α) :
    (((timeLag α + 1 : ℕ) : ℝ) / α) * Real.exp (-nu α * ((timeLag α + 1 : ℕ) : ℝ)) =
      (((timeLag α : ℝ) + 1) / (timeLag α : ℝ)) * Real.exp (-nu α) := by
  rw [show Real.exp (-nu α * ((timeLag α + 1 : ℕ) : ℝ)) = Real.exp (-nu α * (timeLag α : ℝ)) *
      Real.exp (-nu α) by rw [← Real.exp_add]; congr 1; push_cast; ring]; push_cast
  linear_combination (((timeLag α : ℝ) + 1) * Real.exp (-nu α)) *
    exp_neg_nu_timeLag_div_alpha hα

private lemma coeff_timeLag_sub_one {α : ℝ} (hα : 0 < α) :
    (((timeLag α - 1 : ℕ) : ℝ) / α) * Real.exp (-nu α * ((timeLag α - 1 : ℕ) : ℝ)) =
      (((timeLag α : ℝ) - 1) / (timeLag α : ℝ)) * Real.exp (nu α) := by
  have h_cast : ((timeLag α - 1 : ℕ) : ℝ) = (timeLag α : ℝ) - 1 := by
    rw [Nat.cast_sub (one_le_timeLag α), Nat.cast_one]
  rw [show Real.exp (-nu α * ((timeLag α - 1 : ℕ) : ℝ)) = Real.exp (-nu α * (timeLag α : ℝ)) *
      Real.exp (nu α) by rw [← Real.exp_add, h_cast]; congr 1; ring, h_cast]
  linear_combination (((timeLag α : ℝ) - 1) * Real.exp (nu α)) *
    exp_neg_nu_timeLag_div_alpha hα

private lemma timeLag_one_coeff_le {α : ℝ} (hα : 0 < α) (hα_le : α ≤ 1 / 2)
    {s : ℕ} (hs : 3 ≤ s) : (s : ℝ) * α ^ (s - 1) ≤ 3 / 4 := by
  have h_step : ∀ k : ℕ, 3 ≤ k → (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) ≤ 3 / 4 := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k - 1)]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le hα_le (s - 1))
    (Nat.cast_nonneg s)) (h_step s hs)

private lemma eventually_periodic_normalizedChi_of_timeLag_eq_one {α : ℝ} (hα : 0 < α)
    (hT1 : timeLag α = 1) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ t₁ : ℕ, 1 ≤ t₁ ∧ ∀ t : ℕ, t₁ ≤ t →
      normalizedChi α a (t + timeLag α) = normalizedChi α a t := by
  have hα_le : α ≤ 1 / 2 := by
    have := (timeLag_spec hα).2.2; rw [hT1, alphaBoundary_one] at this; linarith
  have h_exp_one : Real.exp (-nu α) = α := by
    have hT_eq := timeLag_eq_mul_exp_nu hα; rw [hT1, Nat.cast_one, mul_one] at hT_eq
    exact Real.exp_neg _ ▸ inv_eq_of_mul_eq_one_right (by linarith [hT_eq.symm])
  have h_coeff : ∀ s : ℕ, 1 ≤ s →
      ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) = (s : ℝ) * α ^ (s - 1) := fun s hs ↦ by
    rw [show -nu α * (s : ℝ) = (s : ℝ) * (-nu α) by ring, Real.exp_nat_mul, h_exp_one,
      show α ^ s = α ^ (s - 1) * α by rw [← pow_succ, Nat.sub_add_cancel hs]]; field_simp
  obtain ⟨B, hB⟩ := exists_bound_sub_maxIndex hα ha hlim; let T' := max B 2 + 1
  have hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T' := fun t ht ↦ by have := hB t ht; omega
  have h_mono : Monotone (fun n : ℕ ↦ normalizedChi α a (n + 1)) := monotone_nat_of_le_succ
    fun n ↦ by simpa [hT1] using monotone_normalizedChi_step hα a (by omega : 1 ≤ n + 1)
  obtain ⟨c', hc', c₀, _, hbounds⟩ := normalizedChi_bounds hα ha hlim
  have h_bdd : BddAbove (Set.range (fun n : ℕ ↦ normalizedChi α a (n + 1))) :=
    ⟨c₀, by rintro _ ⟨n, rfl⟩; exact (hbounds (n + 1) (by omega)).2⟩
  let C₁ := ⨆ n : ℕ, normalizedChi α a (n + 1)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hc' (le_trans (hbounds 1 le_rfl).1 (le_ciSup h_bdd 0))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_atTop_ciSup h_mono h_bdd)).1 ((3 / 4 : ℝ) * C₁) (by linarith))
  refine ⟨max T' (N + 1), by omega, fun t ht ↦ ?_⟩
  rw [hT1, normalizedChi_eq_sup'_Icc_sub hT' (by omega : T' < t + 1)]
  refine le_antisymm (Finset.sup'_le (Finset.nonempty_Icc.mpr (by omega)) _ fun s hs ↦ ?_) ?_
  · have hs_mem := Finset.mem_Icc.mp hs; rw [h_coeff s hs_mem.1]
    rcases eq_or_lt_of_le hs_mem.1 with rfl | hs_ge2
    · rw [Nat.cast_one, tsub_self, pow_zero, one_mul, one_mul, show t + 1 - 1 = t by omega]
    · rcases eq_or_lt_of_le (show 2 ≤ s by omega) with rfl | hs_ge3
      · have h_step := monotone_normalizedChi_step hα a (by omega : 1 ≤ t - 1)
        rw [hT1, show t - 1 + 1 = t by omega] at h_step; rw [show t + 1 - 2 = t - 1 by omega]
        exact le_trans (mul_le_mul_of_nonneg_right (by norm_num; linarith :
          ((2 : ℕ) : ℝ) * α ^ (2 - 1) ≤ 1) (le_trans hc'.le (hbounds (t - 1) (by omega)).1))
          (by linarith)
      · have h_lt : (3 / 4 : ℝ) * C₁ < normalizedChi α a t :=
          (show t = (t - 1) + 1 by omega) ▸ hN (t - 1) (by omega)
        rw [show t + 1 - s = (t + 1 - s - 1) + 1 by omega]
        exact le_trans (mul_le_mul (timeLag_one_coeff_le hα hα_le hs_ge3) (le_ciSup h_bdd _)
          (le_trans hc'.le (hbounds _ (by omega)).1) (by norm_num)) h_lt.le
  · have h_le := Finset.le_sup' (fun s : ℕ ↦ ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) *
        normalizedChi α a (t + 1 - s))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Icc 1 T')
    rwa [h_coeff 1 le_rfl, Nat.cast_one, tsub_self, pow_zero, one_mul, one_mul,
      show t + 1 - 1 = t by omega] at h_le

private def periodicRes (T : ℕ) (r : ℤ) : ℕ := ((r - 1) % (T : ℤ)).toNat + 1

private lemma one_le_periodicRes {T : ℕ} (r : ℤ) : 1 ≤ periodicRes T r := Nat.le_add_left 1 _

private lemma periodicRes_le {T : ℕ} (hT : 1 ≤ T) (r : ℤ) : periodicRes T r ≤ T := by
  have := Int.emod_lt_of_pos (r - 1) (by omega : (0 : ℤ) < T)
  have := Int.emod_nonneg (r - 1) (by omega : (T : ℤ) ≠ 0); dsimp only [periodicRes]; omega

private lemma periodicRes_add_mul (T : ℕ) (r m : ℤ) :
    periodicRes T (r + m * (T : ℤ)) = periodicRes T r := by
  dsimp only [periodicRes]
  rw [show r + m * (T : ℤ) - 1 = (r - 1) + m * (T : ℤ) by ring, Int.add_mul_emod_self_right]

private lemma periodicRes_coe_nat {T k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    periodicRes T (k : ℤ) = k := by
  dsimp only [periodicRes]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private lemma eq_periodicRes_add_ediv {T : ℕ} (hT : 1 ≤ T) (r : ℤ) :
    r = (periodicRes T r : ℤ) + ((r - 1) / (T : ℤ)) * (T : ℤ) := by
  dsimp only [periodicRes]; have := Int.mul_ediv_add_emod (r - 1) (T : ℤ)
  rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (Int.emod_nonneg (r - 1) (by omega))]
  linarith

private lemma int_add_mul_toNat_eq {T : ℕ} (hT : 1 ≤ T) (r : ℤ) {n : ℤ}
    (hrn : 1 ≤ r + n * (T : ℤ)) :
    (r + n * (T : ℤ)).toNat = periodicRes T r + ((r - 1) / (T : ℤ) + n).toNat * T := by
  have hr_eq := eq_periodicRes_add_ediv hT r; have h_le := periodicRes_le hT r
  have hq : (((r - 1) / (T : ℤ) + n).toNat : ℤ) = (r - 1) / (T : ℤ) + n :=
    Int.toNat_of_nonneg (by nlinarith)
  exact toNat_eq_of_eq_natCast (periodicRes T r + ((r - 1) / (T : ℤ) + n).toNat * T)
    (by push_cast; rw [hq]; linarith)

private noncomputable def limNormalizedChi (α : ℝ) (a : ℕ → ℝ) (r : ℤ) : ℝ :=
  ⨆ n : ℕ, normalizedChi α a (periodicRes (timeLag α) r + n * timeLag α)

private lemma limNormalizedChi_add_mul (α : ℝ) (a : ℕ → ℝ) (r m : ℤ) :
    limNormalizedChi α a (r + m * (timeLag α : ℤ)) = limNormalizedChi α a r := by
  simp only [limNormalizedChi, periodicRes_add_mul]

private lemma bddAbove_normalizedChi_orbit {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) (r : ℤ) :
    BddAbove (Set.range
      (fun n : ℕ ↦ normalizedChi α a (periodicRes (timeLag α) r + n * timeLag α))) :=
  let ⟨_, _, c₀, _, hb⟩ := normalizedChi_bounds hα ha hlim
  ⟨c₀, by rintro _ ⟨n, rfl⟩; exact (hb _ (Nat.le_add_right_of_le (one_le_periodicRes r))).2⟩

private lemma limNormalizedChi_pos {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) (r : ℤ) :
    0 < limNormalizedChi α a r := by
  obtain ⟨c', hc', _, _, hb⟩ := normalizedChi_bounds hα ha hlim
  exact lt_of_lt_of_le (lt_of_lt_of_le hc' (hb _ (one_le_periodicRes r)).1)
    (by simpa [limNormalizedChi] using le_ciSup (bddAbove_normalizedChi_orbit hα ha hlim r) 0)

private lemma normalizedChi_le_limNormalizedChi {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (r : ℤ) (n : ℕ) (hrn : 1 ≤ r + (n : ℤ) * (timeLag α : ℤ)) :
    normalizedChi α a (r + (n : ℤ) * (timeLag α : ℤ)).toNat ≤ limNormalizedChi α a r := by
  rw [int_add_mul_toNat_eq (one_le_timeLag α) r hrn]
  exact le_ciSup (bddAbove_normalizedChi_orbit hα ha hlim r) _

private lemma tendsto_normalizedChi_limNormalizedChi {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) (r : ℤ) :
    Tendsto (fun n : ℕ ↦ normalizedChi α a (r + (n : ℤ) * (timeLag α : ℤ)).toNat)
      atTop (𝓝 (limNormalizedChi α a r)) := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have h_mono : Monotone (fun m : ℕ ↦ normalizedChi α a (periodicRes T r + m * T)) :=
    monotone_nat_of_le_succ fun m ↦ by
      simpa [add_assoc, add_mul, one_mul] using
        @monotone_normalizedChi_step α hα a (periodicRes T r + m * T)
          (Nat.le_add_right_of_le (one_le_periodicRes r))
  let q : ℤ := (r - 1) / (T : ℤ)
  refine ((tendsto_atTop_ciSup h_mono (bddAbove_normalizedChi_orbit hα ha hlim r)).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (-q).toNat, fun n hn ↦ by omega⟩ :
      Tendsto (fun n : ℕ ↦ (q + (n : ℤ)).toNat) atTop atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop ((-q).toNat + 1)] with n hn
  have hrn : 1 ≤ r + (n : ℤ) * (T : ℤ) := by
    have := eq_periodicRes_add_ediv hT_pos r; have := one_le_periodicRes (T := T) r
    have : (T : ℤ) ≤ (q + (n : ℤ)) * (T : ℤ) := le_mul_of_one_le_left (by omega) (by omega)
    linarith
  change normalizedChi α a (periodicRes T r + (q + (n : ℤ)).toNat * T) = _
  rw [int_add_mul_toNat_eq hT_pos r hrn]

private lemma limNormalizedChi_eq_sup' {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {T' : ℕ} (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T') (r : ℤ) :
    limNormalizedChi α a r = (Finset.Icc 1 T').sup' (Finset.nonempty_Icc.mpr (by
      have := hT' 1 le_rfl; have := maxIndex_lt (α := α) (a := a) le_rfl; omega))
      (fun s : ℕ ↦ ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) *
        limNormalizedChi α a (r - (s : ℤ))) := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have hne : (Finset.Icc 1 T').Nonempty := Finset.nonempty_Icc.mpr (by
    have := hT' 1 le_rfl; have := maxIndex_lt (α := α) (a := a) le_rfl; omega)
  let k := periodicRes T r
  have h_lhs : Tendsto (fun n : ℕ ↦ normalizedChi α a (k + n * T)) atTop
      (𝓝 (limNormalizedChi α a r)) := by
    have h0 := tendsto_normalizedChi_limNormalizedChi hα ha hlim (k : ℤ)
    rw [show limNormalizedChi α a (k : ℤ) = limNormalizedChi α a r by
      dsimp only [limNormalizedChi]
      rw [periodicRes_coe_nat (one_le_periodicRes r) (periodicRes_le hT_pos r)]] at h0
    exact h0.congr fun n ↦ by rw [toNat_eq_of_eq_natCast (k + n * T) (by push_cast; rfl)]
  have h_rhs : Tendsto (fun n : ℕ ↦ (Finset.Icc 1 T').sup' hne (fun s : ℕ ↦
        ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * normalizedChi α a (k + n * T - s)))
      atTop (𝓝 ((Finset.Icc 1 T').sup' hne (fun s : ℕ ↦
        ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * limNormalizedChi α a (r - (s : ℤ))))) := by
    refine tendsto_finset_sup' hne fun s hs ↦ tendsto_const_nhds.mul ?_
    have h0 := tendsto_normalizedChi_limNormalizedChi hα ha hlim ((k : ℤ) - (s : ℤ))
    rw [show limNormalizedChi α a ((k : ℤ) - (s : ℤ)) = limNormalizedChi α a (r - (s : ℤ)) by
      have := eq_periodicRes_add_ediv hT_pos r
      rw [show r - (s : ℤ) = ((k : ℤ) - (s : ℤ)) + ((r - 1) / (T : ℤ)) * (T : ℤ) by
        change r - (s : ℤ) = ((periodicRes T r : ℤ) - (s : ℤ)) + _; linarith,
        limNormalizedChi_add_mul]] at h0
    refine h0.congr' ?_; filter_upwards [eventually_ge_atTop (T' + 1)] with n hn
    have : T' + 1 ≤ n * T := le_trans hn (Nat.le_mul_of_pos_right n hT_pos)
    have : s ≤ T' := (Finset.mem_Icc.mp hs).2
    rw [toNat_eq_of_eq_natCast (k + n * T - s)
      (by rw [Nat.cast_sub (by omega : s ≤ k + n * T)]; push_cast; ring)]
  refine tendsto_nhds_unique h_lhs (h_rhs.congr' ?_)
  filter_upwards [eventually_ge_atTop (T' + 1)] with n hn
  have : T' + 1 ≤ n * T := le_trans hn (Nat.le_mul_of_pos_right n hT_pos)
  exact (normalizedChi_eq_sup'_Icc_sub hT' (by omega)).symm

private noncomputable def limPhi (α : ℝ) (a : ℕ → ℝ) (r : ℤ) : ℝ :=
  limNormalizedChi α a r * Real.exp (nu α) / limNormalizedChi α a (r - 1)

private lemma limPhi_add_mul (α : ℝ) (a : ℕ → ℝ) (r m : ℤ) :
    limPhi α a (r + m * (timeLag α : ℤ)) = limPhi α a r := by
  dsimp only [limPhi]; rw [limNormalizedChi_add_mul,
    show r + m * (timeLag α : ℤ) - 1 = (r - 1) + m * (timeLag α : ℤ) by ring,
    limNormalizedChi_add_mul]

private lemma limPhi_periodicRes (α : ℝ) (a : ℕ → ℝ) (r : ℤ) :
    limPhi α a r = limPhi α a (periodicRes (timeLag α) r : ℤ) := by
  conv_lhs => rw [eq_periodicRes_add_ediv (one_le_timeLag α) r]; exact limPhi_add_mul α a _ _

private lemma limPhi_pos {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) (r : ℤ) :
    0 < limPhi α a r :=
  div_pos (mul_pos (limNormalizedChi_pos hα ha hlim r) (Real.exp_pos _))
    (limNormalizedChi_pos hα ha hlim (r - 1))

private lemma limPhi_bounds {α : ℝ} (hα : 0 < α) (hT_gt : 1 < timeLag α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {T' : ℕ} (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T') (hT'_big : timeLag α + 1 ≤ T')
    (r : ℤ) :
    ((timeLag α : ℝ) + 1) / (timeLag α : ℝ) ≤ limPhi α a r ∧
      limPhi α a r ≤ (timeLag α : ℝ) / ((timeLag α : ℝ) - 1) := by
  let T := timeLag α; have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
  have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hT_gt)
  have hCm1 := limNormalizedChi_pos hα ha hlim (r - 1); constructor
  · have h_le := Finset.le_sup' (fun s : ℕ ↦
      ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * limNormalizedChi α a (r - (s : ℤ)))
      (Finset.mem_Icc.mpr ⟨by omega, hT'_big⟩ : T + 1 ∈ Finset.Icc 1 T')
    rw [← limNormalizedChi_eq_sup' hα ha hlim hT' r, coeff_timeLag_add_one hα,
      show r - ((T + 1 : ℕ) : ℤ) = (r - 1) + (-1 : ℤ) * (T : ℤ) by push_cast; ring,
      limNormalizedChi_add_mul] at h_le
    dsimp only [limPhi]; rw [le_div_iff₀ hCm1]
    have h_mul := mul_le_mul_of_nonneg_right h_le (Real.exp_pos (nu α)).le
    rw [show (((T : ℝ) + 1) / (T : ℝ) * Real.exp (-nu α) * limNormalizedChi α a (r - 1)) *
        Real.exp (nu α) = ((T : ℝ) + 1) / (T : ℝ) * limNormalizedChi α a (r - 1) *
        (Real.exp (-nu α) * Real.exp (nu α)) by ring, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at h_mul; exact h_mul
  · have h_le := Finset.le_sup' (fun s : ℕ ↦
      ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * limNormalizedChi α a ((r - 1) - (s : ℤ)))
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : T - 1 ∈ Finset.Icc 1 T')
    rw [← limNormalizedChi_eq_sup' hα ha hlim hT' (r - 1), coeff_timeLag_sub_one hα,
      show (r - 1) - ((T - 1 : ℕ) : ℤ) = r + (-1 : ℤ) * (T : ℤ) by
        rw [Nat.cast_sub (one_le_timeLag α)]; push_cast; ring,
      limNormalizedChi_add_mul] at h_le
    dsimp only [limPhi]; rw [div_le_div_iff₀ hCm1 hTm1]
    linarith [mul_le_mul_of_nonneg_left h_le hT_r.le,
      show (T : ℝ) * ((((T : ℝ) - 1) / (T : ℝ)) * Real.exp (nu α) * limNormalizedChi α a r) =
        limNormalizedChi α a r * Real.exp (nu α) * ((T : ℝ) - 1) by field_simp [hT_r.ne']]

private lemma limNormalizedChi_add_nat {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (r : ℤ) (p : ℕ) :
    limNormalizedChi α a (r + (p : ℤ)) = limNormalizedChi α a r *
      Real.exp (-nu α * (p : ℝ)) * ∏ j ∈ Finset.Icc 1 p, limPhi α a (r + (j : ℤ)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hC_pos := limNormalizedChi_pos hα ha hlim (r + (p : ℤ))
    have h_lhs : limNormalizedChi α a (r + ((p + 1 : ℕ) : ℤ)) =
        limPhi α a (r + ((p + 1 : ℕ) : ℤ)) *
          (limNormalizedChi α a (r + (p : ℤ)) * Real.exp (-nu α)) := by
      dsimp only [limPhi]; rw [show r + ((p + 1 : ℕ) : ℤ) - 1 = r + (p : ℤ) by push_cast; ring,
        Real.exp_neg]
      field_simp [hC_pos.ne', (Real.exp_pos (nu α)).ne']
    rw [h_lhs, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ p + 1),
      show -nu α * ((p + 1 : ℕ) : ℝ) = -nu α * (p : ℝ) + -nu α by push_cast; ring, Real.exp_add]
    ring

private lemma prod_limPhi {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) (r : ℤ) :
    ∏ j ∈ Finset.Icc 1 (timeLag α), limPhi α a (r + (j : ℤ)) = (timeLag α : ℝ) / α := by
  let T := timeLag α; have h_id := limNormalizedChi_add_nat hα ha hlim r T
  rw [show r + (T : ℤ) = r + 1 * (T : ℤ) by ring, limNormalizedChi_add_mul] at h_id
  have h_eq : ∏ j ∈ Finset.Icc 1 T, limPhi α a (r + (j : ℤ)) = Real.exp (nu α * (T : ℝ)) := by
    rw [neg_mul, Real.exp_neg] at h_id
    field_simp [(limNormalizedChi_pos hα ha hlim r).ne',
      (Real.exp_pos (nu α * (T : ℝ))).ne'] at h_id
    exact h_id.symm
  dsimp only [T] at h_eq ⊢
  rw [h_eq]; exact (eq_div_iff hα.ne').mpr (by linarith [timeLag_eq_mul_exp_nu hα])

private lemma bernoulli_strict_lt_one {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) {p : ℕ} (hp : 2 ≤ p) :
    1 - (p : ℝ) * X < (1 - X) ^ p := by
  induction p, hp using Nat.le_induction with
  | base => push_cast; nlinarith [sq_pos_of_pos hX0]
  | succ p hp ih =>
    have := mul_lt_mul_of_pos_left ih (by linarith : 0 < 1 - X)
    have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    push_cast; rw [pow_succ']; nlinarith [sq_pos_of_pos hX0]

private lemma one_add_mul_lt_one_add_pow {X : ℝ} (hX0 : 0 < X) {p : ℕ} (hp : 2 ≤ p) :
    1 + (p : ℝ) * X < (1 + X) ^ p := by
  induction p, hp using Nat.le_induction with
  | base => push_cast; nlinarith [sq_pos_of_pos hX0]
  | succ p hp ih =>
    have := mul_lt_mul_of_pos_left ih (by linarith : 0 < 1 + X)
    have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    push_cast; rw [pow_succ']; nlinarith [sq_pos_of_pos hX0]

private lemma strict_bound_away_from_timeLag {α : ℝ} (hα : 0 < α) (hT_gt : 1 < timeLag α)
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {T' : ℕ} (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T') (hT'_big : timeLag α + 1 ≤ T')
    (r : ℤ) {s : ℕ} (_hs1 : 1 ≤ s) (_hs_ne1 : s ≠ timeLag α - 1)
    (hs_ne0 : s ≠ timeLag α) (_hs_ne2 : s ≠ timeLag α + 1) :
    ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * limNormalizedChi α a (r - (s : ℤ)) <
      limNormalizedChi α a r := by
  let T := timeLag α; have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
  have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hT_gt)
  have hC_pos := limNormalizedChi_pos hα ha hlim r
  have hX0 : 0 < (1 : ℝ) / (T : ℝ) := one_div_pos.mpr hT_r
  have hX1 : (1 : ℝ) / (T : ℝ) < 1 := (div_lt_one hT_r).mpr (by exact_mod_cast hT_gt)
  rcases lt_or_gt_of_ne hs_ne0 with hlt | hgt
  · let p := T - s
    have hs_eq : (s : ℝ) = (T : ℝ) - (p : ℝ) := by dsimp only [p]; rw [Nat.cast_sub hlt.le]; ring
    rw [show r - (s : ℤ) = (r + (p : ℤ)) + (-1 : ℤ) * (T : ℤ) by dsimp only [p]; omega,
      limNormalizedChi_add_mul, limNormalizedChi_add_nat hα ha hlim r p]
    have h_exp : (Real.exp (-nu α * (s : ℝ)) * Real.exp (-nu α * (p : ℝ))) / α = 1 / (T : ℝ) := by
      rw [← Real.exp_add, hs_eq, show -nu α * ((T : ℝ) - (p : ℝ)) + -nu α * (p : ℝ) =
        -nu α * (T : ℝ) by ring, exp_neg_nu_timeLag_div_alpha hα]
    have h_prod_le : ∏ j ∈ Finset.Icc 1 p, limPhi α a (r + (j : ℤ)) ≤
        ((T : ℝ) / ((T : ℝ) - 1)) ^ p := by
      simpa only [prod_Icc_const] using Finset.prod_le_prod₀ (s := Finset.Icc 1 p)
        (fun j _ ↦ (limPhi_pos hα ha hlim _).le)
        (fun j _ ↦ (limPhi_bounds hα hT_gt ha hlim hT' hT'_big (r + (j : ℤ))).2)
    have h_factor_lt : ((s : ℝ) / (T : ℝ)) * ((T : ℝ) / ((T : ℝ) - 1)) ^ p < 1 := by
      have h_sub : (1 : ℝ) - 1 / (T : ℝ) = ((T : ℝ) - 1) / (T : ℝ) := by field_simp [hT_r.ne']
      rw [show ((s : ℝ) / (T : ℝ)) * ((T : ℝ) / ((T : ℝ) - 1)) ^ p =
          (1 - (p : ℝ) * ((1 : ℝ) / (T : ℝ))) / (1 - ((1 : ℝ) / (T : ℝ))) ^ p by
        rw [h_sub, hs_eq, div_pow, div_pow]; field_simp [hT_r.ne', hTm1.ne'],
        div_lt_one (pow_pos (by linarith) p)]
      exact bernoulli_strict_lt_one hX0 hX1 (by omega : 2 ≤ p)
    rw [show ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) *
          (limNormalizedChi α a r * Real.exp (-nu α * (p : ℝ)) *
            ∏ j ∈ Finset.Icc 1 p, limPhi α a (r + (j : ℤ))) =
        limNormalizedChi α a r * (((s : ℝ) / (T : ℝ)) *
          ∏ j ∈ Finset.Icc 1 p, limPhi α a (r + (j : ℤ))) by
      linear_combination (limNormalizedChi α a r * (s : ℝ) *
        ∏ j ∈ Finset.Icc 1 p, limPhi α a (r + (j : ℤ))) * h_exp]
    nlinarith [mul_lt_mul_of_pos_left h_factor_lt hC_pos, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h_prod_le (div_nonneg (Nat.cast_nonneg s) hT_r.le)) hC_pos.le]
  · let p := s - T
    have hs_eq : (s : ℝ) = (T : ℝ) + (p : ℝ) := by dsimp only [p]; rw [Nat.cast_sub hgt.le]; ring
    rw [show r - (s : ℤ) = (r - (p : ℤ)) + (-1 : ℤ) * (T : ℤ) by dsimp only [p]; omega,
      limNormalizedChi_add_mul]
    have h_id := limNormalizedChi_add_nat hα ha hlim (r - (p : ℤ)) p
    rw [show (r - (p : ℤ)) + (p : ℤ) = r by ring] at h_id
    have h_prod_ge : (((T : ℝ) + 1) / (T : ℝ)) ^ p ≤
        ∏ j ∈ Finset.Icc 1 p, limPhi α a ((r - (p : ℤ)) + (j : ℤ)) := by
      simpa only [prod_Icc_const] using Finset.prod_le_prod₀ (s := Finset.Icc 1 p)
        (fun _ _ ↦ by positivity)
        (fun j _ ↦ (limPhi_bounds hα hT_gt ha hlim hT' hT'_big ((r - (p : ℤ)) + (j : ℤ))).1)
    have h_C_le : Real.exp (-nu α * (p : ℝ)) * limNormalizedChi α a (r - (p : ℤ)) ≤
        limNormalizedChi α a r / (((T : ℝ) + 1) / (T : ℝ)) ^ p :=
      (le_div_iff₀ (by positivity)).mpr <| by
        have := mul_le_mul_of_nonneg_left h_prod_ge (mul_nonneg
          (Real.exp_pos (-nu α * (p : ℝ))).le (limNormalizedChi_pos hα ha hlim (r - (p : ℤ))).le)
        linarith [h_id]
    have h_factor_lt : ((s : ℝ) / (T : ℝ)) / (((T : ℝ) + 1) / (T : ℝ)) ^ p < 1 := by
      rw [show ((s : ℝ) / (T : ℝ)) = 1 + (p : ℝ) * ((1 : ℝ) / (T : ℝ)) by
          rw [hs_eq]; field_simp [hT_r.ne'],
        show (((T : ℝ) + 1) / (T : ℝ)) = 1 + ((1 : ℝ) / (T : ℝ)) by field_simp [hT_r.ne'],
        div_lt_one (pow_pos (by linarith) p)]
      exact one_add_mul_lt_one_add_pow hX0 (by omega : 2 ≤ p)
    have h_exp : Real.exp (-nu α * (s : ℝ)) / α =
        (1 / (T : ℝ)) * Real.exp (-nu α * (p : ℝ)) := by
      rw [hs_eq, show -nu α * ((T : ℝ) + (p : ℝ)) = -nu α * (T : ℝ) + -nu α * (p : ℝ) by ring,
        Real.exp_add, mul_div_right_comm, exp_neg_nu_timeLag_div_alpha hα]
    rw [show ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * limNormalizedChi α a (r - (p : ℤ)) =
        ((s : ℝ) / (T : ℝ)) *
          (Real.exp (-nu α * (p : ℝ)) * limNormalizedChi α a (r - (p : ℤ))) by
      linear_combination ((s : ℝ) * limNormalizedChi α a (r - (p : ℤ))) * h_exp]
    have h_le := mul_le_mul_of_nonneg_left h_C_le (div_nonneg (Nat.cast_nonneg s) hT_r.le)
    nlinarith [mul_lt_mul_of_pos_left h_factor_lt hC_pos,
      show ((s : ℝ) / (T : ℝ)) * (limNormalizedChi α a r / (((T : ℝ) + 1) / (T : ℝ)) ^ p) =
        limNormalizedChi α a r * (((s : ℝ) / (T : ℝ)) / (((T : ℝ) + 1) / (T : ℝ)) ^ p) by ring]

private def DeltaRec (α : ℝ) (a : ℕ → ℝ) (M₀ : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 (timeLag α), ∀ n : ℕ, M₀ ≤ n →
    normalizedChi α a (k + (n + 1) * timeLag α) =
      max (normalizedChi α a (k + n * timeLag α))
        (max ((((timeLag α : ℝ) + 1) / (timeLag α : ℝ)) * Real.exp (-nu α) *
            normalizedChi α a (k + n * timeLag α - 1))
          ((((timeLag α : ℝ) - 1) / (timeLag α : ℝ)) * Real.exp (nu α) *
            normalizedChi α a (k + n * timeLag α + 1)))

private lemma normalizedChi_add_timeLag_eq_max_three {α : ℝ} (hα : 0 < α)
    (hT_gt : 1 < timeLag α) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ DeltaRec α a M₀ := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  obtain ⟨B, hB⟩ := exists_bound_sub_maxIndex hα ha hlim; let T' := max B (T + 1) + 1
  have hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T' := fun t ht ↦ by have := hB t ht; omega
  let S := (Finset.Icc 1 T').filter (fun s ↦ s ≠ T - 1 ∧ s ≠ T ∧ s ≠ T + 1)
  have hS_ne : S.Nonempty :=
    ⟨T + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩⟩
  let gap : ℕ × ℕ → ℝ := fun ks ↦ limNormalizedChi α a (ks.1 : ℤ) -
    ((ks.2 : ℝ) / α) * Real.exp (-nu α * (ks.2 : ℝ)) *
      limNormalizedChi α a ((ks.1 : ℤ) - (ks.2 : ℤ))
  let ε := (Finset.Icc 1 T ×ˢ S).inf' ((Finset.nonempty_Icc.mpr hT_pos).product hS_ne) gap
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro ks hks
    have hs_mem := Finset.mem_filter.mp (Finset.mem_product.mp hks).2
    have hlt := strict_bound_away_from_timeLag hα hT_gt ha hlim hT' (by omega) (ks.1 : ℤ)
      (Finset.mem_Icc.mp hs_mem.1).1 hs_mem.2.1 hs_mem.2.2.1 hs_mem.2.2.2
    dsimp only [gap]; linarith
  obtain ⟨N_max, hN_max⟩ := exists_max_nat_Icc T
    (fun k n ↦ limNormalizedChi α a (k : ℤ) - ε < normalizedChi α a (k + n * T)) fun k _ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp
        (tendsto_normalizedChi_limNormalizedChi hα ha hlim (k : ℤ))).1
        (limNormalizedChi α a (k : ℤ) - ε) (by linarith))
      exact ⟨N, fun n hn ↦ (toNat_eq_of_eq_natCast (k + n * T) (by push_cast; rfl)) ▸ hN n hn⟩
  refine ⟨max (T' + 1) N_max, by omega, fun k hk n hn ↦ ?_⟩
  have hk_mem := Finset.mem_Icc.mp hk
  have hn_mul : T' + 1 ≤ n * T :=
    le_trans (le_trans (le_max_left _ _) hn) (Nat.le_mul_of_pos_right n hT_pos)
  have h_succ_mul : (n + 1) * T = n * T + T := Nat.succ_mul n T
  let f : ℕ → ℝ := fun s ↦
    ((s : ℝ) / α) * Real.exp (-nu α * (s : ℝ)) * normalizedChi α a (k + (n + 1) * T - s)
  have h_fT : f T = normalizedChi α a (k + n * T) := by
    dsimp only [f]; rw [show k + (n + 1) * T - T = k + n * T by rw [h_succ_mul]; omega,
      coeff_timeLag_eq_one hα, one_mul]
  have h_fTp1 : f (T + 1) = (((T : ℝ) + 1) / (T : ℝ)) * Real.exp (-nu α) *
      normalizedChi α a (k + n * T - 1) := by
    dsimp only [f]; rw [show k + (n + 1) * T - (T + 1) = k + n * T - 1 by rw [h_succ_mul]; omega,
      coeff_timeLag_add_one hα]
  have h_fTm1 : f (T - 1) = (((T : ℝ) - 1) / (T : ℝ)) * Real.exp (nu α) *
      normalizedChi α a (k + n * T + 1) := by
    dsimp only [f]; rw [show k + (n + 1) * T - (T - 1) = k + n * T + 1 by rw [h_succ_mul]; omega,
      coeff_timeLag_sub_one hα]
  rw [normalizedChi_eq_sup'_Icc_sub hT' (by omega : T' < k + (n + 1) * T)]
  refine le_antisymm (Finset.sup'_le (Finset.nonempty_Icc.mpr (by omega)) _ fun s hs ↦ ?_)
    (max_le (h_fT ▸ Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hT_pos, by omega⟩))
      (max_le (h_fTp1 ▸ Finset.le_sup' f (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (h_fTm1 ▸ Finset.le_sup' f (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))))
  change f s ≤ _; by_cases hsT : s = T
  · rw [hsT, h_fT]; exact le_max_left _ _
  · by_cases hsTp1 : s = T + 1
    · rw [hsTp1, h_fTp1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · by_cases hsTm1 : s = T - 1
      · rw [hsTm1, h_fTm1]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · have hs_le : s ≤ T' := (Finset.mem_Icc.mp hs).2
        have hε_le := Finset.inf'_le gap (Finset.mem_product.mpr ⟨hk,
          Finset.mem_filter.mpr ⟨hs, hsTm1, hsT, hsTp1⟩⟩ : (k, s) ∈ Finset.Icc 1 T ×ˢ S)
        have h_le_C := normalizedChi_le_limNormalizedChi hα ha hlim ((k : ℤ) - (s : ℤ)) (n + 1)
          (by have : (T' + 1 : ℤ) ≤ (n : ℤ) * (T : ℤ) := (by exact_mod_cast hn_mul)
              change 1 ≤ ((k : ℤ) - (s : ℤ)) + ((n + 1 : ℕ) : ℤ) * (T : ℤ); omega)
        rw [toNat_eq_of_eq_natCast (k + (n + 1) * T - s) (by
          rw [Nat.cast_sub (by rw [h_succ_mul]; omega : s ≤ k + (n + 1) * T)]; push_cast; ring)]
          at h_le_C
        dsimp only [gap] at hε_le
        exact le_trans (le_trans (mul_le_mul_of_nonneg_left h_le_C (by positivity))
          (by linarith [hN_max k hk n (le_trans (le_max_right _ _) hn)])) (le_max_left _ _)

private lemma one_le_add_mul_timeLag {α : ℝ} {r : ℤ} (hr : 1 ≤ r) (n : ℕ) :
    1 ≤ r + (n : ℤ) * (timeLag α : ℤ) := by
  linarith [(by positivity : (0 : ℤ) ≤ (n : ℤ) * (timeLag α : ℤ))]

private noncomputable def deltaSeq (α : ℝ) (a : ℕ → ℝ) (r : ℤ) (n : ℕ) : ℝ :=
  1 - normalizedChi α a (r + (n : ℤ) * (timeLag α : ℤ)).toNat / limNormalizedChi α a r

private lemma deltaSeq_nonneg {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (r : ℤ) (n : ℕ) (hrn : 1 ≤ r + (n : ℤ) * (timeLag α : ℤ)) : 0 ≤ deltaSeq α a r n := by
  dsimp only [deltaSeq]; linarith [(div_le_one (limNormalizedChi_pos hα ha hlim r)).mpr
    (normalizedChi_le_limNormalizedChi hα ha hlim r n hrn)]

private lemma deltaSeq_antitone_step {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (r : ℤ) (n : ℕ) (hrn : 1 ≤ r + (n : ℤ) * (timeLag α : ℤ)) :
    deltaSeq α a r (n + 1) ≤ deltaSeq α a r n := by
  dsimp only [deltaSeq]; have hC_pos := limNormalizedChi_pos hα ha hlim r
  rw [toNat_eq_of_eq_natCast ((r + (n : ℤ) * (timeLag α : ℤ)).toNat + timeLag α)
    (by (conv_rhs => rw [Nat.cast_add, Int.toNat_of_nonneg (by omega)]); push_cast; ring)]
  linarith [div_le_div_of_nonneg_right (monotone_normalizedChi_step hα a
    (by omega : 1 ≤ (r + (n : ℤ) * (timeLag α : ℤ)).toNat)) hC_pos.le]

private lemma deltaSeq_antitone_tail {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (r : ℤ) {m n : ℕ} (hrm : 1 ≤ r + (m : ℤ) * (timeLag α : ℤ)) (hmn : m ≤ n) :
    deltaSeq α a r n ≤ deltaSeq α a r m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans (deltaSeq_antitone_step hα ha hlim r n
      (by have := one_le_timeLag α; nlinarith)) ih

private lemma deltaSeq_eq_zero_of_le {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {r : ℤ} (hr : 1 ≤ r) {m n : ℕ} (hmn : m ≤ n) (hm : deltaSeq α a r m ≤ 0) :
    deltaSeq α a r n = 0 :=
  le_antisymm (le_trans (deltaSeq_antitone_tail hα ha hlim r (one_le_add_mul_timeLag hr m) hmn)
    hm) (deltaSeq_nonneg hα ha hlim r n (one_le_add_mul_timeLag hr n))

private lemma tendsto_deltaSeq_zero {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (r : ℤ) : Tendsto (fun n : ℕ ↦ deltaSeq α a r n) atTop (𝓝 0) := by
  have h_div := (tendsto_normalizedChi_limNormalizedChi hα ha hlim r).div_const
    (limNormalizedChi α a r)
  rw [div_self (limNormalizedChi_pos hα ha hlim r).ne'] at h_div
  simpa only [deltaSeq, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_div

private lemma deltaSeq_eq_zero_of_const {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {r : ℤ} {M : ℕ} (h_step : ∀ n : ℕ, M ≤ n → deltaSeq α a r (n + 1) = deltaSeq α a r n)
    {n : ℕ} (hn : M ≤ n) : deltaSeq α a r n = 0 := by
  have h_const : ∀ m : ℕ, M ≤ m → deltaSeq α a r m = deltaSeq α a r M := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [h_step m hm, ih]
  exact (h_const n hn).trans (tendsto_const_nhds_iff.mp
    ((tendsto_deltaSeq_zero hα ha hlim r).congr'
      (by filter_upwards [eventually_ge_atTop M] with m hm; exact h_const m hm)))

private lemma deltaSeq_shift (α : ℝ) (a : ℕ → ℝ) (r m : ℤ) (n : ℕ) (hnm : 0 ≤ (n : ℤ) + m) :
    deltaSeq α a (r + m * (timeLag α : ℤ)) n = deltaSeq α a r ((n : ℤ) + m).toNat := by
  dsimp only [deltaSeq]; rw [limNormalizedChi_add_mul, show r + m * (timeLag α : ℤ) +
    (n : ℤ) * (timeLag α : ℤ) = r + (((n : ℤ) + m).toNat : ℤ) * (timeLag α : ℤ) by
    rw [Int.toNat_of_nonneg hnm]; ring]

private lemma deltaSeq_periodicRes (α : ℝ) (a : ℕ → ℝ) {r : ℤ} (hr : 1 ≤ r) (n : ℕ) :
    deltaSeq α a r n = deltaSeq α a (periodicRes (timeLag α) r : ℤ)
      (n + ((r - 1) / (timeLag α : ℤ)).toNat) := by
  let q : ℤ := (r - 1) / (timeLag α : ℤ)
  have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  conv_lhs => rw [eq_periodicRes_add_ediv (one_le_timeLag α) r]
  rw [deltaSeq_shift α a (periodicRes (timeLag α) r : ℤ) q n (by omega),
    show ((n : ℤ) + q).toNat = n + q.toNat by omega]

private lemma deltaSeq_succ_eq_min {α : ℝ} (hα : 0 < α) (hT_gt : 1 < timeLag α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {M₀ : ℕ} (_hM₀_pos : 1 ≤ M₀) (h_rec : DeltaRec α a M₀)
    {r : ℤ} (hr : 1 ≤ r) {n : ℕ} (hn : M₀ ≤ n) :
    deltaSeq α a r (n + 1) = min (deltaSeq α a r n)
      (min (1 - ((timeLag α : ℝ) + 1) / ((timeLag α : ℝ) * limPhi α a r) *
          (1 - deltaSeq α a (r - 1) n))
        (1 - ((timeLag α : ℝ) - 1) / (timeLag α : ℝ) * limPhi α a (r + 1) *
          (1 - deltaSeq α a (r + 1) n))) := by
  let T := timeLag α; let k := periodicRes T r; let q : ℤ := (r - 1) / (T : ℤ)
  have h_r_eq := eq_periodicRes_add_ediv (one_le_timeLag α) r
  have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega); let n' : ℕ := (q + (n : ℤ)).toNat
  have hq_cast : (n' : ℤ) = q + (n : ℤ) := Int.toNat_of_nonneg (by omega)
  have h_max := h_rec k
    (Finset.mem_Icc.mpr ⟨one_le_periodicRes r, periodicRes_le (one_le_timeLag α) r⟩) n' (by omega)
  have h_big : 2 ≤ k + n' * T := by nlinarith [show 2 ≤ T from hT_gt, show 1 ≤ n' by omega]
  have h_base : r + (n : ℤ) * (T : ℤ) = ((k + n' * T : ℕ) : ℤ) := by
    push_cast; rw [hq_cast]; change r + _ = (k : ℤ) + (q + (n : ℤ)) * (T : ℤ); linarith
  have hC_pos := limNormalizedChi_pos hα ha hlim r
  have h_sub_max : ∀ x y : ℝ, 1 - max x y / limNormalizedChi α a r =
      min (1 - x / limNormalizedChi α a r) (1 - y / limNormalizedChi α a r) := fun x y ↦ by
    rcases le_total x y with h | h <;> have := div_le_div_of_nonneg_right h hC_pos.le
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  dsimp only [deltaSeq]
  rw [toNat_eq_of_eq_natCast (k + (n' + 1) * T) (by push_cast at h_base ⊢; linarith),
    h_max, h_sub_max, h_sub_max, toNat_eq_of_eq_natCast (k + n' * T) h_base,
    toNat_eq_of_eq_natCast (k + n' * T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one, ← h_base]; ring),
    toNat_eq_of_eq_natCast (k + n' * T + 1) (by push_cast at h_base ⊢; linarith)]
  have hexp : Real.exp (nu α) ≠ 0 := (Real.exp_pos _).ne'
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (timeLag_pos α); congr 1; congr 1
  · rw [sub_sub_cancel]; dsimp only [limPhi]; rw [Real.exp_neg]
    field_simp [(limNormalizedChi_pos hα ha hlim (r - 1)).ne', hC_pos.ne', hT_r.ne']; ring
  · rw [sub_sub_cancel]; dsimp only [limPhi]; rw [show r + 1 - 1 = r by ring]
    field_simp [(limNormalizedChi_pos hα ha hlim (r + 1)).ne', hC_pos.ne', hT_r.ne']; ring

private lemma deltaSeq_succ_le_second {α : ℝ} (hα : 0 < α) (hT_gt : 1 < timeLag α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {M₀ : ℕ} (hM₀_pos : 1 ≤ M₀) (h_rec : DeltaRec α a M₀)
    {r : ℤ} (hr : 1 ≤ r) (hphi : limPhi α a r = ((timeLag α : ℝ) + 1) / (timeLag α : ℝ))
    {n : ℕ} (hn : M₀ ≤ n) : deltaSeq α a r (n + 1) ≤ deltaSeq α a (r - 1) n := by
  rw [deltaSeq_succ_eq_min hα hT_gt ha hlim hM₀_pos h_rec hr hn, hphi,
    show 1 - ((timeLag α : ℝ) + 1) / ((timeLag α : ℝ) * (((timeLag α : ℝ) + 1) /
      (timeLag α : ℝ))) * (1 - deltaSeq α a (r - 1) n) = deltaSeq α a (r - 1) n by
        field_simp [(Nat.cast_pos.mpr (timeLag_pos α)).ne',
          (by positivity : (timeLag α : ℝ) + 1 ≠ 0)]; ring]
  exact le_trans (min_le_right _ _) (min_le_left _ _)

private lemma deltaSeq_succ_le_third {α : ℝ} (hα : 0 < α) (hT_gt : 1 < timeLag α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {M₀ : ℕ} (hM₀_pos : 1 ≤ M₀) (h_rec : DeltaRec α a M₀)
    {r : ℤ} (hr : 1 ≤ r) (hphi : limPhi α a (r + 1) = (timeLag α : ℝ) / ((timeLag α : ℝ) - 1))
    {n : ℕ} (hn : M₀ ≤ n) : deltaSeq α a r (n + 1) ≤ deltaSeq α a (r + 1) n := by
  rw [deltaSeq_succ_eq_min hα hT_gt ha hlim hM₀_pos h_rec hr hn, hphi,
    show 1 - ((timeLag α : ℝ) - 1) / (timeLag α : ℝ) * ((timeLag α : ℝ) /
      ((timeLag α : ℝ) - 1)) * (1 - deltaSeq α a (r + 1) n) = deltaSeq α a (r + 1) n by
        field_simp [(Nat.cast_pos.mpr (timeLag_pos α)).ne',
          (sub_pos.mpr (by exact_mod_cast hT_gt : (1 : ℝ) < timeLag α)).ne']; ring]
  exact le_trans (min_le_right _ _) (min_le_right _ _)

private lemma deltaSeq_zero_spread_Icc {α : ℝ} {a : ℕ → ℝ} {k₀ : ℕ}
    (hk₀ : k₀ ∈ Finset.Icc 1 (timeLag α))
    (h_all : ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → deltaSeq α a ((k₀ : ℤ) + (j : ℤ)) n = 0) :
    ∀ k ∈ Finset.Icc 1 (timeLag α), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → deltaSeq α a (k : ℤ) n = 0 := by
  let T := timeLag α; intro k hk; let j : ℕ := if k₀ ≤ k then k - k₀ else k + T - k₀
  have h_rem : ∃ q : ℕ, (k₀ : ℤ) + (j : ℤ) = (k : ℤ) + (q : ℤ) * (T : ℤ) := by
    have hk₀T := (Finset.mem_Icc.mp hk₀).2; have hkT := (Finset.mem_Icc.mp hk).2
    dsimp only [j]; split_ifs with hle
    · exact ⟨0, by rw [Nat.cast_sub hle]; ring⟩
    · exact ⟨1, by rw [Nat.cast_sub (by omega : k₀ ≤ k + T)]; push_cast; ring⟩
  obtain ⟨q, hq⟩ := h_rem; obtain ⟨N, hN⟩ := h_all j; refine ⟨N + q, fun n hn ↦ ?_⟩
  have h0 := hN (n - q) (by omega)
  rwa [hq, deltaSeq_shift α a (k : ℤ) (q : ℤ) (n - q) (by omega),
    toNat_eq_of_eq_natCast n (by rw [Nat.cast_sub (by omega : q ≤ n)]; ring)] at h0

private lemma exists_max_nat_Icc_deltaSeq_lt {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    (P : ℕ → Prop) (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.Icc 1 (timeLag α), P k → 0 < f k) :
    ∃ M : ℕ, ∀ k ∈ Finset.Icc 1 (timeLag α), ∀ n : ℕ, M ≤ n → P k →
      deltaSeq α a (k : ℤ) n < f k :=
  exists_max_nat_Icc (timeLag α) (fun k n ↦ P k → deltaSeq α a (k : ℤ) n < f k) fun k hk ↦ by
    by_cases hP : P k
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_order.mp (tendsto_deltaSeq_zero hα ha hlim (k : ℤ))).2 _ (hf k hk hP))
      exact ⟨N, fun n hn _ ↦ hN n hn⟩
    · exact ⟨0, fun _ _ h ↦ absurd h hP⟩

private lemma eventually_deltaSeq_eq_zero_of_eq_alphaBoundary {α : ℝ} (hα : 0 < α)
    (hT_gt : 1 < timeLag α) (hbound : α = alphaBoundary (timeLag α)) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {T' : ℕ} (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T') (hT'_big : timeLag α + 1 ≤ T')
    {M₀ : ℕ} (hM₀_pos : 1 ≤ M₀) (h_rec : DeltaRec α a M₀) :
    ∀ k ∈ Finset.Icc 1 (timeLag α), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → deltaSeq α a (k : ℤ) n = 0 := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have h_phi_eq : ∀ r : ℤ, limPhi α a r = ((T : ℝ) + 1) / (T : ℝ) := by
    have h_prod_eq : ∏ j ∈ Finset.Icc 1 T, limPhi α a (j : ℤ) =
        ∏ _j ∈ Finset.Icc 1 T, (((T : ℝ) + 1) / (T : ℝ)) := by
      rw [show ∏ j ∈ Finset.Icc 1 T, limPhi α a (j : ℤ) = (T : ℝ) / α by
          simpa only [zero_add] using prod_limPhi hα ha hlim 0, prod_Icc_const, div_pow,
        show α = (T : ℝ) ^ (T + 1) / ((T : ℝ) + 1) ^ T by rw [hbound, alphaBoundary_apply],
        pow_succ']
      field_simp [hT_r.ne', (by positivity : (T : ℝ) + 1 ≠ 0)]
    intro r; rw [limPhi_periodicRes]; by_contra hne; let k := periodicRes T r
    linarith [Finset.prod_lt_prod₀ (s := Finset.Icc 1 T) (fun _ _ ↦ by positivity)
      (fun j _ ↦ (limPhi_bounds hα hT_gt ha hlim hT' hT'_big (j : ℤ)).1)
      ⟨k, Finset.mem_Icc.mpr ⟨one_le_periodicRes r, periodicRes_le hT_pos r⟩,
        lt_of_le_of_ne (limPhi_bounds hα hT_gt ha hlim hT' hT'_big (k : ℤ)).1 (Ne.symm hne)⟩]
  obtain ⟨N_bnd, hN_bnd⟩ := exists_max_nat_Icc_deltaSeq_lt hα ha hlim
    (fun _ ↦ True) (fun _ ↦ 1 / (T : ℝ) ^ 2) (fun _ _ _ ↦ by positivity)
  let M₁ := max M₀ N_bnd
  have h_min_eq : ∀ {r : ℤ}, 1 ≤ r → ∀ {n : ℕ}, M₁ ≤ n →
      deltaSeq α a r (n + 1) = min (deltaSeq α a r n) (deltaSeq α a (r - 1) n) := by
    intro r hr n hn
    have h_t3 : 1 / (T : ℝ) ^ 2 ≤ 1 - ((T : ℝ) - 1) / (T : ℝ) * (((T : ℝ) + 1) / (T : ℝ)) *
        (1 - deltaSeq α a (r + 1) n) := by
      rw [show ((T : ℝ) - 1) / (T : ℝ) * (((T : ℝ) + 1) / (T : ℝ)) = 1 - 1 / (T : ℝ) ^ 2 by
        field_simp [hT_r.ne']; ring]
      have : 0 ≤ 1 - 1 / (T : ℝ) ^ 2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by nlinarith [show (1 : ℝ) ≤ T by exact_mod_cast hT_pos]))
      nlinarith [deltaSeq_nonneg hα ha hlim (r + 1) n (one_le_add_mul_timeLag (by omega) n)]
    have h_del_lt : deltaSeq α a r n < 1 / (T : ℝ) ^ 2 := deltaSeq_periodicRes α a hr n ▸
      hN_bnd _ (Finset.mem_Icc.mpr ⟨one_le_periodicRes r, periodicRes_le hT_pos r⟩)
        _ (by omega) trivial
    rw [deltaSeq_succ_eq_min hα hT_gt ha hlim hM₀_pos h_rec hr (by omega), h_phi_eq r,
      h_phi_eq (r + 1), show 1 - ((T : ℝ) + 1) / ((T : ℝ) * (((T : ℝ) + 1) / (T : ℝ))) *
          (1 - deltaSeq α a (r - 1) n) = deltaSeq α a (r - 1) n by
        field_simp [hT_r.ne', (by positivity : (T : ℝ) + 1 ≠ 0)]; ring,
      min_comm (deltaSeq α a (r - 1) n), ← min_assoc, min_eq_left (le_trans h_del_lt.le h_t3)]
  by_cases h_zero : ∃ k₀ ∈ Finset.Icc 1 T, ∃ m : ℕ, M₁ ≤ m ∧ deltaSeq α a (k₀ : ℤ) m = 0
  · obtain ⟨k₀, hk₀_mem, m, hm_ge, hm_zero⟩ := h_zero; have hk₀1 := (Finset.mem_Icc.mp hk₀_mem).1
    have h_prop : ∀ j : ℕ, deltaSeq α a ((k₀ : ℤ) + (j : ℤ)) (m + j) = 0 := fun j ↦ by
      induction j with
      | zero => simpa using hm_zero
      | succ j ih =>
        have h_le := deltaSeq_succ_le_second hα hT_gt ha hlim hM₀_pos h_rec
          (r := (k₀ : ℤ) + (j : ℤ) + 1) (by omega) (h_phi_eq _) (n := m + j) (by omega)
        rw [show (k₀ : ℤ) + (j : ℤ) + 1 - 1 = (k₀ : ℤ) + (j : ℤ) by ring, ih,
          show (k₀ : ℤ) + (j : ℤ) + 1 = (k₀ : ℤ) + ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          show m + j + 1 = m + (j + 1) by omega] at h_le
        exact deltaSeq_eq_zero_of_le hα ha hlim (by omega) le_rfl h_le
    exact deltaSeq_zero_spread_Icc hk₀_mem fun j ↦ ⟨m + j, fun n hn ↦
      deltaSeq_eq_zero_of_le hα ha hlim (by omega) hn (h_prop j).le⟩
  · exfalso; push Not at h_zero
    have h_pos_all : ∀ k ∈ Finset.Icc 1 T, ∀ m : ℕ, M₁ ≤ m → 0 < deltaSeq α a (k : ℤ) m :=
      fun k hk m hm ↦ lt_of_le_of_ne (deltaSeq_nonneg hα ha hlim (k : ℤ) m
        (one_le_add_mul_timeLag (by exact_mod_cast (Finset.mem_Icc.mp hk).1) m))
        (h_zero k hk m hm).symm
    have h_min_step : ∀ {r : ℤ}, 1 ≤ r → ∀ s : ℕ, 1 ≤ s →
        deltaSeq α a r (M₁ + s) = min (deltaSeq α a r M₁) (deltaSeq α a (r - 1) (M₁ + s - 1)) :=
      fun {r} hr s hs ↦ by
        induction s, hs using Nat.le_induction with
        | base => exact h_min_eq hr le_rfl
        | succ s _ ih =>
          have h_anti := deltaSeq_antitone_step hα ha hlim (r - 1) (M₁ + s - 1) (by
            have : (2 : ℤ) ≤ T := by exact_mod_cast hT_gt
            have : (1 : ℤ) ≤ ↑(M₁ + s - 1) := by exact_mod_cast (by omega : 1 ≤ M₁ + s - 1)
            nlinarith)
          rw [show (M₁ + s - 1) + 1 = M₁ + s by omega] at h_anti
          rw [show M₁ + (s + 1) = (M₁ + s) + 1 by omega, h_min_eq hr (by omega), ih, min_assoc,
            min_eq_right h_anti, Nat.add_sub_cancel]
    obtain ⟨S₀_pred, hS₀_pred⟩ := exists_max_nat_Icc T
      (fun k s ↦ deltaSeq α a ((k : ℤ) - 1) (M₁ + s) < deltaSeq α a (k : ℤ) M₁) fun k hk ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_deltaSeq_zero hα ha hlim
          ((k : ℤ) - 1))).2 (deltaSeq α a (k : ℤ) M₁) (h_pos_all k hk M₁ le_rfl))
        exact ⟨N, fun s hs ↦ hN (M₁ + s) (by omega)⟩
    let S₀ := S₀_pred + 1
    have h_step_T : ∀ s : ℕ, S₀ + T ≤ s →
        deltaSeq α a (T : ℤ) (M₁ + s) = deltaSeq α a (T : ℤ) (M₁ + s - T - 1) := fun s hs ↦ by
      have h_down : ∀ j : ℕ, j ≤ T →
          deltaSeq α a (T : ℤ) (M₁ + s) = deltaSeq α a ((T : ℤ) - (j : ℤ)) (M₁ + s - j) := by
        intro j; induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have h_m := h_min_step (r := (T : ℤ) - (j : ℤ)) (by omega) (s - j) (by omega)
          have h_lt := hS₀_pred (T - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (s - j - 1) (by omega)
          rw [Nat.cast_sub (by omega),
            show M₁ + (s - j - 1) = M₁ + (s - j) - 1 by omega] at h_lt
          rw [show M₁ + s - j = M₁ + (s - j) by omega, h_m, min_eq_right h_lt.le] at ih
          rw [ih (by omega), show (T : ℤ) - ((j + 1 : ℕ) : ℤ) = (T : ℤ) - (j : ℤ) - 1 by
            push_cast; ring, show M₁ + s - (j + 1) = M₁ + (s - j) - 1 by omega]
      rw [h_down T le_rfl, sub_self, show (0 : ℤ) = (T : ℤ) + (-1 : ℤ) * (T : ℤ) by ring,
        deltaSeq_shift α a (T : ℤ) (-1) (M₁ + s - T) (by omega)]; congr 1; omega
    have h_lim0 := deltaSeq_eq_zero_of_const hα ha hlim (M := M₁ + (S₀ + T)) (fun m hm ↦ by
      have hTz : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT_pos
      rw [show m = M₁ + (m - M₁) by omega, show M₁ + (m - M₁) + 1 = M₁ + (m - M₁ + 1) by omega]
      exact le_antisymm
        (deltaSeq_antitone_tail hα ha hlim (T : ℤ) (one_le_add_mul_timeLag hTz _) (by omega))
        (by rw [h_step_T (m - M₁ + 1) (by omega)]
            exact deltaSeq_antitone_tail hα ha hlim (T : ℤ) (one_le_add_mul_timeLag hTz _)
              (by omega))) le_rfl
    linarith [h_pos_all T (Finset.mem_Icc.mpr ⟨hT_pos, le_rfl⟩) (M₁ + (S₀ + T)) (by omega)]

private lemma eventually_deltaSeq_eq_zero_of_ne_alphaBoundary {α : ℝ} (hα : 0 < α)
    (hT_gt : 1 < timeLag α) (h_ne : α ≠ alphaBoundary (timeLag α)) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0))
    {T' : ℕ} (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T') (hT'_big : timeLag α + 1 ≤ T')
    {M₀ : ℕ} (hM₀_pos : 1 ≤ M₀) (h_rec : DeltaRec α a M₀) :
    ∀ k ∈ Finset.Icc 1 (timeLag α), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → deltaSeq α a (k : ℤ) n = 0 := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hT_gt)
  have hspec := timeLag_spec hα
  have ⟨k₀, hk₀_mem, hk₀_gt⟩ :
      ∃ k₀ ∈ Finset.Icc 1 T, ((T : ℝ) + 1) / (T : ℝ) < limPhi α a (k₀ : ℤ) := by
    by_contra h_all; push Not at h_all
    have h_prod_le := Finset.prod_le_prod₀ (s := Finset.Icc 1 T)
      (fun j _ ↦ (limPhi_pos hα ha hlim (j : ℤ)).le) h_all
    rw [prod_Icc_const, show ∏ j ∈ Finset.Icc 1 T, limPhi α a (j : ℤ) = (T : ℝ) / α by
      simpa only [zero_add] using prod_limPhi hα ha hlim 0] at h_prod_le
    have h_ab : (T : ℝ) / alphaBoundary T = (((T : ℝ) + 1) / (T : ℝ)) ^ T := by
      rw [alphaBoundary_apply, div_pow, pow_succ']
      field_simp [hT_r.ne', (by positivity : (T : ℝ) + 1 ≠ 0)]
    linarith [div_lt_div_of_pos_left hT_r hα (lt_of_le_of_ne hspec.2.2 h_ne)]
  have h_exists_small : ∀ r : ℤ,
      ∃ i ∈ Finset.Icc 1 T, limPhi α a (r + (i : ℤ)) < (T : ℝ) / ((T : ℝ) - 1) := by
    intro r; by_contra h_all; push Not at h_all
    have h_prod_ge := Finset.prod_le_prod₀ (s := Finset.Icc 1 T)
      (fun _ _ ↦ by positivity) h_all
    rw [prod_Icc_const, prod_limPhi hα ha hlim r] at h_prod_ge
    have h_ab_eq : (T : ℝ) / alphaBoundary (T - 1) = ((T : ℝ) / ((T : ℝ) - 1)) ^ T := by
      rw [← alphaBoundary_pred_sub_eq hT_pos, div_pow, show (T : ℝ) ^ T =
        (T : ℝ) * (T : ℝ) ^ (T - 1) by rw [← pow_succ', Nat.sub_add_cancel hT_pos]]
      field_simp [hT_r.ne', hTm1.ne']
    linarith [div_lt_div_of_pos_left hT_r (alphaBoundary_pos (by omega)) hspec.2.1]
  obtain ⟨N1_max, hN1_max⟩ := exists_max_nat_Icc_deltaSeq_lt hα ha hlim
    (fun k ↦ ((T : ℝ) + 1) / (T : ℝ) < limPhi α a (k : ℤ))
    (fun k ↦ 1 - ((T : ℝ) + 1) / ((T : ℝ) * limPhi α a (k : ℤ))) fun k _ hgt ↦ by
      rw [sub_pos, div_lt_one (mul_pos hT_r (limPhi_pos hα ha hlim _))]
      exact (div_lt_iff₀ hT_r).mp hgt |>.trans_eq (mul_comm _ _)
  obtain ⟨N2_max, hN2_max⟩ := exists_max_nat_Icc_deltaSeq_lt hα ha hlim
    (fun k ↦ limPhi α a ((k : ℤ) + 1) < (T : ℝ) / ((T : ℝ) - 1))
    (fun k ↦ 1 - ((T : ℝ) - 1) / (T : ℝ) * limPhi α a ((k : ℤ) + 1)) fun k _ hlt ↦ by
      rw [sub_pos]; have h1 := mul_lt_mul_of_pos_left hlt (div_pos hTm1 hT_r)
      rwa [show ((T : ℝ) - 1) / (T : ℝ) * ((T : ℝ) / ((T : ℝ) - 1)) = 1 by
        field_simp [hTm1.ne', hT_r.ne']] at h1
  let M₂ := max M₀ (max N1_max N2_max); have hM₂_M₀ : M₀ ≤ M₂ := le_max_left _ _
  have h_del_N1 : ∀ {r : ℤ}, 1 ≤ r → ((T : ℝ) + 1) / (T : ℝ) < limPhi α a r →
      ∀ {n : ℕ}, M₂ ≤ n → deltaSeq α a r n < 1 - ((T : ℝ) + 1) / ((T : ℝ) * limPhi α a r) := by
    intro r hr hgt n hn; rw [deltaSeq_periodicRes α a hr n]; rw [limPhi_periodicRes] at hgt ⊢
    exact hN1_max _ (Finset.mem_Icc.mpr ⟨one_le_periodicRes r, periodicRes_le hT_pos r⟩) _
      (by omega) hgt
  have h_del_N2 : ∀ {r : ℤ}, 1 ≤ r → limPhi α a (r + 1) < (T : ℝ) / ((T : ℝ) - 1) →
      ∀ {n : ℕ}, M₂ ≤ n →
        deltaSeq α a r n < 1 - ((T : ℝ) - 1) / (T : ℝ) * limPhi α a (r + 1) := by
    intro r hr hlt n hn; rw [deltaSeq_periodicRes α a hr n]
    rw [show r + 1 = ((periodicRes T r : ℤ) + 1) + ((r - 1) / (T : ℤ)) * (T : ℤ) by
      linarith [eq_periodicRes_add_ediv hT_pos r], limPhi_add_mul] at hlt ⊢
    exact hN2_max _ (Finset.mem_Icc.mpr ⟨one_le_periodicRes r, periodicRes_le hT_pos r⟩) _
      (by omega) hlt
  have h_forward : ∀ {r : ℤ}, 1 ≤ r → ((T : ℝ) + 1) / (T : ℝ) < limPhi α a r →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → deltaSeq α a r n = 0 := by
    intro r hr hgt
    let S_lt := (Finset.Icc 1 T).filter
      (fun i : ℕ ↦ limPhi α a (r + (i : ℤ)) < (T : ℝ) / ((T : ℝ) - 1))
    have hS_ne : S_lt.Nonempty :=
      let ⟨i, hi, hlt⟩ := h_exists_small r; ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
    let i₀ := S_lt.min' hS_ne
    have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_lt hS_ne)
    have hi₀1 : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀_mem.1).1; let k' := i₀ - 1
    have h_top_lt : limPhi α a (r + (k' : ℤ) + 1) < (T : ℝ) / ((T : ℝ) - 1) :=
      (show r + (k' : ℤ) + 1 = r + (i₀ : ℤ) by omega) ▸ hi₀_mem.2
    have h_mid_eq : ∀ i : ℕ, 1 ≤ i → i ≤ k' →
        limPhi α a (r + (i : ℤ)) = (T : ℝ) / ((T : ℝ) - 1) := fun i hi1 hik' ↦ by
      by_contra hne
      have hi_mem : i ∈ S_lt := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi1, by have := (Finset.mem_Icc.mp hi₀_mem.1).2; omega⟩,
          lt_of_le_of_ne (limPhi_bounds hα hT_gt ha hlim hT' hT'_big (r + (i : ℤ))).2 hne⟩
      have := Finset.min'_le S_lt i hi_mem; omega
    have h_lo_lt : ((T : ℝ) + 1) / (T : ℝ) < (T : ℝ) / ((T : ℝ) - 1) := by
      rw [div_lt_div_iff₀ hT_r hTm1]; nlinarith [show (1 : ℝ) < (T : ℝ) by exact_mod_cast hT_gt]
    have h_gt_i : ∀ i : ℕ, i ≤ k' → ((T : ℝ) + 1) / (T : ℝ) < limPhi α a (r + (i : ℤ)) :=
      fun i hik' ↦ match i with
        | 0 => by simpa using hgt
        | i + 1 => by rw [h_mid_eq (i + 1) (by omega) hik']; exact h_lo_lt
    have h_down : ∀ d : ℕ, d ≤ k' →
        ∀ n : ℕ, M₂ + d ≤ n → deltaSeq α a (r + ((k' - d : ℕ) : ℤ)) n = 0 := by
      intro d; induction d with
      | zero =>
        intro _ n hn; rw [Nat.sub_zero]
        refine deltaSeq_eq_zero_of_const hα ha hlim (M := M₂) (fun m hm ↦ ?_) hn
        have h_n_mul : (2 : ℤ) ≤ (m : ℤ) * (timeLag α : ℤ) := by
          nlinarith [(by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℤ) ≤ m),
            (by exact_mod_cast hT_gt : (2 : ℤ) ≤ timeLag α)]
        rw [deltaSeq_succ_eq_min hα hT_gt ha hlim hM₀_pos h_rec
          (r := r + (k' : ℤ)) (by omega) (le_trans hM₂_M₀ hm)]
        refine min_eq_left (le_min ?_ ?_)
        · nlinarith [deltaSeq_nonneg hα ha hlim ((r + (k' : ℤ)) - 1) m (by omega),
            (h_del_N1 (by omega) (h_gt_i k' le_rfl) hm).le, div_nonneg (add_nonneg hT_r.le
              zero_le_one) (mul_pos hT_r (limPhi_pos hα ha hlim (r + (k' : ℤ)))).le]
        · nlinarith [deltaSeq_nonneg hα ha hlim (r + (k' : ℤ) + 1) m (by omega),
            (h_del_N2 (by omega) h_top_lt hm).le, mul_nonneg (div_nonneg hTm1.le hT_r.le)
              (limPhi_pos hα ha hlim (r + (k' : ℤ) + 1)).le]
      | succ d ih =>
        intro hd_le n hn; let j := k' - (d + 1)
        have h_le3 := deltaSeq_succ_le_third hα hT_gt ha hlim hM₀_pos h_rec
          (r := r + (j : ℤ)) (by omega) (by
            rw [show r + (j : ℤ) + 1 = r + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
            exact h_mid_eq (j + 1) (by omega) (by omega))
          (n := M₂ + d) (le_trans hM₂_M₀ (by omega))
        rw [show r + (j : ℤ) + 1 = r + ((k' - d : ℕ) : ℤ) by
          rw [show k' - d = j + 1 by omega]; push_cast; ring, ih (by omega) (M₂ + d) le_rfl]
          at h_le3
        exact deltaSeq_eq_zero_of_le hα ha hlim (by omega) hn h_le3
    exact ⟨M₂ + k', fun n hn ↦ by simpa [Nat.sub_self] using h_down k' le_rfl n hn⟩
  have h_step_m : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → deltaSeq α a ((k₀ : ℤ) + (m : ℤ)) n = 0 := by
    intro m; induction m with
    | zero => simpa using h_forward (by have := (Finset.mem_Icc.mp hk₀_mem).1; omega) hk₀_gt
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      have hk₀1 : 1 ≤ (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ) := by
        have := (Finset.mem_Icc.mp hk₀_mem).1; omega
      rcases eq_or_lt_of_le (limPhi_bounds hα hT_gt ha hlim hT' hT'_big
          ((k₀ : ℤ) + ((m + 1 : ℕ) : ℤ))).1 with h_eq | h_gt
      · refine ⟨max M₂ N + 1, fun n hn ↦ ?_⟩
        have h_le2 := deltaSeq_succ_le_second hα hT_gt ha hlim hM₀_pos h_rec hk₀1 h_eq.symm
          (le_trans hM₂_M₀ (le_max_left M₂ N))
        rw [show ((k₀ : ℤ) + ((m + 1 : ℕ) : ℤ)) - 1 = (k₀ : ℤ) + (m : ℤ) by push_cast; ring,
          hN (max M₂ N) (le_max_right _ _)] at h_le2
        exact deltaSeq_eq_zero_of_le hα ha hlim hk₀1 hn h_le2
      · exact h_forward hk₀1 h_gt
  exact deltaSeq_zero_spread_Icc hk₀_mem h_step_m

private lemma eventually_periodic_normalizedChi_ge_two {α : ℝ} (hα : 0 < α)
    (hT_gt : 1 < timeLag α) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ t₁ : ℕ, 1 ≤ t₁ ∧ ∀ t : ℕ, t₁ ≤ t →
      normalizedChi α a (t + timeLag α) = normalizedChi α a t := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  obtain ⟨B, hB⟩ := exists_bound_sub_maxIndex hα ha hlim; let T' := max B (T + 1) + 1
  have hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T' := fun t ht ↦ by have := hB t ht; omega
  obtain ⟨M₀, hM₀_pos, h_rec⟩ := normalizedChi_add_timeLag_eq_max_three hα hT_gt ha hlim
  obtain ⟨N, hN⟩ := exists_max_nat_Icc T (fun k n ↦ deltaSeq α a (k : ℤ) n = 0) (by
    by_cases hbound : α = alphaBoundary T
    · exact eventually_deltaSeq_eq_zero_of_eq_alphaBoundary hα hT_gt hbound ha hlim hT' (by omega)
        hM₀_pos h_rec
    · exact eventually_deltaSeq_eq_zero_of_ne_alphaBoundary hα hT_gt hbound ha hlim hT' (by omega)
        hM₀_pos h_rec)
  refine ⟨1 + N * T, by omega, fun t ht ↦ ?_⟩
  let k := (t - 1) % T + 1; let n := (t - 1) / T
  have hk_mem : k ∈ Finset.Icc 1 T :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ hT_pos)⟩
  have hkn : k + n * T = t := by
    have := Nat.div_add_mod (t - 1) T; dsimp only [k, n]; rw [mul_comm]; omega
  have hn_ge : N ≤ n := (Nat.le_div_iff_mul_le hT_pos).mpr (by omega)
  have h0 := hN k hk_mem n hn_ge; have h1 := hN k hk_mem (n + 1) (by omega)
  dsimp only [deltaSeq] at h0 h1; have hC_pos := limNormalizedChi_pos hα ha hlim (k : ℤ)
  rw [toNat_eq_of_eq_natCast t (by rw [← hkn]; push_cast; rfl)] at h0
  rw [toNat_eq_of_eq_natCast (t + T) (by rw [← hkn]; push_cast; ring)] at h1
  exact ((div_eq_one_iff_eq hC_pos.ne').mp (by linarith)).trans
    ((div_eq_one_iff_eq hC_pos.ne').mp (by linarith)).symm

/-- Eventual `timeLag α`-periodicity of `normalizedChi α a` under `ideal_conv` hypotheses. -/
theorem eventually_periodic_normalizedChi {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ t₁ : ℕ, 1 ≤ t₁ ∧ ∀ t : ℕ, t₁ ≤ t →
      normalizedChi α a (t + timeLag α) = normalizedChi α a t := by
  rcases eq_or_lt_of_le (one_le_timeLag α) with hT1 | hT_gt
  · exact eventually_periodic_normalizedChi_of_timeLag_eq_one hα hT1.symm ha hlim
  · exact eventually_periodic_normalizedChi_ge_two hα hT_gt ha hlim

end Periodicity

section NonUniqueness

/-- Admissibility conditions for a `timeLag α`-periodic multiplier profile `φ : ℕ → ℝ`. -/
def AdmissibleMultipliers (α : ℝ) (φ : ℕ → ℝ) : Prop :=
  (∀ j, 0 < φ j) ∧
    (∀ j, φ (j + timeLag α) = φ j) ∧
    (∀ k, ((timeLag α : ℝ) + 1) / (timeLag α : ℝ) ≤ φ k) ∧
    (1 < timeLag α → ∀ k, φ k ≤ (timeLag α : ℝ) / ((timeLag α : ℝ) - 1)) ∧
    ∏ j ∈ Finset.Icc 1 (timeLag α), φ j = (timeLag α : ℝ) / α

/-- Definitional equation for `AdmissibleMultipliers`. -/
theorem admissibleMultipliers_def :
    AdmissibleMultipliers = fun (α : ℝ) (φ : ℕ → ℝ) ↦
      (∀ j, 0 < φ j) ∧
        (∀ j, φ (j + timeLag α) = φ j) ∧
        (∀ k, ((timeLag α : ℝ) + 1) / (timeLag α : ℝ) ≤ φ k) ∧
        (1 < timeLag α → ∀ k, φ k ≤ (timeLag α : ℝ) / ((timeLag α : ℝ) - 1)) ∧
        ∏ j ∈ Finset.Icc 1 (timeLag α), φ j = (timeLag α : ℝ) / α := by rfl

/-- Characterization lemma for `AdmissibleMultipliers`. -/
@[simp]
theorem admissibleMultipliers_iff (α : ℝ) (φ : ℕ → ℝ) :
    AdmissibleMultipliers α φ ↔
      (∀ j, 0 < φ j) ∧
        (∀ j, φ (j + timeLag α) = φ j) ∧
        (∀ k, ((timeLag α : ℝ) + 1) / (timeLag α : ℝ) ≤ φ k) ∧
        (1 < timeLag α → ∀ k, φ k ≤ (timeLag α : ℝ) / ((timeLag α : ℝ) - 1)) ∧
        ∏ j ∈ Finset.Icc 1 (timeLag α), φ j = (timeLag α : ℝ) / α := Iff.rfl

/-- The constant sequence `fun _ ↦ exp (nu α)` is admissible for every `0 < α`. -/
theorem homogeneousMultipliers_admissible {α : ℝ} (hα : 0 < α) :
    AdmissibleMultipliers α (fun _ ↦ Real.exp (nu α)) := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have hT_ne : T ≠ 0 := (timeLag_pos α).ne'
  have hspec := timeLag_spec hα; have h_pow := exp_nu_pow_timeLag hα
  refine ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ rfl, fun _ ↦ ?_, fun hT_gt _ ↦ ?_,
    by rw [prod_Icc_const, h_pow]⟩
  · refine (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le hT_ne).mp ?_
    rw [h_pow, div_pow, div_le_div_iff₀ (by positivity) hα]
    have h_mul := mul_le_mul_of_nonneg_left (by simpa [alphaBoundary_apply] using hspec.2.2 :
      α ≤ (T : ℝ) ^ (T + 1) / ((T : ℝ) + 1) ^ T) (by positivity : 0 ≤ ((T : ℝ) + 1) ^ T)
    rw [mul_div_cancel₀ _ (by positivity), pow_succ'] at h_mul; linarith
  · have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hT_gt)
    refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) hT_ne).mp ?_
    rw [h_pow, div_pow, div_le_div_iff₀ hα (by positivity)]
    have h_mul : ((T : ℝ) - 1) ^ T ≤ α * (T : ℝ) ^ (T - 1) := (div_le_iff₀ (by positivity)).mp
      (by simpa [alphaBoundary_pred_sub_eq hT_pos] using hspec.2.1.le)
    have h_m2 := mul_le_mul_of_nonneg_left h_mul (Nat.cast_nonneg T)
    rwa [← mul_assoc, mul_comm (T : ℝ) α, mul_assoc, ← show (T : ℝ) ^ T = (T : ℝ) *
        (T : ℝ) ^ (T - 1) by rw [← pow_succ', Nat.sub_add_cancel hT_pos], mul_comm α] at h_m2

private lemma periodic_nat_eq_of_Icc {T : ℕ} (hT : 1 ≤ T) {f : ℕ → ℝ}
    (hf : ∀ j, f (j + T) = f j) (c : ℝ) (hc : ∀ k ∈ Finset.Icc 1 T, f k = c) (j : ℕ) :
    f j = c := by
  have h_mul : ∀ q m : ℕ, f (m + q * T) = f m := fun q m ↦ by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← add_assoc, hf, ih]
  have := Nat.div_add_mod j T; rcases Nat.eq_zero_or_pos (j % T) with h0 | hpos
  · rw [show j = 0 + (j / T) * T by rw [mul_comm (j / T) T]; omega, h_mul, ← hf 0, zero_add]
    exact hc T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
  · rw [show j = j % T + (j / T) * T by rw [mul_comm (j / T) T]; omega, h_mul]
    exact hc (j % T) (Finset.mem_Icc.mpr ⟨hpos, (Nat.mod_lt j hT).le⟩)

/-- Uniqueness of admissible multipliers at the boundary `α = alphaBoundary (timeLag α)`. -/
theorem eq_exp_nu_of_admissible_of_eq_alphaBoundary {α : ℝ} (hα : 0 < α)
    (hbound : α = alphaBoundary (timeLag α)) {φ : ℕ → ℝ} (hφ : AdmissibleMultipliers α φ)
    (j : ℕ) : φ j = Real.exp (nu α) := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have hT_ne : T ≠ 0 := (timeLag_pos α).ne'; have h_exp_pow := exp_nu_pow_timeLag hα
  have h_exp_eq : Real.exp (nu α) = ((T : ℝ) + 1) / (T : ℝ) := by
    have h_pow : (Real.exp (nu α)) ^ T = (((T : ℝ) + 1) / (T : ℝ)) ^ T := by
      have hα_eq : α = (T : ℝ) ^ (T + 1) / ((T : ℝ) + 1) ^ T := hbound ▸ alphaBoundary_apply T
      rw [h_exp_pow]; change (T : ℝ) / α = _; rw [hα_eq, div_pow, pow_succ']
      field_simp [(Nat.cast_pos.mpr hT_pos).ne', (by positivity : (T : ℝ) + 1 ≠ 0)]
    exact le_antisymm
      ((pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) hT_ne).mp h_pow.le)
      ((pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le hT_ne).mp h_pow.symm.le)
  have h_Icc : ∀ k ∈ Finset.Icc 1 T, φ k = ((T : ℝ) + 1) / (T : ℝ) := fun k hk ↦ by
    by_contra hne
    have h_lt := Finset.prod_lt_prod₀ (s := Finset.Icc 1 T) (fun _ _ ↦ by positivity)
      (fun m _ ↦ hφ.2.2.1 m) ⟨k, hk, lt_of_le_of_ne (hφ.2.2.1 k) (Ne.symm hne)⟩
    rw [prod_Icc_const, hφ.2.2.2.2, ← h_exp_eq, h_exp_pow] at h_lt; exact lt_irrefl _ h_lt
  rw [h_exp_eq]; exact periodic_nat_eq_of_Icc hT_pos hφ.2.1 (((T : ℝ) + 1) / (T : ℝ)) h_Icc j

/-- Prefix product `ψ_i = ∏ j ∈ Finset.Icc 1 i, φ j`. -/
noncomputable def multiplierProd (φ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 i, φ j

/-- Definitional equation for `multiplierProd`. -/
theorem multiplierProd_def :
    multiplierProd = fun (φ : ℕ → ℝ) (i : ℕ) ↦ ∏ j ∈ Finset.Icc 1 i, φ j := by rfl

/-- Evaluation lemma for `multiplierProd`. -/
@[simp]
theorem multiplierProd_apply (φ : ℕ → ℝ) (i : ℕ) :
    multiplierProd φ i = ∏ j ∈ Finset.Icc 1 i, φ j := by rfl

/-- At `i = 0`, `multiplierProd φ 0 = 1`. -/
theorem multiplierProd_zero (φ : ℕ → ℝ) : multiplierProd φ 0 = 1 := by simp

/-- Inductive step `multiplierProd φ (i + 1) = multiplierProd φ i * φ (i + 1)`. -/
theorem multiplierProd_succ (φ : ℕ → ℝ) (i : ℕ) :
    multiplierProd φ (i + 1) = multiplierProd φ i * φ (i + 1) :=
  multiplierProd_apply φ (i + 1) ▸ multiplierProd_apply φ i ▸
    Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1) φ

/-- Strict positivity of `multiplierProd φ i` when `φ j > 0` for all `j`. -/
theorem multiplierProd_pos {φ : ℕ → ℝ} (hφ : ∀ j, 0 < φ j) (i : ℕ) :
    0 < multiplierProd φ i :=
  multiplierProd_apply φ i ▸ Finset.prod_pos fun j _ ↦ hφ j

/-- Periodicity scaling `multiplierProd φ (i + timeLag α) = multiplierProd φ i * (timeLag α / α)`
for admissible multipliers. -/
theorem multiplierProd_add_timeLag {α : ℝ} {φ : ℕ → ℝ} (hφ : AdmissibleMultipliers α φ) (i : ℕ) :
    multiplierProd φ (i + timeLag α) = multiplierProd φ i * ((timeLag α : ℝ) / α) := by
  induction i with
  | zero => simp [hφ.2.2.2.2]
  | succ i ih =>
    rw [show i + 1 + timeLag α = (i + timeLag α) + 1 by omega, multiplierProd_succ,
      multiplierProd_succ, ih, show i + timeLag α + 1 = (i + 1) + timeLag α by omega, hφ.2.1]
    ring

/-- Explicit input sequence `a_t` realizing a given periodic multiplier profile `φ`. -/
noncomputable def realizationSeq (α : ℝ) (φ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (Finset.range (timeLag α)).sup' (Finset.nonempty_range_iff.mpr (timeLag_pos α).ne')
    (fun i ↦ (((timeLag α : ℝ) - (i : ℝ) + (t : ℝ) - 1) / α) * multiplierProd φ i)

/-- Definitional equation for `realizationSeq`. -/
theorem realizationSeq_def :
    realizationSeq = fun (α : ℝ) (φ : ℕ → ℝ) (t : ℕ) ↦
      (Finset.range (timeLag α)).sup' (Finset.nonempty_range_iff.mpr (timeLag_pos α).ne')
        (fun i ↦ (((timeLag α : ℝ) - (i : ℝ) + (t : ℝ) - 1) / α) * multiplierProd φ i) := by rfl

/-- Evaluation lemma for `realizationSeq`. -/
@[simp]
theorem realizationSeq_apply (α : ℝ) (φ : ℕ → ℝ) (t : ℕ) :
    realizationSeq α φ t =
      (Finset.range (timeLag α)).sup' (Finset.nonempty_range_iff.mpr (timeLag_pos α).ne')
        (fun i ↦ (((timeLag α : ℝ) - (i : ℝ) + (t : ℝ) - 1) / α) * multiplierProd φ i) := by rfl

/-- Strict positivity of `realizationSeq α φ t` for `t ≥ 1` when `0 < α` and `∀ j, 0 < φ j`. -/
theorem realizationSeq_pos {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ} (hφ : ∀ j, 0 < φ j)
    {t : ℕ} (ht : 1 ≤ t) : 0 < realizationSeq α φ t := by
  have hT_ge : (1 : ℝ) ≤ (timeLag α : ℝ) := by exact_mod_cast one_le_timeLag α
  have ht_ge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [realizationSeq_apply]
  exact lt_of_lt_of_le (mul_pos (div_pos (by simp; linarith :
    0 < (timeLag α : ℝ) - ((0 : ℕ) : ℝ) + (t : ℝ) - 1) hα) (multiplierProd_pos hφ 0))
    (Finset.le_sup' (fun i : ℕ ↦ (((timeLag α : ℝ) - (i : ℝ) + (t : ℝ) - 1) / α) *
      multiplierProd φ i) (Finset.mem_range.mpr (timeLag_pos α)))

/-- `realizationSeq α φ t * exp (-nu α * t) → 0` as `t → ∞`, satisfying `ideal_conv`. -/
theorem tendsto_realizationSeq_mul_exp_neg_nu {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ}
    (hφ : ∀ j, 0 < φ j) :
    Tendsto (fun t : ℕ ↦ realizationSeq α φ t * Real.exp (-nu α * (t : ℝ))) atTop (𝓝 0) := by
  let T := timeLag α
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (timeLag_pos α).ne'
  let M : ℝ := (Finset.range T).sup' hne (multiplierProd φ)
  have h_ub : ∀ᶠ t : ℕ in atTop, realizationSeq α φ t * Real.exp (-nu α * (t : ℝ)) ≤
      (M / α) * (((T : ℝ) + (t : ℝ)) * Real.exp (-nu α * (t : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h_sup : realizationSeq α φ t ≤ (((T : ℝ) + (t : ℝ)) / α) * M := by
      rw [realizationSeq_apply]; refine Finset.sup'_le hne _ fun i hi ↦ ?_
      have : (i : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hα.le)
        (Finset.le_sup' (multiplierProd φ) hi) (multiplierProd_pos hφ i).le (by positivity)
    exact (mul_le_mul_of_nonneg_right h_sup (Real.exp_pos _).le).trans_eq (by ring)
  have hnu_pos := nu_pos hα
  have h_t_exp : Tendsto (fun t : ℕ ↦ (t : ℝ) * Real.exp (-nu α * (t : ℝ))) atTop (𝓝 0) := by
    have hc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hnu_pos)).div_const (nu α)
    simp only [Function.comp_def, pow_one, zero_div] at hc
    exact hc.congr fun t ↦ by field_simp [hnu_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Function.comp_def, mul_zero, add_zero, add_mul] using
        (tendsto_const_nhds (x := M / α)).mul (((tendsto_const_nhds (x := (T : ℝ))).mul
          (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
            (by linarith)))).add h_t_exp))
    ((eventually_ge_atTop 1).mono fun _ ht ↦
      mul_nonneg (realizationSeq_pos hα hφ ht).le (Real.exp_pos _).le) h_ub

private lemma realization_term_le {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ}
    (hφ : AdmissibleMultipliers α φ) (n i : ℕ) (hi : i < n + timeLag α) :
    (((timeLag α : ℝ) - (i : ℝ) + (n : ℝ)) / α) * multiplierProd φ i ≤
      multiplierProd φ (n + timeLag α) := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let g : ℕ → ℝ := fun j ↦ (((T : ℝ) - (j : ℝ) + (n : ℝ)) / α) * multiplierProd φ j
  have h_step_up : ∀ j : ℕ, 1 ≤ j → j ≤ n → g (j - 1) ≤ g j := fun j hj1 hjn ↦ by
    have := (div_le_iff₀ hT_r).mp (hφ.2.2.1 j)
    have h_succ := multiplierProd_succ φ (j - 1); rw [Nat.sub_add_cancel hj1] at h_succ
    refine sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (mul_pos hT_r hα))
    rw [show ((T : ℝ) * α) * (g j - g (j - 1)) = multiplierProd φ (j - 1) *
        (((T : ℝ) - (j : ℝ) + (n : ℝ)) * ((T : ℝ) * φ j) -
          ((T : ℝ) - (j : ℝ) + (n : ℝ) + 1) * (T : ℝ)) by
      dsimp only [g]; rw [Nat.cast_sub hj1, Nat.cast_one, h_succ]; field_simp [hα.ne']; ring]
    exact mul_nonneg (multiplierProd_pos hφ.1 (j - 1)).le (by
      nlinarith [(by exact_mod_cast hjn : (j : ℝ) ≤ n),
        (by exact_mod_cast hT_pos : (1 : ℝ) ≤ T)])
  have h_step_dn : ∀ j : ℕ, n ≤ j → j + 1 < n + T → g (j + 1) ≤ g j := fun j hnj hjt ↦ by
    have hT_gt : 1 < T := by omega
    have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hT_gt)
    have := (le_div_iff₀ hTm1).mp (hφ.2.2.2.1 hT_gt (j + 1))
    refine sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (mul_pos hTm1 hα))
    rw [show (((T : ℝ) - 1) * α) * (g j - g (j + 1)) = multiplierProd φ j *
        (((T : ℝ) - (j : ℝ) + (n : ℝ)) * ((T : ℝ) - 1) -
          ((T : ℝ) - (j : ℝ) + (n : ℝ) - 1) * (((T : ℝ) - 1) * φ (j + 1))) by
      dsimp only [g]; rw [multiplierProd_succ]; push_cast; field_simp [hα.ne']; ring]
    exact mul_nonneg (multiplierProd_pos hφ.1 j).le (by
      nlinarith [(by exact_mod_cast hnj : (n : ℝ) ≤ j),
        (by exact_mod_cast hjt : (j : ℝ) + 1 < (n : ℝ) + T)])
  rw [← show g n = multiplierProd φ (n + T) by
    dsimp only [g]; rw [show (T : ℝ) - (n : ℝ) + (n : ℝ) = (T : ℝ) by ring,
      multiplierProd_add_timeLag hφ n, mul_comm]]
  change g i ≤ g n; rcases le_or_gt i n with hle | hgt
  · suffices ∀ j, i ≤ j → j ≤ n → g i ≤ g j from this n hle le_rfl
    intro j hij hjn; induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (ih (by omega)).trans (h_step_up (j + 1) (by omega) hjn)
  · suffices ∀ j, n ≤ j → j < n + T → g j ≤ g n from this i hgt.le hi
    intro j hnj hjt; induction j, hnj using Nat.le_induction with
    | base => rfl
    | succ j hnj ih => exact (h_step_dn j hnj hjt).trans (ih (by omega))

/-- Exact formula `chi α (realizationSeq α φ) t = multiplierProd φ (t + timeLag α - 1)` for all
`t ≥ 1` under `AdmissibleMultipliers α φ`. -/
theorem chi_realizationSeq_eq {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ}
    (hφ : AdmissibleMultipliers α φ) {t : ℕ} (ht : 1 ≤ t) :
    chi α (realizationSeq α φ) t = multiplierProd φ (t + timeLag α - 1) := by
  let T := timeLag α; have hT_pos : 1 ≤ T := one_le_timeLag α; revert ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht; rcases eq_or_lt_of_le ht with rfl | ht_gt
    · rw [chi_one, realizationSeq_apply, show 1 + T - 1 = 0 + T by omega]
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by
        simpa using realization_term_le hα hφ 0 i (by simpa using Finset.mem_range.mp hi)) ?_
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun i : ℕ ↦
        (((T : ℝ) - (i : ℝ) + ((1 : ℕ) : ℝ) - 1) / α) * multiplierProd φ i)
        (Finset.mem_range.mpr hT_pos))
      rw [multiplierProd_add_timeLag hφ 0, multiplierProd_zero, one_mul]; push_cast; ring
    · let n := t - 1
      rw [show t = n + 1 by omega, show n + 1 + T - 1 = n + T by omega]; refine le_antisymm ?_ ?_
      · refine chi_le_of_forall (by omega : 1 ≤ n + 1) ?_ ?_
        · rw [realizationSeq_apply]; refine Finset.sup'_le _ _ fun i hi ↦ ?_
          rw [show ((T : ℝ) - (i : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) / α =
              ((T : ℝ) - (i : ℝ) + (n : ℝ)) / α by push_cast; ring]
          exact realization_term_le hα hφ n i (by have := Finset.mem_range.mp hi; omega)
        · intro k hk1 hkt; rw [ih k (by omega) hk1, show (((n + 1 : ℕ) : ℝ) - (k : ℝ)) / α =
              ((T : ℝ) - ((k + T - 1 : ℕ) : ℝ) + (n : ℝ)) / α by
            rw [Nat.cast_sub (by omega : 1 ≤ k + T)]; push_cast; ring]
          exact realization_term_le hα hφ n (k + T - 1) (by omega)
      · rw [multiplierProd_add_timeLag hφ n, mul_comm]; rcases lt_or_ge n T with hnT | hnT
        · refine le_trans ?_ (le_chi_self (by omega : 1 ≤ n + 1))
          rw [realizationSeq_apply]
          exact le_trans (le_of_eq (by push_cast; ring)) (Finset.le_sup' (fun i : ℕ ↦
            (((T : ℝ) - (i : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) / α) * multiplierProd φ i)
            (Finset.mem_range.mpr hnT))
        · let k := n + 1 - T
          have h_mul_le := mul_chi_le_chi (α := α) (a := realizationSeq α φ)
            (by omega : 1 ≤ k) (by omega : k < n + 1)
          rwa [ih k (by omega) (by omega), show k + T - 1 = n by omega,
            show ((n + 1 : ℕ) : ℝ) - (k : ℝ) = (T : ℝ) by
              rw [← Nat.cast_sub (by omega), show n + 1 - k = T by omega]] at h_mul_le

/-- Explicit product form of `normalizedChi α (realizationSeq α φ) t` for `t ≥ 1`. -/
theorem normalizedChi_realizationSeq_eq {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ}
    (hφ : AdmissibleMultipliers α φ) {t : ℕ} (ht : 1 ≤ t) :
    normalizedChi α (realizationSeq α φ) t =
      multiplierProd φ (t + timeLag α - 1) * Real.exp (-nu α * (t : ℝ)) := by
  rw [normalizedChi_apply, chi_realizationSeq_eq hα hφ ht]

/-- Under `AdmissibleMultipliers α φ`, `normalizedChi α (realizationSeq α φ)` is
`timeLag α`-periodic starting from `t = 1`. -/
theorem normalizedChi_realizationSeq_periodic {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ}
    (hφ : AdmissibleMultipliers α φ) {t : ℕ} (ht : 1 ≤ t) :
    normalizedChi α (realizationSeq α φ) (t + timeLag α) =
      normalizedChi α (realizationSeq α φ) t := by
  rw [normalizedChi_realizationSeq_eq hα hφ (by omega : 1 ≤ t + timeLag α),
    normalizedChi_realizationSeq_eq hα hφ ht,
    show t + timeLag α + timeLag α - 1 = (t + timeLag α - 1) + timeLag α by omega,
    multiplierProd_add_timeLag hφ, show Real.exp (-nu α * ((t + timeLag α : ℕ) : ℝ)) =
      Real.exp (-nu α * (timeLag α : ℝ)) * Real.exp (-nu α * (t : ℝ)) by
        rw [← Real.exp_add]; congr 1; push_cast; ring,
    mul_assoc (multiplierProd φ _), ← mul_assoc ((timeLag α : ℝ) / α),
    coeff_timeLag_eq_one hα, one_mul]

end NonUniqueness

end Papers.arxiv_2212_02631

end
