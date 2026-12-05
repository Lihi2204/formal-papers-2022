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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Time Lag, Growth Rate, and Deterministic Recursion

This module formalizes the deterministic core of the analysis of branching processes with
selection and Fréchet-type mutant fitness distributions under standard Lean axioms:

* The boundary sequence `alphaBoundary m = m ^ (m + 1) / (m + 1) ^ m`, strict monotonicity and
  divergence to `+∞`, and existence and uniqueness of the integer time lag `timeLag α` for
  `0 < α`.
* The growth-rate exponent `nu α = (1 / T) * Real.log (T / α)`, positivity, strict antitonicity,
  continuity on `(0, ∞)`, its discrete variational characterization, and the continuous
  approximation maximum.
* The deterministic recursion `chi α a`, explicit exponential upper and lower bounds, the growth
  rate limit `Real.log (chi α a t) / t → nu α`, the shifted sequence `tildeChi`, boundedness of
  the lag `t - maxIndex α a t`, and the finite lookback window representation.
-/

public section

namespace Papers.arxiv_2212_02631

open Filter Topology

private lemma monotone_map_finset_sup' {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {s : Finset ι} (hs : s.Nonempty) (g : ι → α) :
    f (s.sup' hs g) = s.sup' hs (fun i ↦ f (g i)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs g
    rw [heq]
    exact Finset.le_sup' (fun j ↦ f (g j)) hi
  · refine Finset.sup'_le hs _ fun j hj ↦ ?_
    exact hf (Finset.le_sup' g hj)

section BoundaryAndNu

/-- Boundary sequence `m ^ (m + 1) / (m + 1) ^ m` separating consecutive integer time lags. -/
noncomputable def alphaBoundary (m : ℕ) : ℝ :=
  (m : ℝ) ^ (m + 1) / (m + 1 : ℝ) ^ m

/-- Definitional equation for `alphaBoundary`. -/
theorem alphaBoundary_def :
    alphaBoundary = fun m : ℕ ↦ (m : ℝ) ^ (m + 1) / (m + 1 : ℝ) ^ m := by
  rfl

/-- Evaluation lemma for `alphaBoundary`. -/
@[simp]
theorem alphaBoundary_apply (m : ℕ) :
    alphaBoundary m = (m : ℝ) ^ (m + 1) / (m + 1 : ℝ) ^ m := by
  rfl

/-- `alphaBoundary 0 = 0`. -/
theorem alphaBoundary_zero : alphaBoundary 0 = 0 := by
  rw [alphaBoundary_apply]
  norm_num

/-- `alphaBoundary 1 = 1 / 2`. -/
theorem alphaBoundary_one : alphaBoundary 1 = 1 / 2 := by
  rw [alphaBoundary_apply]
  norm_num

/-- `alphaBoundary 2 = 8 / 9`. -/
theorem alphaBoundary_two : alphaBoundary 2 = 8 / 9 := by
  rw [alphaBoundary_apply]
  norm_num

/-- `alphaBoundary 3 = 81 / 64`. -/
theorem alphaBoundary_three : alphaBoundary 3 = 81 / 64 := by
  rw [alphaBoundary_apply]
  norm_num

/-- `alphaBoundary m` is non-negative for every `m : ℕ`. -/
theorem alphaBoundary_nonneg (m : ℕ) : 0 ≤ alphaBoundary m := by
  rw [alphaBoundary_apply]
  positivity

/-- `alphaBoundary m` is strictly positive for `m ≥ 1`. -/
theorem alphaBoundary_pos {m : ℕ} (hm : 0 < m) : 0 < alphaBoundary m := by
  rw [alphaBoundary_apply]
  positivity

/-- Rewriting `(T - 1 : ℕ) ^ T / T ^ (T - 1)` as `alphaBoundary (T - 1)` for `1 ≤ T`. -/
theorem alphaBoundary_pred_eq {T : ℕ} (hT : 1 ≤ T) :
    ((T - 1 : ℕ) : ℝ) ^ T / (T : ℝ) ^ (T - 1) = alphaBoundary (T - 1) := by
  have h1 : T - 1 + 1 = T := by omega
  rw [alphaBoundary_apply, h1]
  congr 2
  exact_mod_cast h1.symm

/-- Rewriting `((T : ℝ) - 1) ^ T / T ^ (T - 1)` as `alphaBoundary (T - 1)` for `1 ≤ T`. -/
theorem alphaBoundary_pred_sub_eq {T : ℕ} (hT : 1 ≤ T) :
    ((T : ℝ) - 1) ^ T / (T : ℝ) ^ (T - 1) = alphaBoundary (T - 1) := by
  rw [← alphaBoundary_pred_eq hT, Nat.cast_sub hT, Nat.cast_one]

/-- The sequence `alphaBoundary` is strictly increasing on `ℕ`. -/
theorem strictMono_alphaBoundary : StrictMono alphaBoundary := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [alphaBoundary_zero]
    exact alphaBoundary_pos Nat.one_pos
  · rw [alphaBoundary_apply, alphaBoundary_apply]
    have hden₁ : (0 : ℝ) < (m + 1 : ℝ) ^ m := by positivity
    have hden₂ : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) ^ (m + 1) := by positivity
    rw [div_lt_div_iff₀ hden₁ hden₂]
    have hbase : (m : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) < ((m + 1 : ℝ) ^ 2) := by
      push_cast
      nlinarith
    have hpow :
        ((m : ℝ) * ((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 1) < ((m + 1 : ℝ) ^ 2) ^ (m + 1) :=
      pow_lt_pow_left₀ hbase (by positivity) (Nat.succ_ne_zero m)
    have hlhs :
        (m : ℝ) ^ (m + 1) * ((m + 1 : ℕ) + 1 : ℝ) ^ (m + 1) =
          ((m : ℝ) * ((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 1) := by
      rw [mul_pow]
    have hrhs :
        ((m + 1 : ℕ) : ℝ) ^ (m + 1 + 1) * (m + 1 : ℝ) ^ m = ((m + 1 : ℝ) ^ 2) ^ (m + 1) := by
      push_cast
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hlhs, hrhs]
    exact hpow

/-- Lower bound `m / exp 1 ≤ alphaBoundary m` for all `m : ℕ`. -/
theorem alphaBoundary_div_exp_le (m : ℕ) :
    (m : ℝ) / Real.exp 1 ≤ alphaBoundary m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h_step : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (m : ℝ))]
    have h_pow : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h_step m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by
          congr 1
          field_simp
    have h_eq :
        ((m + 1 : ℝ) / (m : ℝ)) ^ m * alphaBoundary m = (m : ℝ) := by
      rw [alphaBoundary_apply, div_pow]
      field_simp
      rw [pow_succ']
    have h_base_eq : (m + 1 : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
      field_simp
    have h_prod : (m : ℝ) ≤ Real.exp 1 * alphaBoundary m := by
      calc (m : ℝ) = ((m + 1 : ℝ) / (m : ℝ)) ^ m * alphaBoundary m := h_eq.symm
        _ = (1 + 1 / (m : ℝ)) ^ m * alphaBoundary m := by rw [h_base_eq]
        _ ≤ Real.exp 1 * alphaBoundary m :=
          mul_le_mul_of_nonneg_right h_pow (alphaBoundary_nonneg m)
    exact (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith)

/-- `alphaBoundary m → +∞` as `m → ∞`. -/
theorem tendsto_alphaBoundary_atTop :
    Tendsto alphaBoundary atTop atTop := by
  have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) / Real.exp 1) atTop atTop :=
    Tendsto.atTop_div_const (Real.exp_pos 1) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono alphaBoundary_div_exp_le hlin

/-- For every `α > 0`, there exists a unique `T ≥ 1` with
`alphaBoundary (T - 1) < α ≤ alphaBoundary T`. -/
theorem existsUnique_timeLag {α : ℝ} (hα : 0 < α) :
    ∃! T : ℕ, 1 ≤ T ∧ alphaBoundary (T - 1) < α ∧ α ≤ alphaBoundary T := by
  classical
  have h_exists : ∃ m : ℕ, α ≤ alphaBoundary m :=
    (tendsto_atTop.mp tendsto_alphaBoundary_atTop α).exists
  let T : ℕ := Nat.find h_exists
  have hT_le : α ≤ alphaBoundary T := Nat.find_spec h_exists
  have hT_ne : T ≠ 0 := by
    intro h0
    rw [h0, alphaBoundary_zero] at hT_le
    linarith
  have hT_pos : 1 ≤ T := Nat.pos_of_ne_zero hT_ne
  have hT_lo : alphaBoundary (T - 1) < α := by
    by_contra hnot
    have hle : α ≤ alphaBoundary (T - 1) := not_lt.mp hnot
    have hmin := Nat.find_min h_exists (show T - 1 < T by omega)
    exact hmin hle
  refine ⟨T, ⟨hT_pos, hT_lo, hT_le⟩, ?_⟩
  rintro T' ⟨hT'pos, hT'lo, hT'le⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : T' ≤ T - 1 := by omega
    have hb : alphaBoundary T' ≤ alphaBoundary (T - 1) :=
      strictMono_alphaBoundary.monotone hle
    linarith
  · have hle : T ≤ T' - 1 := by omega
    have hb : alphaBoundary T ≤ alphaBoundary (T' - 1) :=
      strictMono_alphaBoundary.monotone hle
    linarith

/-- Explicit power form of `existsUnique_timeLag`. -/
theorem existsUnique_timeLag_pow {α : ℝ} (hα : 0 < α) :
    ∃! T : ℕ,
      1 ≤ T ∧
        ((T : ℝ) - 1) ^ T / (T : ℝ) ^ (T - 1) < α ∧
          α ≤ (T : ℝ) ^ (T + 1) / (T + 1 : ℝ) ^ T := by
  obtain ⟨T, ⟨hT, hlo, hhi⟩, huniq⟩ := existsUnique_timeLag hα
  refine ⟨T, ⟨hT, ?_, ?_⟩, ?_⟩
  · rwa [alphaBoundary_pred_sub_eq hT]
  · rwa [← alphaBoundary_apply]
  · rintro T' ⟨hT', hlo', hhi'⟩
    refine huniq T' ⟨hT', ?_, ?_⟩
    · rwa [← alphaBoundary_pred_sub_eq hT']
    · rwa [alphaBoundary_apply]

/-- The unique integer time lag `T(α) ≥ 1` associated to `α > 0` (and `1` for `α ≤ 0`). -/
noncomputable def timeLag (α : ℝ) : ℕ :=
  if hα : 0 < α then Classical.choose (existsUnique_timeLag hα).exists else 1

/-- Definitional equation for `timeLag`. -/
theorem timeLag_def :
    timeLag = fun α : ℝ ↦
      if hα : 0 < α then Classical.choose (existsUnique_timeLag hα).exists else 1 := by
  rfl

/-- On `α ≤ 0`, `timeLag α = 1`. -/
theorem timeLag_of_nonpos {α : ℝ} (hα : α ≤ 0) : timeLag α = 1 := by
  rw [timeLag_def]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα)

/-- `1 ≤ timeLag α` for all `α : ℝ`. -/
theorem one_le_timeLag (α : ℝ) : 1 ≤ timeLag α := by
  rw [timeLag_def]
  dsimp only
  split_ifs with hα
  · exact (Classical.choose_spec (existsUnique_timeLag hα).exists).1
  · exact le_rfl

/-- `0 < timeLag α` for all `α : ℝ`. -/
theorem timeLag_pos (α : ℝ) : 0 < timeLag α :=
  one_le_timeLag α

/-- Characteristic specification of `timeLag α` for `0 < α`. -/
theorem timeLag_spec {α : ℝ} (hα : 0 < α) :
    1 ≤ timeLag α ∧
      alphaBoundary (timeLag α - 1) < α ∧ α ≤ alphaBoundary (timeLag α) := by
  rw [timeLag_def]
  dsimp only
  split_ifs
  exact Classical.choose_spec (existsUnique_timeLag hα).exists

/-- Uniqueness characterization of `timeLag α` from its bracketing inequalities. -/
theorem timeLag_eq_of_bounds {α : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hlo : alphaBoundary (T - 1) < α) (hhi : α ≤ alphaBoundary T) :
    timeLag α = T := by
  have hα : 0 < α := lt_of_le_of_lt (alphaBoundary_nonneg (T - 1)) hlo
  exact (existsUnique_timeLag hα).unique (timeLag_spec hα) ⟨hT, hlo, hhi⟩

/-- `timeLag` is monotone on `ℝ`. -/
theorem timeLag_mono : Monotone timeLag := by
  intro α β hαβ
  by_cases hα : 0 < α
  · have hβ : 0 < β := lt_of_lt_of_le hα hαβ
    have hspecα := timeLag_spec hα
    have hspecβ := timeLag_spec hβ
    by_contra hlt
    have hlt' : timeLag β ≤ timeLag α - 1 := by omega
    have hb : alphaBoundary (timeLag β) ≤ alphaBoundary (timeLag α - 1) :=
      strictMono_alphaBoundary.monotone hlt'
    linarith [hspecα.2.1, hspecβ.2.2]
  · rw [timeLag_of_nonpos (not_lt.mp hα)]
    exact one_le_timeLag β

/-- `timeLag` is monotone on `(0, ∞)`. -/
theorem monotoneOn_timeLag : MonotoneOn timeLag (Set.Ioi 0) :=
  fun _ _ _ _ h ↦ timeLag_mono h

/-- `timeLag 1 = 3` (since `8 / 9 < 1 ≤ 81 / 64`). -/
theorem timeLag_one : timeLag 1 = 3 := by
  refine timeLag_eq_of_bounds (by omega) ?_ ?_
  · rw [show (3 - 1 : ℕ) = 2 by omega, alphaBoundary_two]
    norm_num
  · rw [alphaBoundary_three]
    norm_num

/-- The asymptotic double-exponential growth rate `ν(α) = (1 / T(α)) * log (T(α) / α)`. -/
noncomputable def nu (α : ℝ) : ℝ :=
  (1 / (timeLag α : ℝ)) * Real.log ((timeLag α : ℝ) / α)

/-- Definitional equation for `nu`. -/
theorem nu_def :
    nu = fun α : ℝ ↦ (1 / (timeLag α : ℝ)) * Real.log ((timeLag α : ℝ) / α) := by
  rfl

/-- Evaluation lemma for `nu`. -/
@[simp]
theorem nu_apply (α : ℝ) :
    nu α = (1 / (timeLag α : ℝ)) * Real.log ((timeLag α : ℝ) / α) := by
  rfl

/-- For `0 < α`, we always have `α < timeLag α`. -/
theorem alpha_lt_timeLag {α : ℝ} (hα : 0 < α) : α < (timeLag α : ℝ) := by
  have hspec := timeLag_spec hα
  have hT_pos : (0 : ℝ) < timeLag α := Nat.cast_pos.mpr (timeLag_pos α)
  have hfrac : (timeLag α : ℝ) / (timeLag α + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hpow : ((timeLag α : ℝ) / (timeLag α + 1 : ℝ)) ^ timeLag α < 1 :=
    pow_lt_one₀ (by positivity) hfrac (Nat.ne_of_gt (timeLag_pos α))
  have hbound : alphaBoundary (timeLag α) < (timeLag α : ℝ) := by
    rw [alphaBoundary_apply, pow_succ', mul_div_assoc, ← div_pow]
    calc (timeLag α : ℝ) * ((timeLag α : ℝ) / (timeLag α + 1 : ℝ)) ^ timeLag α
        < (timeLag α : ℝ) * 1 := mul_lt_mul_of_pos_left hpow hT_pos
      _ = timeLag α := mul_one _
  exact lt_of_le_of_lt hspec.2.2 hbound

/-- `nu α > 0` for all `α > 0`. -/
theorem nu_pos {α : ℝ} (hα : 0 < α) : 0 < nu α := by
  rw [nu_apply]
  have hT_pos : (0 : ℝ) < timeLag α := Nat.cast_pos.mpr (timeLag_pos α)
  have h_one_lt : 1 < (timeLag α : ℝ) / α := (one_lt_div hα).mpr (alpha_lt_timeLag hα)
  exact mul_pos (one_div_pos.mpr hT_pos) (Real.log_pos h_one_lt)

end BoundaryAndNu

section VariationalAndContinuity

private lemma log_ratio_step_diff {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (1 / (m : ℝ)) * Real.log ((m : ℝ) / α) -
        (1 / ((m + 1 : ℕ) : ℝ)) * Real.log (((m + 1 : ℕ) : ℝ) / α) =
      (1 / ((m : ℝ) * (m + 1 : ℝ))) * Real.log (alphaBoundary m / α) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have h_log_lhs :
      Real.log (alphaBoundary m / α) =
        (m + 1 : ℝ) * Real.log ((m : ℝ) / α) - (m : ℝ) * Real.log ((m + 1 : ℝ) / α) := by
    have h_eq :
        alphaBoundary m / α = ((m : ℝ) / α) ^ (m + 1) / ((m + 1 : ℝ) / α) ^ m := by
      rw [alphaBoundary_apply, div_pow, div_pow]
      have hαne : α ≠ 0 := hα.ne'
      field_simp
      ring
    rw [h_eq, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  push_cast
  rw [h_log_lhs]
  field_simp

/-- `nu α` is the maximum of `(1 / m) * log (m / α)` over all integers `m ≥ 1`. -/
theorem isGreatest_nu {α : ℝ} (hα : 0 < α) :
    IsGreatest
      {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ r = (1 / (m : ℝ)) * Real.log ((m : ℝ) / α)}
      (nu α) := by
  let f : ℕ → ℝ := fun m ↦ (1 / (m : ℝ)) * Real.log ((m : ℝ) / α)
  have hT := timeLag_spec hα
  have hf_lt_succ : ∀ m : ℕ, 1 ≤ m → m < timeLag α → f m < f (m + 1) := by
    intro m hm hlt
    have hle : m ≤ timeLag α - 1 := by omega
    have hbound : alphaBoundary m < α :=
      lt_of_le_of_lt (strictMono_alphaBoundary.monotone hle) hT.2.1
    have hdiv : alphaBoundary m / α < 1 := (div_lt_one hα).mpr hbound
    have hlog : Real.log (alphaBoundary m / α) < 0 :=
      Real.log_neg (div_pos (alphaBoundary_pos hm) hα) hdiv
    have hdiff := log_ratio_step_diff hα hm
    have hm_pos : (0 : ℝ) < (m : ℝ) * (m + 1 : ℝ) := by positivity
    have hneg : (1 / ((m : ℝ) * (m + 1 : ℝ))) * Real.log (alphaBoundary m / α) < 0 :=
      mul_neg_of_pos_of_neg (one_div_pos.mpr hm_pos) hlog
    change f m - f (m + 1) = _ at hdiff
    linarith
  have hf_succ_le : ∀ m : ℕ, timeLag α ≤ m → f (m + 1) ≤ f m := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hT.1 hm
    have hbound : α ≤ alphaBoundary m :=
      le_trans hT.2.2 (strictMono_alphaBoundary.monotone hm)
    have hdiv : 1 ≤ alphaBoundary m / α := (one_le_div hα).mpr hbound
    have hlog : 0 ≤ Real.log (alphaBoundary m / α) := Real.log_nonneg hdiv
    have hdiff := log_ratio_step_diff hα hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) * (m + 1 : ℝ) := by positivity
    have hnonneg : 0 ≤ (1 / ((m : ℝ) * (m + 1 : ℝ))) * Real.log (alphaBoundary m / α) :=
      mul_nonneg (one_div_pos.mpr hm_pos).le hlog
    change f m - f (m + 1) = _ at hdiff
    linarith
  refine ⟨⟨timeLag α, hT.1, nu_apply α⟩, ?_⟩
  rintro r ⟨m, hm, rfl⟩
  change f m ≤ nu α
  rw [nu_apply]
  change f m ≤ f (timeLag α)
  rcases le_total m (timeLag α) with hle | hle
  · have hstep : ∀ d k : ℕ, 1 ≤ k → k + d ≤ timeLag α → f k ≤ f (k + d) := by
      intro d
      induction d with
      | zero =>
        intro k _ _
        simp
      | succ d ih =>
        intro k hk hkd
        exact le_trans (ih k hk (by omega)) (hf_lt_succ (k + d) (by omega) (by omega)).le
    have := hstep (timeLag α - m) m hm (by omega)
    rwa [Nat.add_sub_cancel' hle] at this
  · have hstep : ∀ d : ℕ, f (timeLag α + d) ≤ f (timeLag α) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        exact le_trans (hf_succ_le (timeLag α + d) (by omega)) ih
    have := hstep (m - timeLag α)
    rwa [Nat.add_sub_cancel' hle] at this

/-- For all `m ≥ 1` and `α > 0`, `m ≤ α * exp (nu α * m)`. -/
theorem le_mul_exp_nu {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ≤ α * Real.exp (nu α * m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmax : (1 / (m : ℝ)) * Real.log ((m : ℝ) / α) ≤ nu α :=
    (isGreatest_nu hα).2 ⟨m, hm, rfl⟩
  have hlog : Real.log ((m : ℝ) / α) ≤ nu α * m := by
    have := mul_le_mul_of_nonneg_right hmax hm_pos.le
    rwa [mul_comm (1 / (m : ℝ)), mul_assoc, one_div_mul_cancel hm_pos.ne', mul_one] at this
  have hdiv : (m : ℝ) / α ≤ Real.exp (nu α * m) :=
    (Real.log_le_iff_le_exp (div_pos hm_pos hα)).mp hlog
  simpa [mul_comm] using (div_le_iff₀ hα).mp hdiv

/-- At `m = timeLag α`, equality holds: `timeLag α = α * exp (nu α * timeLag α)`. -/
theorem timeLag_eq_mul_exp_nu {α : ℝ} (hα : 0 < α) :
    (timeLag α : ℝ) = α * Real.exp (nu α * timeLag α) := by
  have hT_pos : (0 : ℝ) < timeLag α := Nat.cast_pos.mpr (timeLag_pos α)
  have harg : nu α * (timeLag α : ℝ) = Real.log ((timeLag α : ℝ) / α) := by
    rw [nu_apply]
    field_simp
  rw [harg, Real.exp_log (div_pos hT_pos hα), mul_div_cancel₀ _ hα.ne']

/-- Characterization of equality in `m ≤ α * exp (nu α * m)`. -/
theorem eq_mul_exp_nu_iff {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) = α * Real.exp (nu α * m) ↔
      m = timeLag α ∨ (m = timeLag α + 1 ∧ α = alphaBoundary (timeLag α)) := by
  let f : ℕ → ℝ := fun k ↦ (1 / (k : ℝ)) * Real.log ((k : ℝ) / α)
  have hT := timeLag_spec hα
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_eq_iff_f : (m : ℝ) = α * Real.exp (nu α * m) ↔ f m = nu α := by
    constructor
    · intro h
      have hdiv : (m : ℝ) / α = Real.exp (nu α * m) :=
        (div_eq_iff hα.ne').mpr (by linarith [h])
      have hlog : Real.log ((m : ℝ) / α) = nu α * m := by
        rw [hdiv, Real.log_exp]
      change (1 / (m : ℝ)) * Real.log ((m : ℝ) / α) = nu α
      rw [hlog]
      field_simp
    · intro h
      have hlog : Real.log ((m : ℝ) / α) = nu α * m := by
        change (1 / (m : ℝ)) * Real.log ((m : ℝ) / α) = nu α at h
        calc Real.log ((m : ℝ) / α)
            = ((1 / (m : ℝ)) * Real.log ((m : ℝ) / α)) * (m : ℝ) := by field_simp
          _ = nu α * (m : ℝ) := by rw [h]
      have hdiv : (m : ℝ) / α = Real.exp (nu α * m) := by
        rw [← hlog, Real.exp_log (div_pos hm_pos hα)]
      have hmul := (div_eq_iff hα.ne').mp hdiv
      linarith
  rw [h_eq_iff_f, nu_apply]
  change f m = f (timeLag α) ↔ _
  constructor
  · intro heq
    rcases lt_trichotomy m (timeLag α) with hlt | rfl | hgt
    · exfalso
      have hf_succ : f (m + 1) ≤ f (timeLag α) := by
        have := (isGreatest_nu hα).2 ⟨m + 1, by omega, rfl⟩
        simpa [f, nu_apply] using this
      have hlt_step : f m < f (m + 1) := by
        have hdiff := log_ratio_step_diff hα hm
        have hbound : alphaBoundary m < α :=
          lt_of_le_of_lt (strictMono_alphaBoundary.monotone (by omega : m ≤ timeLag α - 1))
            hT.2.1
        have hlog : Real.log (alphaBoundary m / α) < 0 :=
          Real.log_neg (div_pos (alphaBoundary_pos hm) hα) ((div_lt_one hα).mpr hbound)
        have hm_prod_pos : (0 : ℝ) < (m : ℝ) * (m + 1 : ℝ) := by positivity
        have hneg : (1 / ((m : ℝ) * (m + 1 : ℝ))) * Real.log (alphaBoundary m / α) < 0 :=
          mul_neg_of_pos_of_neg (one_div_pos.mpr hm_prod_pos) hlog
        change f m - f (m + 1) = _ at hdiff
        linarith
      linarith
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le (show timeLag α + 1 ≤ m by omega) with rfl | hgt2
      · refine Or.inr ⟨rfl, ?_⟩
        have hdiff := log_ratio_step_diff hα hT.1
        change f (timeLag α) - f (timeLag α + 1) = _ at hdiff
        rw [heq, sub_self] at hdiff
        have hT0 : (0 : ℝ) < timeLag α := Nat.cast_pos.mpr hT.1
        have hden : (1 / ((timeLag α : ℝ) * (timeLag α + 1 : ℝ))) ≠ 0 := by positivity
        have hlog0 : Real.log (alphaBoundary (timeLag α) / α) = 0 :=
          (mul_eq_zero.mp hdiff.symm).resolve_left hden
        have hdiv1 : alphaBoundary (timeLag α) / α = 1 :=
          (Real.log_eq_zero.mp hlog0).resolve_left (div_pos (alphaBoundary_pos hT.1) hα).ne'
          |>.resolve_right (by linarith [div_pos (alphaBoundary_pos hT.1) hα])
        exact ((div_eq_one_iff_eq hα.ne').mp hdiv1).symm
      · exfalso
        have hm1_pos : 1 ≤ m - 1 := by omega
        have hdiff := log_ratio_step_diff hα hm1_pos
        have h_pred : m - 1 + 1 = m := by omega
        have h_ab : α < alphaBoundary (m - 1) :=
          lt_of_le_of_lt hT.2.2 (strictMono_alphaBoundary (by omega : timeLag α < m - 1))
        have hlog : 0 < Real.log (alphaBoundary (m - 1) / α) :=
          Real.log_pos ((one_lt_div hα).mpr h_ab)
        have h_cast_pos : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr hm1_pos
        have hden : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) + 1 : ℝ) := by positivity
        have hpos :
            0 < (1 / (((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) + 1 : ℝ))) *
              Real.log (alphaBoundary (m - 1) / α) :=
          mul_pos (one_div_pos.mpr hden) hlog
        change f (m - 1) - f (m - 1 + 1) = _ at hdiff
        rw [h_pred] at hdiff
        have hf_pred : f (m - 1) ≤ f (timeLag α) := by
          have := (isGreatest_nu hα).2 ⟨m - 1, hm1_pos, rfl⟩
          simpa [f, nu_apply] using this
        linarith
  · rintro (rfl | ⟨rfl, hαeq⟩)
    · rfl
    · have hdiff := log_ratio_step_diff hα hT.1
      change f (timeLag α) - f (timeLag α + 1) = _ at hdiff
      rw [← hαeq, div_self hα.ne', Real.log_one, mul_zero] at hdiff
      linarith

/-- `nu` is strictly antitone on `(0, ∞)`. -/
theorem nu_strictAnti : StrictAntiOn nu (Set.Ioi 0) := by
  intro α hα β hβ hlt
  have hα_pos : 0 < α := hα
  have hβ_pos : 0 < β := hβ
  have hTβ : 1 ≤ timeLag β := one_le_timeLag β
  have hTβ_pos : (0 : ℝ) < timeLag β := Nat.cast_pos.mpr hTβ
  have h1 : nu β < (1 / (timeLag β : ℝ)) * Real.log ((timeLag β : ℝ) / α) := by
    rw [nu_apply]
    refine mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hTβ_pos hβ_pos) ?_)
      (one_div_pos.mpr hTβ_pos)
    exact div_lt_div_of_pos_left hTβ_pos hα_pos hlt
  have h2 : (1 / (timeLag β : ℝ)) * Real.log ((timeLag β : ℝ) / α) ≤ nu α :=
    (isGreatest_nu hα_pos).2 ⟨timeLag β, hTβ, rfl⟩
  exact lt_of_lt_of_le h1 h2

/-- `nu` is antitone on `(0, ∞)`. -/
theorem nu_anti : AntitoneOn nu (Set.Ioi 0) :=
  nu_strictAnti.antitoneOn

/-- `nu` is continuous on `(0, ∞)`. -/
theorem nu_continuousOn : ContinuousOn nu (Set.Ioi 0) := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀ := hα₀
  let T₀ := timeLag α₀
  have hspec₀ := timeLag_spec hα₀_pos
  let a := alphaBoundary (T₀ - 1)
  let b := alphaBoundary (T₀ + 1)
  have ha_lt : a < α₀ := hspec₀.2.1
  have h_lt_b : α₀ < b :=
    lt_of_le_of_lt hspec₀.2.2 (strictMono_alphaBoundary (Nat.lt_succ_self T₀))
  let g₀ : ℝ → ℝ := fun α ↦ (1 / (T₀ : ℝ)) * Real.log ((T₀ : ℝ) / α)
  let g₁ : ℝ → ℝ := fun α ↦ (1 / ((T₀ + 1 : ℕ) : ℝ)) * Real.log (((T₀ + 1 : ℕ) : ℝ) / α)
  have hEq : Set.EqOn nu (fun α ↦ max (g₀ α) (g₁ α)) (Set.Ioo a b) := by
    intro α hα
    have hα_pos : 0 < α := lt_of_le_of_lt (alphaBoundary_nonneg (T₀ - 1)) hα.1
    have hg₀_le : g₀ α ≤ nu α := (isGreatest_nu hα_pos).2 ⟨T₀, hspec₀.1, rfl⟩
    have hg₁_le : g₁ α ≤ nu α := (isGreatest_nu hα_pos).2 ⟨T₀ + 1, by omega, rfl⟩
    apply le_antisymm _ (max_le hg₀_le hg₁_le)
    rcases le_or_gt α (alphaBoundary T₀) with hle | hgt
    · have hT : timeLag α = T₀ := timeLag_eq_of_bounds hspec₀.1 hα.1 hle
      have hnu : nu α = g₀ α := by rw [nu_apply, hT]
      rw [hnu]
      exact le_max_left _ _
    · have hT : timeLag α = T₀ + 1 := by
        refine timeLag_eq_of_bounds (by omega) ?_ hα.2.le
        simpa using hgt
      have hnu : nu α = g₁ α := by rw [nu_apply, hT]
      rw [hnu]
      exact le_max_right _ _
  have hcont₀ : ContinuousAt g₀ α₀ := by
    refine ContinuousAt.mul continuousAt_const ?_
    refine (Real.continuousAt_log (div_pos (Nat.cast_pos.mpr hspec₀.1) hα₀_pos).ne').comp ?_
    exact continuousAt_const.div continuousAt_id hα₀_pos.ne'
  have hcont₁ : ContinuousAt g₁ α₀ := by
    refine ContinuousAt.mul continuousAt_const ?_
    refine (Real.continuousAt_log
      (div_pos (Nat.cast_pos.mpr (by omega : 0 < T₀ + 1)) hα₀_pos).ne').comp ?_
    exact continuousAt_const.div continuousAt_id hα₀_pos.ne'
  have hcont_max : ContinuousAt (fun α ↦ max (g₀ α) (g₁ α)) α₀ := hcont₀.max hcont₁
  have h_nhds : Set.Ioo a b ∈ 𝓝 α₀ := isOpen_Ioo.mem_nhds ⟨ha_lt, h_lt_b⟩
  have hcont_nu : ContinuousAt nu α₀ :=
    hcont_max.congr (Filter.eventuallyEq_of_mem h_nhds hEq).symm
  exact hcont_nu.continuousWithinAt

/-- Continuous relaxation of the variational formula for `nu α` over `x ≥ 1`. -/
theorem naiveNu_isGreatest {α : ℝ} (hα : 0 < α) :
    IsGreatest
      {r : ℝ | ∃ x : ℝ, 1 ≤ x ∧ r = (1 / x) * Real.log (x / α)}
      (if 1 ≤ α * Real.exp 1 then 1 / (Real.exp 1 * α) else -Real.log α) := by
  split_ifs with hcase
  · refine ⟨⟨α * Real.exp 1, hcase, ?_⟩, ?_⟩
    · have h_cancel : (α * Real.exp 1) / α = Real.exp 1 := by field_simp
      rw [h_cancel, Real.log_exp, mul_one, mul_comm α (Real.exp 1)]
    · rintro r ⟨x, hx, rfl⟩
      have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
      have h_arg_pos : 0 < x / (Real.exp 1 * α) := by positivity
      have hlog := Real.log_le_sub_one_of_pos h_arg_pos
      have h_eq : Real.log (x / (Real.exp 1 * α)) = Real.log (x / α) - 1 := by
        rw [show x / (Real.exp 1 * α) = (x / α) / Real.exp 1 by ring,
          Real.log_div (div_pos hx_pos hα).ne' (Real.exp_pos 1).ne', Real.log_exp]
      rw [h_eq] at hlog
      have hlog' : Real.log (x / α) ≤ x / (Real.exp 1 * α) := by linarith
      calc (1 / x) * Real.log (x / α)
          ≤ (1 / x) * (x / (Real.exp 1 * α)) :=
            mul_le_mul_of_nonneg_left hlog' (one_div_pos.mpr hx_pos).le
        _ = 1 / (Real.exp 1 * α) := by field_simp
  · have hlt : α * Real.exp 1 < 1 := not_le.mp hcase
    refine ⟨⟨1, le_rfl, ?_⟩, ?_⟩
    · rw [one_div_one, one_mul, one_div, Real.log_inv]
    · rintro r ⟨x, hx, rfl⟩
      have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
      have hlog_neg : Real.log (α * Real.exp 1) < 0 := by
        simpa [Real.log_one] using Real.log_lt_log (by positivity) hlt
      rw [Real.log_mul hα.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_neg
      have h1_lt : 1 < -Real.log α := by linarith
      have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
      have hmul : x - 1 ≤ (x - 1) * (-Real.log α) :=
        le_mul_of_one_le_right (sub_nonneg.mpr hx) h1_lt.le
      have hbound : Real.log (x / α) ≤ x * (-Real.log α) := by
        rw [Real.log_div hx_pos.ne' hα.ne']
        linarith
      calc (1 / x) * Real.log (x / α)
          ≤ (1 / x) * (x * (-Real.log α)) :=
            mul_le_mul_of_nonneg_left hbound (one_div_pos.mpr hx_pos).le
        _ = -Real.log α := by field_simp

end VariationalAndContinuity

section RecursionChi

/-- Deterministic recursion `χ_t(α, a)` defined by well-founded recursion on `t : ℕ`,
with `χ_0 = 0` and `χ_t = max { a_t, ((t - k) / α) * χ_k : 1 ≤ k < t }` for `t ≥ 1`. -/
noncomputable def chi (α : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  if ht : t = 0 then 0
  else
    (Finset.range t).sup' (Finset.nonempty_range_iff.mpr ht) fun k ↦
      if k = 0 then a t
      else if k < t then (((t : ℝ) - (k : ℝ)) / α) * chi α a k
      else 0

/-- Definitional equation for `chi`. -/
theorem chi_def (α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    chi α a t =
      if ht : t = 0 then 0
      else
        (Finset.range t).sup' (Finset.nonempty_range_iff.mpr ht) fun k ↦
          if k = 0 then a t
          else if k < t then (((t : ℝ) - (k : ℝ)) / α) * chi α a k
          else 0 := by
  conv_lhs => rw [chi]

/-- At `t = 0`, `chi α a 0 = 0`. -/
@[simp]
theorem chi_zero (α : ℝ) (a : ℕ → ℝ) : chi α a 0 = 0 := by
  rw [chi_def]
  simp

/-- For `t ≥ 1`, `chi α a t` equals the supremum over `Finset.range t`. -/
theorem chi_eq_sup'_range {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    chi α a t =
      (Finset.range t).sup' (Finset.nonempty_range_iff.mpr (by omega)) fun k ↦
        if k = 0 then a t else (((t : ℝ) - (k : ℝ)) / α) * chi α a k := by
  have ht0 : t ≠ 0 := by omega
  have hne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr ht0
  rw [chi_def]
  split_ifs with h
  · exact absurd h ht0
  · refine Finset.sup'_congr hne rfl fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    split_ifs with hk0
    · rfl
    · rfl

/-- At `t = 1`, `chi α a 1 = a 1`. -/
@[simp]
theorem chi_one (α : ℝ) (a : ℕ → ℝ) : chi α a 1 = a 1 := by
  rw [chi_eq_sup'_range le_rfl]
  simp

/-- Unfolding `chi` at `t + 1`. -/
theorem chi_succ (α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    chi α a (t + 1) =
      (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) fun k ↦
        if k = 0 then a (t + 1)
        else (((t + 1 : ℕ) : ℝ) - (k : ℝ)) / α * chi α a k :=
  chi_eq_sup'_range (by omega : 1 ≤ t + 1)

/-- For `t ≥ 2`, `chi α a t` splits into `max (a t)` and the supremum over `1 ≤ k ≤ t - 1`. -/
theorem chi_eq_max_Icc {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 2 ≤ t) :
    chi α a t =
      max (a t)
        ((Finset.Icc 1 (t - 1)).sup' (Finset.nonempty_Icc.mpr (by omega)) fun k ↦
          (((t : ℝ) - (k : ℝ)) / α) * chi α a k) := by
  rw [chi_eq_sup'_range (by omega : 1 ≤ t)]
  have h_range_ne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hset : Finset.range t = insert 0 (Finset.Icc 1 (t - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h_ne : (Finset.Icc 1 (t - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have h_congr :
      (Finset.Icc 1 (t - 1)).sup' h_ne
          (fun k ↦ if k = 0 then a t else (((t : ℝ) - (k : ℝ)) / α) * chi α a k) =
        (Finset.Icc 1 (t - 1)).sup' h_ne
          (fun k ↦ (((t : ℝ) - (k : ℝ)) / α) * chi α a k) := by
    refine Finset.sup'_congr h_ne rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk0
  rw [Finset.sup'_congr h_range_ne hset fun _ _ ↦ rfl]
  rw [Finset.sup'_insert (H := h_ne)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h_congr]

/-- `a t ≤ chi α a t` for all `t ≥ 1`. -/
theorem le_chi_self {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    a t ≤ chi α a t := by
  rw [chi_eq_sup'_range ht]
  have h0 : 0 ∈ Finset.range t := Finset.mem_range.mpr ht
  have hle := Finset.le_sup' (fun k ↦ if k = 0 then a t else (((t : ℝ) - k) / α) * chi α a k) h0
  rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hle

/-- For `1 ≤ k < t`, `((t - k) / α) * chi α a k ≤ chi α a t`. -/
theorem mul_chi_le_chi {α : ℝ} {a : ℕ → ℝ} {t k : ℕ} (hk : 1 ≤ k) (hkt : k < t) :
    (((t : ℝ) - (k : ℝ)) / α) * chi α a k ≤ chi α a t := by
  rw [chi_eq_sup'_range (by omega : 1 ≤ t)]
  have hmem : k ∈ Finset.range t := Finset.mem_range.mpr hkt
  have hk0 : k ≠ 0 := by omega
  have hle :=
    Finset.le_sup' (fun j ↦ if j = 0 then a t else (((t : ℝ) - j) / α) * chi α a j) hmem
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hk0] at hle

/-- Upper bound induction step for `chi α a t`. -/
theorem chi_le_of_forall {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) {M : ℝ}
    (ha : a t ≤ M)
    (hk : ∀ k : ℕ, 1 ≤ k → k < t → (((t : ℝ) - (k : ℝ)) / α) * chi α a k ≤ M) :
    chi α a t ≤ M := by
  rw [chi_eq_sup'_range ht]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hjt : j < t := Finset.mem_range.mp hj
  split_ifs with hj0
  · exact ha
  · exact hk j (by omega) hjt

/-- Non-negativity of `chi α a t` when `a n ≥ 0` for `n ≥ 1`. -/
theorem chi_nonneg {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n) (α : ℝ) (t : ℕ) :
    0 ≤ chi α a t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact le_trans (ha t ht) (le_chi_self ht)

/-- Strict positivity of `chi α a t` for `t ≥ 1` when `a n > 0` for `n ≥ 1`. -/
theorem chi_pos {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n) (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    0 < chi α a t :=
  lt_of_lt_of_le (ha t ht) (le_chi_self ht)

/-- Growth step across `timeLag α`: `exp (ν * T) * χ_t ≤ χ_{t + T}` for `t ≥ 1` and `α > 0`. -/
theorem chi_add_timeLag_ge {α : ℝ} (hα : 0 < α) (a : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Real.exp (nu α * (timeLag α : ℝ)) * chi α a t ≤ chi α a (t + timeLag α) := by
  have hT_pos : 1 ≤ timeLag α := one_le_timeLag α
  have h_eq : Real.exp (nu α * (timeLag α : ℝ)) = (timeLag α : ℝ) / α := by
    calc Real.exp (nu α * (timeLag α : ℝ))
        = (α * Real.exp (nu α * (timeLag α : ℝ))) / α := by field_simp
      _ = (timeLag α : ℝ) / α := by rw [← timeLag_eq_mul_exp_nu hα]
  have h_sub : ((t + timeLag α : ℕ) : ℝ) - (t : ℝ) = (timeLag α : ℝ) := by
    push_cast
    ring
  rw [h_eq, ← h_sub]
  exact mul_chi_le_chi ht (by omega)

/-- Positive scaling of `a` scales `chi α a` homogeneously. -/
theorem chi_mul_left (α : ℝ) {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    chi α (fun n ↦ c * a n) t = c * chi α a t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rw [chi_eq_sup'_range ht, chi_eq_sup'_range ht]
      have h_ne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have h_mono : Monotone (fun x : ℝ ↦ c * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
      rw [monotone_map_finset_sup' h_mono h_ne]
      refine Finset.sup'_congr h_ne rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      split_ifs with hk0
      · rfl
      · rw [ih k hkt]
        ring

/-- Explicit lower-bound constant `c' = exp (-ν * T) * min_{1 ≤ k ≤ T} χ_k`. -/
noncomputable def chiLowerConst (α : ℝ) (a : ℕ → ℝ) : ℝ :=
  Real.exp (-nu α * (timeLag α : ℝ)) *
    (Finset.Icc 1 (timeLag α)).inf' (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a)

/-- Definitional equation for `chiLowerConst`. -/
theorem chiLowerConst_def :
    chiLowerConst = fun α a ↦
      Real.exp (-nu α * (timeLag α : ℝ)) *
        (Finset.Icc 1 (timeLag α)).inf'
          (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a) := by
  rfl

/-- Evaluation lemma for `chiLowerConst`. -/
@[simp]
theorem chiLowerConst_apply (α : ℝ) (a : ℕ → ℝ) :
    chiLowerConst α a =
      Real.exp (-nu α * (timeLag α : ℝ)) *
        (Finset.Icc 1 (timeLag α)).inf'
          (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a) := by
  rfl

/-- Positivity of `chiLowerConst α a` when `a n > 0` for `n ≥ 1`. -/
theorem chiLowerConst_pos (α : ℝ) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n) :
    0 < chiLowerConst α a := by
  rw [chiLowerConst_apply]
  refine mul_pos (Real.exp_pos _) ?_
  rw [Finset.lt_inf'_iff]
  intro k hk
  exact chi_pos ha α (Finset.mem_Icc.mp hk).1

/-- Lower exponential bound `chiLowerConst α a * exp (nu α * t) ≤ chi α a t` for all `t ≥ 1`. -/
theorem chiLowerConst_mul_exp_le {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n) {t : ℕ} (ht : 1 ≤ t) :
    chiLowerConst α a * Real.exp (nu α * (t : ℝ)) ≤ chi α a t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases le_or_gt t (timeLag α) with hle | hgt
    · rw [chiLowerConst_apply]
      have h_inf_le :
          (Finset.Icc 1 (timeLag α)).inf'
              (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a) ≤
            chi α a t :=
        Finset.inf'_le (chi α a) (Finset.mem_Icc.mpr ⟨ht, hle⟩)
      have h_inf_nonneg :
          0 ≤ (Finset.Icc 1 (timeLag α)).inf'
            (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a) := by
        rw [Finset.le_inf'_iff]
        intro k _
        exact chi_nonneg ha α k
      have h_exp_le :
          Real.exp (-nu α * (timeLag α : ℝ)) * Real.exp (nu α * (t : ℝ)) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]
        refine Real.exp_le_exp.mpr ?_
        have hnu_pos : 0 < nu α := nu_pos hα
        have h_cast : (t : ℝ) ≤ (timeLag α : ℝ) := Nat.cast_le.mpr hle
        nlinarith
      calc (Real.exp (-nu α * (timeLag α : ℝ)) *
              (Finset.Icc 1 (timeLag α)).inf'
                (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a)) *
              Real.exp (nu α * (t : ℝ))
          = (Real.exp (-nu α * (timeLag α : ℝ)) * Real.exp (nu α * (t : ℝ))) *
              (Finset.Icc 1 (timeLag α)).inf'
                (Finset.nonempty_Icc.mpr (one_le_timeLag α)) (chi α a) := by ring
        _ ≤ 1 * chi α a t :=
            mul_le_mul h_exp_le h_inf_le h_inf_nonneg zero_le_one
        _ = chi α a t := one_mul _
    · let k := t - timeLag α
      have hk1 : 1 ≤ k := by omega
      have hkt : k < t := by
        have := one_le_timeLag α
        omega
      have hk_add : k + timeLag α = t := by omega
      have h_ih := ih k hkt hk1
      have h_step := chi_add_timeLag_ge hα a hk1
      rw [hk_add] at h_step
      have h_cast : (t : ℝ) = (k : ℝ) + (timeLag α : ℝ) := by
        exact_mod_cast hk_add.symm
      calc chiLowerConst α a * Real.exp (nu α * (t : ℝ))
          = Real.exp (nu α * (timeLag α : ℝ)) *
              (chiLowerConst α a * Real.exp (nu α * (k : ℝ))) := by
            rw [h_cast, mul_add, Real.exp_add]
            ring
        _ ≤ Real.exp (nu α * (timeLag α : ℝ)) * chi α a k :=
            mul_le_mul_of_nonneg_left h_ih (Real.exp_pos _).le
        _ ≤ chi α a t := h_step

/-- Explicit upper bound `chi α a t ≤ c * exp (nu α * t)` given `n₀ ≥ 1` beyond which
`a n ≤ exp (nu α * n)`. -/
theorem chi_le_upperConst_mul_exp {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (h_tail : ∀ n : ℕ, n₀ ≤ n → a n ≤ Real.exp (nu α * (n : ℝ)))
    {t : ℕ} (ht : 1 ≤ t) :
    chi α a t ≤
      max 1 ((Finset.Icc 1 n₀).sup' (Finset.nonempty_Icc.mpr hn₀) (chi α a)) *
        Real.exp (nu α * (t : ℝ)) := by
  let c := max 1 ((Finset.Icc 1 n₀).sup' (Finset.nonempty_Icc.mpr hn₀) (chi α a))
  have hc_ge_one : 1 ≤ c := le_max_left _ _
  have hnu_pos : 0 < nu α := nu_pos hα
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases le_or_gt t n₀ with hle | hgt
    · have h_le_c : chi α a t ≤ c :=
        le_trans (Finset.le_sup' (chi α a) (Finset.mem_Icc.mpr ⟨ht, hle⟩)) (le_max_right _ _)
      have h_exp : 1 ≤ Real.exp (nu α * (t : ℝ)) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonneg hnu_pos.le (Nat.cast_nonneg t))
      calc chi α a t ≤ c := h_le_c
        _ = c * 1 := (mul_one c).symm
        _ ≤ c * Real.exp (nu α * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left h_exp (by linarith)
    · refine chi_le_of_forall ht ?_ ?_
      · refine le_trans (h_tail t hgt.le) ?_
        exact le_mul_of_one_le_left (Real.exp_pos _).le hc_ge_one
      · intro k hk1 hkt
        have h_ih := ih k hkt hk1
        have h_nu_m : ((t - k : ℕ) : ℝ) ≤ α * Real.exp (nu α * ((t - k : ℕ) : ℝ)) :=
          le_mul_exp_nu hα (by omega : 1 ≤ t - k)
        have h_div : (((t : ℝ) - (k : ℝ)) / α) ≤ Real.exp (nu α * ((t : ℝ) - (k : ℝ))) := by
          rw [← Nat.cast_sub hkt.le]
          exact (div_le_iff₀ hα).mpr (by linarith [h_nu_m])
        have h_chi_nonneg : 0 ≤ chi α a k := chi_nonneg ha α k
        have h_div_nonneg : 0 ≤ ((t : ℝ) - (k : ℝ)) / α := by
          have : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt.le
          exact div_nonneg (sub_nonneg.mpr this) hα.le
        calc (((t : ℝ) - (k : ℝ)) / α) * chi α a k
            ≤ Real.exp (nu α * ((t : ℝ) - (k : ℝ))) * (c * Real.exp (nu α * (k : ℝ))) :=
              mul_le_mul h_div h_ih h_chi_nonneg (Real.exp_pos _).le
          _ = c * Real.exp (nu α * (t : ℝ)) := by
            have h_exp_prod :
                Real.exp (nu α * ((t : ℝ) - (k : ℝ))) * Real.exp (nu α * (k : ℝ)) =
                  Real.exp (nu α * (t : ℝ)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc Real.exp (nu α * ((t : ℝ) - (k : ℝ))) * (c * Real.exp (nu α * (k : ℝ)))
                = c * (Real.exp (nu α * ((t : ℝ) - (k : ℝ))) * Real.exp (nu α * (k : ℝ))) := by
                  ring
              _ = c * Real.exp (nu α * (t : ℝ)) := by rw [h_exp_prod]

/-- Exponential growth bounds for `chi α a` under `a n * exp (-nu α * n) → 0`. -/
theorem chi_bounds {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ c' > 0, ∃ c > 0, ∀ t : ℕ, 1 ≤ t →
      c' * Real.exp (nu α * (t : ℝ)) ≤ chi α a t ∧
        chi α a t ≤ c * Real.exp (nu α * (t : ℝ)) := by
  have ha_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := fun n hn ↦ (ha n hn).le
  have h_ev : ∀ᶠ n : ℕ in atTop, a n * Real.exp (-nu α * (n : ℝ)) < 1 :=
    (tendsto_order.mp hlim).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
  let n₀ := max N 1
  have hn₀ : 1 ≤ n₀ := le_max_right N 1
  have h_tail : ∀ n : ℕ, n₀ ≤ n → a n ≤ Real.exp (nu α * (n : ℝ)) := by
    intro n hn
    have h1 : a n * Real.exp (-nu α * (n : ℝ)) < 1 := hN n (le_trans (le_max_left N 1) hn)
    calc a n = (a n * Real.exp (-nu α * (n : ℝ))) * Real.exp (nu α * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ ≤ 1 * Real.exp (nu α * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1.le (Real.exp_pos _).le
      _ = Real.exp (nu α * (n : ℝ)) := one_mul _
  let c := max 1 ((Finset.Icc 1 n₀).sup' (Finset.nonempty_Icc.mpr hn₀) (chi α a))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨chiLowerConst α a, chiLowerConst_pos α ha, c, hc_pos, fun t ht ↦ ?_⟩
  exact ⟨chiLowerConst_mul_exp_le hα ha_nonneg ht,
    chi_le_upperConst_mul_exp hα ha_nonneg hn₀ h_tail ht⟩

/-- Asymptotic exponential growth rate `Real.log (chi α a t) / t → nu α`. -/
theorem tendsto_log_chi_div {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ Real.log (chi α a t) / (t : ℝ)) atTop (𝓝 (nu α)) := by
  obtain ⟨c', hc', c, hc, hbounds⟩ := chi_bounds hα ha hlim
  have h_lower :
      ∀ᶠ t : ℕ in atTop, Real.log c' / (t : ℝ) + nu α ≤ Real.log (chi α a t) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hb := (hbounds t ht).1
    have hlog := Real.log_le_log (mul_pos hc' (Real.exp_pos _)) hb
    rw [Real.log_mul hc'.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [div_add' _ _ _ ht_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
  have h_upper :
      ∀ᶠ t : ℕ in atTop, Real.log (chi α a t) / (t : ℝ) ≤ Real.log c / (t : ℝ) + nu α := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hb := (hbounds t ht).2
    have hlog := Real.log_le_log (chi_pos ha α ht) hb
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [div_add' _ _ _ ht_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
  have ht_lower : Tendsto (fun t : ℕ ↦ Real.log c' / (t : ℝ) + nu α) atTop (𝓝 (nu α)) := by
    have h0 : Tendsto (fun t : ℕ ↦ Real.log c' / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h0.add tendsto_const_nhds
  have ht_upper : Tendsto (fun t : ℕ ↦ Real.log c / (t : ℝ) + nu α) atTop (𝓝 (nu α)) := by
    have h0 : Tendsto (fun t : ℕ ↦ Real.log c / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h0.add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lower ht_upper h_lower h_upper

end RecursionChi

section DominantIndexWindow

/-- Shifted sequence `\tilde χ_i(t)` taking values in `WithBot ℝ`, equal to `⊥` for `i < 0`
or `i ≥ t` (except `i = 0`), `a t` at `i = 0`, and `((t - i) / α) * χ_i` for `1 ≤ i < t`. -/
noncomputable def tildeChi (α : ℝ) (a : ℕ → ℝ) (i : ℤ) (t : ℕ) : WithBot ℝ :=
  if i < 0 then ⊥
  else if i = 0 then (a t : WithBot ℝ)
  else if i < (t : ℤ) then
    (((((t : ℝ) - (i : ℝ)) / α) * chi α a i.toNat : ℝ) : WithBot ℝ)
  else ⊥

/-- Definitional equation for `tildeChi`. -/
theorem tildeChi_def :
    tildeChi = fun (α : ℝ) (a : ℕ → ℝ) (i : ℤ) (t : ℕ) ↦
      if i < 0 then ⊥
      else if i = 0 then (a t : WithBot ℝ)
      else if i < (t : ℤ) then
        (((((t : ℝ) - (i : ℝ)) / α) * chi α a i.toNat : ℝ) : WithBot ℝ)
      else ⊥ := by
  rfl

/-- `tildeChi α a i t = ⊥` for `i < 0`. -/
@[simp]
theorem tildeChi_of_neg (α : ℝ) (a : ℕ → ℝ) {i : ℤ} (hi : i < 0) (t : ℕ) :
    tildeChi α a i t = ⊥ := by
  rw [tildeChi_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- `tildeChi α a 0 t = (a t : WithBot ℝ)`. -/
@[simp]
theorem tildeChi_zero (α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    tildeChi α a 0 t = (a t : WithBot ℝ) := by
  rw [tildeChi_def]
  simp

/-- For `0 < i < t`, `tildeChi α a i t = (((t - i) / α) * chi α a i.toNat : WithBot ℝ)`. -/
@[simp]
theorem tildeChi_of_pos_of_lt (α : ℝ) (a : ℕ → ℝ) {i : ℤ} {t : ℕ}
    (hi : 0 < i) (hit : i < (t : ℤ)) :
    tildeChi α a i t =
      (((((t : ℝ) - (i : ℝ)) / α) * chi α a i.toNat : ℝ) : WithBot ℝ) := by
  rw [tildeChi_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]

/-- For `t ≤ i` and `i ≠ 0`, `tildeChi α a i t = ⊥`. -/
@[simp]
theorem tildeChi_of_le (α : ℝ) (a : ℕ → ℝ) {i : ℤ} {t : ℕ}
    (hit : (t : ℤ) ≤ i) (hi0 : i ≠ 0) :
    tildeChi α a i t = ⊥ := by
  rw [tildeChi_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
    ite_eq_right_iff.mpr (by omega)]

/-- Real-valued restriction `tildeChiNat α a i t` matching `tildeChi α a i t` for `0 ≤ i < t`. -/
noncomputable def tildeChiNat (α : ℝ) (a : ℕ → ℝ) (i t : ℕ) : ℝ :=
  if i = 0 then a t else (((t : ℝ) - (i : ℝ)) / α) * chi α a i

/-- Definitional equation for `tildeChiNat`. -/
theorem tildeChiNat_def :
    tildeChiNat = fun (α : ℝ) (a : ℕ → ℝ) (i t : ℕ) ↦
      if i = 0 then a t else (((t : ℝ) - (i : ℝ)) / α) * chi α a i := by
  rfl

/-- At `i = 0`, `tildeChiNat α a 0 t = a t`. -/
@[simp]
theorem tildeChiNat_zero (α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    tildeChiNat α a 0 t = a t := by
  rw [tildeChiNat_def]
  simp

/-- For `0 < i`, `tildeChiNat α a i t = (((t - i) / α) * chi α a i)`. -/
@[simp]
theorem tildeChiNat_of_pos (α : ℝ) (a : ℕ → ℝ) {i : ℕ} (hi : 0 < i) (t : ℕ) :
    tildeChiNat α a i t = (((t : ℝ) - (i : ℝ)) / α) * chi α a i := by
  rw [tildeChiNat_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Coincidence of `tildeChi` and `tildeChiNat` for natural indices `i < t`. -/
theorem tildeChi_coe_nat_of_lt (α : ℝ) (a : ℕ → ℝ) {i t : ℕ} (hit : i < t) :
    tildeChi α a (i : ℤ) t = (tildeChiNat α a i t : WithBot ℝ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [tildeChi_of_pos_of_lt α a (by exact_mod_cast hi) (by exact_mod_cast hit),
      tildeChiNat_of_pos α a hi t, Int.toNat_natCast]
    push_cast
    rfl

/-- `chi α a t` as `sup'` of `tildeChiNat` over `Finset.range t`. -/
theorem chi_eq_sup'_tildeChiNat {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    chi α a t =
      (Finset.range t).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun i ↦ tildeChiNat α a i t) := by
  have h_ne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  rw [chi_eq_sup'_range ht]
  refine Finset.sup'_congr h_ne rfl fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi.ne'), tildeChiNat_of_pos α a hi t]

/-- Every `tildeChiNat α a i t` for `i < t` is bounded above by `chi α a t`. -/
theorem tildeChiNat_le_chi {α : ℝ} {a : ℕ → ℝ} {i t : ℕ} (hit : i < t) :
    tildeChiNat α a i t ≤ chi α a t := by
  rw [chi_eq_sup'_tildeChiNat (by omega : 1 ≤ t)]
  exact Finset.le_sup' (fun k ↦ tildeChiNat α a k t) (Finset.mem_range.mpr hit)

/-- Every `tildeChi α a i t` (for `t ≥ 1`) is bounded above by `(chi α a t : WithBot ℝ)`. -/
theorem tildeChi_le_chi {α : ℝ} {a : ℕ → ℝ} {i : ℤ} {t : ℕ} (ht : 1 ≤ t) :
    tildeChi α a i t ≤ (chi α a t : WithBot ℝ) := by
  rcases lt_or_ge i 0 with hneg | hnn
  · rw [tildeChi_of_neg α a hneg t]
    exact bot_le
  · rcases lt_or_ge i (t : ℤ) with hlt | hge
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      have hkt : k < t := by omega
      rw [tildeChi_coe_nat_of_lt α a hkt]
      exact WithBot.coe_le_coe.mpr (tildeChiNat_le_chi hkt)
    · rw [tildeChi_of_le α a hge (by omega)]
      exact bot_le

/-- `(chi α a t : WithBot ℝ)` as `sup'` of `tildeChi` over `Finset.range t`. -/
theorem chi_coe_eq_sup'_tildeChi {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    (chi α a t : WithBot ℝ) =
      (Finset.range t).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun i ↦ tildeChi α a (i : ℤ) t) := by
  have h_ne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have h_mono : Monotone (WithBot.some : ℝ → WithBot ℝ) := fun _ _ h ↦ WithBot.coe_le_coe.mpr h
  calc (chi α a t : WithBot ℝ)
      = WithBot.some ((Finset.range t).sup' h_ne (fun i ↦ tildeChiNat α a i t)) := by
        rw [chi_eq_sup'_tildeChiNat ht]
    _ = (Finset.range t).sup' h_ne (fun i ↦ (tildeChiNat α a i t : WithBot ℝ)) :=
        monotone_map_finset_sup' h_mono h_ne (fun i ↦ tildeChiNat α a i t)
    _ = (Finset.range t).sup' h_ne (fun i ↦ tildeChi α a (i : ℤ) t) := by
        refine Finset.sup'_congr h_ne rfl fun i hi ↦ ?_
        exact (tildeChi_coe_nat_of_lt α a (Finset.mem_range.mp hi)).symm

/-- Nonemptiness of the set of maximizing indices `< t` for `t ≥ 1`. -/
theorem maxIndex_set_nonempty {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    ((Finset.range t).filter (fun i ↦ chi α a t = tildeChiNat α a i t)).Nonempty := by
  have h_ne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨i, hi, heq⟩ :=
    Finset.exists_mem_eq_sup' (H := h_ne) (fun i ↦ tildeChiNat α a i t)
  rw [← chi_eq_sup'_tildeChiNat ht] at heq
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq⟩⟩

/-- Largest index `I_t < t` attaining `tildeChiNat α a I_t t = chi α a t` (and `0` at `t = 0`). -/
noncomputable def maxIndex (α : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℕ :=
  if ht : 1 ≤ t then
    ((Finset.range t).filter (fun i ↦ chi α a t = tildeChiNat α a i t)).max'
      (maxIndex_set_nonempty ht)
  else 0

/-- Definitional equation for `maxIndex`. -/
theorem maxIndex_def :
    maxIndex = fun α a t ↦
      if ht : 1 ≤ t then
        ((Finset.range t).filter (fun i ↦ chi α a t = tildeChiNat α a i t)).max'
          (maxIndex_set_nonempty ht)
      else 0 := by
  rfl

/-- At `t = 0`, `maxIndex α a 0 = 0`. -/
@[simp]
theorem maxIndex_zero (α : ℝ) (a : ℕ → ℝ) : maxIndex α a 0 = 0 := by
  rw [maxIndex_def]
  simp

/-- For `t ≥ 1`, `maxIndex α a t < t`. -/
theorem maxIndex_lt {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    maxIndex α a t < t := by
  rw [maxIndex_def]
  dsimp only
  split_ifs
  exact Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.max'_mem _ (maxIndex_set_nonempty ht))).1

/-- At `i = maxIndex α a t`, `tildeChiNat` attains `chi α a t`. -/
theorem tildeChiNat_maxIndex {α : ℝ} {a : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    tildeChiNat α a (maxIndex α a t) t = chi α a t := by
  rw [maxIndex_def]
  dsimp only
  split_ifs
  exact ((Finset.mem_filter.mp (Finset.max'_mem _ (maxIndex_set_nonempty ht))).2).symm

/-- Maximality of `maxIndex α a t` among indices `i < t` achieving `chi α a t`. -/
theorem le_maxIndex_of_eq {α : ℝ} {a : ℕ → ℝ} {t i : ℕ} (ht : 1 ≤ t) (hi : i < t)
    (heq : tildeChiNat α a i t = chi α a t) :
    i ≤ maxIndex α a t := by
  rw [maxIndex_def]
  dsimp only
  split_ifs
  exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq.symm⟩)

/-- Integer maximality of `(maxIndex α a t : ℤ)` for `tildeChi` attaining `chi α a t`. -/
theorem int_le_maxIndex_of_eq {α : ℝ} {a : ℕ → ℝ} {t : ℕ} {i : ℤ} (ht : 1 ≤ t)
    (hi : i < (t : ℤ)) (heq : tildeChi α a i t = (chi α a t : WithBot ℝ)) :
    i ≤ (maxIndex α a t : ℤ) := by
  have hnn : 0 ≤ i := by
    by_contra hneg
    rw [tildeChi_of_neg α a (not_le.mp hneg) t] at heq
    exact absurd heq (by simp)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
  have hkt : k < t := by omega
  rw [tildeChi_coe_nat_of_lt α a hkt] at heq
  exact Int.ofNat_le.mpr (le_maxIndex_of_eq ht hkt (WithBot.coe_inj.mp heq))

/-- Boundedness of the lag `t - maxIndex α a t` under `ideal_conv` hypotheses. -/
theorem exists_bound_sub_maxIndex {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a n * Real.exp (-nu α * (n : ℝ))) atTop (𝓝 0)) :
    ∃ B : ℕ, ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t ≤ B := by
  obtain ⟨c', hc', c, hc, hbounds⟩ := chi_bounds hα ha hlim
  have hnu_pos : 0 < nu α := nu_pos hα
  have h_ev_a : ∀ᶠ t : ℕ in atTop, a t * Real.exp (-nu α * (t : ℝ)) < c' :=
    (tendsto_order.mp hlim).2 c' hc'
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h_ev_a
  have h_tendsto_m :
      Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.exp (-nu α * (m : ℝ))) atTop (𝓝 0) := by
    have h_real : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h_scale : Tendsto (fun m : ℕ ↦ nu α * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hnu_pos
    have h_comp := (h_real.comp h_scale).div_const (nu α)
    simp only [Function.comp_def, pow_one, zero_div] at h_comp
    refine h_comp.congr fun m ↦ ?_
    have hnu_ne : nu α ≠ 0 := hnu_pos.ne'
    field_simp
  have h_ev_m :
      ∀ᶠ m : ℕ in atTop, c * ((m : ℝ) * Real.exp (-nu α * (m : ℝ)) / α) < c' := by
    have h_lim_A :
        Tendsto (fun m : ℕ ↦ c * ((m : ℝ) * Real.exp (-nu α * (m : ℝ)) / α)) atTop (𝓝 0) := by
      simpa using ((h_tendsto_m.div_const α).const_mul c)
    exact (tendsto_order.mp h_lim_A).2 c' hc'
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp h_ev_m
  refine ⟨max t₀ m₀, fun t ht ↦ ?_⟩
  rcases le_or_gt t (max t₀ m₀) with h_small | h_large
  · exact le_trans (Nat.sub_le t _) h_small
  · have ht_gt_t₀ : t₀ < t := lt_of_le_of_lt (le_max_left t₀ m₀) h_large
    have ht_ge_1 : 1 ≤ t := ht
    have h_a_lt : a t < chi α a t := by
      have ha_small : a t < c' * Real.exp (nu α * (t : ℝ)) := by
        have h1 := ht₀ t ht_gt_t₀.le
        calc a t = (a t * Real.exp (-nu α * (t : ℝ))) * Real.exp (nu α * (t : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]
              simp
          _ < c' * Real.exp (nu α * (t : ℝ)) :=
              mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      exact lt_of_lt_of_le ha_small (hbounds t ht_ge_1).1
    have hI_ne : maxIndex α a t ≠ 0 := by
      intro h0
      have heq := tildeChiNat_maxIndex (α := α) (a := a) ht_ge_1
      rw [h0, tildeChiNat_zero] at heq
      linarith
    have hI_pos : 1 ≤ maxIndex α a t := Nat.pos_of_ne_zero hI_ne
    have hI_lt : maxIndex α a t < t := maxIndex_lt ht_ge_1
    let m := t - maxIndex α a t
    have hm_pos : 1 ≤ m := by omega
    by_contra h_gt_B
    have hm_ge_m₀ : m₀ ≤ m := by
      have : max t₀ m₀ < m := not_le.mp h_gt_B
      exact le_trans (le_max_right t₀ m₀) this.le
    have h_max_eq :
        chi α a t = ((m : ℝ) / α) * chi α a (maxIndex α a t) := by
      have heq := tildeChiNat_maxIndex (α := α) (a := a) ht_ge_1
      rw [tildeChiNat_of_pos α a hI_pos t] at heq
      rw [← heq]
      congr 2
      have : m + maxIndex α a t = t := Nat.sub_add_cancel hI_lt.le
      have hcast : (m : ℝ) + (maxIndex α a t : ℝ) = (t : ℝ) := by exact_mod_cast this
      linarith
    have h_ub : chi α a (maxIndex α a t) ≤ c * Real.exp (nu α * (maxIndex α a t : ℝ)) :=
      (hbounds (maxIndex α a t) hI_pos).2
    have h_div_pos : 0 < (m : ℝ) / α := div_pos (Nat.cast_pos.mpr hm_pos) hα
    have h_chi_lt : chi α a t < c' * Real.exp (nu α * (t : ℝ)) := by
      calc chi α a t
          = ((m : ℝ) / α) * chi α a (maxIndex α a t) := h_max_eq
        _ ≤ ((m : ℝ) / α) * (c * Real.exp (nu α * (maxIndex α a t : ℝ))) :=
            mul_le_mul_of_nonneg_left h_ub h_div_pos.le
        _ = (c * ((m : ℝ) * Real.exp (-nu α * (m : ℝ)) / α)) * Real.exp (nu α * (t : ℝ)) := by
            have hcast : (m : ℝ) + (maxIndex α a t : ℝ) = (t : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hI_lt.le
            have hexp :
                Real.exp (-nu α * (m : ℝ)) * Real.exp (nu α * (t : ℝ)) =
                  Real.exp (nu α * (maxIndex α a t : ℝ)) := by
              rw [← Real.exp_add]
              congr 1
              rw [← hcast]
              ring
            calc ((m : ℝ) / α) * (c * Real.exp (nu α * (maxIndex α a t : ℝ)))
                = (c * ((m : ℝ) / α)) *
                    (Real.exp (-nu α * (m : ℝ)) * Real.exp (nu α * (t : ℝ))) := by
                  rw [hexp]
                  ring
              _ = (c * ((m : ℝ) * Real.exp (-nu α * (m : ℝ)) / α)) * Real.exp (nu α * (t : ℝ)) :=
                  by ring
        _ < c' * Real.exp (nu α * (t : ℝ)) :=
            mul_lt_mul_of_pos_right (hm₀ m hm_ge_m₀) (Real.exp_pos _)
    linarith [(hbounds t ht_ge_1).1]

/-- Finite lookback window representation in `ℕ` for `chi α a t`. -/
theorem chi_eq_sup'_window {α : ℝ} {a : ℕ → ℝ} {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T')
    {t : ℕ} (ht : 1 ≤ t) :
    chi α a t =
      (Finset.Ico (t - T') t).sup'
        (Finset.nonempty_Ico.mpr (by
          have h1 := hT' 1 le_rfl
          have _hI1 : maxIndex α a 1 < 1 := maxIndex_lt le_rfl
          omega))
        (fun i ↦ tildeChiNat α a i t) := by
  have hT'_pos : 1 ≤ T' := by
    have := hT' 1 le_rfl
    have := maxIndex_lt (α := α) (a := a) le_rfl
    omega
  have hI_mem : maxIndex α a t ∈ Finset.Ico (t - T') t := by
    rw [Finset.mem_Ico]
    have hlt := maxIndex_lt (α := α) (a := a) ht
    have hgap := hT' t ht
    omega
  refine le_antisymm ?_ ?_
  · rw [← tildeChiNat_maxIndex (α := α) (a := a) ht]
    exact Finset.le_sup' (fun i ↦ tildeChiNat α a i t) hI_mem
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact tildeChiNat_le_chi (Finset.mem_Ico.mp hi).2

/-- Finite lookback window representation in `WithBot ℝ` for `tildeChi α a`. -/
theorem chi_coe_eq_sup'_window {α : ℝ} {a : ℕ → ℝ} {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T')
    {t : ℕ} (ht : 1 ≤ t) :
    (chi α a t : WithBot ℝ) =
      (Finset.Ico ((t : ℤ) - (T' : ℤ)) (t : ℤ)).sup'
        (Finset.nonempty_Ico.mpr (by
          have h1 := hT' 1 le_rfl
          have _hI1 : maxIndex α a 1 < 1 := maxIndex_lt le_rfl
          omega))
        (fun i ↦ tildeChi α a i t) := by
  have hI_lt := maxIndex_lt (α := α) (a := a) ht
  have hgap := hT' t ht
  have hI_mem : (maxIndex α a t : ℤ) ∈ Finset.Ico ((t : ℤ) - (T' : ℤ)) (t : ℤ) := by
    rw [Finset.mem_Ico]
    omega
  refine le_antisymm ?_ ?_
  · have h_eq : tildeChi α a (maxIndex α a t : ℤ) t = (chi α a t : WithBot ℝ) := by
      rw [tildeChi_coe_nat_of_lt α a hI_lt, tildeChiNat_maxIndex ht]
    rw [← h_eq]
    exact Finset.le_sup' (fun i ↦ tildeChi α a i t) hI_mem
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact tildeChi_le_chi ht

/-- For `t > T'`, `chi α a t` is the maximum of `(s / α) * chi α a (t - s)` over `1 ≤ s ≤ T'`. -/
theorem chi_eq_sup'_Icc_sub {α : ℝ} {a : ℕ → ℝ} {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α a t < T')
    {t : ℕ} (ht : T' < t) :
    chi α a t =
      (Finset.Icc 1 T').sup'
        (Finset.nonempty_Icc.mpr (by
          have := hT' 1 le_rfl
          have := maxIndex_lt (α := α) (a := a) le_rfl
          omega))
        (fun s : ℕ ↦ ((s : ℝ) / α) * chi α a (t - s)) := by
  have hT'_pos : 1 ≤ T' := by
    have := hT' 1 le_rfl
    have := maxIndex_lt (α := α) (a := a) le_rfl
    omega
  have ht_pos : 1 ≤ t := by omega
  have hI_lt := maxIndex_lt (α := α) (a := a) ht_pos
  have hgap := hT' t ht_pos
  let s₀ := t - maxIndex α a t
  have hs₀_mem : s₀ ∈ Finset.Icc 1 T' := by
    rw [Finset.mem_Icc]
    omega
  refine le_antisymm ?_ ?_
  · have hI_pos : 1 ≤ maxIndex α a t := by omega
    have h_eq : ((s₀ : ℝ) / α) * chi α a (t - s₀) = chi α a t := by
      have heq := tildeChiNat_maxIndex (α := α) (a := a) ht_pos
      rw [tildeChiNat_of_pos α a hI_pos t] at heq
      have h_ts : t - s₀ = maxIndex α a t := by omega
      have h_s_cast : (s₀ : ℝ) = (t : ℝ) - (maxIndex α a t : ℝ) := by
        have : s₀ + maxIndex α a t = t := Nat.sub_add_cancel hI_lt.le
        have hcast : (s₀ : ℝ) + (maxIndex α a t : ℝ) = (t : ℝ) := by exact_mod_cast this
        linarith
      rw [h_ts, h_s_cast, heq]
    rw [← h_eq]
    exact Finset.le_sup' (fun s : ℕ ↦ ((s : ℝ) / α) * chi α a (t - s)) hs₀_mem
  · refine Finset.sup'_le _ _ fun s hs ↦ ?_
    have hs_mem := Finset.mem_Icc.mp hs
    have hk_pos : 1 ≤ t - s := by omega
    have hk_lt : t - s < t := by omega
    have h_cast : (s : ℝ) = (t : ℝ) - ((t - s : ℕ) : ℝ) := by
      have : s + (t - s) = t := by omega
      have hcast : (s : ℝ) + ((t - s : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast this
      linarith
    rw [h_cast]
    exact mul_chi_le_chi hk_pos hk_lt

end DominantIndexWindow

end Papers.arxiv_2212_02631

end
