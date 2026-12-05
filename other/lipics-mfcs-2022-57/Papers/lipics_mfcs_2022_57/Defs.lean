module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane A. Hemaspaandra, Mandar Juvekar, Arian
   Nadjimzadah, and Patrick A. Phillips, "Gaps, Ambiguity, and Establishing Complexity-Class
   Containments via Iterative Constant-Setting", lipics-mfcs-2022-57, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.57. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.FewP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LucasLehmer
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Size

/-!
# Definitions, Basic Containments, and Nongappiness Equivalences

This module formalizes the foundational definitions and basic propositions from Sections 1, 2,
and 4 of Hemaspaandra, Juvekar, Nadjimzadah, and Phillips, *"Gaps, Ambiguity, and Establishing
Complexity-Class Containments via Iterative Constant-Setting"* (MFCS 2022).

## Main definitions

* `Papers.lipics_mfcs_2022_57.log2p`: base-2 logarithm with the paper's `max 1` convention.
* `Papers.lipics_mfcs_2022_57.logStarReal`: real-valued iterated logarithm `log*`.
* `Papers.lipics_mfcs_2022_57.logDoubleStar`: `log^{\circledast}` (Definition 4.16).
* `Papers.lipics_mfcs_2022_57.RC`: restricted counting classes `RC_S`.
* `Papers.lipics_mfcs_2022_57.UPle`, `UPleReal`, `UPleClass`, `UPleConst`, `UPleBigOConst`:
  ambiguity-bounded `UP` classes `UP_{≤ f}` and `UP_{≤ F}`.
* `Papers.lipics_mfcs_2022_57.PPrintable`: polynomial-time printable sets of positive integers.
* `Papers.lipics_mfcs_2022_57.IsNongappyValue`, `IsAddConstNongappy`, `IsNongappy`,
  `IsLinearNongappy`, `IsNLogNNongappy`, `IsPolyLogExpNongappy`: nongappiness predicates
  (Definitions 2.2, 2.4, 4.6, 4.8, 4.18).
* `Papers.lipics_mfcs_2022_57.PRIMES`, `COMPOSITES`, `MersennePRIMES`, `mersenneCounting`,
  `LenstraPomeranceWagstaffConjecture`.

## Main results

* `RC_pos_eq_NP`, `RC_singleton_one_eq_UP`, `UPleConst_eq_RC`, `UPleBigOConst_eq_iUnion`,
  `FewP_eq_UPle_poly`, `NP_subset_RC_composites`: Section 1, 2, and 4 basic characterizations.
* `isNongappyValue_iff_length_gap`, `isAddConstNongappy_iff_isNongappyValue`,
  `isLinearNongappy_iff_exists_mul`: Propositions 2.3, 2.5, and 4.9.
* `logStar_sub_le_logDoubleStar`, `logDoubleStar_le_logStar`: Proposition 4.17.
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM Filter Topology

/-! ### Base-2 logarithms, `log*`, and `log^{\circledast}` -/

/-- Base-2 logarithm under the paper's `log(max(1, ·))` domain-safety convention (Section 2). -/
@[expose] noncomputable def log2p (x : ℝ) : ℝ := Real.logb 2 (max 1 x)

lemma log2p_nonneg (x : ℝ) : 0 ≤ log2p x := by
  unfold log2p
  exact Real.logb_nonneg one_lt_two (le_max_left 1 x)

lemma log2p_of_le_one {x : ℝ} (hx : x ≤ 1) : log2p x = 0 := by
  unfold log2p
  rw [max_eq_left hx, Real.logb_one]

lemma log2p_of_one_le {x : ℝ} (hx : 1 ≤ x) : log2p x = Real.logb 2 x := by
  unfold log2p
  rw [max_eq_right hx]

lemma log2p_monotone : Monotone log2p := by
  intro a b hab
  unfold log2p
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left 1 a))
    (max_le_max_left 1 hab)

lemma log2p_iterate_monotone (k : ℕ) : Monotone (log2p^[k]) :=
  log2p_monotone.iterate k

lemma log2p_lt_self {x : ℝ} (hx : 1 < x) : log2p x < x := by
  rw [log2p_of_one_le hx.le]
  by_cases hx2 : x ≤ 2
  · have hle : Real.logb 2 x ≤ 1 :=
      (Real.logb_le_iff_le_rpow one_lt_two (lt_trans zero_lt_one hx)).2 (by simpa using hx2)
    linarith
  · push Not at hx2
    have hlog : Real.log (x / 2) ≤ x / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hln2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog' : Real.log x ≤ x / 2 - 1 + Real.log 2 := by
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have heq : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
      linarith
    rw [Real.logb]
    have h1 : Real.log x / Real.log 2 ≤ (x / 2 - 1) / Real.log 2 + 1 := by
      have hln2_ne : Real.log 2 ≠ 0 := by linarith
      calc Real.log x / Real.log 2
          ≤ (x / 2 - 1 + Real.log 2) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog' (by linarith)
        _ = (x / 2 - 1) / Real.log 2 + Real.log 2 / Real.log 2 := by ring
        _ = (x / 2 - 1) / Real.log 2 + 1 := by rw [div_self hln2_ne]
    have h2 : (x / 2 - 1) / Real.log 2 ≤ (x / 2 - 1) / (69 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    have h3 : Real.log x / Real.log 2 ≤ (x / 2 - 1) / (69 / 100 : ℝ) + 1 :=
      h1.trans (add_le_add_left h2 1)
    linarith

lemma exists_log2p_iterate_le_one (x : ℝ) : ∃ k : ℕ, log2p^[k] x ≤ 1 := by
  by_cases hx : x ≤ 1
  · exact ⟨0, by simpa using hx⟩
  · push Not at hx
    have hstep : ∀ y : ℝ, 2 < y → log2p y ≤ y - 1 / 2 := by
      intro y hy
      rw [log2p_of_one_le (by linarith)]
      have hlog : Real.log (y / 2) ≤ y / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hln2 : (0.69 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlog' : Real.log y ≤ y / 2 - 1 + Real.log 2 := by
        have hy0 : 0 < y := by linarith
        have heq : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy0.ne' (by norm_num)
        linarith
      rw [Real.logb]
      have h1 : Real.log y / Real.log 2 ≤ (y / 2 - 1) / Real.log 2 + 1 := by
        have hln2_ne : Real.log 2 ≠ 0 := by linarith
        calc Real.log y / Real.log 2
            ≤ (y / 2 - 1 + Real.log 2) / Real.log 2 :=
              div_le_div_of_nonneg_right hlog' (by linarith)
          _ = (y / 2 - 1) / Real.log 2 + Real.log 2 / Real.log 2 := by ring
          _ = (y / 2 - 1) / Real.log 2 + 1 := by rw [div_self hln2_ne]
      have h2 : (y / 2 - 1) / Real.log 2 ≤ (y / 2 - 1) / (69 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      have h3 : Real.log y / Real.log 2 ≤ (y / 2 - 1) / (69 / 100 : ℝ) + 1 :=
        h1.trans (add_le_add_left h2 1)
      linarith
    have hrec : ∀ m : ℕ, (∀ i < m, 2 < log2p^[i] x) → log2p^[m] x ≤ x - (m : ℝ) / 2 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hih := ih fun i hi => hm i (Nat.lt_succ_of_lt hi)
        have h2 := hm m (Nat.lt_succ_self m)
        rw [Function.iterate_succ_apply']
        have hlt := hstep (log2p^[m] x) h2
        push_cast
        linarith
    by_cases hall : ∀ m : ℕ, 2 < log2p^[m] x
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * x)
      have hlt := hrec N (fun i _ => hall i)
      have hN2 := hall N
      linarith
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      by_cases hm1 : log2p^[m] x ≤ 1
      · rw [log2p_of_le_one hm1]; norm_num
      · push Not at hm1
        rw [log2p_of_one_le hm1.le, Real.logb_le_iff_le_rpow one_lt_two (lt_trans zero_lt_one hm1)]
        simpa using hm

/-- Base-2 iterated logarithm `log*(α)` for `α ≥ 0`: the least `k` with `log2p^[k] α ≤ 1`. -/
@[expose] noncomputable def logStarReal (α : ℝ) : ℕ :=
  sInf {k : ℕ | log2p^[k] α ≤ 1}

lemma log2p_iterate_logStarReal_le_one (α : ℝ) : log2p^[logStarReal α] α ≤ 1 :=
  Nat.sInf_mem (s := {k : ℕ | log2p^[k] α ≤ 1}) (exists_log2p_iterate_le_one α)

lemma logStarReal_le_iff {α : ℝ} {k : ℕ} :
    logStarReal α ≤ k ↔ log2p^[k] α ≤ 1 := by
  constructor
  · intro hk
    induction hk with
    | refl => exact log2p_iterate_logStarReal_le_one α
    | @step m _ ih =>
      rw [Function.iterate_succ_apply', log2p_of_le_one ih]
      norm_num
  · intro hk
    exact Nat.sInf_le hk

lemma one_lt_log2p_iterate_of_lt_logStarReal {α : ℝ} {k : ℕ} (hk : k < logStarReal α) :
    1 < log2p^[k] α := by
  by_contra h
  push Not at h
  have := logStarReal_le_iff.2 h
  omega

lemma logStarReal_of_le_one {α : ℝ} (hα : α ≤ 1) : logStarReal α = 0 :=
  Nat.le_zero.1 (logStarReal_le_iff.2 (by simpa using hα))

lemma logStarReal_zero : logStarReal 0 = 0 :=
  logStarReal_of_le_one zero_le_one

lemma logStarReal_monotone : Monotone logStarReal := by
  intro a b hab
  rw [logStarReal_le_iff]
  exact (log2p_iterate_monotone (logStarReal b) hab).trans (log2p_iterate_logStarReal_le_one b)

/-- Definition 4.16: `log^{\circledast}(α)` is the largest `k` such that `log2p^[k] α ≥ k` for
`α > 0`, and `0` for `α ≤ 0`. -/
@[expose] noncomputable def logDoubleStar (α : ℝ) : ℕ :=
  if α ≤ 0 then 0 else sSup {k : ℕ | (k : ℝ) ≤ log2p^[k] α}

private lemma logDoubleStar_set_bddAbove {α : ℝ} :
    BddAbove {k : ℕ | (k : ℝ) ≤ log2p^[k] α} := by
  refine ⟨max 1 (logStarReal α), fun k hk => ?_⟩
  by_contra hgt
  push Not at hgt
  have hge : logStarReal α ≤ k := (le_max_right 1 _).trans hgt.le
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (le_max_left 1 _).trans_lt hgt
  have h1 : log2p^[k] α ≤ 1 := logStarReal_le_iff.1 hge
  have hk_mem : (k : ℝ) ≤ log2p^[k] α := hk
  linarith

lemma logDoubleStar_of_le_zero {α : ℝ} (hα : α ≤ 0) : logDoubleStar α = 0 := by
  simp [logDoubleStar, hα]

lemma logDoubleStar_of_le_one {α : ℝ} (hα : α ≤ 1) : logDoubleStar α = 0 := by
  by_cases h0 : α ≤ 0
  · exact logDoubleStar_of_le_zero h0
  · push Not at h0
    simp only [logDoubleStar, not_le.2 h0, ↓reduceIte]
    refine Nat.le_zero.1 (csSup_le ⟨0, by simpa using h0.le⟩ fun k hk => ?_)
    by_contra hpos
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by omega)
    cases k with
    | zero => contradiction
    | succ k =>
      have hk0 : log2p^[k] α ≤ 1 := logStarReal_le_iff.1
        (by rw [logStarReal_of_le_one hα]; exact Nat.zero_le _)
      have hzero : log2p^[k + 1] α = 0 := by
        rw [Function.iterate_succ_apply', log2p_of_le_one hk0]
      have hmem : ((k + 1 : ℕ) : ℝ) ≤ log2p^[k + 1] α := hk
      push_cast at hmem
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith

lemma le_log2p_iterate_logDoubleStar {α : ℝ} (hα : 0 < α) :
    (logDoubleStar α : ℝ) ≤ log2p^[logDoubleStar α] α := by
  simp only [logDoubleStar, not_le.2 hα, ↓reduceIte]
  have hne : {k : ℕ | (k : ℝ) ≤ log2p^[k] α}.Nonempty := ⟨0, by simpa using hα.le⟩
  exact Nat.sSup_mem hne logDoubleStar_set_bddAbove

lemma le_logDoubleStar_of_le {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : (k : ℝ) ≤ log2p^[k] α) :
    k ≤ logDoubleStar α := by
  simp only [logDoubleStar, not_le.2 hα, ↓reduceIte]
  exact le_csSup logDoubleStar_set_bddAbove hk

/-- Proposition 4.17 (upper bound): for all `α ≥ 0`, `log^{\circledast}(α) ≤ log*(α)`. -/
theorem logDoubleStar_le_logStar {α : ℝ} (_hα : 0 ≤ α) :
    logDoubleStar α ≤ logStarReal α := by
  by_cases h1 : α ≤ 1
  · rw [logDoubleStar_of_le_one h1]
    exact Nat.zero_le _
  · push Not at h1
    have hls_pos : 1 ≤ logStarReal α := by
      by_contra h0
      have h0' : logStarReal α = 0 := by omega
      have := log2p_iterate_logStarReal_le_one α
      rw [h0'] at this
      simp only [Function.iterate_zero, id_eq] at this
      linarith
    have hgt : ∀ k : ℕ, logStarReal α < k → ¬((k : ℝ) ≤ log2p^[k] α) := by
      intro k hk hmem
      have h1' : log2p^[k] α ≤ 1 := logStarReal_le_iff.1 hk.le
      have hk2 : (2 : ℝ) ≤ k := by
        have : 2 ≤ k := by omega
        exact_mod_cast this
      linarith
    by_contra hlt
    push Not at hlt
    exact hgt (logDoubleStar α) hlt (le_log2p_iterate_logDoubleStar (lt_trans zero_lt_one h1))

/-- Proposition 4.17 (lower bound): for all `α ≥ 0`,
`log*(α) - log*(log*(α) + 1) - 1 ≤ log^{\circledast}(α)`. -/
theorem logStar_sub_le_logDoubleStar {α : ℝ} (hα : 0 ≤ α) :
    (logStarReal α : ℤ) - logStarReal ((logStarReal α : ℝ) + 1) - 1 ≤
      (logDoubleStar α : ℤ) := by
  set s := logStarReal α
  set t := logStarReal ((s : ℝ) + 1)
  by_cases hst : s ≤ t + 1
  · have : (s : ℤ) - t - 1 ≤ 0 := by omega
    exact this.trans (Int.natCast_nonneg _)
  · push Not at hst
    set k := s - t - 1
    have hk_pos : 1 ≤ k := by omega
    have hkt : k + t = s - 1 := by omega
    have hkt_lt : k + t < s := by omega
    have h1 : 1 < log2p^[k + t] α := one_lt_log2p_iterate_of_lt_logStarReal hkt_lt
    rw [Nat.add_comm k t, Function.iterate_add_apply] at h1
    have h2 : log2p^[t] ((s : ℝ) + 1) ≤ 1 := log2p_iterate_logStarReal_le_one _
    have hlt_real : (s : ℝ) + 1 < log2p^[k] α := by
      by_contra hle
      push Not at hle
      have hmono := log2p_iterate_monotone t hle
      linarith
    have hk_le_s : (k : ℝ) ≤ s := by
      exact_mod_cast (show k ≤ s by omega)
    have hk_le_log : (k : ℝ) ≤ log2p^[k] α := by linarith
    have hα_pos : 0 < α := by
      by_contra h0
      have h0' : α = 0 := le_antisymm (not_lt.1 h0) hα
      have : s = 0 := by simp [s, h0', logStarReal_zero]
      omega
    have hk_le_lds : k ≤ logDoubleStar α := le_logDoubleStar_of_le hα_pos hk_le_log
    have : (s : ℤ) - t - 1 = k := by omega
    rw [this]
    exact_mod_cast hk_le_lds

/-! ### Exact integer characterization of `logDoubleStar` on `ℕ` -/

private lemma floor_logb_two_eq_nat_log {x : ℝ} (hx : 1 ≤ x) :
    ⌊Real.logb 2 x⌋₊ = Nat.log 2 ⌊x⌋₊ := by
  set m := ⌊x⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
  have hm_pos : 0 < m := hm1
  have h1 : (2 ^ Nat.log 2 m : ℝ) ≤ x := by
    have : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
    have : (2 ^ Nat.log 2 m : ℝ) ≤ m := by exact_mod_cast this
    exact this.trans (Nat.floor_le (le_trans zero_le_one hx))
  have h2 : x < (2 ^ (Nat.log 2 m + 1) : ℝ) := by
    have : m + 1 ≤ 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
    have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hle : ((m : ℝ) + 1) ≤ (2 ^ (Nat.log 2 m + 1) : ℝ) := by exact_mod_cast this
    exact lt_of_lt_of_le hlt hle
  have hlog_lo : (Nat.log 2 m : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le zero_lt_one hx)]
    simpa [Real.rpow_natCast] using h1
  have hlog_hi : Real.logb 2 x < (Nat.log 2 m : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (lt_of_lt_of_le zero_lt_one hx)]
    calc x < (2 ^ (Nat.log 2 m + 1) : ℝ) := h2
      _ = (2 : ℝ) ^ (Nat.log 2 m + 1 : ℕ) := by norm_cast
      _ = (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
  exact (Nat.floor_eq_iff (Real.logb_nonneg one_lt_two hx)).2 ⟨hlog_lo, hlog_hi⟩

private lemma floor_log2p_eq {x : ℝ} (hx : 0 ≤ x) :
    ⌊log2p x⌋₊ = Nat.log 2 ⌊x⌋₊ := by
  by_cases h1 : x ≤ 1
  · rw [log2p_of_le_one h1, Nat.floor_zero]
    have hm : ⌊x⌋₊ < 2 := (Nat.floor_lt hx).2 (by norm_num; linarith)
    symm
    exact Nat.log_of_lt (by omega)
  · push Not at h1
    rw [log2p_of_one_le h1.le, floor_logb_two_eq_nat_log h1.le]

lemma floor_log2p_iterate_nat (n k : ℕ) :
    ⌊log2p^[k] (n : ℝ)⌋₊ = (Nat.log 2)^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', floor_log2p_eq, ih]
    cases k with
    | zero => exact Nat.cast_nonneg n
    | succ k' =>
      rw [Function.iterate_succ_apply']
      exact log2p_nonneg _

lemma le_log2p_iterate_nat_iff {n k : ℕ} :
    (k : ℝ) ≤ log2p^[k] (n : ℝ) ↔ k ≤ (Nat.log 2)^[k] n := by
  rw [← floor_log2p_iterate_nat n k]
  constructor
  · intro h
    exact Nat.le_floor h
  · intro h
    have h0 : 0 ≤ log2p^[k] (n : ℝ) := by
      cases k with
      | zero => exact Nat.cast_nonneg n
      | succ k' => rw [Function.iterate_succ_apply']; exact log2p_nonneg _
    exact (Nat.cast_le.2 h).trans (Nat.floor_le h0)

/-- Exact integer formula for `log^{\circledast}(n)` on `n : ℕ`. -/
@[expose] def logDoubleStarNat (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((List.range (n + 1)).filter fun k => decide (k ≤ (Nat.log 2)^[k] n)).foldl max 0

lemma logDoubleStarNat_zero : logDoubleStarNat 0 = 0 := by simp [logDoubleStarNat]

lemma logDoubleStarNat_succ (n : ℕ) :
    logDoubleStarNat (n + 1) =
      ((List.range (n + 2)).filter fun k => decide (k ≤ (Nat.log 2)^[k] (n + 1))).foldl
        max 0 := by
  simp [logDoubleStarNat]

private lemma nat_log_two_iterate_lt_of_pos {n k : ℕ} (h : k ≤ (Nat.log 2)^[k] n) :
    k ≤ n := by
  have hle : (Nat.log 2)^[k] n ≤ n := by
    clear h
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.log_le_self 2 _).trans ih
  exact h.trans hle

lemma logDoubleStar_nat_eq (n : ℕ) :
    logDoubleStar (n : ℝ) = logDoubleStarNat n := by
  by_cases hn : n = 0
  · subst hn
    simp [logDoubleStarNat, logDoubleStar_of_le_zero]
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [logDoubleStarNat, hn, ↓reduceIte]
    have fold_mem_le : ∀ (l : List ℕ) (acc x : ℕ),
        (x ∈ l ∨ x ≤ acc) → x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil =>
        intro acc x hx
        rcases hx with hx | hx
        · simp at hx
        · exact hx
      | cons a l ih =>
        intro acc x hx
        rw [List.foldl_cons]
        apply ih
        rcases hx with hx | hx
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · right; exact le_max_right _ _
          · left; exact hx
        · right; exact hx.trans (le_max_left _ _)
    have fold_le_of : ∀ (l : List ℕ) (acc B : ℕ),
        acc ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max acc ≤ B := by
      intro l
      induction l with
      | nil => intro acc B h _; simpa using h
      | cons a l ih =>
        intro acc B hacc hl
        rw [List.foldl_cons]
        apply ih
        · exact max_le hacc (hl a (by simp))
        · intro x hx
          exact hl x (by simp [hx])
    apply le_antisymm
    · have hle_mem := le_log2p_iterate_logDoubleStar hn_pos
      rw [le_log2p_iterate_nat_iff] at hle_mem
      have hle_n : logDoubleStar (n : ℝ) ≤ n := nat_log_two_iterate_lt_of_pos hle_mem
      apply fold_mem_le
      left
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Nat.lt_succ_of_le hle_n, hle_mem⟩
    · apply fold_le_of _ _ _ (Nat.zero_le _)
      intro x hx
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
      exact le_logDoubleStar_of_le hn_pos (le_log2p_iterate_nat_iff.2 hx.2)

/-! ### Big-O, Restricted Counting (`RC`), Ambiguity-Bounded `UP`, and P-printability -/

/-- Standard Big-O function class for functions `ℕ → ℝ` (Section 2):
`f ∈ BigO g` iff there exist `c > 0` and `n₀ > 0` such that `∀ n ≥ n₀, f n ≤ c * g n`. -/
@[expose] def BigO (g : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {f | ∃ c : ℕ, 0 < c ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n, n₀ ≤ n → f n ≤ (c : ℝ) * g n}

lemma mem_bigO_iff {f g : ℕ → ℝ} :
    f ∈ BigO g ↔ ∃ c : ℕ, 0 < c ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n, n₀ ≤ n → f n ≤ (c : ℝ) * g n :=
  Iff.rfl

/-- Restricted counting class `RC_S` (Section 1): languages `L` having a `#P` witness `f` such that
`x ∉ L → f x = 0` and `x ∈ L → f x ∈ S`. -/
@[expose] def RC {α : Type} (enc : α ↪ List Bool) (S : Set ℕ) : Set (Set α) :=
  {L | ∃ f ∈ SharpP enc, ∀ x, (x ∉ L → f x = 0) ∧ (x ∈ L → f x ∈ S)}

/-- Ambiguity-bounded `UP` class `UP_{≤ f}` for `f : ℕ → ℕ` (Section 1). -/
@[expose] def UPle {α : Type} (enc : α ↪ List Bool) (f : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ g ∈ SharpP enc, ∀ x,
    (x ∉ L → g x = 0) ∧ (x ∈ L → 1 ≤ g x ∧ g x ≤ f (enc x).length)}

/-- Ambiguity-bounded `UP` class `UP_{≤ f}` for `f : ℕ → ℝ` (Section 1). -/
@[expose] def UPleReal {α : Type} (enc : α ↪ List Bool) (f : ℕ → ℝ) : Set (Set α) :=
  {L | ∃ g ∈ SharpP enc, ∀ x,
    (x ∉ L → g x = 0) ∧ (x ∈ L → 1 ≤ g x ∧ (g x : ℝ) ≤ f (enc x).length)}

/-- Ambiguity-bounded `UP` class `UP_{≤ F}` for a family `F` of functions `ℕ → ℝ` (Section 2). -/
@[expose] def UPleClass {α : Type} (enc : α ↪ List Bool) (F : Set (ℕ → ℝ)) : Set (Set α) :=
  ⋃ f ∈ {f ∈ F | ∀ n, 1 ≤ f n}, UPleReal enc f

/-- Constant-ambiguity class `UP_{≤ k}` (Section 2). -/
@[expose] def UPleConst {α : Type} (enc : α ↪ List Bool) (k : ℕ) : Set (Set α) :=
  UPle enc (fun _ => k)

/-- Constant-bounded ambiguity class `UP_{≤ O(1)}` (Section 2). -/
@[expose] def UPleBigOConst {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  UPleClass enc (BigO (fun _ => 1))

lemma mem_UPleClass_iff {α : Type} {enc : α ↪ List Bool}
    {F : Set (ℕ → ℝ)} {L : Set α} :
    L ∈ UPleClass enc F ↔ ∃ f ∈ F, (∀ n, 1 ≤ f n) ∧ L ∈ UPleReal enc f := by
  simp [UPleClass, and_assoc]

lemma mem_UPleConst_iff {α : Type} {enc : α ↪ List Bool} {k : ℕ} {L : Set α} :
    L ∈ UPleConst enc k ↔
      ∃ g ∈ SharpP enc, ∀ x, (x ∉ L → g x = 0) ∧ (x ∈ L → 1 ≤ g x ∧ g x ≤ k) :=
  Iff.rfl

lemma UPle_eq_UPleReal {α : Type} (enc : α ↪ List Bool) (f : ℕ → ℕ) :
    UPle enc f = UPleReal enc (fun n => (f n : ℝ)) := by
  ext L
  simp [UPle, UPleReal, Nat.cast_le]

lemma UPleReal_eq_floor {α : Type} (enc : α ↪ List Bool) {f : ℕ → ℝ} (hf : ∀ n, 1 ≤ f n) :
    UPleReal enc f = UPle enc (fun n => ⌊f n⌋₊) := by
  ext L
  refine exists_congr fun g => and_congr_right fun _ => forall_congr' fun x => ?_
  refine and_congr_right fun _ => imp_congr_right fun _ => and_congr_right fun _ => ?_
  exact (Nat.le_floor_iff (le_trans zero_le_one (hf (enc x).length))).symm

lemma UPleReal_mono {α : Type} (enc : α ↪ List Bool) {f g : ℕ → ℝ} (hfg : ∀ n, f n ≤ g n) :
    UPleReal enc f ⊆ UPleReal enc g := by
  rintro L ⟨w, hw, h⟩
  refine ⟨w, hw, fun x => ⟨(h x).1, fun hx => ?_⟩⟩
  exact ⟨(h x).2 hx |>.1, ((h x).2 hx |>.2).trans (hfg _)⟩

lemma UPle_mono {α : Type} (enc : α ↪ List Bool) {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) :
    UPle enc f ⊆ UPle enc g := by
  rintro L ⟨w, hw, h⟩
  refine ⟨w, hw, fun x => ⟨(h x).1, fun hx => ?_⟩⟩
  exact ⟨(h x).2 hx |>.1, ((h x).2 hx |>.2).trans (hfg _)⟩

lemma RC_mono {α : Type} (enc : α ↪ List Bool) {S T : Set ℕ} (hST : S ⊆ T) :
    RC enc S ⊆ RC enc T := by
  rintro L ⟨f, hf, h⟩
  exact ⟨f, hf, fun x => ⟨(h x).1, fun hx => hST ((h x).2 hx)⟩⟩

/-- `RC_{ℕ⁺} = NP` (Section 1). -/
theorem RC_pos_eq_NP {α : Type} (enc : α ↪ List Bool) :
    RC enc {n : ℕ | 0 < n} = NP enc := by
  ext L
  rw [mem_NP_iff_exists_SharpP]
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun x => ⟨fun hx => (h x).2 hx, fun hpos => ?_⟩⟩
    by_contra hx
    have := (h x).1 hx
    omega
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun x => ⟨fun hx => by_contra fun hne => hx ((h x).2 (Nat.pos_of_ne_zero hne)),
      fun hx => (h x).1 hx⟩⟩

/-- `RC_{{1}} = UP` (Section 1). -/
theorem RC_singleton_one_eq_UP {α : Type} (enc : α ↪ List Bool) :
    RC enc ({1} : Set ℕ) = UP enc := by
  ext L
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ L
      · exact le_of_eq ((h x).2 hx)
      · rw [(h x).1 hx]; exact zero_le_one
    · refine ⟨fun hx => (h x).2 hx, fun h1 => ?_⟩
      by_contra hx
      have := (h x).1 hx
      omega
  · rintro ⟨f, hf, hle, hA⟩
    refine ⟨f, hf, fun x => ⟨fun hx => ?_, fun hx => (hA x).1 hx⟩⟩
    have := hle x
    have hne : f x ≠ 1 := fun h1 => hx ((hA x).2 h1)
    omega

/-- `UP_{≤ k} = RC_{{1, ..., k}}` (Section 2). -/
theorem UPleConst_eq_RC {α : Type} (enc : α ↪ List Bool) (k : ℕ) :
    UPleConst enc k = RC enc (Set.Icc 1 k) := by
  ext L
  simp [UPleConst, UPle, RC, Set.mem_Icc]

/-- `UP_{≤ O(1)} = ⋃_{k ∈ ℕ⁺} UP_{≤ k}` (Section 2). -/
theorem UPleBigOConst_eq_iUnion {α : Type} (enc : α ↪ List Bool) :
    UPleBigOConst enc = ⋃ (k : ℕ) (_ : 0 < k), UPleConst enc k := by
  ext L
  simp only [UPleBigOConst, UPleClass, Set.mem_iUnion, mem_bigO_iff]
  constructor
  · rintro ⟨f, ⟨⟨c, hc, n₀, hn₀, hf⟩, hf1⟩, hL⟩
    let K : ℕ := max c (Finset.sup (Finset.range n₀) fun n => ⌈f n⌉₊) + 1
    refine ⟨K, Nat.succ_pos _, ?_⟩
    rw [UPleConst, UPle]
    obtain ⟨g, hg, hgx⟩ := hL
    refine ⟨g, hg, fun x => ⟨(hgx x).1, fun hx => ⟨(hgx x).2 hx |>.1, ?_⟩⟩⟩
    have hle : (g x : ℝ) ≤ f (enc x).length := (hgx x).2 hx |>.2
    have hK : f (enc x).length ≤ K := by
      by_cases hn : n₀ ≤ (enc x).length
      · have := hf _ hn
        have hcK : (c : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_left _ _) (Nat.le_succ _)
        linarith
      · push Not at hn
        have hmem : (enc x).length ∈ Finset.range n₀ := Finset.mem_range.2 hn
        have hsup : ⌈f (enc x).length⌉₊ ≤ Finset.sup (Finset.range n₀) (fun n => ⌈f n⌉₊) :=
          Finset.le_sup (f := fun n => ⌈f n⌉₊) hmem
        have hle1 : f (enc x).length ≤ ⌈f (enc x).length⌉₊ := Nat.le_ceil _
        have hle2 : (⌈f (enc x).length⌉₊ : ℝ) ≤ K := by
          exact_mod_cast (hsup.trans (le_max_right _ _)).trans (Nat.le_succ _)
        exact hle1.trans hle2
    exact_mod_cast hle.trans hK
  · rintro ⟨k, hk, hL⟩
    refine ⟨fun _ => (k : ℝ), ⟨⟨k, hk, 1, Nat.one_pos, fun _ _ => by simp⟩,
      fun _ => by dsimp; exact_mod_cast hk⟩, ?_⟩
    rwa [UPleConst, UPle_eq_UPleReal] at hL

/-- `FewP = ⋃_{p : Polynomial ℕ} UP_{≤ p}` (Section 2). -/
theorem FewP_eq_UPle_poly {α : Type} (enc : α ↪ List Bool) :
    FewP enc = ⋃ p : Polynomial ℕ, UPle enc (fun n => p.eval n) := by
  ext L
  simp only [FewP, Set.mem_ofPred_eq, Set.mem_iUnion, UPle]
  constructor
  · rintro ⟨f, hf, p, hle, hA⟩
    refine ⟨p, f, hf, fun x => ⟨fun hx => ?_, fun hx => ⟨?_, hle x⟩⟩⟩
    · by_contra hne
      exact hx ((hA x).2 (Nat.pos_of_ne_zero hne))
    · exact (hA x).1 hx
  · rintro ⟨p, f, hf, h⟩
    refine ⟨f, hf, p, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ L
      · exact (h x).2 hx |>.2
      · rw [(h x).1 hx]; exact Nat.zero_le _
    · refine ⟨fun hx => (h x).2 hx |>.1, fun hpos => ?_⟩
      by_contra hx
      have := (h x).1 hx
      omega

/-- The prime numbers `PRIMES ⊆ ℕ⁺` (Section 2). -/
@[expose] def PRIMES : Set ℕ := {p : ℕ | p.Prime}

/-- The composite numbers `COMPOSITES ⊆ ℕ⁺` (Section 2). -/
@[expose] def COMPOSITES : Set ℕ := {n : ℕ | ∃ d, 1 < d ∧ d < n ∧ d ∣ n}

lemma primes_pos {p : ℕ} (hp : p ∈ PRIMES) : 0 < p := hp.pos

lemma composites_pos {n : ℕ} (hn : n ∈ COMPOSITES) : 0 < n := by
  rcases hn with ⟨d, hd1, hdn, _⟩
  omega

/-- `NP ⊆ RC_{COMPOSITES}` (Section 4): clone every accepting path into 4 paths. -/
theorem NP_subset_RC_composites {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ RC enc COMPOSITES := by
  intro L hL
  rw [mem_NP_iff_exists_SharpP] at hL
  obtain ⟨f, hf, h⟩ := hL
  refine ⟨4 * f, SharpP.mul_mem (SharpP.natCast_mem 4) hf, fun x => ?_⟩
  constructor
  · intro hx
    have hf0 : f x = 0 := by
      by_contra hne
      exact hx ((h x).2 (Nat.pos_of_ne_zero hne))
    simp [hf0]
  · intro hx
    have hf1 : 1 ≤ f x := (h x).1 hx
    refine ⟨2, by decide, by simp; omega, ⟨2 * f x, by simp; ring⟩⟩

/-- P-printability of a set `S ⊆ ℕ⁺` (Section 2): there is a polynomial-time function on unary `1^n`
printing a list of all elements of `S` of binary length at most `n` (encoded via `encNat`). -/
@[expose] def PPrintable (S : Set ℕ) : Prop :=
  (∀ m ∈ S, 0 < m) ∧
    ∃ enum : ℕ → List ℕ, ComputableInPolyTime enum encUnary (encList encNat) ∧
      ∀ n m, m ∈ enum n ↔ m ∈ S ∧ m.size ≤ n

lemma pPrintable_subset_pos {S : Set ℕ} (hS : PPrintable S) {m : ℕ} (hm : m ∈ S) : 0 < m :=
  hS.1 m hm

/-! ### Nongappiness predicates (Definitions 2.2, 2.4, 4.6, 4.8, 4.18) -/

/-- Definition 2.2: `S ⊆ ℕ⁺` is `nongappy_value` if `S` is nonempty and consecutive gaps in value
are bounded by a multiplicative constant `k > 0`. -/
@[expose] def IsNongappyValue (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
    ∃ k : ℝ, 0 < k ∧ ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ (m' : ℝ) / m ≤ k

/-- Proposition 2.3: `S` is `nongappy_value` iff `S` is nonempty and consecutive gaps in binary
length are bounded by an additive constant `k > 0`. -/
theorem isNongappyValue_iff_length_gap {S : Set ℕ} :
    IsNongappyValue S ↔ S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ m'.size ≤ m.size + k := by
  constructor
  · rintro ⟨hne, hpos, k, hk, hgap⟩
    obtain ⟨d, hd⟩ := exists_nat_gt k
    refine ⟨hne, hpos, d + 1, Nat.succ_pos d, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hratio⟩ := hgap m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hpos m hm
    have hm'_le : (m' : ℝ) ≤ k * m := (div_le_iff₀ hm_pos).1 hratio
    have hm'_nat : m' ≤ d * m := by
      have : (m' : ℝ) ≤ (d : ℝ) * m := hm'_le.trans (mul_le_mul_of_nonneg_right hd.le hm_pos.le)
      exact_mod_cast this
    refine ⟨m', hm', hmm', Nat.size_le.2 ?_⟩
    calc m' ≤ d * m := hm'_nat
      _ < 2 ^ (d + 1) * 2 ^ m.size := by
        have hd_pow : d < 2 ^ (d + 1) :=
          (Nat.lt_succ_self d).trans (Nat.lt_two_pow_self (n := d + 1))
        exact Nat.mul_lt_mul_of_lt_of_lt hd_pow (Nat.lt_size_self m)
      _ = 2 ^ (m.size + (d + 1)) := by rw [← pow_add, add_comm]
  · rintro ⟨hne, hpos, k, hk, hgap⟩
    refine ⟨hne, hpos, (2 ^ (k + 1) : ℝ), by positivity, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := hgap m hm
    refine ⟨m', hm', hmm', ?_⟩
    have hm_pos : 0 < m := hpos m hm
    have hm_size_pos : 1 ≤ m.size := Nat.size_pos.2 hm_pos
    have hlo : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.1 (Nat.sub_lt hm_size_pos Nat.one_pos)
    have hhi : m' < 2 ^ m'.size := Nat.lt_size_self m'
    have hm'_lt : m' < 2 ^ (k + 1) * m := by
      calc m' < 2 ^ m'.size := hhi
        _ ≤ 2 ^ (m.size + k) := Nat.pow_le_pow_right (by decide) hlen
        _ = 2 ^ (k + 1) * 2 ^ (m.size - 1) := by
          rw [← pow_add]
          congr 1
          omega
        _ ≤ 2 ^ (k + 1) * m := Nat.mul_le_mul_left _ hlo
    have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    exact (div_le_iff₀ hm_pos_r).2 (by exact_mod_cast hm'_lt.le)

/-- Definition 2.4: `S ⊆ ℕ⁺` is `(n + O(1))`-nongappy. -/
@[expose] def IsAddConstNongappy (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
    ∃ f ∈ BigO (fun _ => (1 : ℝ)), ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ (m'.size : ℝ) ≤ m.size + f m.size

/-- Proposition 2.5: `S` is `(n + O(1))`-nongappy iff `S` is `nongappy_value`. -/
theorem isAddConstNongappy_iff_isNongappyValue {S : Set ℕ} :
    IsAddConstNongappy S ↔ IsNongappyValue S := by
  rw [isNongappyValue_iff_length_gap]
  constructor
  · rintro ⟨hne, hpos, f, ⟨c, hc, n₀, hn₀, hf⟩, hgap⟩
    let K : ℕ := max c (Finset.sup (Finset.range n₀) fun n => ⌈f n⌉₊) + 1
    refine ⟨hne, hpos, K, Nat.succ_pos _, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := hgap m hm
    refine ⟨m', hm', hmm', ?_⟩
    have hf_le : f m.size ≤ K := by
      by_cases hmn : n₀ ≤ m.size
      · have := hf m.size hmn
        have hcK : (c : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_left _ _) (Nat.le_succ _)
        linarith
      · push Not at hmn
        have hmem : m.size ∈ Finset.range n₀ := Finset.mem_range.2 hmn
        have hsup := Finset.le_sup (f := fun n => ⌈f n⌉₊) hmem
        have h1 : f m.size ≤ ⌈f m.size⌉₊ := Nat.le_ceil _
        have h2 : (⌈f m.size⌉₊ : ℝ) ≤ K := by
          exact_mod_cast (hsup.trans (le_max_right _ _)).trans (Nat.le_succ _)
        exact h1.trans h2
    exact_mod_cast hlen.trans (add_le_add_right hf_le _)
  · rintro ⟨hne, hpos, k, hk, hgap⟩
    refine ⟨hne, hpos, fun _ => (k : ℝ), ⟨k, hk, 1, Nat.one_pos, fun _ _ => by simp⟩,
      fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := hgap m hm
    exact ⟨m', hm', hmm', by dsimp; exact_mod_cast hlen⟩

/-- Definition 4.6: `S ⊆ ℕ⁺` is `F`-nongappy for `F : ℝ → ℝ`. -/
@[expose] def IsNongappy (F : ℝ → ℝ) (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
    ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ (m'.size : ℝ) ≤ F (m.size : ℝ)

/-- Definition 4.8: `S ⊆ ℕ⁺` is `O(n)`-nongappy. -/
@[expose] def IsLinearNongappy (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
    ∃ f ∈ BigO (fun n => (n : ℝ)), ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ (m'.size : ℝ) ≤ f m.size

/-- Proposition 4.9: `S` is `O(n)`-nongappy iff there exists `k ∈ ℕ⁺` such that `S` is
`k n`-nongappy. -/
theorem isLinearNongappy_iff_exists_mul {S : Set ℕ} :
    IsLinearNongappy S ↔ ∃ k : ℕ, 0 < k ∧ IsNongappy (fun t => (k : ℝ) * t) S := by
  constructor
  · rintro ⟨hne, hpos, f, ⟨c, hc, n₀, hn₀, hf⟩, hgap⟩
    let K : ℕ := max c (Finset.sup (Finset.range n₀) fun n => ⌈f n⌉₊) + 1
    refine ⟨K, Nat.succ_pos _, hne, hpos, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := hgap m hm
    refine ⟨m', hm', hmm', hlen.trans ?_⟩
    have hm1 : 1 ≤ m.size := Nat.size_pos.2 (hpos m hm)
    by_cases hmn : n₀ ≤ m.size
    · have := hf m.size hmn
      have hcK : (c : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_left _ _) (Nat.le_succ _)
      exact this.trans (mul_le_mul_of_nonneg_right hcK (Nat.cast_nonneg _))
    · push Not at hmn
      have hmem : m.size ∈ Finset.range n₀ := Finset.mem_range.2 hmn
      have hsup := Finset.le_sup (f := fun n => ⌈f n⌉₊) hmem
      have h1 : f m.size ≤ ⌈f m.size⌉₊ := Nat.le_ceil _
      have h2 : (⌈f m.size⌉₊ : ℝ) ≤ K := by
        exact_mod_cast (hsup.trans (le_max_right _ _)).trans (Nat.le_succ _)
      have h3 : (K : ℝ) ≤ (K : ℝ) * m.size := by
        have : (1 : ℝ) ≤ m.size := by exact_mod_cast hm1
        nlinarith
      exact h1.trans (h2.trans h3)
  · rintro ⟨k, hk, hne, hpos, hgap⟩
    refine ⟨hne, hpos, fun n => (k : ℝ) * n, ⟨k, hk, 1, Nat.one_pos, fun _ _ => le_rfl⟩, hgap⟩

/-- Definition 4.18 (1): `S ⊆ ℕ⁺` is `O(n log n)`-nongappy. -/
@[expose] def IsNLogNNongappy (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
    ∃ f ∈ BigO (fun n => (n : ℝ) * log2p n),
      ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ (m'.size : ℝ) ≤ f m.size

/-- Definition 4.18 (2): `S ⊆ ℕ⁺` is `n^{(log n)^{O(1)}}`-nongappy. -/
@[expose] def IsPolyLogExpNongappy (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ m ∈ S, 0 < m) ∧
    ∃ f ∈ BigO (fun _ => (1 : ℝ)),
      ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧
        (m'.size : ℝ) ≤ (m.size : ℝ) ^ (log2p m.size) ^ (f m.size)

/-! ### Mersenne primes and the Lenstra–Pomerance–Wagstaff Conjecture -/

/-- The set of Mersenne primes `2^k - 1` (Section 4). -/
@[expose] def MersennePRIMES : Set ℕ := {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = mersenne k}

lemma mem_MersennePRIMES_iff {p : ℕ} :
    p ∈ MersennePRIMES ↔ p.Prime ∧ ∃ k : ℕ, p = mersenne k :=
  Iff.rfl

lemma mersennePRIMES_subset_PRIMES : MersennePRIMES ⊆ PRIMES :=
  fun _ hp => hp.1

/-- The Mersenne prime counting function `μ(n)` (Section 4): number of Mersenne primes of binary
length at most `n`. -/
@[expose] noncomputable def mersenneCounting (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => (mersenne k).Prime).card

lemma mersenneCounting_eq (n : ℕ) :
    mersenneCounting n = ((Finset.range (n + 1)).filter fun k => (mersenne k).Prime).card :=
  rfl

/-- The Lenstra–Pomerance–Wagstaff Conjecture (Section 4): there are infinitely many Mersenne
primes, and `μ(n)` is asymptotic to `e^γ * log₂(n)`, where `γ` is the Euler–Mascheroni
constant. -/
@[expose] def LenstraPomeranceWagstaffConjecture : Prop :=
  MersennePRIMES.Infinite ∧
    Tendsto (fun n : ℕ =>
      (mersenneCounting n : ℝ) / (Real.exp Real.eulerMascheroniConstant * log2p n))
      atTop (𝓝 1)

end Papers.lipics_mfcs_2022_57

