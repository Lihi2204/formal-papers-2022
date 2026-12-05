module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2210_12982.FrobeniusCF
public import Papers.arxiv_2210_12982.PeriodicCF

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Markoff Tree Paths, Convergent Limits, and the Purely Periodic Quadratic Spectrum

Section 4, Part I of Markus Perling, *Unfocused notes on the Markoff equation
and T-Singularities* (`arXiv:2210.12982v1`), in `namespace Papers.arxiv_2210_12982`.

## Source correspondence
- Lines 929–966: `InfPath.const`, `InfPath.prepend`, `InfPath.LexLt`,
  `InfPath.eventuallyConstOfNonempty_surjective`, `cardinal_infPath`, `quotient_strictAnti_lex`,
  `tendsto_fib_odd_div`, `tendsto_pell_div`, `markoff_quotient_bounds`, `markoff_slope_bounds`.
- Lines 970–1191: `infFrobeniusSeq`,
  `pathLimit`, `convs_pathLimit_convIdx`, `limitsexist`, `irrational_pathLimit`,
  `pathLimit_bounds`, `pathLimit_strictAnti_lex`, `quadraticspectrum1`, `quadPeriod_zipWith_add`.

## Formalization Notes
- `arXiv:2210.12982v1`, Proposition 4.4(ii) (`\label{firstoffprop}`, line 1013): for `p = R^n\bar L`
  (`n ≥ 1`), the odd-indexed formula uses `(P_{2n+1}, P_{2n-1}, P_{2n-3})`, whereas `(P_{2n-1},
  P_{2n+1}, 2)` has `r_g = P_{2n}, s_g = P_{2n-1}` (`firstoffprop_ii`); at `n = 2`, `pathLimit p =
  (111 + √7565) / 82 ≠ (97 + √7565) / 32` (`firstoffprop_ii_paper_counterexample`).
-/

public section
open Filter Topology
namespace Papers.arxiv_2210_12982

/-! ### 1. Infinite Tree Paths, Cardinality, and Lexicographic Order -/

namespace InfPath
/-- Constant infinite path repeating `d : TreeDir`. -/
def const (d : TreeDir) : InfPath := fun _ ↦ d
@[simp] theorem const_apply (d : TreeDir) (k : ℕ) : const d k = d := by rfl
/-- Prepend a finite path `p : TreePath` onto an infinite path `q : InfPath`. -/
def prepend (p : TreePath) (q : InfPath) : InfPath :=
  fun k ↦ if h : k < p.length then p[k] else q (k - p.length)
@[simp] theorem prepend_nil (q : InfPath) : prepend [] q = q := by ext k; simp [prepend]
/-- On indices `k < p.length`, `prepend p q` agrees with `p[k]`. -/
theorem prepend_lt {p : TreePath} {q : InfPath} {k : ℕ} (hk : k < p.length) :
    prepend p q k = p[k] := by simp [prepend, hk]
/-- On indices `p.length ≤ k`, `prepend p q` shifts into `q`. -/
theorem prepend_ge {p : TreePath} {q : InfPath} {k : ℕ} (hk : p.length ≤ k) :
    prepend p q k = q (k - p.length) := by simp [prepend, Nat.not_lt.mpr hk]
@[simp] theorem prepend_const (p : TreePath) (d : TreeDir) :
    prepend p (const d) = repeatTail p d := by
  ext k; by_cases hk : k < p.length; · rw [prepend_lt hk, repeatTail_lt hk]
  rw [prepend_ge (Nat.le_of_not_lt hk), const_apply, repeatTail_ge (Nat.le_of_not_lt hk)]
private lemma prefixPath_eq_map (p : InfPath) (k : ℕ) : p.prefixPath k = (List.range k).map p := rfl
@[simp] theorem prefixPath_length (p : InfPath) (k : ℕ) : (p.prefixPath k).length = k := by
  simp [prefixPath_eq_map]
/-- Entry `(p.prefixPath k)[i]` equals `p i` for `i < k`. -/
theorem getElem_prefixPath (p : InfPath) {k i : ℕ} (hi : i < (p.prefixPath k).length) :
    (p.prefixPath k)[i] = p i := by simp [prefixPath_eq_map]
/-- Equality of `prefixPath k` is equivalent to agreement on all `i < k`. -/
theorem prefixPath_eq_iff (p q : InfPath) (k : ℕ) :
    p.prefixPath k = q.prefixPath k ↔ ∀ i < k, p i = q i :=
  ⟨fun h i hi ↦ Option.some.inj (by simpa only [prefixPath_eq_map, List.getElem?_map,
      List.getElem?_range, hi, Option.map_some] using congrArg (·[i]?) h),
   fun h ↦ List.ext_getElem (by simp) fun i hi _ ↦ by
      rw [getElem_prefixPath, getElem_prefixPath, h i (by simpa using hi)]⟩
@[simp] theorem prefixPath_const (d : TreeDir) (k : ℕ) :
    (const d).prefixPath k = List.replicate k d :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [getElem_prefixPath]
/-- Prefix of length `p.length + m` of `prepend p q` equals `p ++ q.prefixPath m`. -/
theorem prefixPath_prepend_add (p : TreePath) (q : InfPath) (m : ℕ) :
    (prepend p q).prefixPath (p.length + m) = p ++ q.prefixPath m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; rw [getElem_prefixPath]
  by_cases hlt : i < p.length; · rw [prepend_lt hlt, List.getElem_append_left hlt]
  rw [prepend_ge (Nat.le_of_not_lt hlt), List.getElem_append_right (Nat.le_of_not_lt hlt),
    getElem_prefixPath]
/-- Prefix of length `p.length + m` of `repeatTail p d` equals `p ++ List.replicate m d`. -/
theorem prefixPath_repeatTail_add (p : TreePath) (d : TreeDir) (m : ℕ) :
    (repeatTail p d).prefixPath (p.length + m) = p ++ List.replicate m d := by
  rw [← prepend_const, prefixPath_prepend_add, prefixPath_const]
/-- Explicit surjection from nonempty finite tree paths onto eventually constant infinite paths. -/
theorem eventuallyConstOfNonempty_surjective : Function.Surjective eventuallyConstOfNonempty :=
  fun ⟨_, q, d, h⟩ ↦ ⟨⟨q ++ [d], List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil d [])⟩,
    Subtype.ext (by subst h; change repeatTail (q ++ [d]).dropLast ((q ++ [d]).getLast _) = _
                    simp)⟩
/-- Strict lexicographic order on infinite binary tree paths (`L < R` at first divergence). -/
def LexLt (p q : InfPath) : Prop := ∃ k : ℕ, p.prefixPath k = q.prefixPath k ∧ p k < q k
/-- Explicit divergence characterization of `LexLt`. -/
theorem lexLt_iff (p q : InfPath) :
    LexLt p q ↔ ∃ k : ℕ, (∀ i < k, p i = q i) ∧ p k = .L ∧ q k = .R := by
  simp only [LexLt, prefixPath_eq_iff, TreeDir.lt_iff]
/-- Irreflexivity of `LexLt`. -/
theorem lexLt_irrefl (p : InfPath) : ¬ LexLt p p := fun ⟨_, _, hk⟩ ↦ lt_irrefl _ hk
/-- Trichotomy of `LexLt` on `InfPath`. -/
theorem lexLt_trichotomy (p q : InfPath) : LexLt p q ∨ p = q ∨ LexLt q p := by
  by_cases hpq : p = q; · exact Or.inr (Or.inl hpq)
  classical have hex : ∃ k : ℕ, p k ≠ q k := Function.ne_iff.mp hpq; let k := Nat.find hex
  have hpref := (prefixPath_eq_iff p q k).mpr fun i hi ↦ not_ne_iff.mp (Nat.find_min hex hi)
  exact (lt_trichotomy (p k) (q k)).imp (⟨k, hpref, ·⟩) fun h ↦
    h.elim (fun heq ↦ absurd heq (Nat.find_spec hex)) (Or.inr ⟨k, hpref.symm, ·⟩)
end InfPath
/-- `InfPath` has continuum cardinality `𝔠` and the same cardinality as `ℝ`. -/
theorem cardinal_infPath :
    Cardinal.mk InfPath = Cardinal.continuum ∧ Cardinal.mk InfPath = Cardinal.mk ℝ := by
  have hc : Cardinal.mk InfPath = Cardinal.continuum := by
    rw [Cardinal.mk_congr (Equiv.arrowCongr (Equiv.refl ℕ) TreeDir.equivBool), Cardinal.mk_arrow,
      Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.two_power_aleph0]
  exact ⟨hc, hc.trans Cardinal.mk_real.symm⟩

/-! ### 2. Levelwise Quotient Ordering, Outer-Branch Limits, and Spectrum Bounds -/

/-- Strict anti-monotonicity of `(markoffAt p).g / (markoffAt p).rG` across level `n`. -/
theorem quotient_strictAnti_lex {p q : TreePath} (hlen : p.length = q.length)
    (hlex : List.Lex (· < ·) p q) :
    ((markoffAt q).g : ℝ) / (markoffAt q).rG < ((markoffAt p).g : ℝ) / (markoffAt p).rG := by
  obtain ⟨hp_pos, hlt, -⟩ := slope_strictMono_lex hlen hlex
  simpa [one_div_div] using one_div_lt_one_div_of_lt (by exact_mod_cast hp_pos)
    (by exact_mod_cast hlt : ((markoffAt p).rG : ℝ) / _ < ((markoffAt q).rG : ℝ) / _)
private lemma lex_replicate_L_of_ne : ∀ {p : TreePath}, p ≠ List.replicate p.length .L →
    List.Lex (· < ·) (List.replicate p.length .L) p
  | [], h => absurd rfl h | .R :: _, _ => .rel TreeDir.L_lt_R
  | .L :: p, h => .cons (lex_replicate_L_of_ne fun hp ↦ h (by simp [List.replicate_succ, ← hp]))
private lemma lex_replicate_R_of_ne : ∀ {p : TreePath}, p ≠ List.replicate p.length .R →
    List.Lex (· < ·) p (List.replicate p.length .R)
  | [], h => absurd rfl h | .L :: _, _ => .rel TreeDir.L_lt_R
  | .R :: p, h => .cons (lex_replicate_R_of_ne fun hp ↦ h (by simp [List.replicate_succ, ← hp]))
/-- Extremal Fibonacci and Pell quotient bounds across level `n` (`p.length = n`). -/
theorem quotient_bounds_of_length {p : TreePath} {n : ℕ} (hn : p.length = n) :
    (pell (2 * n + 3) : ℝ) / pell (2 * n + 2) ≤ ((markoffAt p).g : ℝ) / (markoffAt p).rG ∧
      ((markoffAt p).g : ℝ) / (markoffAt p).rG ≤
        (Nat.fib (2 * n + 5) : ℝ) / Nat.fib (2 * n + 3) := by
  have hL : ((markoffAt (List.replicate n .L)).g : ℝ) / (markoffAt (List.replicate n .L)).rG =
      (Nat.fib (2 * n + 5) : ℝ) / Nat.fib (2 * n + 3) := by
    rw [(markoffAt_replicate_L n).2.1, (markoffAt_replicate_L_weights n).2.1]; push_cast; rfl
  have hR : ((markoffAt (List.replicate n .R)).g : ℝ) / (markoffAt (List.replicate n .R)).rG =
      (pell (2 * n + 3) : ℝ) / pell (2 * n + 2) := by
    rw [(markoffAt_replicate_R n).2.1, (markoffAt_replicate_R_weights n).2.1]; push_cast; rfl
  exact ⟨if hpR : p = List.replicate n .R then hpR ▸ hR.ge else hR ▸
      (quotient_strictAnti_lex (by simp [hn]) (hn ▸ lex_replicate_R_of_ne (hn ▸ hpR))).le,
    if hpL : p = List.replicate n .L then hpL ▸ hL.le else hL ▸
      (quotient_strictAnti_lex (by simp [hn]) (hn ▸ lex_replicate_L_of_ne (hn ▸ hpL))).le⟩
/-- Golden-ratio periodic value `purePeriodicVal [1] = (1 + √5) / 2`. -/
theorem purePeriodicVal_one : purePeriodicVal [1] = (1 + √5) / 2 := by
  have h := purePeriodicVal_eq_sqrt (p := [1]) (by simp) (by simp); norm_num at h; linarith
/-- Silver-ratio periodic value `purePeriodicVal [2] = 1 + √2`. -/
theorem purePeriodicVal_two : purePeriodicVal [2] = 1 + √2 := by
  have h := purePeriodicVal_eq_sqrt (p := [2]) (by simp) (by simp); norm_num at h
  rw [h, show √(8 : ℝ) = 2 * √2 by rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]; ring
/-- Interior Frobenius word `S(μ, ν)` at the Stern-Brocot midpoint `(μ, ν) = (sbAt q).mid`. -/
abbrev frobeniusSAt (q : TreePath) : List ℕ := frobeniusS (sbAt q).mid.1 (sbAt q).mid.2
private abbrev frobeniusCFAt (q : TreePath) : List ℕ := frobeniusCF (sbAt q).mid.1 (sbAt q).mid.2
private lemma cfNat_frobeniusCF_at (q : TreePath) :
    cfNat (frobeniusCFAt q) = ((markoffAt q).g : ℚ) / (markoffAt q).rG := by
  have h := cfNat_frobeniusCF (markoffAt q); dsimp only at h; rwa [pathOfTriple_markoffAt] at h
private lemma cfNat_frobeniusCF_real (q : TreePath) :
    (cfNat (frobeniusCFAt q) : ℝ) = ((markoffAt q).g : ℝ) / (markoffAt q).rG := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (cfNat_frobeniusCF_at q); push_cast at h; exact h
private lemma cfNat_two_cons {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    cfNat (2 :: l) = 1 + cfNat (1 :: l) := by
  cases l with | nil => norm_num [cfNat_def] | cons b bs =>
    have hbs : ∀ x ∈ bs, 0 < x := fun x hx ↦ hl x (List.mem_cons_of_mem b hx)
    rw [cfNat_cons_cons_of_pos 2 (hl b List.mem_cons_self) hbs,
      cfNat_cons_cons_of_pos 1 (hl b List.mem_cons_self) hbs]; push_cast; ring
private lemma flatten_replicate_singleton (a : ℕ) :
    ∀ k : ℕ, (List.replicate k [a]).flatten = List.replicate k a
  | 0 => rfl | k + 1 => by simp [List.replicate_succ, flatten_replicate_singleton a k]
/-- Continued-fraction identities `[2, 1_{2n}, 2] = [2, 1_{2n+2}] = F_{2n+5} / F_{2n+3}`. -/
theorem cfNat_fib_branch (n : ℕ) :
    cfNat ([2] ++ List.replicate (2 * n) 1 ++ [2]) =
      (Nat.fib (2 * n + 5) : ℚ) / Nat.fib (2 * n + 3) ∧
    cfNat ([2] ++ List.replicate (2 * (n + 1)) 1) =
      (Nat.fib (2 * n + 5) : ℚ) / Nat.fib (2 * n + 3) := by
  have hcf := cfNat_frobeniusCF_at (List.replicate n .L)
  rw [frobeniusCFAt, sbAt_replicate_L, frobeniusCF_def, frobeniusS_one_right, Nat.add_sub_cancel,
    (markoffAt_replicate_L n).2.1, (markoffAt_replicate_L_weights n).2.1] at hcf
  push_cast at hcf; refine ⟨hcf, ?_⟩
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_add, ← List.append_assoc,
    show List.replicate 2 (1 : ℕ) = [1, 1] from rfl, cfNat_append_one, hcf]
/-- Continued-fraction identity `[2_{2n+2}] = P_{2n+3} / P_{2n+2}` on the Pell branch. -/
theorem cfNat_pell_branch (n : ℕ) :
    cfNat (List.replicate (2 * n + 2) 2) = (pell (2 * n + 3) : ℚ) / pell (2 * n + 2) := by
  have hcf := cfNat_frobeniusCF_at (List.replicate n .R)
  rw [frobeniusCFAt, sbAt_replicate_R, frobeniusCF_one_left (by omega : 0 < n + 1),
    show 2 * (n + 1) = 2 * n + 2 by omega, (markoffAt_replicate_R n).2.1,
    (markoffAt_replicate_R_weights n).2.1] at hcf; simpa using hcf
/-- Strict monotonicity of the odd-index Fibonacci quotients `F_{2n+3} / F_{2n+1}`. -/
theorem strictMono_fib_odd_div :
    StrictMono (fun n : ℕ ↦ (Nat.fib (2 * n + 3) : ℝ) / Nat.fib (2 * n + 1)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hc := (markoffAt (List.replicate n .L)).cofactor_g_rF_sub_f_rG
    rw [(markoffAt_replicate_L n).2.1, (markoffAt_replicate_L n).2.2,
      (markoffAt_replicate_L_weights n).2.1, (markoffAt_replicate_L_weights n).2.2.1,
      (markoffAt_replicate_L n).1] at hc
    rw [show 2 * (n + 1) + 3 = 2 * n + 5 by omega, show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      div_lt_div_iff₀ (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
        (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))]
    linarith [show (Nat.fib (2 * n + 5) : ℝ) * Nat.fib (2 * n + 1) -
      (Nat.fib (2 * n + 3) : ℝ) * Nat.fib (2 * n + 3) = 1 by exact_mod_cast hc]
/-- Convergence `F_{2n+3} / F_{2n+1} → (3 + √5) / 2` along the Fibonacci branch. -/
theorem tendsto_fib_odd_div :
    Tendsto (fun n : ℕ ↦ (Nat.fib (2 * n + 3) : ℝ) / Nat.fib (2 * n + 1))
      atTop (𝓝 ((3 + √5) / 2)) := by
  have hm : StrictMono (fun m : ℕ ↦ 2 * m + 2) := fun _ _ h ↦ by dsimp; omega
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).add <| (tendsto_cfReal_replicate_append (p := [1])
    (v := []) (by simp) (by simp) (by simp)).comp hm.tendsto_atTop
  rw [purePeriodicVal_one, show (1 : ℝ) + (1 + √5) / 2 = (3 + √5) / 2 by ring] at h1
  refine (tendsto_add_atTop_iff_nat 1).mp (h1.congr fun m ↦ ?_); dsimp [Function.comp_apply]
  rw [List.append_nil, flatten_replicate_singleton, List.replicate_succ, ← Rat.cast_one,
    ← Rat.cast_add, ← cfNat_two_cons (fun _ hx ↦ by rw [List.eq_of_mem_replicate hx]; omega)]
  have h := congrArg (Rat.cast : ℚ → ℝ) (cfNat_fib_branch m).2; push_cast at h
  simpa [Nat.mul_add] using h
private lemma pell_pos_of_pos : ∀ {k : ℕ}, 0 < k → 0 < pell k
  | 1, _ => by decide
  | k + 2, _ => by rw [pell_add_two]; have := pell_pos_of_pos (by omega : 0 < k + 1); omega
/-- Strict anti-monotonicity of the Pell branch quotients `P_{2n+3} / P_{2n+2}`. -/
theorem strictAnti_pell_odd_div_even :
    StrictAnti (fun n : ℕ ↦ (pell (2 * n + 3) : ℝ) / pell (2 * n + 2)) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hc := (markoffAt (List.replicate (n + 1) .R)).cofactor_e_rG_sub_g_rE
    rw [(markoffAt_replicate_R (n + 1)).1, (markoffAt_replicate_R (n + 1)).2.1,
      (markoffAt_replicate_R (n + 1)).2.2, (markoffAt_replicate_R_weights (n + 1)).1,
      (markoffAt_replicate_R_weights (n + 1)).2.1] at hc
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (pell_pos_of_pos (by omega)))
      (Nat.cast_pos.mpr (pell_pos_of_pos (by omega))),
      show 2 * n + 3 = 2 * (n + 1) + 1 by omega, show 2 * n + 2 = 2 * (n + 1) by omega]
    linarith [show (pell (2 * (n + 1) + 1) : ℝ) * pell (2 * (n + 1) + 2) -
      (pell (2 * (n + 1) + 3) : ℝ) * pell (2 * (n + 1)) = 2 by exact_mod_cast hc]
/-- Convergence `P_{2n+3} / P_{2n+2} → 1 + √2` along the Pell branch. -/
theorem tendsto_pell_div :
    Tendsto (fun n : ℕ ↦ (pell (2 * n + 3) : ℝ) / pell (2 * n + 2)) atTop (𝓝 (1 + √2)) := by
  have hm : StrictMono (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp; omega
  have h2 := (tendsto_cfReal_replicate_append (p := [2]) (v := []) (by simp) (by simp)
    (by simp)).comp hm.tendsto_atTop
  rw [purePeriodicVal_two] at h2; refine h2.congr fun m ↦ ?_; dsimp [Function.comp_apply]
  rw [List.append_nil, flatten_replicate_singleton]
  have h := congrArg (Rat.cast : ℚ → ℝ) (cfNat_pell_branch m); push_cast at h; exact h
/-- Strict spectrum enclosure `1 + √2 < g / r_g < (3 + √5) / 2` for every regular Markoff triple. -/
theorem markoff_quotient_bounds (T : RegularMarkoffTriple) :
    1 + √2 < (T.g : ℝ) / T.rG ∧ (T.g : ℝ) / T.rG < (3 + √5) / 2 := by
  let p := pathOfTriple T; let n := p.length
  obtain ⟨hlo_n, hhi_n⟩ := quotient_bounds_of_length (p := p) (n := n) rfl
  rw [markoffAt_pathOfTriple] at hlo_n hhi_n
  have hfib_le := ge_of_tendsto tendsto_fib_odd_div
    (eventually_atTop.mpr ⟨n + 2, fun _ hm ↦ strictMono_fib_odd_div.monotone hm⟩)
  have hfib_lt : (Nat.fib (2 * n + 5) : ℝ) / Nat.fib (2 * n + 3) <
      (Nat.fib (2 * (n + 2) + 3) : ℝ) / Nat.fib (2 * (n + 2) + 1) := by
    simpa [Nat.mul_add] using strictMono_fib_odd_div (Nat.lt_succ_self (n + 1))
  have hpell_ge := le_of_tendsto tendsto_pell_div
    (eventually_atTop.mpr ⟨n + 1, fun _ hm ↦ strictAnti_pell_odd_div_even.antitone hm⟩)
  exact ⟨hpell_ge.trans_lt ((strictAnti_pell_odd_div_even (Nat.lt_succ_self n)).trans_le hlo_n),
    hhi_n.trans_lt (hfib_lt.trans_le hfib_le)⟩
/-- Strict slope enclosure `(3 - √5) / 2 < r_g / g < √2 - 1` for every regular Markoff triple. -/
theorem markoff_slope_bounds (T : RegularMarkoffTriple) :
    (3 - √5) / 2 < (T.rG : ℝ) / T.g ∧ (T.rG : ℝ) / T.g < √2 - 1 := by
  obtain ⟨hlo, hhi⟩ := markoff_quotient_bounds T; have hp12 : 0 < 1 + √(2 : ℝ) := by positivity
  have h1 : ((T.g : ℝ) / T.rG)⁻¹ = (T.rG : ℝ) / T.g := inv_div _ _
  have hc2 : (1 + √(2 : ℝ))⁻¹ = √2 - 1 := inv_eq_of_mul_eq_one_right <| by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hc5 : (((3 + √(5 : ℝ)) / 2))⁻¹ = (3 - √5) / 2 := inv_eq_of_mul_eq_one_right <| by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  exact ⟨hc5 ▸ h1 ▸ inv_strictAnti₀ (hp12.trans hlo) hhi, hc2 ▸ h1 ▸ inv_strictAnti₀ hp12 hlo⟩

/-! ### 3. Infinite Frobenius Sequences, Path Limits, Exact Convergents, and Order -/

private lemma mem_frobeniusS_one_or_two {μ ν x : ℕ} (hx : x ∈ frobeniusS μ ν) : x = 1 ∨ x = 2 :=
  frobeniusCF_mem (frobeniusCF_def μ ν ▸ List.mem_append_left [2] (List.mem_append_right [2] hx))
private lemma frobeniusS_pos_mem {μ ν x : ℕ} (hx : x ∈ frobeniusS μ ν) : 0 < x := by
  rcases mem_frobeniusS_one_or_two hx with rfl | rfl <;> omega
private def stepPair : TreeDir → List ℕ | .L => [1, 1] | .R => [2, 2]
private lemma frobeniusSAt_prefixPath_step (p : InfPath) (n : ℕ) :
    ∃ rest : List ℕ, frobeniusSAt (p.prefixPath (n + 1)) =
      frobeniusSAt (p.prefixPath n) ++ stepPair (p n) ++ rest := by
  rw [InfPath.prefixPath_succ]; cases p n
  exacts [frobeniusS_snoc_L_prefix (p.prefixPath n), frobeniusS_snoc_R_prefix (p.prefixPath n)]
private lemma two_mul_le_length_frobeniusSAt (p : InfPath) :
    ∀ n : ℕ, 2 * n ≤ (frobeniusSAt (p.prefixPath n)).length
  | 0 => Nat.zero_le _ | n + 1 => by
    obtain ⟨_, h⟩ := frobeniusSAt_prefixPath_step p n; have ih := two_mul_le_length_frobeniusSAt p n
    have hp2 : (stepPair (p n)).length = 2 := by cases p n <;> rfl
    rw [h, List.length_append, List.length_append]; omega
private lemma frobeniusSAt_prefixPath_mono (p : InfPath) {n m : ℕ} (hnm : n ≤ m) :
    ∃ rest : List ℕ, frobeniusSAt (p.prefixPath m) = frobeniusSAt (p.prefixPath n) ++ rest := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  induction k with | zero => exact ⟨[], by simp⟩ | succ k ih =>
    obtain ⟨r1, hr1⟩ := ih; obtain ⟨r2, hr2⟩ := frobeniusSAt_prefixPath_step p (n + k)
    exact ⟨r1 ++ stepPair (p (n + k)) ++ r2, by rw [← Nat.add_assoc, hr2, hr1]; simp⟩
/-- Infinite continued-fraction sequence `[2; a₁, a₂, ...]` attached to `p : InfPath`. -/
def infFrobeniusSeq (p : InfPath) : ℕ → ℕ
  | 0 => 2 | k + 1 => (frobeniusSAt (p.prefixPath (k + 1))).getD k 1
@[simp] theorem infFrobeniusSeq_zero (p : InfPath) : infFrobeniusSeq p 0 = 2 := by rfl
/-- Stabilization of `infFrobeniusSeq p (k + 1)` on `(frobeniusSAt (p.prefixPath m))[k]`. -/
theorem infFrobeniusSeq_succ_eq_getElem (p : InfPath) {m k : ℕ}
    (hk : k < (frobeniusSAt (p.prefixPath m)).length) :
    infFrobeniusSeq p (k + 1) = (frobeniusSAt (p.prefixPath m))[k] := by
  have hk1 : k < (frobeniusSAt (p.prefixPath (k + 1))).length := by
    have := two_mul_le_length_frobeniusSAt p (k + 1); omega
  obtain ⟨r1, hr1⟩ := frobeniusSAt_prefixPath_mono p (Nat.le_max_left m (k + 1))
  obtain ⟨r2, hr2⟩ := frobeniusSAt_prefixPath_mono p (Nat.le_max_right m (k + 1))
  rw [infFrobeniusSeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk,
    ← List.getElem?_append_left hk1 (l₂ := r2), ← hr2, hr1, List.getElem?_append_left hk])
/-- Every partial quotient of `infFrobeniusSeq p` is `1` or `2`. -/
theorem infFrobeniusSeq_mem (p : InfPath) (n : ℕ) :
    infFrobeniusSeq p n = 1 ∨ infFrobeniusSeq p n = 2 := by
  rcases n with _ | k; · exact Or.inr rfl
  have hk1 : k < (frobeniusSAt (p.prefixPath (k + 1))).length := by
    have := two_mul_le_length_frobeniusSAt p (k + 1); omega
  rw [infFrobeniusSeq_succ_eq_getElem p hk1]; exact mem_frobeniusS_one_or_two (List.getElem_mem hk1)
/-- Every partial quotient of `infFrobeniusSeq p` is at least `1`. -/
theorem one_le_infFrobeniusSeq (p : InfPath) (n : ℕ) : 1 ≤ infFrobeniusSeq p n := by
  rcases infFrobeniusSeq_mem p n with h | h <;> omega
/-- Limit `\mathfrak{l}_p` along an infinite path `p`, evaluated as `[2; infFrobeniusSeq p]`. -/
noncomputable def pathLimit (p : InfPath) : ℝ := GenContFract.infEvalInt 2 (infFrobeniusSeq p)
/-- Definitional formula for `pathLimit`. -/
theorem pathLimit_def (p : InfPath) : pathLimit p = GenContFract.infEvalInt 2 (infFrobeniusSeq p) :=
  by rfl
/-- Convergent index `L_n + 2` (`p n = .L`) or `L_n + 1` (`p n = .R`) realizing `g_n / r_n`. -/
def convIdx (p : InfPath) (n : ℕ) : ℕ :=
  (frobeniusSAt (p.prefixPath n)).length + if p n = .L then 2 else 1
/-- `convIdx p` is strictly increasing in `n`. -/
theorem convIdx_strictMono (p : InfPath) : StrictMono (convIdx p) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨_, hstep⟩ := frobeniusSAt_prefixPath_step p n
    have hp2 : (stepPair (p n)).length = 2 := by cases p n <;> rfl
    have hlen : (frobeniusSAt (p.prefixPath n)).length + 2 ≤
        (frobeniusSAt (p.prefixPath (n + 1))).length := by
      rw [hstep, List.length_append, List.length_append]; omega
    dsimp only [convIdx]; split_ifs <;> omega
private lemma floor_fract_infEvalInt (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ⌊GenContFract.infEvalInt a₀ a⌋ = a₀ ∧ (Int.fract (GenContFract.infEvalInt a₀ a))⁻¹ =
      GenContFract.infEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1)) := by
  have hp := GenContFract.infEvalInt_zero_pos ha; have h1 := GenContFract.infEvalInt_zero_lt_one ha
  have hadd := GenContFract.infEvalInt_eq_add a₀ ha
  have hfl : ⌊GenContFract.infEvalInt a₀ a⌋ = a₀ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hinv := GenContFract.infEvalInt_eq_add_inv 0 ha; rw [Int.cast_zero, zero_add] at hinv
  exact ⟨hfl, by rw [Int.fract, hfl, show GenContFract.infEvalInt a₀ a - a₀ =
    GenContFract.infEvalInt 0 a by linarith, hinv, inv_inv]⟩
private lemma convs_of_infEvalInt_eq_finEvalInt :
    ∀ (n : ℕ) (a₀ : ℤ) {a : ℕ → ℕ}, (∀ i, 1 ≤ i → 1 ≤ a i) →
      (GenContFract.of (GenContFract.infEvalInt a₀ a)).convs n = GenContFract.finEvalInt a₀ a n
  | 0, a₀, _, ha => by rw [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor,
      (floor_fract_infEvalInt a₀ ha).1, GenContFract.finEvalInt_zero]
  | n + 1, a₀, a, ha => by
    obtain ⟨hfl, hfr⟩ := floor_fract_infEvalInt a₀ ha; rw [GenContFract.convs_succ, hfl, hfr,
      convs_of_infEvalInt_eq_finEvalInt n (a 1 : ℤ) (fun i _ ↦ ha (i + 1) (by omega)),
      GenContFract.finEvalInt_succ_eq, one_div]
private lemma step_digits_of_step {p : InfPath} {k : ℕ} {S r : List ℕ}
    (hstep : frobeniusSAt (p.prefixPath (k + 1)) = S ++ stepPair (p k) ++ r) :
    (∀ i (hi : i < S.length), infFrobeniusSeq p (i + 1) = S[i]) ∧
    infFrobeniusSeq p (S.length + 1) = (if p k = .L then 1 else 2) ∧
    infFrobeniusSeq p (S.length + 2) = (if p k = .L then 1 else 2) := by
  have hp2 : (stepPair (p k)).length = 2 := by cases p k <;> rfl
  have hget : ∀ j < (S ++ stepPair (p k)).length,
      some (infFrobeniusSeq p (j + 1)) = (S ++ stepPair (p k))[j]? := fun j hj ↦ by
    have hlt : j < (frobeniusSAt (p.prefixPath (k + 1))).length := by
      rw [hstep, List.length_append]; omega
    rw [infFrobeniusSeq_succ_eq_getElem p hlt, ← List.getElem?_eq_getElem hlt, hstep,
      List.getElem?_append_left hj]
  exact ⟨fun i hi ↦ Option.some.inj (by rw [hget i (by rw [List.length_append]; omega),
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]),
    Option.some.inj (by rw [hget S.length (by rw [List.length_append]; omega),
      List.getElem?_append_right le_rfl, Nat.sub_self]; cases p k <;> rfl),
    Option.some.inj (by rw [hget (S.length + 1) (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; cases p k <;> rfl)⟩
/-- Prefix evaluation of `infFrobeniusSeq p` at `convIdx p n` equals `g_n / r_n`. -/
theorem finEvalInt_infFrobeniusSeq_convIdx (p : InfPath) (n : ℕ) :
    GenContFract.finEvalInt 2 (infFrobeniusSeq p) (convIdx p n) =
      ((markoffAt (p.prefixPath n)).g : ℝ) / (markoffAt (p.prefixPath n)).rG := by
  set S := frobeniusSAt (p.prefixPath n); obtain ⟨_, hstep⟩ := frobeniusSAt_prefixPath_step p n
  obtain ⟨hmap_i, hd0, hd1⟩ := step_digits_of_step hstep
  have hS_pos : ∀ b ∈ S ++ [2], 0 < b := fun b hb ↦
    (List.mem_append.mp hb).elim frobeniusS_pos_mem (by simp; omega)
  have hev := (cfNat_eq_finEvalList (l := 2 :: (S ++ [2])) (by simp) (by simpa using hS_pos)).symm
  have hcf_n : GenContFract.finEvalList 2 (S ++ [2]) =
      ((markoffAt (p.prefixPath n)).g : ℝ) / (markoffAt (p.prefixPath n)).rG := by
    simpa [frobeniusCFAt, frobeniusCF_def, S] using hev.trans
      (by simpa [frobeniusCFAt, frobeniusCF_def, S] using cfNat_frobeniusCF_real (p.prefixPath n))
  have hmap_S : (List.range S.length).map (fun i ↦ infFrobeniusSeq p (i + 1)) = S :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.getElem_map, List.getElem_range]; exact hmap_i i (by simpa using hi)
  rw [GenContFract.finEvalInt_def]; change GenContFract.finEvalList 2
    ((List.range (S.length + if p n = .L then 2 else 1)).map fun i ↦ infFrobeniusSeq p (i + 1)) = _
  cases hpn : p n
  · simp only [↓reduceIte, hpn] at hd0 hd1 ⊢
    rw [show S.length + 2 = (S.length + 1) + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, hmap_S, List.map_singleton, List.map_singleton, hd0, hd1,
      List.append_assoc, List.singleton_append, GenContFract.finEvalList_append_collapse 2 S 1,
      hcf_n]
  · simp only [show ¬ (TreeDir.R = .L) by decide, ↓reduceIte, hpn] at hd0 ⊢
    rw [List.range_succ, List.map_append, hmap_S, List.map_singleton, hd0, hcf_n]
/-- Every finite-prefix quotient `g_n / r_n` is a convergent of `GenContFract.of (pathLimit p)`. -/
theorem convs_pathLimit_convIdx (p : InfPath) (n : ℕ) :
    (GenContFract.of (pathLimit p)).convs (convIdx p n) =
      ((markoffAt (p.prefixPath n)).g : ℝ) / (markoffAt (p.prefixPath n)).rG := by
  rw [pathLimit_def, convs_of_infEvalInt_eq_finEvalInt _ 2 fun i _ ↦ one_le_infFrobeniusSeq p i,
    finEvalInt_infFrobeniusSeq_convIdx]
/-- Canonical partial quotients of `pathLimit p - 2` recover `infFrobeniusSeq p` for all `k ≥ 1`. -/
theorem cfDigit_pathLimit_sub_two (p : InfPath) {k : ℕ} (hk : 1 ≤ k) :
    GenContFract.cfDigit (pathLimit p - 2) k = infFrobeniusSeq p k := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ infFrobeniusSeq p i := fun i _ ↦ one_le_infFrobeniusSeq p i
  rw [show pathLimit p - 2 = GenContFract.infEvalInt 0 (infFrobeniusSeq p) by
    rw [pathLimit_def, GenContFract.infEvalInt_eq_add 2 ha]; push_cast; ring,
    GenContFract.cfDigit_infEvalInt_zero ha hk]
/-- Convergence `(markoffAt (p.prefixPath n)).g / (markoffAt (p.prefixPath n)).rG → pathLimit p`. -/
theorem tendsto_markoff_div_rG (p : InfPath) :
    Tendsto (fun n ↦ ((markoffAt (p.prefixPath n)).g : ℝ) / (markoffAt (p.prefixPath n)).rG)
      atTop (𝓝 (pathLimit p)) :=
  ((GenContFract.tendsto_finEvalInt (a₀ := 2) (fun i _ ↦ one_le_infFrobeniusSeq p i)).comp
    (convIdx_strictMono p).tendsto_atTop).congr (finEvalInt_infFrobeniusSeq_convIdx p)
/-- Existence of `pathLimit p` and realization of every `g_n / r_n` as a CF convergent. -/
theorem limitsexist (p : InfPath) :
    Tendsto (fun n ↦ ((markoffAt (p.prefixPath n)).g : ℝ) / (markoffAt (p.prefixPath n)).rG)
      atTop (𝓝 (pathLimit p)) ∧
    ∀ n : ℕ, ∃ k : ℕ, (GenContFract.of (pathLimit p)).convs k =
      (((markoffAt (p.prefixPath n)).g : ℚ) / (markoffAt (p.prefixPath n)).rG : ℝ) :=
  ⟨tendsto_markoff_div_rG p, fun n ↦ ⟨convIdx p n, by simpa using convs_pathLimit_convIdx p n⟩⟩
/-- Every path limit `pathLimit p` is irrational. -/
theorem irrational_pathLimit (p : InfPath) : Irrational (pathLimit p) :=
  GenContFract.irrational_infEvalInt 2 fun i _ ↦ one_le_infFrobeniusSeq p i
/-- Closed interval enclosure `1 + √2 ≤ pathLimit p ≤ (3 + √5) / 2` for all `p : InfPath`. -/
theorem pathLimit_bounds (p : InfPath) : 1 + √2 ≤ pathLimit p ∧ pathLimit p ≤ (3 + √5) / 2 :=
  ⟨ge_of_tendsto (tendsto_markoff_div_rG p)
      (Eventually.of_forall fun _ ↦ (markoff_quotient_bounds _).1.le),
   le_of_tendsto (tendsto_markoff_div_rG p)
      (Eventually.of_forall fun _ ↦ (markoff_quotient_bounds _).2.le)⟩
/-- Every path limit `pathLimit p` is strictly positive. -/
theorem pathLimit_pos (p : InfPath) : 0 < pathLimit p :=
  lt_of_lt_of_le (by positivity) (pathLimit_bounds p).1
/-- Path limit along the Fibonacci branch `\bar{L}` equals `(3 + √5) / 2`. -/
theorem pathLimit_const_L : pathLimit (.const .L) = (3 + √5) / 2 := by
  refine tendsto_nhds_unique (tendsto_markoff_div_rG (.const .L))
    (((tendsto_add_atTop_iff_nat 1).mpr tendsto_fib_odd_div).congr fun n ↦ ?_)
  rw [InfPath.prefixPath_const, (markoffAt_replicate_L n).2.1,
    (markoffAt_replicate_L_weights n).2.1, show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega]; push_cast; rfl
/-- Path limit along the Pell branch `\bar{R}` equals `1 + √2`. -/
theorem pathLimit_const_R : pathLimit (.const .R) = 1 + √2 := by
  refine tendsto_nhds_unique (tendsto_markoff_div_rG (.const .R)) (tendsto_pell_div.congr fun n ↦
    by rw [InfPath.prefixPath_const, (markoffAt_replicate_R n).2.1,
         (markoffAt_replicate_R_weights n).2.1]; push_cast; rfl)
private lemma lex_snoc_LR : ∀ u : TreePath, List.Lex (· < ·) (u ++ [.L]) (u ++ [.R])
  | [] => .rel TreeDir.L_lt_R | _ :: u => .cons (lex_snoc_LR u)
private lemma lex_append_singleton : ∀ {a b : TreePath} {x y : TreeDir},
    a.length = b.length → List.Lex (· < ·) a b → List.Lex (· < ·) (a ++ [x]) (b ++ [y])
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, _, .rel h => .rel h
  | _ :: _, _ :: _, _, _, hlen, .cons h => .cons (lex_append_singleton (Nat.succ.inj hlen) h)
/-- Strict anti-monotonicity of `pathLimit` with respect to lexicographic order on `InfPath`. -/
theorem pathLimit_strictAnti_lex {p q : InfPath} (h : InfPath.LexLt p q) :
    pathLimit q < pathLimit p := by
  obtain ⟨k, hpref_eq, hpk, hqk⟩ := (InfPath.lexLt_iff p q).mp h
  have hp_eq : p.prefixPath k = q.prefixPath k := (InfPath.prefixPath_eq_iff p q k).mpr hpref_eq
  have hlex_n : ∀ m, List.Lex (· < ·) (p.prefixPath (k + 1 + m)) (q.prefixPath (k + 1 + m)) :=
    fun m ↦ by induction m with
      | zero => rw [Nat.add_zero, InfPath.prefixPath_succ, InfPath.prefixPath_succ, ← hp_eq, hpk,
                  hqk]; exact lex_snoc_LR _
      | succ m ih => rw [← Nat.add_assoc, InfPath.prefixPath_succ, InfPath.prefixPath_succ]
                     exact lex_append_singleton (by simp) ih
  have hle := le_of_tendsto_of_tendsto (tendsto_markoff_div_rG q) (tendsto_markoff_div_rG p)
    (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (quotient_strictAnti_lex (by simp) (hlex_n m)).le⟩)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨_, hrp⟩ := frobeniusSAt_prefixPath_step p k
  obtain ⟨_, hrq⟩ := frobeniusSAt_prefixPath_step q k; rw [← hp_eq] at hrq
  obtain ⟨-, hp_L1, -⟩ := step_digits_of_step hrp; obtain ⟨-, hq_L1, -⟩ := step_digits_of_step hrq
  have hd := congrArg (fun x ↦ GenContFract.cfDigit (x - 2)
    ((frobeniusSAt (p.prefixPath k)).length + 1)) heq
  rw [cfDigit_pathLimit_sub_two q (by omega), cfDigit_pathLimit_sub_two p (by omega),
    hq_L1, hp_L1] at hd; simp [hqk, hpk] at hd
/-- Strict monotonicity of the reciprocal slope `1 / pathLimit` in lexicographic order. -/
theorem inv_pathLimit_strictMono_lex {p q : InfPath} (h : InfPath.LexLt p q) :
    1 / pathLimit p < 1 / pathLimit q :=
  one_div_lt_one_div_of_lt (pathLimit_pos q) (pathLimit_strictAnti_lex h)
/-- `pathLimit : InfPath → ℝ` is injective. -/
theorem pathLimit_injective : Function.Injective pathLimit := fun p q heq ↦
  (InfPath.lexLt_trichotomy p q).elim (fun h ↦ absurd heq (pathLimit_strictAnti_lex h).ne')
    fun h ↦ h.elim id fun h ↦ absurd heq (pathLimit_strictAnti_lex h).ne

/-! ### 4. Purely Periodic Quadratic Spectrum and Opposite-Position Symmetry -/

/-- Left-sibling purely periodic block `[2, S(μ, ν), 1, 1, 2]` attached to `p : TreePath`. -/
def quadPeriodLeft (p : TreePath) : List ℕ := [2] ++ frobeniusSAt p ++ [1, 1, 2]
/-- Right-sibling purely periodic block `[1, S(μ, ν), 2, 2, 1]` attached to `p : TreePath`. -/
def quadPeriodRight (p : TreePath) : List ℕ := [1] ++ frobeniusSAt p ++ [2, 2, 1]
private lemma quadPeriodLeft_bounds (p : TreePath) {x : ℕ} (hx : x ∈ quadPeriodLeft p) :
    0 < x ∧ x ≤ 3 := by
  simp only [quadPeriodLeft, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | hs) | rfl | rfl | rfl; · omega
  · rcases mem_frobeniusS_one_or_two hs with rfl | rfl <;> omega
  all_goals omega
private lemma quadPeriodLeft_pos (p : TreePath) : ∀ x ∈ quadPeriodLeft p, 0 < x :=
  fun _ hx ↦ (quadPeriodLeft_bounds p hx).1
private lemma quadPeriodRight_pos (p : TreePath) : ∀ x ∈ quadPeriodRight p, 0 < x := fun x hx ↦ by
  simp only [quadPeriodRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | hs) | rfl | rfl | rfl <;>
    [omega; exact frobeniusS_pos_mem hs; omega; omega; omega]
private lemma frobeniusSAt_map_flip (p : TreePath) :
    frobeniusSAt (p.map TreeDir.flip) = (frobeniusSAt p).map (3 - ·) := by
  obtain ⟨hμ, hν⟩ := sbAt_mid_pos p; have hcop := sbAt_mid_coprime p
  have hmid : (sbAt (p.map TreeDir.flip)).mid = ((sbAt p).mid.2, (sbAt p).mid.1) := by
    rw [sbAt_map_flip]; rfl
  simp [frobeniusSAt, hmid, frobeniusS_swap hμ hν hcop]
/-- Opposite-position complement symmetry of `quadPeriodLeft` and `quadPeriodRight` under `flip`. -/
theorem quadPeriod_map_flip (p : TreePath) :
    quadPeriodRight (p.map TreeDir.flip) = (quadPeriodLeft p).map (3 - ·) ∧
    quadPeriodLeft (p.map TreeDir.flip) = (quadPeriodRight p).map (3 - ·) :=
  ⟨by simp [quadPeriodRight, quadPeriodLeft, frobeniusSAt_map_flip],
   by simp [quadPeriodLeft, quadPeriodRight, frobeniusSAt_map_flip]⟩
@[simp] private lemma sbLeft_mid (S : SBTriple) :
    (sbLeft S).mid = (S.left.1 + S.mid.1, S.left.2 + S.mid.2) := rfl
@[simp] private lemma sbLeft_right (S : SBTriple) : (sbLeft S).right = S.mid := rfl
@[simp] private lemma sbRight_left (S : SBTriple) : (sbRight S).left = S.mid := rfl
@[simp] private lemma sbRight_mid (S : SBTriple) :
    (sbRight S).mid = (S.mid.1 + S.right.1, S.mid.2 + S.right.2) := rfl
@[simp] private lemma sbRight_right (S : SBTriple) : (sbRight S).right = S.right := rfl
private lemma sbAt_append_replicate_R (q : TreePath) :
    ∀ k : ℕ, (sbAt (q ++ List.replicate k .R)).right = (sbAt q).right ∧
      (sbAt (q ++ List.replicate k .R)).mid =
        ((sbAt q).mid.1 + k * (sbAt q).right.1, (sbAt q).mid.2 + k * (sbAt q).right.2)
  | 0 => by simp | k + 1 => by
    obtain ⟨hr, hm⟩ := sbAt_append_replicate_R q k
    rw [List.replicate_succ', ← List.append_assoc, sbAt_snoc_R, sbRight_right, sbRight_mid, hr, hm]
    exact ⟨rfl, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
private lemma frobeniusCF_snoc_L_replicate_R (p : TreePath) :
    ∀ k : ℕ, frobeniusCFAt (p ++ [.L] ++ List.replicate k .R) =
      (List.replicate k (quadPeriodLeft p)).flatten ++ frobeniusCFAt (p ++ [.L])
  | 0 => by simp | k + 1 => by
    set q₀ := p ++ [.L]; set rk := q₀ ++ List.replicate k .R; obtain ⟨hm1, hm2⟩ := sbAt_mid_pos p
    have hl1 : 0 < (sbAt p).left.1 := Nat.pos_of_ne_zero fun h0 ↦ by
      have hu := (sbAt_unimodular p).1; rw [h0, Nat.cast_zero, zero_mul] at hu
      nlinarith [Int.natCast_nonneg (sbAt p).left.2, Int.natCast_nonneg (sbAt p).mid.1]
    obtain ⟨_, hmid⟩ := sbAt_append_replicate_R q₀ (k + 1)
    have hq0 : (sbAt q₀).right = (sbAt p).mid ∧ 1 < (sbAt q₀).mid.1 ∧ 1 ≤ (sbAt q₀).mid.2 :=
      ⟨by simp [q₀], by simp [q₀]; omega, by simp [q₀]; omega⟩
    have hrk : rk ++ [.R] = q₀ ++ List.replicate (k + 1) .R := by
      simp [rk, List.replicate_succ', List.append_assoc]
    obtain ⟨_, c2⟩ := frobeniusS_concat (rk ++ [.R])
      (by rw [hrk, hmid, hq0.1]; dsimp; nlinarith [hq0.2.1])
      (by rw [hrk, hmid, hq0.1]; dsimp; nlinarith [hq0.2.2])
    rw [show (sbAt (rk ++ [.R])).right = (sbAt p).mid by
          rw [sbAt_snoc_R, sbRight_right, (sbAt_append_replicate_R q₀ k).1, hq0.1],
        show (sbAt (rk ++ [.R])).left = (sbAt rk).mid by rw [sbAt_snoc_R, sbRight_left]] at c2
    have hrew : [2] ++ (frobeniusSAt p ++ [1, 1, 2, 2] ++ frobeniusSAt rk) ++ [2] =
        quadPeriodLeft p ++ frobeniusCFAt rk := by simp [quadPeriodLeft, frobeniusCF_def]
    rw [← hrk, frobeniusCFAt, frobeniusCF_def, c2, hrew, frobeniusCF_snoc_L_replicate_R p k,
      List.replicate_succ, List.flatten_cons, List.append_assoc]
private lemma frobeniusS_snoc_R_replicate_L (p : TreePath) (k : ℕ) :
    [1] ++ frobeniusSAt (p ++ [.R] ++ List.replicate k .L) ++ [2] =
      (List.replicate k (quadPeriodRight p)).flatten ++
        ([1] ++ frobeniusSAt (p ++ [.R]) ++ [2]) := by
  let p' := p.map TreeDir.flip
  have hflip (q : TreePath) : (q.map TreeDir.flip).map TreeDir.flip = q := by
    simp [List.map_map, Function.comp_def]
  have hL := congrArg (fun l ↦ (l.dropLast.map (3 - ·)) ++ [2])
    (frobeniusCF_snoc_L_replicate_R p' k)
  rw [frobeniusCFAt, frobeniusCF_def, List.dropLast_append_of_ne_nil (by simp),
    List.dropLast_singleton, List.append_nil, frobeniusCFAt, frobeniusCF_def,
    List.dropLast_append_of_ne_nil (by simp), List.dropLast_append_of_ne_nil (by simp),
    List.dropLast_singleton, List.append_nil] at hL
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatten, List.map_replicate,
    ← frobeniusSAt_map_flip, ← (quadPeriod_map_flip p').1] at hL
  simpa [p', hflip, List.map_append, List.map_replicate, List.append_assoc] using hL
private lemma continuantMatrix_natCast_entries (a z : ℕ) (m : List ℕ) :
    GenContFract.continuantMatrix (([a] ++ m ++ [z]).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![((GenContFract.continuant ([a] ++ m ++ [z]) : ℕ) : ℤ),
        ((GenContFract.continuant ([a] ++ m ++ [z]).dropLast : ℕ) : ℤ)],
        ![((GenContFract.continuant ([a] ++ m ++ [z]).tail : ℕ) : ℤ),
          ((GenContFract.continuant m : ℕ) : ℤ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [GenContFract.continuantMatrix_zero_zero, continuant_map_natCast]
  · rw [GenContFract.continuantMatrix_zero_one_eq_dropLast (by simp), ← List.map_dropLast,
      continuant_map_natCast]
  · rw [GenContFract.continuantMatrix_one_zero_eq_tail (by simp), ← List.map_tail,
      continuant_map_natCast]
  · rw [show ([a] ++ m ++ [z]).map (Nat.cast : ℕ → ℤ) = (a : ℤ) :: m.map Nat.cast ++ [(z : ℤ)] by
      simp, GenContFract.continuantMatrix_one_one, continuant_map_natCast]
private lemma purePeriodicVal_eq_sqrt_of_matrix {a z : ℕ} {m : List ℕ} {A Ap B Bp : ℤ}
    (hpos : ∀ x ∈ [a] ++ m ++ [z], 0 < x)
    (hM : GenContFract.continuantMatrix (([a] ++ m ++ [z]).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![A, Ap], ![B, Bp]]) : purePeriodicVal ([a] ++ m ++ [z]) =
      ((A : ℝ) - Bp + √(((A : ℝ) - Bp) ^ 2 + 4 * Ap * B)) / (2 * B) := by
  have hs := purePeriodicVal_eq_sqrt (p := [a] ++ m ++ [z]) (by simp) hpos; dsimp only at hs
  rw [ite_eq_right (by simp : ¬ (([a] ++ m ++ [z]).length ≤ 1))] at hs
  rw [continuantMatrix_natCast_entries] at hM
  have htd : ([a] ++ m ++ [z]).tail.dropLast = m := by simp
  have ent (i j : Fin 2) := congrArg (fun M ↦ (M i j : ℝ)) hM
  have e00 := ent 0 0; have e01 := ent 0 1; have e10 := ent 1 0; have e11 := ent 1 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
    at e00 e01 e10 e11; rw [hs, htd, e00, e01, e10, e11]
private lemma continuantMatrix_frobeniusCF_at (p : TreePath) :
    GenContFract.continuantMatrix ((frobeniusCFAt p).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![(markoffAt p).g, (markoffAt p).rG], ![(markoffAt p).rG, (markoffAt p).sG]] := by
  set T := markoffAt p; obtain ⟨hμ, hν⟩ := sbAt_mid_pos p; have hcop := sbAt_mid_coprime p
  obtain ⟨hKg, hKr⟩ := frobeniusCF_continuants p; have hKs := frobeniusS_continuant p
  have hs_nn : 0 ≤ T.sG := by have := T.rG_sq; nlinarith [T.g_pos, sq_nonneg T.rG]
  have hrev : ([2] ++ frobeniusSAt p ++ [2]).dropLast =
      ([2] ++ frobeniusSAt p ++ [2]).tail.reverse := by
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
      List.singleton_append, List.cons_append, List.tail_cons, List.reverse_append,
      frobeniusS_reverse hμ hν hcop]; rfl
  rw [frobeniusCFAt, frobeniusCF_def, show frobeniusS _ _ = frobeniusSAt p from rfl,
    continuantMatrix_natCast_entries, hrev, GenContFract.continuant_reverse]
  rw [show [2] ++ frobeniusSAt p ++ [2] = frobeniusCF (sbAt p).mid.1 (sbAt p).mid.2 from rfl, hKg,
    hKr, Int.natAbs_of_nonneg T.g_pos.le, Int.natAbs_of_nonneg T.rG_nonneg, frobeniusSAt, hKs,
    Int.natAbs_of_nonneg hs_nn]
private lemma sandwich_continuantMatrix {S : List ℕ} {g r s : ℤ}
    (hM : GenContFract.continuantMatrix (([2] ++ S ++ [2]).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![g, r], ![r, s]]) :
    GenContFract.continuantMatrix ((([2] : List ℕ) ++ (S ++ [1, 1]) ++ [2]).map
      (Nat.cast : ℕ → ℤ)) = Matrix.of ![![3 * g - r, g], ![3 * r - s, r]] ∧
    GenContFract.continuantMatrix ((([1] : List ℕ) ++ (S ++ [2, 2]) ++ [1]).map
      (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![3 * g - 2 * r - s, 2 * g - r - s], ![3 * r + s, 2 * r + s]] := by
  let J : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, -2]]
  set C2 := GenContFract.continuantMatrix [(2 : ℤ)]
  set MS := GenContFract.continuantMatrix (S.map (Nat.cast : ℕ → ℤ))
  have hJ : C2 * J = 1 ∧ J * C2 = 1 := by constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [C2, J, Matrix.mul_apply, Fin.sum_univ_two])
  have hfac : C2 * MS * C2 = Matrix.of ![![g, r], ![r, s]] := by
    rw [← GenContFract.continuantMatrix_append, ← GenContFract.continuantMatrix_append]
    simpa [List.append_assoc] using hM
  have hMS : MS = J * Matrix.of ![![g, r], ![r, s]] * J := by
    rw [← hfac]; simp only [Matrix.mul_assoc]
    rw [hJ.1, Matrix.mul_one, ← Matrix.mul_assoc, hJ.2, Matrix.one_mul]
  have hm1 : (([2] : List ℕ) ++ (S ++ [1, 1]) ++ [2]).map (Nat.cast : ℕ → ℤ) =
      [(2 : ℤ)] ++ S.map (Nat.cast : ℕ → ℤ) ++ [(1 : ℤ), 1, 2] := by simp [List.append_assoc]
  have hm2 : (([1] : List ℕ) ++ (S ++ [2, 2]) ++ [1]).map (Nat.cast : ℕ → ℤ) =
      [(1 : ℤ)] ++ S.map (Nat.cast : ℕ → ℤ) ++ [(2 : ℤ), 2, 1] := by simp [List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [hm1, GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append]
    change C2 * MS * GenContFract.continuantMatrix [(1 : ℤ), 1, 2] = _; rw [hMS]; ext i j
    fin_cases i <;> fin_cases j <;> simp [C2, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [hm2, GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append]
    change GenContFract.continuantMatrix [(1 : ℤ)] * MS *
      GenContFract.continuantMatrix [(2 : ℤ), 2, 1] = _; rw [hMS]; ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Purely periodic quadratic spectrum formulas for any `T : RegularMarkoffTriple`. -/
theorem quadraticspectrum1 (T : RegularMarkoffTriple) :
    let p := pathOfTriple T; let μ := (sbAt p).mid.1; let ν := (sbAt p).mid.2
    let p₁ := InfPath.prepend (p ++ [.L]) (.const .R)
    let p₂ := InfPath.prepend (p ++ [.R]) (.const .L)
    pathLimit p₁ = purePeriodicVal ([2] ++ frobeniusS μ ν ++ [1, 1, 2]) ∧
    pathLimit p₁ = (3 * (T.g : ℝ) - 2 * T.rG + √(9 * (T.g : ℝ) ^ 2 - 4)) / (2 * (3 * T.rG - T.sG)) ∧
    pathLimit p₂ = 1 + purePeriodicVal ([1] ++ frobeniusS μ ν ++ [2, 2, 1]) ∧ pathLimit p₂ - 1 =
      (3 * (T.g : ℝ) - 4 * T.rG - 2 * T.sG + √(9 * (T.g : ℝ) ^ 2 - 4)) / (2 * (3 * T.rG + T.sG)) ∧
    pathLimit p₂ =
      (3 * (T.g : ℝ) + 2 * T.rG + √(9 * (T.g : ℝ) ^ 2 - 4)) / (2 * (3 * T.rG + T.sG)) := by
  dsimp only; set p := pathOfTriple T; set S := frobeniusSAt p; have hT := markoffAt_pathOfTriple T
  set p₁ := InfPath.prepend (p ++ [.L]) (.const .R)
  set p₂ := InfPath.prepend (p ++ [.R]) (.const .L)
  have hsub_lim : ∀ q : InfPath, Tendsto (fun m : ℕ ↦
      ((markoffAt (q.prefixPath ((p.length + 1) + (m + 1)))).g : ℝ) /
        (markoffAt (q.prefixPath ((p.length + 1) + (m + 1)))).rG) atTop (𝓝 (pathLimit q)) :=
    fun q ↦ ((tendsto_markoff_div_rG q).comp (tendsto_add_atTop_nat (p.length + 2))).congr fun m ↦
      by dsimp [Function.comp_apply]; rw [show m + (p.length + 2) = (p.length + 1) + (m + 1) by
        omega]
  have hp1_lim : pathLimit p₁ = purePeriodicVal (quadPeriodLeft p) := by
    have hper := tendsto_cfReal_replicate_append (p := quadPeriodLeft p)
      (v := frobeniusCFAt (p ++ [.L])) (by simp [quadPeriodLeft]) (quadPeriodLeft_pos p)
      (fun x hx ↦ by rcases frobeniusCF_mem hx with rfl | rfl <;> omega)
    refine tendsto_nhds_unique (hsub_lim p₁) (hper.congr fun m ↦ ?_)
    have hpref := InfPath.prefixPath_repeatTail_add (p ++ [.L]) .R (m + 1)
    rw [show p₁.prefixPath ((p.length + 1) + (m + 1)) = p ++ [.L] ++ List.replicate (m + 1) .R by
      simpa [p₁] using hpref, ← frobeniusCF_snoc_L_replicate_R p (m + 1), cfNat_frobeniusCF_real]
  have hp2_lim : pathLimit p₂ = 1 + purePeriodicVal (quadPeriodRight p) := by
    have hv_pos : ∀ x ∈ [1] ++ frobeniusSAt (p ++ [.R]) ++ [2], 0 < x := fun x hx ↦ by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (rfl | hs) | rfl <;> [omega; exact frobeniusS_pos_mem hs; omega]
    have hper := tendsto_const_nhds (x := (1 : ℝ)).add <|
      tendsto_cfReal_replicate_append (p := quadPeriodRight p)
        (v := [1] ++ frobeniusSAt (p ++ [.R]) ++ [2]) (by simp [quadPeriodRight])
        (quadPeriodRight_pos p) hv_pos
    refine tendsto_nhds_unique (hsub_lim p₂) (hper.congr fun m ↦ ?_)
    have hpref := InfPath.prefixPath_repeatTail_add (p ++ [.R]) .L (m + 1)
    rw [show p₂.prefixPath ((p.length + 1) + (m + 1)) = p ++ [.R] ++ List.replicate (m + 1) .L by
      simpa [p₂] using hpref]; set sm := p ++ [.R] ++ List.replicate (m + 1) .L
    have hS_pos : ∀ x ∈ frobeniusSAt sm ++ [2], 0 < x := fun x hx ↦
      (List.mem_append.mp hx).elim frobeniusS_pos_mem (by simp; omega)
    rw [← frobeniusS_snoc_R_replicate_L p (m + 1), List.singleton_append, List.cons_append,
      ← Rat.cast_one, ← Rat.cast_add, ← cfNat_two_cons hS_pos, ← List.cons_append,
      ← List.singleton_append, ← frobeniusCF_def, cfNat_frobeniusCF_real]
  have hM := continuantMatrix_frobeniusCF_at p; rw [hT] at hM
  obtain ⟨hM1, hM2⟩ := sandwich_continuantMatrix
    (by simpa [frobeniusCFAt, frobeniusCF_def, S] using hM)
  have hsqR : (T.rG : ℝ) ^ 2 = -1 + T.sG * T.g := by exact_mod_cast T.rG_sq
  have hq1 : [2] ++ (S ++ [1, 1]) ++ [2] = quadPeriodLeft p := by
    simp [quadPeriodLeft, S, List.append_assoc]
  have hq2 : [1] ++ (S ++ [2, 2]) ++ [1] = quadPeriodRight p := by
    simp [quadPeriodRight, S, List.append_assoc]
  have hper1 : purePeriodicVal (quadPeriodLeft p) =
      (3 * (T.g : ℝ) - 2 * T.rG + √(9 * (T.g : ℝ) ^ 2 - 4)) / (2 * (3 * T.rG - T.sG)) := by
    rw [← hq1, purePeriodicVal_eq_sqrt_of_matrix (hq1 ▸ quadPeriodLeft_pos p) hM1]; push_cast
    rw [show (3 * (T.g : ℝ) - T.rG - T.rG) ^ 2 + 4 * T.g * (3 * T.rG - T.sG) =
      9 * (T.g : ℝ) ^ 2 - 4 by linear_combination 4 * hsqR]; ring
  have hper2 : purePeriodicVal (quadPeriodRight p) =
      (3 * (T.g : ℝ) - 4 * T.rG - 2 * T.sG + √(9 * (T.g : ℝ) ^ 2 - 4)) /
        (2 * (3 * T.rG + T.sG)) := by
    rw [← hq2, purePeriodicVal_eq_sqrt_of_matrix (hq2 ▸ quadPeriodRight_pos p) hM2]; push_cast
    rw [show (3 * (T.g : ℝ) - 2 * T.rG - T.sG - (2 * T.rG + T.sG)) ^ 2 +
      4 * (2 * T.g - T.rG - T.sG) * (3 * T.rG + T.sG) = 9 * (T.g : ℝ) ^ 2 - 4 by
      linear_combination 4 * hsqR]; ring
  have hden2_pos : (0 : ℝ) < 3 * T.rG + T.sG := by
    have hs : 0 ≤ T.sG := by have := T.rG_sq; nlinarith [T.g_pos, sq_nonneg T.rG]
    exact_mod_cast (by linarith [T.rG_pos] : 0 < 3 * T.rG + T.sG)
  exact ⟨hp1_lim, hp1_lim.trans hper1, hp2_lim, by linarith,
    by rw [hp2_lim, hper2]; field_simp [hden2_pos.ne']; ring⟩
private lemma zipWith_add_map_sub : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ 3) →
    List.zipWith (· + ·) l (l.map (3 - ·)) = List.replicate l.length 3
  | [], _ => rfl | x :: xs, h => by
    simp [List.replicate_succ, Nat.add_sub_of_le (h x List.mem_cons_self),
      zipWith_add_map_sub fun y hy ↦ h y (List.mem_cons_of_mem x hy)]
/-- Entrywise sum `x_i + y_i = 3` between `quadPeriodLeft p` and `quadPeriodRight (p.map flip)`. -/
theorem quadPeriod_zipWith_add (p : TreePath) :
    List.zipWith (· + ·) (quadPeriodLeft p) (quadPeriodRight (p.map TreeDir.flip)) =
      List.replicate (2 * ((sbAt p).mid.1 + (sbAt p).mid.2)) 3 := by
  obtain ⟨hμ, hν⟩ := sbAt_mid_pos p; have hcop := sbAt_mid_coprime p
  rw [(quadPeriod_map_flip p).1, zipWith_add_map_sub fun _ hx ↦ (quadPeriodLeft_bounds p hx).2]
  simp [quadPeriodLeft, frobeniusSAt, frobeniusS_length hμ hν hcop]; omega

/-! ### 5. First-Off-Branch Periodic Limits and Source-Errata Counterexample -/

/-- First-off-Fibonacci-branch limit and radical formula for `p = L^n \bar{R}` (`n ≥ 1`). -/
theorem firstoffprop_i {n : ℕ} (hn : 1 ≤ n) :
    let p := InfPath.prepend (List.replicate n .L) (.const .R)
    pathLimit p = purePeriodicVal ([2] ++ List.replicate (2 * n) 1 ++ [2]) ∧
    pathLimit p = (3 * (Nat.fib (2 * n + 3) : ℝ) - 2 * Nat.fib (2 * n + 1) +
      √(9 * (Nat.fib (2 * n + 3) : ℝ) ^ 2 - 4)) /
      (2 * (3 * Nat.fib (2 * n + 1) - Nat.fib (2 * n - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; dsimp only
  obtain ⟨h1, h2, -, -, -⟩ := quadraticspectrum1 (markoffAt (List.replicate k .L))
  rw [pathOfTriple_markoffAt] at h1 h2
  have hper : [2] ++ frobeniusSAt (List.replicate k .L) ++ [1, 1, 2] =
      [2] ++ List.replicate (2 * (k + 1)) 1 ++ [2] := by
    rw [frobeniusSAt, sbAt_replicate_L]; dsimp only; rw [frobeniusS_one_right, Nat.add_sub_cancel,
      show 2 * (k + 1) = 2 * k + 2 by omega, List.replicate_add]; simp [List.append_assoc]
  rw [List.replicate_succ']; refine ⟨h1.trans (congrArg purePeriodicVal hper), ?_⟩
  rw [h2, (markoffAt_replicate_L k).2.1, (markoffAt_replicate_L_weights k).2.1,
    (markoffAt_replicate_L_weights k).2.2.2.2.1, show 2 * (k + 1) + 3 = 2 * k + 5 by omega,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  push_cast; rfl
/-- Repaired first-off-Pell-branch limit and radical formula for `p = R^n \bar{L}` (`n ≥ 1`). -/
theorem firstoffprop_ii {n : ℕ} (hn : 1 ≤ n) :
    let p := InfPath.prepend (List.replicate n .R) (.const .L)
    pathLimit p = 1 + purePeriodicVal ([1] ++ List.replicate (2 * n) 2 ++ [1]) ∧
    pathLimit p = (3 * (pell (2 * n + 1) : ℝ) + 2 * pell (2 * n) +
      √(9 * (pell (2 * n + 1) : ℝ) ^ 2 - 4)) / (2 * (3 * pell (2 * n) + pell (2 * n - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; dsimp only
  obtain ⟨-, -, h3, -, h5⟩ := quadraticspectrum1 (markoffAt (List.replicate k .R))
  rw [pathOfTriple_markoffAt] at h3 h5
  have hper : [1] ++ frobeniusSAt (List.replicate k .R) ++ [2, 2, 1] =
      [1] ++ List.replicate (2 * (k + 1)) 2 ++ [1] := by
    rw [frobeniusSAt, sbAt_replicate_R]; dsimp only; rw [frobeniusS_one_left (by omega : 0 < k + 1),
      Nat.add_sub_cancel, show 2 * (k + 1) = 2 * k + 2 by omega, List.replicate_add]
    simp [List.append_assoc]
  rw [List.replicate_succ']; refine ⟨h3.trans (congrArg (1 + purePeriodicVal ·) hper), ?_⟩
  rw [h5, (markoffAt_replicate_R k).2.1, (markoffAt_replicate_R_weights k).2.1,
    (markoffAt_replicate_R_weights k).2.2.2.2.1, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  push_cast; rfl
/-- Counterexample at `n = 2` (`p = R^2 \bar{L}`) showing `pathLimit p = (111 + √7565) / 82`
differs from the odd-indexed expression `(3 P_5 + 2 P_3 + √(9 P_5^2 - 4)) / (2 (3 P_3 + P_1))`. -/
theorem firstoffprop_ii_paper_counterexample :
    let p := InfPath.prepend [.R, .R] (.const .L); pathLimit p = (111 + √7565) / 82 ∧
      pathLimit p ≠ (3 * (pell 5 : ℝ) + 2 * pell 3 + √(9 * (pell 5 : ℝ) ^ 2 - 4)) /
        (2 * (3 * pell 3 + pell 1)) := by
  dsimp only; rw [InfPath.prepend_const]
  have hp : pell 1 = 1 ∧ pell 3 = 5 ∧ pell 4 = 12 ∧ pell 5 = 29 := by decide
  have htrue := (firstoffprop_ii (n := 2) (by omega)).2
  rw [show List.replicate 2 TreeDir.R = [.R, .R] from rfl, show 2 * 2 + 1 = 5 from rfl,
    show 2 * 2 = 4 from rfl, show 2 * 2 - 1 = 3 from rfl, hp.2.1, hp.2.2.1, hp.2.2.2] at htrue
  norm_num at htrue; refine ⟨htrue, fun hbad ↦ ?_⟩; rw [htrue, hp.1, hp.2.1, hp.2.2.2] at hbad
  norm_num at hbad; linarith [Real.sqrt_nonneg (7565 : ℝ)]

end Papers.arxiv_2210_12982
