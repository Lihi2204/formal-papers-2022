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

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2210_12982.Continuants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Periodic Continued Fractions and Convergence (Appendix A, Part II)

Formalization of infinite prefix convergence, block-repetition limits, purely periodic continued
fractions, quadratic irrationality, period-shift identities, Galois conjugates, and reversal
relations of Appendix A of Markus Perling, *Unfocused notes on the Markoff
equation and T-Singularities* (`arXiv:2210.12982v1`), built on `GenContFract.infEvalInt` and
`Real.IsQuadraticIrrational` in `namespace Papers.arxiv_2210_12982` under standard Lean axioms.

## Main declarations

- **Periodic sequences & irrationality**: `purePeriodicSeq`, `purePeriodicVal`,
  `purePeriodicVal_gt_one`, `irrational_infEvalInt_of_pos`, `irrational_purePeriodicVal`,
  `isQuadraticIrrational_purePeriodicVal`.
- **Prefix & block-repetition convergence**: `tendsto_cfNat_prefix_of_infSeq`,
  `tendsto_cfNat_of_stabilize`, `tendsto_cfReal_replicate_append`,
  `tendsto_cfReal_append_replicate`.
- **Periodic quadratic equations & radical formulas**:
  `purePeriodicVal_eq_div`, `purePeriodicVal_quadratic`, `purePeriodicVal_eq_sqrt`.
- **Period shifts, conjugates & reversal**: `purePeriodicVal_rotate_eq_periodshift1`,
  `purePeriodicVal_rotate_eq_periodshift2`, `purePeriodicConj`,
  `purePeriodicVal_reverse_eq_neg_inv_conj`,
  `purePeriodicVal_reverse_rotate_eq_reverseperiodshift`, `continuants_appendix_witnesses`.

## Source correspondence & errata

- `markov_notes.tex` (`arXiv:2210.12982v1`), Appendix A
  (lines 2341–2405): `\label{makeperiodic}`,
  `\label{reverseperiodshift}`.
- Source discrepancies: None.
-/

@[expose] public section
open Filter Topology

namespace Papers.arxiv_2210_12982

/-! ### 1. Prefix Convergence, Block-Repetition Limits, and Purely Periodic CFs -/

section PeriodicAndLimits
/-- Periodic index sequence repeating the entries of `p : List ℕ` modulo `p.length`. -/
def purePeriodicSeq (p : List ℕ) (n : ℕ) : ℕ := p.getD (n % p.length) 0
/-- Definitional indexing formula for `purePeriodicSeq`. -/
theorem purePeriodicSeq_def (p : List ℕ) (n : ℕ) :
    purePeriodicSeq p n = p.getD (n % p.length) 0 := rfl
/-- Initial term `purePeriodicSeq p 0 = p.headD 0`. -/
@[simp] theorem purePeriodicSeq_zero (p : List ℕ) : purePeriodicSeq p 0 = p.headD 0 := by
  cases p <;> simp [purePeriodicSeq_def]
/-- Periodicity `purePeriodicSeq p (n + p.length) = purePeriodicSeq p n`. -/
theorem purePeriodicSeq_add_length (p : List ℕ) (n : ℕ) :
    purePeriodicSeq p (n + p.length) = purePeriodicSeq p n := by
  simp [purePeriodicSeq_def, Nat.add_mod_right]
/-- Lower bound `1 ≤ purePeriodicSeq p n` for a nonempty list `p` of positive naturals. -/
theorem purePeriodicSeq_pos {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) (n : ℕ) :
    1 ≤ purePeriodicSeq p n := by
  have hmod : n % p.length < p.length := Nat.mod_lt n (List.length_pos_iff.mpr hp_ne)
  rw [purePeriodicSeq_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod,
    Option.getD_some]; exact hp_pos p[n % p.length] (List.getElem_mem hmod)
/-- Value of the purely periodic continued fraction `[\overline{p₀, ..., p_{n-1}}]` in `ℝ`. -/
noncomputable def purePeriodicVal (p : List ℕ) : ℝ :=
  GenContFract.infEvalInt (p.headD 0 : ℤ) (purePeriodicSeq p)
/-- Definitional formula for `purePeriodicVal` via `GenContFract.infEvalInt`. -/
theorem purePeriodicVal_def (p : List ℕ) :
    purePeriodicVal p = GenContFract.infEvalInt (p.headD 0 : ℤ) (purePeriodicSeq p) := rfl
/-- Strict lower bound `1 < purePeriodicVal p` for nonempty positive `p`. -/
theorem purePeriodicVal_gt_one {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) :
    1 < purePeriodicVal p := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ purePeriodicSeq p i := fun i _ ↦ purePeriodicSeq_pos hp_ne hp_pos i
  have hhead : (1 : ℝ) ≤ (p.headD 0 : ℤ) := by
    exact_mod_cast (purePeriodicSeq_zero p ▸ purePeriodicSeq_pos hp_ne hp_pos 0 : 1 ≤ p.headD 0)
  linarith [GenContFract.infEvalInt_zero_pos ha,
    (purePeriodicVal_def p ▸ GenContFract.infEvalInt_eq_add (p.headD 0 : ℤ) ha)]
/-- Irrationality of an infinite continued fraction `GenContFract.infEvalInt a₀ a` with positive
partial quotients `0 < a n` for `n ≥ 1`. -/
theorem irrational_infEvalInt_of_pos (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 0 < a n) :
    Irrational (GenContFract.infEvalInt a₀ a) :=
  GenContFract.irrational_infEvalInt a₀ fun n hn ↦ ha n hn
/-- Every purely periodic continued fraction `purePeriodicVal p` on a nonempty positive period
list `p` is irrational. -/
theorem irrational_purePeriodicVal {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) :
    Irrational (purePeriodicVal p) :=
  GenContFract.irrational_infEvalInt (p.headD 0 : ℤ) fun i _ ↦ purePeriodicSeq_pos hp_ne hp_pos i

private lemma continuant_prefix_eq (a : ℕ → ℕ) (n : ℕ) :
    ((GenContFract.continuant (a 0 :: (List.range n).map fun i ↦ a (i + 1)) : ℕ) : ℝ) =
      (GenContFract.cfNumSeqInt (a 0 : ℤ) a n : ℝ) ∧
    ((GenContFract.continuant ((List.range n).map fun i ↦ a (i + 1)) : ℕ) : ℝ) =
      (GenContFract.cfDenSeq a n : ℝ) := by
  refine ⟨?_, by rw [GenContFract.cfDenSeq_eq_continuant, ← continuant_map_natCast (R := ℝ)]⟩
  rw [GenContFract.cfNumSeqInt_eq_continuant, ← continuant_map_intCast (R := ℝ),
    ← continuant_map_natCast (R := ℝ)]; simp [List.map_map, Function.comp_def]

private lemma cfNat_append_prefix_sub_finEvalInt_le (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {n : ℕ} (hn : 1 ≤ n) {l : List ℕ} (hl_tail : ∀ x ∈ l.tail, 0 < x)
    (hpref : ∀ i ≤ n, l[i]? = some (a i)) :
    |(cfNat l : ℝ) - GenContFract.finEvalInt (a 0 : ℤ) a n| ≤
      1 / ((GenContFract.cfDenSeq a n : ℝ) ^ 2) := by
  have hlen : n + 1 ≤ l.length := by
    by_contra hlt; have hs := hpref n le_rfl
    rw [List.getElem?_eq_none (by omega)] at hs; contradiction
  let u : List ℕ := a 0 :: (List.range n).map fun i ↦ a (i + 1); let v : List ℕ := l.drop (n + 1)
  have htake : l.take (n + 1) = u := by
    apply List.ext_getElem (by rw [List.length_take, min_eq_left hlen]; simp [u])
    intro i hi1 _; rw [List.getElem_take]
    have hi_n : i ≤ n := by rw [List.length_take, min_eq_left hlen] at hi1; omega
    have hsome := hpref i hi_n; rw [List.getElem?_eq_getElem (by omega)] at hsome
    rcases i with _ | j
    · simpa [u] using Option.some.inj hsome
    · have hj : j < n := by omega
      simpa [u, List.getElem_map, List.getElem_range] using Option.some.inj hsome
  have hsplit : l = u ++ v := htake ▸ (List.take_append_drop (n + 1) l).symm
  have hv_pos : ∀ x ∈ v, 0 < x := fun x hx ↦ by
    have hx'' := List.mem_of_mem_drop (by simpa [v, List.drop_drop, Nat.add_comm] using hx :
      x ∈ (l.drop 1).drop n); rw [List.drop_one] at hx''; exact hl_tail x hx''
  obtain ⟨hp_eq, hq_eq⟩ := continuant_prefix_eq a n
  have hu_t : u.tail = (List.range n).map fun i ↦ a (i + 1) := rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn; have hsub_n : n - 1 = k := by omega
  have hdu : u.dropLast = a 0 :: (List.range k).map fun i ↦ a (i + 1) := by
    simp only [u, hk, List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil (a (k + 1)) []), List.dropLast_singleton,
      List.append_nil]
  have hdut : u.tail.dropLast = (List.range k).map fun i ↦ a (i + 1) := by
    simp only [u, hk, List.tail_cons, List.range_succ, List.map_append, List.map_singleton,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil (a (k + 1)) []), List.dropLast_singleton,
      List.append_nil]
  have hq_pos : (0 : ℝ) < GenContFract.cfDenSeq a n :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hfin_div := GenContFract.finEvalInt_eq_div (a 0 : ℤ) (n := n) fun j hj _ ↦ ha j hj
  by_cases hv_nil : v = []
  · rw [hsplit, hv_nil, List.append_nil, cfNat_def, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast, hu_t, hp_eq, hq_eq, ← hfin_div, sub_self, abs_zero]; positivity
  · obtain ⟨_, _, hKeq⟩ := concatenationlaw (List.cons_ne_nil _ _) hv_nil
    rw [← hsplit, ite_eq_right (by simp [u]; omega : ¬ (u.length ≤ 1))] at hKeq
    set U : ℝ := ((GenContFract.continuant v : ℕ) : ℝ)
    set V : ℝ := ((GenContFract.continuant v.tail : ℕ) : ℝ)
    have hV_pos : 0 < V :=
      Nat.cast_pos.mpr (continuant_nat_pos_of_pos fun x hx ↦ hv_pos x (List.mem_of_mem_tail hx))
    have hV_le_U : V ≤ U := by
      dsimp only [U, V]; exact_mod_cast GenContFract.continuant_tail_le_continuant hv_pos
    have hden_pos : 0 < (GenContFract.cfDenSeq a n : ℝ) * U +
        (GenContFract.cfDenSeq a (n - 1) : ℝ) * V := by
      have : 0 < U := hV_pos.trans_le hV_le_U; positivity
    have hcas : (GenContFract.cfNumSeqInt (a 0 : ℤ) a (n - 1) : ℝ) *
        (GenContFract.cfDenSeq a n : ℝ) - (GenContFract.cfNumSeqInt (a 0 : ℤ) a n : ℝ) *
        (GenContFract.cfDenSeq a (n - 1) : ℝ) = (-1 : ℝ) ^ n := by
      rw [hsub_n, hk]; exact_mod_cast GenContFract.cfNumSeqInt_mul_cfDenSeq_sub (a 0 : ℤ) a k
    have hcf : (cfNat l : ℝ) = ((GenContFract.cfNumSeqInt (a 0 : ℤ) a n : ℝ) * U +
          (GenContFract.cfNumSeqInt (a 0 : ℤ) a (n - 1) : ℝ) * V) /
        ((GenContFract.cfDenSeq a n : ℝ) * U + (GenContFract.cfDenSeq a (n - 1) : ℝ) * V) := by
      rw [← hKeq, Rat.cast_div]; push_cast
      rw [hdu, hdut, hu_t, hsub_n, hp_eq, hq_eq,
        (continuant_prefix_eq a k).1, (continuant_prefix_eq a k).2]
    have hdiff : (cfNat l : ℝ) - GenContFract.finEvalInt (a 0 : ℤ) a n = (-1 : ℝ) ^ n * V /
        ((GenContFract.cfDenSeq a n : ℝ) * ((GenContFract.cfDenSeq a n : ℝ) * U +
          (GenContFract.cfDenSeq a (n - 1) : ℝ) * V)) := by
      rw [hcf, hfin_div, div_sub_div _ _ hden_pos.ne' hq_pos.ne',
        div_eq_div_iff (mul_ne_zero hden_pos.ne' hq_pos.ne') (mul_ne_zero hq_pos.ne' hden_pos.ne')]
      linear_combination V * (GenContFract.cfDenSeq a n : ℝ) *
        ((GenContFract.cfDenSeq a n : ℝ) * U + (GenContFract.cfDenSeq a (n - 1) : ℝ) * V) * hcas
    rw [hdiff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hV_pos, abs_of_pos (mul_pos hq_pos hden_pos)]
    have hden_ge : (GenContFract.cfDenSeq a n : ℝ) ^ 2 * V ≤ (GenContFract.cfDenSeq a n : ℝ) *
        ((GenContFract.cfDenSeq a n : ℝ) * U + (GenContFract.cfDenSeq a (n - 1) : ℝ) * V) := by
      have : 0 ≤ (GenContFract.cfDenSeq a (n - 1) : ℝ) * V := by positivity
      nlinarith
    exact (div_le_div_of_nonneg_left hV_pos.le (by positivity) hden_ge).trans_eq
      (by field_simp [hq_pos.ne', hV_pos.ne'])

/-- Convergence of finite continued fractions `cfNat (l m)` whose initial segments stabilize to an
infinite positive sequence `a`. -/
theorem tendsto_cfNat_prefix_of_infSeq {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {l : ℕ → List ℕ} (hl_tail : ∀ m, ∀ x ∈ (l m).tail, 0 < x)
    (hpref : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∀ i ≤ n, (l m)[i]? = some (a i)) :
    Tendsto (fun m ↦ (cfNat (l m) : ℝ)) atTop (𝓝 (GenContFract.infEvalInt (a 0 : ℤ) a)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
  set n : ℕ := N₀ + 1; obtain ⟨M, hM⟩ := hpref n; refine ⟨M, fun m hm ↦ ?_⟩
  have h1 := cfNat_append_prefix_sub_finEvalInt_le a ha (by omega : 1 ≤ n) (hl_tail m) (hM m hm)
  have h2 := GenContFract.abs_infEvalInt_sub_finEvalInt_lt (a 0 : ℤ) ha n
  have hqn : (n : ℝ) ≤ GenContFract.cfDenSeq a n := by
    exact_mod_cast GenContFract.le_cfDenSeq (a := a) (n := n) fun j hj _ ↦ ha j hj
  have hqn1 : (n : ℝ) ≤ GenContFract.cfDenSeq a (n + 1) := by
    have := GenContFract.le_cfDenSeq (a := a) (n := n + 1) fun j hj _ ↦ ha j hj
    exact_mod_cast (by omega : n ≤ GenContFract.cfDenSeq a (n + 1))
  have hden : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.dist_eq]
  linarith [one_div_le_one_div_of_le hden
      (by nlinarith : (n : ℝ) ≤ (GenContFract.cfDenSeq a n) ^ 2),
    one_div_le_one_div_of_le hden (by nlinarith :
      (n : ℝ) ≤ (GenContFract.cfDenSeq a n : ℝ) * GenContFract.cfDenSeq a (n + 1)),
    show 1 / (n : ℝ) < ε / 2 by simpa [n] using hN₀,
    show |(cfNat (l m) : ℝ) - GenContFract.infEvalInt (a 0 : ℤ) a| ≤
      |(cfNat (l m) : ℝ) - GenContFract.finEvalInt (a 0 : ℤ) a n| +
        |GenContFract.infEvalInt (a 0 : ℤ) a - GenContFract.finEvalInt (a 0 : ℤ) a n| by
      rw [abs_sub_comm (GenContFract.infEvalInt (a 0 : ℤ) a)]; exact abs_sub_le _ _ _]
/-- Coordinatewise prefix stabilization implies `cfNat (l m) → GenContFract.infEvalInt (a 0) a`. -/
theorem tendsto_cfNat_of_stabilize {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {l : ℕ → List ℕ} (hl_tail : ∀ m, ∀ x ∈ (l m).tail, 0 < x)
    (hstab : ∀ i : ℕ, ∃ M : ℕ, ∀ m ≥ M, (l m)[i]? = some (a i)) :
    Tendsto (fun m ↦ (cfNat (l m) : ℝ)) atTop (𝓝 (GenContFract.infEvalInt (a 0 : ℤ) a)) := by
  refine tendsto_cfNat_prefix_of_infSeq ha hl_tail fun n ↦ ?_
  induction n with
  | zero => obtain ⟨M, hM⟩ := hstab 0
            exact ⟨M, fun m hm i hi ↦ by rw [Nat.le_zero.mp hi]; exact hM m hm⟩
  | succ k ih =>
    obtain ⟨M₁, hM₁⟩ := ih; obtain ⟨M₂, hM₂⟩ := hstab (k + 1)
    exact ⟨max M₁ M₂, fun m hm i hi ↦ (Nat.lt_or_eq_of_le hi).elim
      (fun h ↦ hM₁ m (le_trans (le_max_left _ _) hm) i (Nat.lt_succ_iff.mp h))
      (fun h ↦ h ▸ hM₂ m (le_trans (le_max_right _ _) hm))⟩

private lemma getElem?_flatten_replicate (p : List ℕ) :
    ∀ k i : ℕ, i < (List.replicate k p).flatten.length →
      ((List.replicate k p).flatten)[i]? = some (purePeriodicSeq p i) := by
  intro k; induction k with | zero => intro i hi; simp at hi | succ k ih =>
    intro i hi; rw [List.replicate_succ, List.flatten_cons] at hi ⊢
    by_cases hlt : i < p.length
    · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, purePeriodicSeq_def,
        Nat.mod_eq_of_lt hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · have hge : p.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge,
        ih (i - p.length) (by rw [List.length_append] at hi; omega),
        purePeriodicSeq_def, purePeriodicSeq_def, ← Nat.mod_eq_sub_mod hge]

/-- Limit of repeated period blocks `(List.replicate (m + 1) p).flatten ++ v` equals
`purePeriodicVal p`. -/
theorem tendsto_cfReal_replicate_append {p v : List ℕ} (hp_ne : p ≠ [])
    (hp_pos : ∀ x ∈ p, 0 < x) (hv_pos : ∀ x ∈ v, 0 < x) :
    Tendsto (fun m ↦ (cfNat (List.flatten (List.replicate (m + 1) p) ++ v) : ℝ))
      atTop (𝓝 (purePeriodicVal p)) := by
  have hp_len : 1 ≤ p.length := List.length_pos_iff.mpr hp_ne
  rw [purePeriodicVal_def, ← purePeriodicSeq_zero]
  refine tendsto_cfNat_prefix_of_infSeq (fun i _ ↦ purePeriodicSeq_pos hp_ne hp_pos i)
    (fun m x hx ↦ (List.mem_append.mp (List.mem_of_mem_tail hx)).elim (fun hfl ↦ by
      obtain ⟨b, hb, hm⟩ := List.mem_flatten.mp hfl; rw [List.eq_of_mem_replicate hb] at hm
      exact hp_pos x hm) (hv_pos x)) fun n ↦ ⟨n, fun m hm i hi ↦ ?_⟩
  have hfl_len : n + 1 ≤ (List.replicate (m + 1) p).flatten.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]; nlinarith
  rw [List.getElem?_append_left (by omega), getElem?_flatten_replicate p (m + 1) i (by omega)]
/-- Möbius limit formula `(P * ξ + Q') / (Q * ξ + Q'')` for a fixed prefix `u` followed by
repeated period blocks `p` with periodic value `ξ = purePeriodicVal p`. -/
theorem tendsto_cfReal_append_replicate {u p : List ℕ} (hu_ne : u ≠ [])
    (hu_pos : ∀ x ∈ u, 0 < x) (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) :
    let ξ := purePeriodicVal p; let P : ℝ := ((GenContFract.continuant u : ℕ) : ℝ)
    let Q : ℝ := ((GenContFract.continuant u.tail : ℕ) : ℝ)
    let Q' : ℝ := ((GenContFract.continuant u.dropLast : ℕ) : ℝ)
    let Q'' : ℝ := if u.length ≤ 1 then 0 else ((GenContFract.continuant u.tail.dropLast : ℕ) : ℝ)
    Tendsto (fun m ↦ (cfNat (u ++ List.flatten (List.replicate (m + 1) p)) : ℝ))
      atTop (𝓝 ((P * ξ + Q') / (Q * ξ + Q''))) := by
  dsimp only
  set ξ := purePeriodicVal p; set P : ℝ := ((GenContFract.continuant u : ℕ) : ℝ)
  set Q : ℝ := ((GenContFract.continuant u.tail : ℕ) : ℝ)
  set Q' : ℝ := ((GenContFract.continuant u.dropLast : ℕ) : ℝ)
  set Q'' : ℝ := if u.length ≤ 1 then 0 else ((GenContFract.continuant u.tail.dropLast : ℕ) : ℝ)
  have hξ_pos : 0 < ξ := zero_lt_one.trans (purePeriodicVal_gt_one hp_ne hp_pos)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos hu_pos)
  have hQ''_nn : 0 ≤ Q'' := by dsimp [Q'']; split_ifs <;> positivity
  have hym : Tendsto (fun m ↦ (cfNat (List.replicate (m + 1) p).flatten : ℝ)) atTop (𝓝 ξ) := by
    simpa using tendsto_cfReal_replicate_append (v := []) hp_ne hp_pos (by simp)
  have hquot : Tendsto (fun m ↦ (P * (cfNat (List.replicate (m + 1) p).flatten : ℝ) + Q') /
      (Q * (cfNat (List.replicate (m + 1) p).flatten : ℝ) + Q''))
      atTop (𝓝 ((P * ξ + Q') / (Q * ξ + Q''))) :=
    ((tendsto_const_nhds.mul hym).add tendsto_const_nhds).div
      ((tendsto_const_nhds.mul hym).add tendsto_const_nhds) (by positivity : 0 < Q * ξ + Q'').ne'
  refine hquot.congr fun m ↦ ?_
  set bm := (List.replicate (m + 1) p).flatten
  have hbm_ne : bm ≠ [] := fun h0 ↦ by
    have : bm.length = 0 := by rw [h0]; simp
    have : bm.length = (m + 1) * p.length := by
      simp [bm, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have := List.length_pos_iff.mpr hp_ne; nlinarith
  have hbm_pos : ∀ x ∈ bm, 0 < x := fun x hx ↦ by
    obtain ⟨b, hb, hm⟩ := List.mem_flatten.mp hx; rw [List.eq_of_mem_replicate hb] at hm
    exact hp_pos x hm
  obtain ⟨_, _, hcat⟩ := concatenationlaw hu_ne hbm_ne
  have hU_pos : (0 : ℝ) < ((GenContFract.continuant bm : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (continuant_nat_pos_of_pos hbm_pos)
  have hV_pos : (0 : ℝ) < ((GenContFract.continuant bm.tail : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos hbm_pos)
  rw [← hcat, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_add, Nat.cast_add,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    (by dsimp only [Q'']; split_ifs <;> simp :
      ((if u.length ≤ 1 then 0 else GenContFract.continuant u.tail.dropLast : ℕ) : ℝ) = Q''),
    (by rw [cfNat_def]; push_cast; rfl : (cfNat bm : ℝ) =
      ((GenContFract.continuant bm : ℕ) : ℝ) / ((GenContFract.continuant bm.tail : ℕ) : ℝ))]
  dsimp only [P, Q, Q']
  field_simp [hV_pos.ne',
    (by positivity : 0 < Q * (((GenContFract.continuant bm : ℕ) : ℝ) /
      ((GenContFract.continuant bm.tail : ℕ) : ℝ)) + Q'').ne',
    (by positivity : 0 < Q * ((GenContFract.continuant bm : ℕ) : ℝ) +
      Q'' * ((GenContFract.continuant bm.tail : ℕ) : ℝ)).ne']

/-! ### 2. Purely Periodic Quadratic Irrationals -/

/-- Möbius fixed-point relation `ξ = (ξ * A_n + A_pred) / (ξ * B_n + B_pred)` for
`ξ = purePeriodicVal p`. -/
theorem purePeriodicVal_eq_div {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) :
    let ξ := purePeriodicVal p; let A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
    let A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
    let B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
    let B_pred : ℝ :=
      if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
    ξ = (ξ * A_n + A_pred) / (ξ * B_n + B_pred) := by
  dsimp only
  have hlim1 : Tendsto (fun m ↦ (cfNat (p ++ (List.replicate (m + 1) p).flatten) : ℝ))
      atTop (𝓝 (purePeriodicVal p)) :=
    ((tendsto_cfReal_replicate_append (v := []) hp_ne hp_pos (by simp)).comp
      (tendsto_add_atTop_nat 1)).congr fun m ↦ by
      simp [Function.comp_apply, List.replicate_succ, List.flatten_cons]
  nth_rw 1 [tendsto_nhds_unique hlim1 (tendsto_cfReal_append_replicate hp_ne hp_pos hp_ne hp_pos)]
  ring
/-- Quadratic equation `B_n * ξ ^ 2 + (B_pred - A_n) * ξ - A_pred = 0` satisfied by
`ξ = purePeriodicVal p`. -/
theorem purePeriodicVal_quadratic {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) :
    let ξ := purePeriodicVal p; let A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
    let A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
    let B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
    let B_pred : ℝ :=
      if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
    B_n * ξ ^ 2 + (B_pred - A_n) * ξ - A_pred = 0 := by
  dsimp only; set B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
  set B_pred : ℝ := if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
  have hξ_pos : 0 < purePeriodicVal p := zero_lt_one.trans (purePeriodicVal_gt_one hp_ne hp_pos)
  have hB_pos : 0 < B_n := Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos hp_pos)
  have hB_nn : 0 ≤ B_pred := by dsimp [B_pred]; split_ifs <;> positivity
  have hmul := congrArg (· * (purePeriodicVal p * B_n + B_pred))
    (purePeriodicVal_eq_div hp_ne hp_pos)
  rw [div_mul_cancel₀ _ (by positivity : 0 < purePeriodicVal p * B_n + B_pred).ne'] at hmul
  linear_combination hmul
/-- Every purely periodic continued fraction `purePeriodicVal p` on a nonempty positive period
list `p` is a quadratic irrational. -/
theorem isQuadraticIrrational_purePeriodicVal {p : List ℕ} (hp_ne : p ≠ [])
    (hp_pos : ∀ x ∈ p, 0 < x) : Real.IsQuadraticIrrational (purePeriodicVal p) := by
  refine ⟨irrational_purePeriodicVal hp_ne hp_pos,
    ((GenContFract.continuant p.tail : ℕ) : ℤ),
    (if p.length ≤ 1 then (0 : ℤ) else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℤ)) -
      ((GenContFract.continuant p : ℕ) : ℤ),
    -((GenContFract.continuant p.dropLast : ℕ) : ℤ),
    Nat.cast_ne_zero.mpr (continuant_tail_nat_pos_of_pos hp_pos).ne', ?_⟩
  have hq := purePeriodicVal_quadratic hp_ne hp_pos; dsimp only at hq
  push_cast; linear_combination hq
/-- Positive-root radical formula for `purePeriodicVal p` in terms of continuants of `p`. -/
theorem purePeriodicVal_eq_sqrt {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ x ∈ p, 0 < x) :
    let A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
    let A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
    let B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
    let B_pred : ℝ :=
      if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
    purePeriodicVal p = (A_n - B_pred + √((A_n - B_pred) ^ 2 + 4 * A_pred * B_n)) / (2 * B_n) := by
  dsimp only; have hquad := purePeriodicVal_quadratic hp_ne hp_pos
  have hξ_pos : 0 < purePeriodicVal p := zero_lt_one.trans (purePeriodicVal_gt_one hp_ne hp_pos)
  set A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
  set B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
  set A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
  set B_pred : ℝ := if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
  have hB_pos : 0 < B_n := Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos hp_pos)
  have hA_pos : 0 < A_pred :=
    Nat.cast_pos.mpr (continuant_nat_pos_of_pos fun x hx ↦ hp_pos x (List.dropLast_subset p hx))
  have hsq : (2 * B_n * purePeriodicVal p - (A_n - B_pred)) ^ 2 =
      (A_n - B_pred) ^ 2 + 4 * A_pred * B_n := by linear_combination 4 * B_n * hquad
  have hlin : 0 < B_n * purePeriodicVal p + B_pred - A_n :=
    pos_of_mul_pos_right ((by linear_combination hquad :
      purePeriodicVal p * (B_n * purePeriodicVal p + B_pred - A_n) = A_pred).symm ▸ hA_pos)
      hξ_pos.le
  rw [← hsq, Real.sqrt_sq (by linarith [mul_pos hB_pos hξ_pos])]; field_simp [hB_pos.ne']; ring

/-! ### 3. Period-Shift Identities -/

private lemma rotate_eq_drop_append_take {α : Type*} (p : List α) {k : ℕ} (hk : k ≤ p.length) :
    p.rotate k = p.drop k ++ p.take k := by
  apply List.ext_getElem (by rw [List.length_rotate]; simp; omega)
  intro i hi1 _; have hip : i < p.length := by simpa [List.length_rotate] using hi1
  rw [List.getElem_rotate]; by_cases hlt : i < (p.drop k).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    simp only [show (i + k) % p.length = k + i by
      rw [Nat.add_comm, Nat.mod_eq_of_lt (by simp at hlt; omega)]]
  · simp [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take,
      show (i + k) % p.length = i - (p.drop k).length by
        rw [List.length_drop, show i + k = (i - (p.length - k)) + p.length by simp at hlt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by simp at hlt; omega)]]
private lemma append_flatten_replicate_append (u v : List ℕ) (m : ℕ) :
    u ++ (List.replicate (m + 1) (v ++ u)).flatten =
      (List.replicate (m + 1) (u ++ v)).flatten ++ u := by
  induction m with | zero => simp [List.append_assoc] | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc, ← List.append_assoc u v u,
      List.append_assoc (u ++ v) u _, ih]
    simp [List.replicate_succ, List.flatten_cons, List.append_assoc]
private lemma continuant_dropLast_mul_tail_sub_ne {w : List ℕ} (hw : w ≠ []) :
    ((GenContFract.continuant w.dropLast : ℕ) : ℝ) * ((GenContFract.continuant w.tail : ℕ) : ℝ) -
      ((GenContFract.continuant w : ℕ) : ℝ) * (if w.length ≤ 1 then 0 else
        ((GenContFract.continuant w.tail.dropLast : ℕ) : ℝ)) ≠ 0 := by
  match w with
  | [] => exact absurd rfl hw
  | [_] => simp
  | x :: y :: rest =>
    rcases (y :: rest).eq_nil_or_concat with hnil | ⟨m, z, hm⟩
    · exact absurd hnil (List.cons_ne_nil y rest)
    · rw [List.concat_eq_append] at hm
      rw [ite_eq_right (by simp : ¬ ((x :: y :: rest).length ≤ 1)),
        show (x :: y :: rest).dropLast = x :: m by
          rw [hm, ← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil z []),
            List.dropLast_singleton, List.append_nil],
        show (x :: y :: rest).tail.dropLast = m by
          rw [List.tail_cons, hm, List.dropLast_append_of_ne_nil (List.cons_ne_nil z []),
            List.dropLast_singleton, List.append_nil], List.tail_cons]
      have hcas' : ((GenContFract.continuant (x :: y :: rest) : ℕ) : ℝ) *
          ((GenContFract.continuant m : ℕ) : ℝ) - ((GenContFract.continuant (x :: m) : ℕ) : ℝ) *
          ((GenContFract.continuant (y :: rest) : ℕ) : ℝ) = (-1 : ℝ) ^ m.length := by
        rw [hm, ← continuant_map_natCast (R := ℝ), ← continuant_map_natCast (R := ℝ),
          ← continuant_map_natCast (R := ℝ), ← continuant_map_natCast (R := ℝ)]
        simpa [List.length_map] using GenContFract.continuant_mul_sub_mul (x : ℝ) (m.map Nat.cast) z
      intro h0
      exact (pow_ne_zero m.length (by norm_num : (-1 : ℝ) ≠ 0)) (by linear_combination -hcas' - h0)

/-- Möbius transformation and inverse relating `purePeriodicVal p` and
`purePeriodicVal (p.rotate k)` via the continuants of `p.take k`. -/
theorem purePeriodicVal_rotate_eq_periodshift1 {p : List ℕ} {k : ℕ}
    (hk_pos : 0 < k) (hk_lt : k < p.length) (hp_pos : ∀ x ∈ p, 0 < x) :
    let u := p.take k; let ξ := purePeriodicVal p; let σ := purePeriodicVal (p.rotate k)
    let A_k : ℝ := ((GenContFract.continuant u : ℕ) : ℝ)
    let A_pred : ℝ := ((GenContFract.continuant u.dropLast : ℕ) : ℝ)
    let B_k : ℝ := ((GenContFract.continuant u.tail : ℕ) : ℝ)
    let B_pred : ℝ :=
      if u.length ≤ 1 then 0 else ((GenContFract.continuant u.tail.dropLast : ℕ) : ℝ)
    ξ = (σ * A_k + A_pred) / (σ * B_k + B_pred) ∧
      σ = (A_pred - ξ * B_pred) / (ξ * B_k - A_k) := by
  dsimp only
  set u := p.take k; set ξ := purePeriodicVal p; set σ := purePeriodicVal (p.rotate k)
  set A_k : ℝ := ((GenContFract.continuant u : ℕ) : ℝ)
  set A_pred : ℝ := ((GenContFract.continuant u.dropLast : ℕ) : ℝ)
  set B_k : ℝ := ((GenContFract.continuant u.tail : ℕ) : ℝ)
  set B_pred : ℝ := if u.length ≤ 1 then 0 else ((GenContFract.continuant u.tail.dropLast : ℕ) : ℝ)
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu_ne : u ≠ [] := by
    rw [← List.length_pos_iff, List.length_take_of_le hk_lt.le]; exact hk_pos
  have hu_pos : ∀ x ∈ u, 0 < x := fun x hx ↦ hp_pos x (List.mem_of_mem_take hx)
  have hrot_ne : p.rotate k ≠ [] := by rw [← List.length_pos_iff, List.length_rotate]; omega
  have hrot_pos : ∀ x ∈ p.rotate k, 0 < x := fun x hx ↦ hp_pos x (List.mem_rotate.mp hx)
  have hξ_eq : ξ = (σ * A_k + A_pred) / (σ * B_k + B_pred) := by
    have hlim1 : Tendsto (fun m ↦ (cfNat (u ++ (List.replicate (m + 1) (p.rotate k)).flatten) : ℝ))
        atTop (𝓝 ξ) := (tendsto_cfReal_replicate_append hp_ne hp_pos hu_pos).congr fun m ↦ by
      rw [rotate_eq_drop_append_take p hk_lt.le, append_flatten_replicate_append,
        ← (List.take_append_drop k p).symm]
    rw [tendsto_nhds_unique hlim1 (tendsto_cfReal_append_replicate hu_ne hu_pos hrot_ne hrot_pos)]
    ring
  have hσ_pos : 0 < σ := zero_lt_one.trans (purePeriodicVal_gt_one hrot_ne hrot_pos)
  have hB_pos : 0 < B_k := Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos hu_pos)
  have hB_nn : 0 ≤ B_pred := by dsimp [B_pred]; split_ifs <;> positivity
  have hmul : ξ * (σ * B_k + B_pred) = σ * A_k + A_pred := by
    have h := congrArg (· * (σ * B_k + B_pred)) hξ_eq
    rwa [div_mul_cancel₀ _ (by positivity : 0 < σ * B_k + B_pred).ne'] at h
  have hξB_ne : ξ * B_k - A_k ≠ 0 := fun h0 ↦ continuant_dropLast_mul_tail_sub_ne hu_ne
    (by dsimp only [A_k, A_pred, B_k, B_pred] at hmul h0 ⊢
        linear_combination (σ * B_k + B_pred) * h0 - B_k * hmul)
  exact ⟨hξ_eq, by rw [eq_div_iff hξB_ne]; linear_combination hmul⟩

private lemma continuant_map_natCast_append_real (v : List ℕ) (hv : v ≠ []) (ξ : ℝ) :
    GenContFract.continuant (v.map (Nat.cast : ℕ → ℝ) ++ [ξ]) =
      ((GenContFract.continuant v : ℕ) : ℝ) * ξ +
        ((GenContFract.continuant v.dropLast : ℕ) : ℝ) := by
  rw [GenContFract.continuant_concat (by simpa using hv) ξ, continuant_map_natCast,
    ← List.map_dropLast, continuant_map_natCast]
private lemma continuant_tail_map_natCast_append_real (v : List ℕ) (hv : v ≠ []) (ξ : ℝ) :
    GenContFract.continuant (v.tail.map (Nat.cast : ℕ → ℝ) ++ [ξ]) =
      ((GenContFract.continuant v.tail : ℕ) : ℝ) * ξ +
        if v.length ≤ 1 then 0 else ((GenContFract.continuant v.tail.dropLast : ℕ) : ℝ) := by
  cases v with | nil => exact absurd rfl hv | cons _ t => cases t with | nil => simp | cons b tl =>
    simp only [List.tail_cons, List.length_cons, show ¬ (tl.length + 1 + 1 ≤ 1) by omega,
      ite_false]
    exact continuant_map_natCast_append_real (b :: tl) (List.cons_ne_nil b tl) ξ

/-- Suffix continuant quotient formula expressing `purePeriodicVal (p.rotate k)` via `p.drop k` and
`ξ = purePeriodicVal p`. -/
theorem purePeriodicVal_rotate_eq_periodshift2 {p : List ℕ} {k : ℕ}
    (hk_pos : 0 < k) (hk_lt : k < p.length) (hp_pos : ∀ x ∈ p, 0 < x) :
    let v := p.drop k; let ξ := purePeriodicVal p
    purePeriodicVal (p.rotate k) =
      GenContFract.continuant (v.map (Nat.cast : ℕ → ℝ) ++ [ξ]) /
        GenContFract.continuant (v.tail.map (Nat.cast : ℕ → ℝ) ++ [ξ]) := by
  dsimp only; set u := p.take k; set v := p.drop k; set ξ := purePeriodicVal p
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv_ne : v ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
  have hv_pos : ∀ x ∈ v, 0 < x := fun x hx ↦ hp_pos x (List.mem_of_mem_drop hx)
  have hlim1 : Tendsto (fun m ↦ (cfNat (v ++ (List.replicate (m + 1) p).flatten) : ℝ))
      atTop (𝓝 (purePeriodicVal (p.rotate k))) :=
    (tendsto_cfReal_replicate_append (by rw [← List.length_pos_iff, List.length_rotate]; omega)
      (fun x hx ↦ hp_pos x (List.mem_rotate.mp hx)) hv_pos).congr fun m ↦ by
      rw [rotate_eq_drop_append_take p hk_lt.le, ← append_flatten_replicate_append v u m,
        ← (List.take_append_drop k p).symm]
  rw [tendsto_nhds_unique hlim1 (tendsto_cfReal_append_replicate hv_ne hv_pos hp_ne hp_pos),
    continuant_map_natCast_append_real v hv_ne ξ,
    continuant_tail_map_natCast_append_real v hv_ne ξ]

/-! ### 4. Conjugate Reversal and Reverse Period Shift -/

/-- Galois conjugate `purePeriodicConj p` of `purePeriodicVal p`. -/
noncomputable def purePeriodicConj (p : List ℕ) : ℝ :=
  let A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
  let A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
  let B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
  let B_pred : ℝ := if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
  (A_n - B_pred - √((A_n - B_pred) ^ 2 + 4 * A_pred * B_n)) / (2 * B_n)
/-- Definitional radical formula for `purePeriodicConj`. -/
theorem purePeriodicConj_def (p : List ℕ) : purePeriodicConj p =
    (let A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
     let A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
     let B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
     let B_pred : ℝ :=
       if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
     (A_n - B_pred - √((A_n - B_pred) ^ 2 + 4 * A_pred * B_n)) / (2 * B_n)) := rfl

private lemma continuants_reverse_real_eq (p : List ℕ) (hp_ne : p ≠ []) :
    ((GenContFract.continuant p.reverse : ℕ) : ℝ) = ((GenContFract.continuant p : ℕ) : ℝ) ∧
    ((GenContFract.continuant p.reverse.dropLast : ℕ) : ℝ) =
      ((GenContFract.continuant p.tail : ℕ) : ℝ) ∧
    ((GenContFract.continuant p.reverse.tail : ℕ) : ℝ) =
      ((GenContFract.continuant p.dropLast : ℕ) : ℝ) ∧
    (if p.reverse.length ≤ 1 then (0 : ℝ) else
      ((GenContFract.continuant p.reverse.tail.dropLast : ℕ) : ℝ)) =
      if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ) := by
  refine ⟨by exact_mod_cast GenContFract.continuant_reverse p, ?_, ?_, ?_⟩
  · match p with
    | [] => exact absurd rfl hp_ne
    | [x] => simp
    | x :: y :: rest =>
      rw [List.reverse_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil x []),
        List.dropLast_singleton, List.append_nil, GenContFract.continuant_reverse, List.tail_cons]
  · rcases p.eq_nil_or_concat with rfl | ⟨r, z, rfl⟩
    · exact absurd rfl hp_ne
    · rw [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.tail_cons, GenContFract.continuant_reverse,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil z []), List.dropLast_singleton,
        List.append_nil]
  · match p with
    | [] => exact absurd rfl hp_ne
    | [_] => simp
    | [_, _] => simp
    | x :: y :: z :: rest =>
      rw [ite_eq_right (by simp : ¬ ((x :: y :: z :: rest).reverse.length ≤ 1)),
        ite_eq_right (by simp : ¬ ((x :: y :: z :: rest).length ≤ 1))]
      rcases (y :: z :: rest).eq_nil_or_concat with h0 | ⟨m, w, hm⟩
      · simp at h0
      · rw [List.concat_eq_append] at hm
        have hp_eq : x :: y :: z :: rest = x :: (m ++ [w]) := by rw [hm]
        rw [show (x :: y :: z :: rest).reverse.tail.dropLast = m.reverse by
            rw [hp_eq, List.reverse_cons, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.cons_append, List.tail_cons,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil x []), List.dropLast_singleton,
              List.append_nil],
          show (x :: y :: z :: rest).tail.dropLast = m by
            rw [hp_eq, List.tail_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil w []),
              List.dropLast_singleton, List.append_nil], GenContFract.continuant_reverse]

/-- Galois reversal identity `purePeriodicVal p.reverse = -1 / purePeriodicConj p` and enclosure
`-1 < purePeriodicConj p < 0`. -/
theorem purePeriodicVal_reverse_eq_neg_inv_conj {p : List ℕ} (hp_ne : p ≠ [])
    (hp_pos : ∀ x ∈ p, 0 < x) : purePeriodicVal p.reverse = -1 / purePeriodicConj p ∧
      -1 < purePeriodicConj p ∧ purePeriodicConj p < 0 := by
  have hrev_ne : p.reverse ≠ [] := by simpa using hp_ne
  have hrev_pos : ∀ x ∈ p.reverse, 0 < x := fun x hx ↦ hp_pos x (List.mem_reverse.mp hx)
  have hη_gt1 : 1 < purePeriodicVal p.reverse := purePeriodicVal_gt_one hrev_ne hrev_pos
  obtain ⟨hAn, hApred, hBn, hBpred⟩ := continuants_reverse_real_eq p hp_ne
  set A_n : ℝ := ((GenContFract.continuant p : ℕ) : ℝ)
  set A_pred : ℝ := ((GenContFract.continuant p.dropLast : ℕ) : ℝ)
  set B_n : ℝ := ((GenContFract.continuant p.tail : ℕ) : ℝ)
  set B_pred : ℝ := if p.length ≤ 1 then 0 else ((GenContFract.continuant p.tail.dropLast : ℕ) : ℝ)
  have hA_pos : 0 < A_pred :=
    Nat.cast_pos.mpr (continuant_nat_pos_of_pos fun x hx ↦ hp_pos x (List.dropLast_subset p hx))
  have hB_pos : 0 < B_n := Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos hp_pos)
  set D : ℝ := (A_n - B_pred) ^ 2 + 4 * A_pred * B_n
  have hprod : purePeriodicConj p * purePeriodicVal p.reverse = -1 := by
    rw [show purePeriodicConj p = (A_n - B_pred - √D) / (2 * B_n) from rfl,
      show purePeriodicVal p.reverse = (A_n - B_pred + √D) / (2 * A_pred) by
        rw [purePeriodicVal_eq_sqrt hrev_ne hrev_pos, hAn, hApred, hBn, hBpred,
          show (A_n - B_pred) ^ 2 + 4 * B_n * A_pred = D by
            change (A_n - B_pred) ^ 2 + 4 * B_n * A_pred =
              (A_n - B_pred) ^ 2 + 4 * A_pred * B_n; ring]]
    field_simp [hB_pos.ne', hA_pos.ne']
    rw [show (A_n - B_pred - √D) * (A_n - B_pred + √D) = (A_n - B_pred) ^ 2 - √D ^ 2 by ring,
      Real.sq_sqrt (by positivity)]; dsimp only [D]; ring
  have hconj_ne : purePeriodicConj p ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod; norm_num at hprod
  have hmain : purePeriodicVal p.reverse = -1 / purePeriodicConj p := by
    rw [eq_div_iff hconj_ne]; linarith [mul_comm (purePeriodicConj p) (purePeriodicVal p.reverse)]
  have hneg : purePeriodicConj p = -(purePeriodicVal p.reverse)⁻¹ := by
    rw [hmain]; field_simp [hconj_ne]
  exact ⟨hmain, by rw [hneg, neg_lt_neg_iff]; exact inv_lt_one_of_one_lt₀ hη_gt1,
    by rw [hneg]; exact neg_lt_zero.mpr (inv_pos.mpr (zero_lt_one.trans hη_gt1))⟩
/-- Reverse period-shift identities expressing `purePeriodicVal (p.reverse.rotate (p.length - k))`
both in terms of `purePeriodicVal p.reverse` and via `purePeriodicConj p`. -/
theorem purePeriodicVal_reverse_rotate_eq_reverseperiodshift {p : List ℕ} {k : ℕ}
    (hk_pos : 0 < k) (hk_lt : k < p.length) (hp_pos : ∀ x ∈ p, 0 < x) :
    let v := p.drop k; let τ := purePeriodicVal (p.reverse.rotate (p.length - k))
    let η := purePeriodicVal p.reverse; let ξ' := purePeriodicConj p
    let B_sub : ℝ :=
      if v.length ≤ 1 then 0 else ((GenContFract.continuant v.tail.dropLast : ℕ) : ℝ)
    τ = (((GenContFract.continuant v.tail : ℕ) : ℝ) - η * B_sub) /
          (η * ((GenContFract.continuant v.dropLast : ℕ) : ℝ) -
            ((GenContFract.continuant v : ℕ) : ℝ)) ∧
      τ = -(GenContFract.continuant (v.tail.map (Nat.cast : ℕ → ℝ) ++ [ξ']) /
          GenContFract.continuant (v.map (Nat.cast : ℕ → ℝ) ++ [ξ'])) := by
  dsimp only
  set v := p.drop k; set τ := purePeriodicVal (p.reverse.rotate (p.length - k))
  set η := purePeriodicVal p.reverse; set ξ' := purePeriodicConj p
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrev_len : p.reverse.length = p.length := List.length_reverse
  have hrev_pos : ∀ x ∈ p.reverse, 0 < x := fun x hx ↦ hp_pos x (List.mem_reverse.mp hx)
  obtain ⟨_, hshift⟩ := purePeriodicVal_rotate_eq_periodshift1 (by omega : 0 < p.length - k)
    (by rw [hrev_len]; omega) hrev_pos
  have hv_ne : v ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
  obtain ⟨hAn, hApred, hBn, hBpred⟩ := continuants_reverse_real_eq v hv_ne
  rw [show p.reverse.take (p.length - k) = v.reverse by
    conv_lhs => rw [(List.take_append_drop k p).symm, List.reverse_append,
      show (p.take k ++ v).length - k = v.reverse.length by simp [v]]
    exact List.take_left, hAn, hApred, hBn, hBpred] at hshift
  refine ⟨hshift, ?_⟩
  obtain ⟨hη_conj, _, hconj_neg⟩ := purePeriodicVal_reverse_eq_neg_inv_conj hp_ne hp_pos
  have hξ'_ne : ξ' ≠ 0 := hconj_neg.ne
  have hden_ne : ((GenContFract.continuant v : ℕ) : ℝ) * ξ' +
      ((GenContFract.continuant v.dropLast : ℕ) : ℝ) ≠ 0 := fun h0 ↦ by
    have hτ_pos : 0 < τ := zero_lt_one.trans (purePeriodicVal_gt_one
      (by rw [← List.length_pos_iff, List.length_rotate, hrev_len]; omega)
      (fun x hx ↦ hrev_pos x (List.mem_rotate.mp hx)))
    have hη_ne : η * ((GenContFract.continuant v.dropLast : ℕ) : ℝ) -
        ((GenContFract.continuant v : ℕ) : ℝ) ≠ 0 := fun h ↦ by
      rw [show purePeriodicVal p.reverse = η from rfl, h, div_zero] at hshift
      change τ = 0 at hshift; linarith
    apply hη_ne; rw [show η = -1 / ξ' from hη_conj]; field_simp [hξ'_ne]; linear_combination -h0
  have hden_ne' : (-1 / ξ' * ((GenContFract.continuant v.dropLast : ℕ) : ℝ) -
      ((GenContFract.continuant v : ℕ) : ℝ)) ≠ 0 := fun h0 ↦ hden_ne (by
    have h1 := congrArg (· * (-ξ')) h0; field_simp [hξ'_ne] at h1; linear_combination h1)
  rw [show τ = _ from hshift, continuant_tail_map_natCast_append_real v hv_ne ξ',
    continuant_map_natCast_append_real v hv_ne ξ', show purePeriodicVal p.reverse = -1 / ξ' from
      hη_conj, ← neg_div, div_eq_div_iff hden_ne' hden_ne]; field_simp [hξ'_ne]; ring
end PeriodicAndLimits

/-! ### 5. Concrete Continued-Fraction Witnesses -/

section Witnesses
/-- Concrete witness identities for reversed continued fractions, concatenation, and purely
periodic quadratic irrationals. -/
theorem continuants_appendix_witnesses : cfNat [2, 3, 4] = 30 / 13 ∧ cfNat [4, 3, 2] = 30 / 7 ∧
      ((13 * 7 : ℤ) ≡ (-1 : ℤ) ^ 2 [ZMOD 30]) ∧ cfNat ([2, 3] ++ [4, 5]) = 157 / 68 ∧
      purePeriodicVal [1, 2] = (1 + √3) / 2 ∧
      purePeriodicVal [2, 1] = -1 / purePeriodicConj [1, 2] := by
  have hrev := cfNat_reverse (l := [2, 3, 4]) (by simp) (by simp)
  have hcat := concatenationlaw (a := [2, 3]) (b := [4, 5]) (by simp) (by simp)
  have hper := purePeriodicVal_eq_sqrt (p := [1, 2]) (by simp) (by simp)
  have hconj := purePeriodicVal_reverse_eq_neg_inv_conj (p := [1, 2]) (by simp) (by simp)
  refine ⟨by norm_num [cfNat_def], by norm_num [cfNat_def], by simpa using hrev.2.2.2,
    by simpa [List.cons_append] using hcat.2.2.symm, ?_, hconj.1⟩
  norm_num at hper; rw [hper, show √(12 : ℝ) = 2 * √3 by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]]; ring
end Witnesses

end Papers.arxiv_2210_12982
