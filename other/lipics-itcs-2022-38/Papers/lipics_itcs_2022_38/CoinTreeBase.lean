module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_38.ExtProgramOps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Coin Problem Circuits (Lemma 14) and Probabilistic Symmetric Circuit Assembly

This module formalizes **Lemma 14** of *Smaller ACC0 Circuits for Symmetric Functions*
(Amano-style alternating `AND`/`OR` circuits for the coin / weight-separation problem `D_{i, j}`),
together with:

* `lemma14_depth2_deterministic_lower_bound`: a compiling witness showing that a literal
  deterministic depth-2 `AND`-of-`OR` (CNF) circuit separating Hamming weight `3m` from `m` on `4m`
  inputs requires at least `(4 / 3) ^ m` clauses, motivating the randomized one-sided-amplified
  formulation used in Section 4;
* `lemma14_randomized_coin_problem`: for every depth `d ≥ 2`, `n ≥ 1`, and distinct weights
  `i, j ≤ n`, an explicit finite uniform distribution of depth-`d` `AC⁰` circuits with `AND` at the
  output and size `exp(O_d(((n / |i - j|) * log(n + 2)) ^ (1 / (d - 1)) + log(n + 2)))` accepting
  every weight-`i` input with probability at least `1 - 1 / (4 * n)` and accepting every weight-`j`
  input with probability at most `exp(-7 * n)`;
* `exists_combined_symmetric_circuit`: the Section 4 probabilistic assembly `⋁_i ⋁_{t=1}^{2n}`
  that collapses root `AND` gates and applies a union bound over all `2^n` inputs to yield a
  deterministic `AC⁰[m]` circuit of depth `≤ d` computing any symmetric Boolean function.
-/

open scoped BigOperators
open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace Papers.lipics_itcs_2022_38

/-! ### Part 1: Depth-2 Deterministic CNF Lower Bound Witness -/

/-- A single disjunctive clause on `n` Boolean variables, specified by its positive and negative
literal sets. -/
public structure CnfClause (n : ℕ) where
  /-- Variables occurring positively in the disjunctive clause. -/
  pos : Finset (Fin n)
  /-- Variables occurring negated in the disjunctive clause. -/
  neg : Finset (Fin n)

/-- Semantics of a disjunctive clause: satisfied iff some positive literal is `true` or some
negative literal is `false`. -/
public def CnfClause.eval {n : ℕ} (c : CnfClause n) (x : BitString n) : Bool :=
  decide ((∃ k ∈ c.pos, x k = true) ∨ (∃ k ∈ c.neg, x k = false))

/-- A depth-2 `AND`-of-`OR` (CNF) formula on `n` inputs with `s` clauses. -/
public abbrev CnfFormula (n s : ℕ) := Fin s → CnfClause n

/-- Semantics of a CNF formula: `true` iff every clause evaluates to `true`. -/
public def CnfFormula.eval {n s : ℕ} (F : CnfFormula n s) (x : BitString n) : Bool :=
  decide (∀ r : Fin s, (F r).eval x = true)

private lemma choose_four_three_ineq (m : ℕ) :
    (3 * m).choose m * 4 ^ m ≤ (4 * m).choose m * 3 ^ m := by
  have hdesc : ∀ k : ℕ, k ≤ m →
      (3 * m).descFactorial k * 4 ^ k ≤ (4 * m).descFactorial k * 3 ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hih := ih (Nat.le_of_succ_le hk)
      have hstep : (3 * m - k) * 4 ≤ (4 * m - k) * 3 := by omega
      calc (3 * m - k) * (3 * m).descFactorial k * (4 ^ k * 4)
          = ((3 * m - k) * 4) * ((3 * m).descFactorial k * 4 ^ k) := by ring
        _ ≤ ((4 * m - k) * 3) * ((4 * m).descFactorial k * 3 ^ k) :=
            Nat.mul_le_mul hstep hih
        _ = (4 * m - k) * (4 * m).descFactorial k * (3 ^ k * 3) := by ring
  have hm := hdesc m le_rfl
  have h1 : (3 * m).descFactorial m = (3 * m).choose m * m.factorial :=
    (Nat.descFactorial_eq_factorial_mul_choose (3 * m) m).trans (Nat.mul_comm _ _)
  have h2 : (4 * m).descFactorial m = (4 * m).choose m * m.factorial :=
    (Nat.descFactorial_eq_factorial_mul_choose (4 * m) m).trans (Nat.mul_comm _ _)
  rw [h1, h2] at hm
  have hmul : (3 * m).choose m * 4 ^ m * m.factorial ≤ (4 * m).choose m * 3 ^ m * m.factorial := by
    linarith
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos m)

/-- Compiling witness for Section 4 (Lemma 14): any deterministic depth-2 CNF formula on `4 * m`
inputs separating Hamming weight `3 * m` (accepted) from Hamming weight `m` (rejected) must have
at least `(4 / 3) ^ m` clauses. -/
public theorem lemma14_depth2_deterministic_lower_bound {m s : ℕ} (F : CnfFormula (4 * m) s)
    (hacc : ∀ x : BitString (4 * m), BitString.weight x = 3 * m → F.eval x = true)
    (hrej : ∀ x : BitString (4 * m), BitString.weight x = m → F.eval x = false) :
    (4 / 3 : ℝ) ^ m ≤ (s : ℝ) := by
  let Wm : Finset (BitString (4 * m)) :=
    Finset.univ.filter fun x => BitString.weight x = m
  -- Bijection between `BitString (4 * m)` of weight `m` and `m`-subsets of `Fin (4 * m)`.
  let toSet (x : BitString (4 * m)) : Finset (Fin (4 * m)) :=
    Finset.univ.filter fun k => x k = true
  have htoSet_card : ∀ x : BitString (4 * m), #(toSet x) = BitString.weight x := by
    intro x
    simp [toSet, BitString.weight]
  have htoSet_inj : Function.Injective toSet := by
    intro x y hxy
    funext k
    have hk : k ∈ toSet x ↔ k ∈ toSet y := by rw [hxy]
    simp only [toSet, mem_filter, mem_univ, true_and] at hk
    cases hx : x k <;> cases hy : y k <;> simp_all
  have hWm_card : #Wm = (4 * m).choose m := by
    have himg : Wm.image toSet = Finset.powersetCard m (Finset.univ : Finset (Fin (4 * m))) := by
      ext S
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, Wm]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [htoSet_card, hx]
      · intro hS
        refine ⟨fun k => decide (k ∈ S), ?_, ?_⟩
        · rw [← htoSet_card]
          convert hS using 2
          ext k; simp [toSet]
        · ext k; simp [toSet]
    rw [← Finset.card_image_of_injective Wm htoSet_inj, himg, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  -- Every `x ∈ Wm` is rejected by some clause `r : Fin s`.
  let Bad (r : Fin s) : Finset (BitString (4 * m)) :=
    Wm.filter fun x => (F r).eval x = false
  have hWm_sub : Wm ⊆ Finset.univ.biUnion Bad := by
    intro x hx
    have hfx : F.eval x = false := hrej x (mem_filter.1 hx).2
    simp only [CnfFormula.eval, decide_eq_false_iff_not, not_forall] at hfx
    obtain ⟨r, hr⟩ := hfx
    have hrf : (F r).eval x = false := by cases h : (F r).eval x <;> simp_all
    exact mem_biUnion.2 ⟨r, mem_univ r, mem_filter.2 ⟨hx, hrf⟩⟩
  -- Each clause `r` rejects at most `(3 * m).choose m` weight-`m` inputs.
  have hBad_le : ∀ r : Fin s, #(Bad r) ≤ (3 * m).choose m := by
    intro r
    by_cases hne : (Bad r).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0_wt : BitString.weight x0 = m := (mem_filter.1 (mem_filter.1 hx0).1).2
      have hx0_eval : (F r).eval x0 = false := (mem_filter.1 hx0).2
      simp only [CnfClause.eval, decide_eq_false_iff_not, not_or, not_exists, not_and] at hx0_eval
      obtain ⟨hpos0, hneg0⟩ := hx0_eval
      have hneg_sub : (F r).neg ⊆ Finset.univ \ (F r).pos := by
        intro k hk
        rw [mem_sdiff]
        refine ⟨mem_univ k, fun hkp => ?_⟩
        exact hneg0 k hk (by cases h : x0 k <;> simp_all)
      have hneg_le : #((F r).neg) ≤ m := by
        have hsub : (F r).neg ⊆ toSet x0 := by
          intro k hk
          simp only [toSet, mem_filter, mem_univ, true_and]
          have := hneg0 k hk
          cases h : x0 k <;> simp_all
        exact (Finset.card_le_card hsub).trans_eq (htoSet_card x0 ▸ hx0_wt)
      -- Clause `r` must have at least `m` positive literals, else we can falsify it at weight `3m`.
      have hpos_ge : m ≤ #((F r).pos) := by
        by_contra hlt
        have hcompl_ge : 3 * m ≤ #(Finset.univ \ (F r).pos) := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        let avail := (Finset.univ \ (F r).pos) \ (F r).neg
        have havail : 3 * m - #((F r).neg) ≤ #avail := by
          rw [Finset.card_sdiff_of_subset hneg_sub]
          omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq havail
        let S := (F r).neg ∪ T
        have hdisj : Disjoint (F r).neg T :=
          Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
        have hScard : #S = 3 * m := by
          rw [Finset.card_union_of_disjoint hdisj, hTcard]
          omega
        have hSsub : S ⊆ Finset.univ \ (F r).pos := by
          refine Finset.union_subset hneg_sub (hTsub.trans Finset.sdiff_subset)
        let y : BitString (4 * m) := fun k => decide (k ∈ S)
        have hy_wt : BitString.weight y = 3 * m := by
          rw [← htoSet_card]
          convert hScard using 2
          ext k; simp [toSet, y]
        have hy_true : (F r).eval y = true := by
          have := hacc y hy_wt
          simp only [CnfFormula.eval, decide_eq_true_iff] at this
          exact this r
        simp only [CnfClause.eval, decide_eq_true_iff] at hy_true
        rcases hy_true with ⟨k, hk, hyk⟩ | ⟨k, hk, hyk⟩
        · simp only [y, decide_eq_true_eq] at hyk
          exact (mem_sdiff.1 (hSsub hyk)).2 hk
        · simp only [y, decide_eq_false_iff_not] at hyk
          exact hyk (mem_union_left T hk)
      -- Every `x ∈ Bad r` has `toSet x ⊆ univ \ (F r).pos` and cardinality `m`.
      have himg_sub : (Bad r).image toSet ⊆ Finset.powersetCard m (Finset.univ \ (F r).pos) := by
        intro S hS
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hS
        have hx_wt : BitString.weight x = m := (mem_filter.1 (mem_filter.1 hx).1).2
        have hx_ev : (F r).eval x = false := (mem_filter.1 hx).2
        simp only [CnfClause.eval, decide_eq_false_iff_not, not_or, not_exists, not_and] at hx_ev
        rw [mem_powersetCard]
        refine ⟨fun k hk => mem_sdiff.2 ⟨mem_univ k, fun hkp => hx_ev.1 k hkp (mem_filter.1 hk).2⟩,
          (htoSet_card x).trans hx_wt⟩
      have hcompl_le : #(Finset.univ \ (F r).pos) ≤ 3 * m := by
        rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      calc #(Bad r) = #((Bad r).image toSet) := (Finset.card_image_of_injective _ htoSet_inj).symm
        _ ≤ #(Finset.powersetCard m (Finset.univ \ (F r).pos)) := Finset.card_le_card himg_sub
        _ = (#(Finset.univ \ (F r).pos)).choose m := Finset.card_powersetCard _ _
        _ ≤ (3 * m).choose m := Nat.choose_le_choose m hcompl_le
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcard_ineq : (4 * m).choose m ≤ s * (3 * m).choose m := by
    calc (4 * m).choose m = #Wm := hWm_card.symm
      _ ≤ #(Finset.univ.biUnion Bad) := Finset.card_le_card hWm_sub
      _ ≤ ∑ r : Fin s, #(Bad r) := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin s, (3 * m).choose m := Finset.sum_le_sum fun r _ => hBad_le r
      _ = s * (3 * m).choose m := by simp
  have hchoose_pos : 0 < (3 * m).choose m := Nat.choose_pos (by omega)
  have hpow_nat : 4 ^ m ≤ s * 3 ^ m := by
    have h1 := choose_four_three_ineq m
    have h2 : (4 * m).choose m * 3 ^ m ≤ s * (3 * m).choose m * 3 ^ m :=
      Nat.mul_le_mul_right (3 ^ m) hcard_ineq
    have h3 : 4 ^ m * (3 * m).choose m ≤ (s * 3 ^ m) * (3 * m).choose m := by linarith
    exact Nat.le_of_mul_le_mul_right h3 hchoose_pos
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hpow_nat

/-! ### Part 2: Finite Uniform Acceptance Probability Helpers -/

/-- Uniform acceptance probability of a Boolean predicate on a finite sample space `Ω`. -/
public noncomputable def acceptProb (Ω : Type*) [Fintype Ω] (p : Ω → Bool) : ℝ :=
  (#(Finset.univ.filter fun ω : Ω => p ω = true) : ℝ) / (Fintype.card Ω : ℝ)

public theorem acceptProb_nonneg {Ω : Type*} [Fintype Ω] (p : Ω → Bool) :
    0 ≤ acceptProb Ω p := by
  unfold acceptProb; positivity

public theorem acceptProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → Bool) :
    acceptProb Ω p ≤ 1 := by
  unfold acceptProb
  rw [div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Finset.card_univ)

public theorem one_sub_acceptProb {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → Bool) :
    1 - acceptProb Ω p = acceptProb Ω (fun ω => !p ω) := by
  classical
  unfold acceptProb
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  rw [one_sub_div hpos]
  congr 1
  have hsum : #(Finset.univ.filter fun ω : Ω => p ω = true) +
      #(Finset.univ.filter fun ω : Ω => (!p ω) = true) = Fintype.card Ω := by
    have hdisj : Disjoint (Finset.univ.filter fun ω : Ω => p ω = true)
        (Finset.univ.filter fun ω : Ω => (!p ω) = true) := by
      rw [Finset.disjoint_filter]
      intro ω _ h1 h2; cases h : p ω <;> simp_all
    have hunion : (Finset.univ.filter fun ω : Ω => p ω = true) ∪
        (Finset.univ.filter fun ω : Ω => (!p ω) = true) = Finset.univ := by
      ext ω; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases p ω <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsumR : (#(Finset.univ.filter fun ω : Ω => p ω = true) : ℝ) +
      (#(Finset.univ.filter fun ω : Ω => (!p ω) = true) : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Acceptance probability of the `AND` of `w` independent uniform samples equals `p ^ w`. -/
public theorem acceptProb_pi_all {Ω : Type*} [Fintype Ω] (w : ℕ) (p : Ω → Bool) :
    acceptProb (Fin w → Ω) (fun ω => decide (∀ t : Fin w, p (ω t) = true)) =
      (acceptProb Ω p) ^ w := by
  unfold acceptProb
  have hcard : #(Finset.univ.filter fun ω : Fin w → Ω =>
      decide (∀ t : Fin w, p (ω t) = true) = true) =
      (#(Finset.univ.filter fun u : Ω => p u = true)) ^ w := by
    let S : Finset Ω := Finset.univ.filter fun u : Ω => p u = true
    have heq : (Finset.univ.filter fun ω : Fin w → Ω =>
        decide (∀ t : Fin w, p (ω t) = true) = true) = Fintype.piFinset (fun _ : Fin w => S) := by
      ext ω
      simp [S, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Fintype.card_fun, Fintype.card_fin, div_pow, Nat.cast_pow, Nat.cast_pow]

/-- Rejection probability of the `OR` of `w` independent uniform samples equals `(1 - p) ^ w`. -/
public theorem one_sub_acceptProb_pi_any {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : ℕ) (p : Ω → Bool) :
    1 - acceptProb (Fin w → Ω) (fun ω => decide (∃ t : Fin w, p (ω t) = true)) =
      (1 - acceptProb Ω p) ^ w := by
  rw [one_sub_acceptProb, one_sub_acceptProb, ← acceptProb_pi_all]
  congr 1
  funext ω
  by_cases h : ∃ t : Fin w, p (ω t) = true
  · obtain ⟨t0, ht0⟩ := h
    have hf : ¬ ∀ t : Fin w, (!p (ω t)) = true := fun hall => by
      have := hall t0; simp [ht0] at this
    have h1 : decide (∃ t : Fin w, p (ω t) = true) = true := decide_eq_true ⟨t0, ht0⟩
    have h2 : decide (∀ t : Fin w, (!p (ω t)) = true) = false := decide_eq_false hf
    rw [h1, h2]; rfl
  · have ht : ∀ t : Fin w, (!p (ω t)) = true := fun t => by
      cases hp : p (ω t)
      · rfl
      · exact absurd ⟨t, hp⟩ h
    have h1 : decide (∃ t : Fin w, p (ω t) = true) = false := decide_eq_false h
    have h2 : decide (∀ t : Fin w, (!p (ω t)) = true) = true := decide_eq_true ht
    rw [h1, h2]; rfl

/-- Marginals of a product distribution preserve `acceptProb`. -/
public theorem acceptProb_comp_proj {α : Type*} [Fintype α] [DecidableEq α]
    {Ω : α → Type*} [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (a0 : α) (p : Ω a0 → Bool) :
    acceptProb (∀ a, Ω a) (fun ω => p (ω a0)) = acceptProb (Ω a0) p := by
  unfold acceptProb
  let S : Finset (Ω a0) := Finset.univ.filter fun u => p u = true
  have hfilt : (Finset.univ.filter fun ω : ∀ a, Ω a => p (ω a0) = true) =
      Fintype.piFinset (fun a => if h : a = a0 then h ▸ S else Finset.univ) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hp a
      by_cases h : a = a0
      · subst h; simp [S, hp]
      · simp [h]
    · intro hall
      have h := hall a0
      simp only [↓reduceDIte, S, mem_filter, mem_univ, true_and] at h
      exact h
  rw [hfilt, Fintype.card_piFinset, Fintype.card_pi]
  have hprod : (∏ a : α, #(if h : a = a0 then h ▸ S else Finset.univ)) =
      #S * ∏ a ∈ Finset.univ.erase a0, Fintype.card (Ω a) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ a0)]
    simp only [↓reduceDIte]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ a0 := (mem_erase.1 ha).1
    simp [hne]
  have hden : (∏ a : α, Fintype.card (Ω a)) =
      Fintype.card (Ω a0) * ∏ a ∈ Finset.univ.erase a0, Fintype.card (Ω a) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ a0)]
  rw [hprod, hden, Nat.cast_mul, Nat.cast_mul]
  have hrest_pos : (0 : ℝ) < ((∏ a ∈ Finset.univ.erase a0, Fintype.card (Ω a) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun a _ => Fintype.card_pos (α := Ω a)
  exact mul_div_mul_right _ _ hrest_pos.ne'

/-- Union bound on `acceptProb` for an existential disjunction over a finite index type. -/
public theorem acceptProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : ι → Ω → Bool) :
    acceptProb Ω (fun ω => decide (∃ i : ι, p i ω = true)) ≤ ∑ i : ι, acceptProb Ω (p i) := by
  classical
  unfold acceptProb
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ?_
  have hsub : (Finset.univ.filter fun ω : Ω => decide (∃ i : ι, p i ω = true) = true) ⊆
      Finset.univ.biUnion (fun i : ι => Finset.univ.filter fun ω : Ω => p i ω = true) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hω
    obtain ⟨i, hi⟩ := hω
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨mem_univ ω, hi⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Monotonicity of `acceptProb`. -/
public theorem acceptProb_mono {Ω : Type*} [Fintype Ω] {p q : Ω → Bool}
    (h : ∀ ω, p ω = true → q ω = true) :
    acceptProb Ω p ≤ acceptProb Ω q := by
  unfold acceptProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro ω hω
  exact mem_filter.2 ⟨mem_univ ω, h ω (mem_filter.1 hω).2⟩

/-- Probabilistic method on a finite sample space: if the sum of per-input error probabilities is
strictly less than `1`, there exists a single sample point `ω` with zero error on every input. -/
public theorem exists_zero_error_of_sum_acceptProb_lt_one {Ω X : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype X] (err : X → Ω → Bool)
    (hsum : ∑ x : X, acceptProb Ω (err x) < 1) :
    ∃ ω : Ω, ∀ x : X, err x ω = false := by
  classical
  have hunion : acceptProb Ω (fun ω => decide (∃ x : X, err x ω = true)) < 1 :=
    (acceptProb_exists_le_sum err).trans_lt hsum
  unfold acceptProb at hunion
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [div_lt_one hpos] at hunion
  have hlt_nat : #(Finset.univ.filter fun ω : Ω => decide (∃ x : X, err x ω = true) = true) <
      #(Finset.univ : Finset Ω) := by
    rw [Finset.card_univ]
    exact_mod_cast hunion
  have hne : (Finset.univ \ (Finset.univ.filter fun ω : Ω =>
      decide (∃ x : X, err x ω = true) = true)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω) ⊆
        Finset.univ.filter fun ω : Ω => decide (∃ x : X, err x ω = true) = true :=
      Finset.sdiff_eq_empty_iff_subset.1 hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt_nat)
  obtain ⟨ω, hω⟩ := hne
  refine ⟨ω, fun x => ?_⟩
  have hnot := (mem_sdiff.1 hω).2
  simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, not_exists] at hnot
  cases h : err x ω
  · rfl
  · exact absurd h (hnot x)

/-! ### Part 3: Depth-0 Input Negation Base & Leaf Compilation -/

/-- Base `AC⁰` program of `k ≤ n` `NOT` gates negating the first `k` inputs, all at
`extGateCost`-depth `0`. -/
def notInputsProg (n : ℕ) : (k : ℕ) → k ≤ n → Program Unbounded.extSignature n k
  | 0, _ => Program.empty
  | k + 1, hk =>
    Program.gate (notInputsProg n k (Nat.le_of_succ_le hk))
      ⟨.ac .not, fun _ => Wire.input ⟨k, hk⟩⟩

private lemma notInputsProg_trace (n : ℕ) (extra : (m : ℕ) → BooleanFunction m) (x : BitString n) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin k),
      (notInputsProg n k hk).trace (Unbounded.extInterpretation extra) x (.gate j) =
        !x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [notInputsProg, Program.trace_gateWire, Program.eval_gate_last, Line.eval,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
    · have hcs : (Wire.gate j'.castSucc : Wire n (k + 1)) = (Wire.gate j' : Wire n k).castSucc :=
        rfl
      rw [hcs, notInputsProg, Program.trace_gate_castSucc]
      exact notInputsProg_trace n extra x k (Nat.le_of_succ_le hk) j'

private lemma notInputsProg_wireDepthsWith (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (w : Wire n k),
      (notInputsProg n k hk).wireDepthsWith extGateCost w = 0
  | 0, _, .input _ => rfl
  | 0, _, .gate j => j.elim0
  | k + 1, hk, .input _ => rfl
  | k + 1, hk, .gate j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Program.wireDepthsWith_gateWire, notInputsProg, Program.depthsWith_gate_last,
        Line.depthWith_eq_sup]
      simp [extGateCost]
    · have hcs : (Wire.gate j'.castSucc : Wire n (k + 1)) = (Wire.gate j' : Wire n k).castSucc :=
        rfl
      rw [hcs, notInputsProg, Program.wireDepthsWith_gate_castSucc]
      exact notInputsProg_wireDepthsWith n k (Nat.le_of_succ_le hk) (.gate j')

/-- A leaf of an alternating `AC⁰` coin tree: constant `true`/`false` or a literal
`x_k` / `¬x_k`. -/
public inductive CoinLeaf (n : ℕ) where
  | constTrue : CoinLeaf n
  | constFalse : CoinLeaf n
  | posLit (k : Fin n) : CoinLeaf n
  | negLit (k : Fin n) : CoinLeaf n
  deriving DecidableEq

/-- Evaluate a `CoinLeaf` literal or constant on an input bitstring `x`. -/
public def CoinLeaf.eval {n : ℕ} : CoinLeaf n → BitString n → Bool
  | .constTrue, _ => true
  | .constFalse, _ => false
  | .posLit k, x => x k
  | .negLit k, x => !x k

/-- Predicate indicating whether a `CoinLeaf` is a variable literal (rather than a constant). -/
public def CoinLeaf.isLit {n : ℕ} : CoinLeaf n → Bool
  | .posLit _ => true
  | .negLit _ => true
  | _ => false

/-- Wire corresponding to a `CoinLeaf` over the `n`-gate negated-inputs layer `notInputsProg`. -/
public def CoinLeaf.toWire {n : ℕ} (hn : 1 ≤ n) : CoinLeaf n → Wire n n
  | .posLit k => Wire.input k
  | .negLit k => Wire.gate k
  | _ => Wire.input ⟨0, hn⟩

private lemma coinLeaf_toWire_trace {n : ℕ} (hn : 1 ≤ n) (extra : (m : ℕ) → BooleanFunction m)
    (x : BitString n) (v : CoinLeaf n) (hv : v.isLit = true) :
    (notInputsProg n n le_rfl).trace (Unbounded.extInterpretation extra) x (v.toWire hn) =
      v.eval x := by
  cases v with
  | constTrue => simp [CoinLeaf.isLit] at hv
  | constFalse => simp [CoinLeaf.isLit] at hv
  | posLit k => rfl
  | negLit k => exact notInputsProg_trace n extra x n le_rfl k

/-- Compile a single bottom-layer `AND` or `OR` gate over `w` `CoinLeaf` values on top of
`notInputsProg n n le_rfl`, achieving `extGateCost`-depth `1` and preserving exact semantics under
any `Unbounded.extInterpretation extra`. -/
private noncomputable def compileLeafGate {n w : ℕ} (hn : 1 ≤ n) (topAnd : Bool)
    (v : Fin w → CoinLeaf n) : Line Unbounded.extSignature n n :=
  if topAnd then
    if ∃ t : Fin w, v t = .constFalse then
      ⟨.ac (.and 2), fun b => if b.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate ⟨0, hn⟩⟩
    else
      let S := Finset.univ.filter fun t : Fin w => (v t).isLit = true
      let e : Fin #S ≃ {t : Fin w // t ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      ⟨.ac (.and #S), fun idx => (v (e idx).1).toWire hn⟩
  else
    if ∃ t : Fin w, v t = .constTrue then
      ⟨.ac (.or 2), fun b => if b.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate ⟨0, hn⟩⟩
    else
      let S := Finset.univ.filter fun t : Fin w => (v t).isLit = true
      let e : Fin #S ≃ {t : Fin w // t ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      ⟨.ac (.or #S), fun idx => (v (e idx).1).toWire hn⟩

private lemma compileLeafGate_isOp {n w : ℕ} (hn : 1 ≤ n) (topAnd : Bool) (v : Fin w → CoinLeaf n) :
    (topAnd = true → ∃ ar, (compileLeafGate hn topAnd v).op = .ac (.and ar)) ∧
    (topAnd = false → ∃ ar, (compileLeafGate hn topAnd v).op = .ac (.or ar)) := by
  constructor <;> intro ht <;> subst ht <;>
    simp only [compileLeafGate, Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> exact ⟨_, rfl⟩
  · split_ifs <;> exact ⟨_, rfl⟩

private lemma compileLeafGate_depth {n w : ℕ} (hn : 1 ≤ n) (topAnd : Bool)
    (v : Fin w → CoinLeaf n) :
    (Program.gate (notInputsProg n n le_rfl) (compileLeafGate hn topAnd v)).wireDepthsWith
      extGateCost (.gate (Fin.last n)) ≤ 1 := by
  rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
  refine (line_depthWith_le _ _ 0 fun a => ?_).trans ?_
  · rw [notInputsProg_wireDepthsWith]
  · cases topAnd <;> simp only [compileLeafGate, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> simp

private lemma compileLeafGate_eval {n w : ℕ} (hn : 1 ≤ n) (extra : (m : ℕ) → BooleanFunction m)
    (topAnd : Bool) (v : Fin w → CoinLeaf n) (x : BitString n) :
    (Program.gate (notInputsProg n n le_rfl) (compileLeafGate hn topAnd v)).trace
        (Unbounded.extInterpretation extra) x (.gate (Fin.last n)) =
      if topAnd then decide (∀ t : Fin w, (v t).eval x = true)
      else decide (∃ t : Fin w, (v t).eval x = true) := by
  rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
  cases topAnd
  · -- `topAnd = false` (`OR` gate)
    simp only [compileLeafGate, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hT
    · obtain ⟨t0, ht0⟩ := hT
      have htrue : (∃ t : Fin w, (v t).eval x = true) := ⟨t0, by rw [ht0]; rfl⟩
      simp only [htrue, decide_true, Line.eval, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or, decide_eq_true_eq]
      by_cases hx0 : x ⟨0, hn⟩ = true
      · refine ⟨⟨0, by decide⟩, ?_⟩; simpa using hx0
      · refine ⟨⟨1, by decide⟩, ?_⟩
        change (notInputsProg n n le_rfl).trace (Unbounded.extInterpretation extra) x
          (if (⟨1, by decide⟩ : Fin 2).val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate ⟨0, hn⟩) =
          true
        have hnot := notInputsProg_trace n extra x n le_rfl ⟨0, hn⟩
        have h1 : (⟨1, by decide⟩ : Fin 2).val ≠ 0 := by decide
        simp only [h1, ↓reduceIte]
        rw [hnot]
        cases hx : x ⟨0, hn⟩ <;> simp_all
    · simp only [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      let S := Finset.univ.filter fun t : Fin w => (v t).isLit = true
      let e : Fin #S ≃ {t : Fin w // t ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      constructor
      · rintro ⟨idx, hidx⟩
        refine ⟨(e idx).1, ?_⟩
        have hlit : (v (e idx).1).isLit = true := (mem_filter.1 (e idx).2).2
        have htr := coinLeaf_toWire_trace hn extra x (v (e idx).1) hlit
        exact htr.symm.trans hidx
      · rintro ⟨t, ht⟩
        have hlit : (v t).isLit = true := by
          cases hvt : v t with
          | constTrue => exact absurd ⟨t, hvt⟩ hT
          | constFalse => rw [hvt] at ht; simp [CoinLeaf.eval] at ht
          | posLit _ => rfl
          | negLit _ => rfl
        have htS : t ∈ S := mem_filter.2 ⟨mem_univ t, hlit⟩
        refine ⟨e.symm ⟨t, htS⟩, ?_⟩
        have htr := coinLeaf_toWire_trace hn extra x (v t) hlit
        change (notInputsProg n n le_rfl).trace (Unbounded.extInterpretation extra) x
          ((v (e (e.symm ⟨t, htS⟩)).1).toWire hn) = true
        rw [Equiv.apply_symm_apply]
        exact htr.trans ht
  · -- `topAnd = true` (`AND` gate)
    simp only [compileLeafGate, ↓reduceIte]
    split_ifs with hF
    · obtain ⟨t0, ht0⟩ := hF
      have hfalse : ¬ (∀ t : Fin w, (v t).eval x = true) := fun hall => by
        have := hall t0; rw [ht0] at this; simp [CoinLeaf.eval] at this
      simp only [hfalse, decide_false, Line.eval, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, decide_eq_false_iff_not, not_forall]
      by_cases hx0 : x ⟨0, hn⟩ = true
      · refine ⟨⟨1, by decide⟩, ?_⟩
        change (notInputsProg n n le_rfl).trace (Unbounded.extInterpretation extra) x
          (if (⟨1, by decide⟩ : Fin 2).val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate ⟨0, hn⟩) ≠
          true
        have hnot := notInputsProg_trace n extra x n le_rfl ⟨0, hn⟩
        have h1 : (⟨1, by decide⟩ : Fin 2).val ≠ 0 := by decide
        simp only [h1, ↓reduceIte]
        rw [hnot, hx0]; decide
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simpa using hx0
    · simp only [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      let S := Finset.univ.filter fun t : Fin w => (v t).isLit = true
      let e : Fin #S ≃ {t : Fin w // t ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      constructor
      · intro hall t
        cases hvt : v t with
        | constTrue => rfl
        | constFalse => exact absurd ⟨t, hvt⟩ hF
        | posLit k =>
          have htS : t ∈ S := mem_filter.2 ⟨mem_univ t, by simp [hvt, CoinLeaf.isLit]⟩
          have h : (notInputsProg n n le_rfl).trace (Unbounded.extInterpretation extra) x
              ((v (e (e.symm ⟨t, htS⟩)).1).toWire hn) = true := hall (e.symm ⟨t, htS⟩)
          rw [Equiv.apply_symm_apply] at h
          have htr := coinLeaf_toWire_trace hn extra x (v t) (by simp [hvt, CoinLeaf.isLit])
          rw [hvt] at htr h
          exact htr.symm.trans h
        | negLit k =>
          have htS : t ∈ S := mem_filter.2 ⟨mem_univ t, by simp [hvt, CoinLeaf.isLit]⟩
          have h : (notInputsProg n n le_rfl).trace (Unbounded.extInterpretation extra) x
              ((v (e (e.symm ⟨t, htS⟩)).1).toWire hn) = true := hall (e.symm ⟨t, htS⟩)
          rw [Equiv.apply_symm_apply] at h
          have htr := coinLeaf_toWire_trace hn extra x (v t) (by simp [hvt, CoinLeaf.isLit])
          rw [hvt] at htr h
          exact htr.symm.trans h
      · intro hall idx
        have hlit : (v (e idx).1).isLit = true := (mem_filter.1 (e idx).2).2
        have htr := coinLeaf_toWire_trace hn extra x (v (e idx).1) hlit
        exact htr.trans (hall (e idx).1)

/-! ### Part 4: Alternating Product Tree Space and Compilation -/

/-- Sample space of a depth-`r` randomized alternating tree with fan-in schedule `fanin` and leaf
sample space `Fin (4 * n)`. -/
@[expose] public def TreeSpace (n : ℕ) : (r : ℕ) → (Fin r → ℕ) → Type
  | 0, _ => Fin (4 * n)
  | r + 1, fanin => Fin (fanin (Fin.last r)) → TreeSpace n r (fun t => fanin t.castSucc)

public instance instFintypeTreeSpace (n : ℕ) :
    ∀ (r : ℕ) (fanin : Fin r → ℕ), Fintype (TreeSpace n r fanin)
  | 0, _ => inferInstanceAs (Fintype (Fin (4 * n)))
  | r + 1, fanin =>
    @Pi.instFintype (Fin (fanin (Fin.last r)))
      (fun _ => TreeSpace n r (fun t => fanin t.castSucc)) _ _
      (fun _ => instFintypeTreeSpace n r (fun t => fanin t.castSucc))

public theorem nonempty_treeSpace {n : ℕ} (hn : 1 ≤ n) :
    ∀ (r : ℕ) (fanin : Fin r → ℕ), Nonempty (TreeSpace n r fanin)
  | 0, _ => ⟨⟨0, by omega⟩⟩
  | r + 1, fanin =>
    let ⟨ω0⟩ := nonempty_treeSpace hn r (fun t => fanin t.castSucc)
    ⟨fun _ => ω0⟩

/-- Semantics of an alternating tree sampled from `TreeSpace n r fanin` with root polarity `topAnd`
and leaf map `leafMap : Fin (4 * n) → CoinLeaf n`. -/
@[expose] public def evalTreeSpace {n : ℕ} (leafMap : Fin (4 * n) → CoinLeaf n) :
    ∀ {r : ℕ} (_topAnd : Bool) (fanin : Fin r → ℕ), TreeSpace n r fanin → BitString n → Bool
  | 0, _, _, ω, x => (leafMap ω).eval x
  | r + 1, topAnd, fanin, ω, x =>
    if topAnd then
      decide (∀ t : Fin (fanin (Fin.last r)),
        evalTreeSpace leafMap false (fun s => fanin s.castSucc) (ω t) x = true)
    else
      decide (∃ t : Fin (fanin (Fin.last r)),
        evalTreeSpace leafMap true (fun s => fanin s.castSucc) (ω t) x = true)

public theorem acceptProb_treeSpace_succ_and {n r : ℕ} (hn : 1 ≤ n)
    (leafMap : Fin (4 * n) → CoinLeaf n) (fanin : Fin (r + 1) → ℕ) (x : BitString n) :
    acceptProb (TreeSpace n (r + 1) fanin) (fun ω => evalTreeSpace leafMap true fanin ω x) =
      (acceptProb (TreeSpace n r (fun s => fanin s.castSucc))
        (fun ω => evalTreeSpace leafMap false (fun s => fanin s.castSucc) ω x)) ^
        (fanin (Fin.last r)) := by
  have : Nonempty (TreeSpace n r (fun s => fanin s.castSucc)) :=
    nonempty_treeSpace hn r (fun s => fanin s.castSucc)
  exact acceptProb_pi_all (fanin (Fin.last r))
    (fun ω => evalTreeSpace leafMap false (fun s => fanin s.castSucc) ω x)

public theorem one_sub_acceptProb_treeSpace_succ_or {n r : ℕ} (hn : 1 ≤ n)
    (leafMap : Fin (4 * n) → CoinLeaf n) (fanin : Fin (r + 1) → ℕ) (x : BitString n) :
    1 - acceptProb (TreeSpace n (r + 1) fanin) (fun ω => evalTreeSpace leafMap false fanin ω x) =
      (1 - acceptProb (TreeSpace n r (fun s => fanin s.castSucc))
        (fun ω => evalTreeSpace leafMap true (fun s => fanin s.castSucc) ω x)) ^
        (fanin (Fin.last r)) := by
  have : Nonempty (TreeSpace n r (fun s => fanin s.castSucc)) :=
    nonempty_treeSpace hn r (fun s => fanin s.castSucc)
  exact one_sub_acceptProb_pi_any (fanin (Fin.last r))
    (fun ω => evalTreeSpace leafMap true (fun s => fanin s.castSucc) ω x)

/-- Upper bound on the compiled circuit size of a depth-`r` tree (`r ≥ 1`). -/
@[expose] public def treeSizeBound (n : ℕ) : ∀ (r : ℕ), (Fin r → ℕ) → ℕ
  | 0, _ => n
  | 1, _ => n + 1
  | r + 2, fanin =>
    1 + fanin (Fin.last (r + 1)) * treeSizeBound n (r + 1) (fun s => fanin s.castSucc)

@[simp] public theorem treeSizeBound_zero (n : ℕ) (fanin : Fin 0 → ℕ) :
    treeSizeBound n 0 fanin = n := rfl

@[simp] public theorem treeSizeBound_one (n : ℕ) (fanin : Fin 1 → ℕ) :
    treeSizeBound n 1 fanin = n + 1 := rfl

@[simp] public theorem treeSizeBound_succ_succ (n r : ℕ) (fanin : Fin (r + 2) → ℕ) :
    treeSizeBound n (r + 2) fanin =
      1 + fanin (Fin.last (r + 1)) * treeSizeBound n (r + 1) (fun s => fanin s.castSucc) := rfl

/-- Every sample `ω : TreeSpace n r fanin` (`r ≥ 1`) compiles into a pure `AC⁰` circuit (in
`Unbounded.extSignature`) of `extGateCost`-depth `≤ r`, size `≤ treeSizeBound n r fanin`, with
root gate matching `topAnd`, evaluating identically to `evalTreeSpace` under every `extra`. -/
public theorem compile_treeSpace {n : ℕ} (hn : 1 ≤ n) (leafMap : Fin (4 * n) → CoinLeaf n) :
    ∀ (r : ℕ) (_hr : 1 ≤ r) (topAnd : Bool) (fanin : Fin r → ℕ) (ω : TreeSpace n r fanin),
      ∃ (gBase : ℕ) (base : Program Unbounded.extSignature n gBase)
        (rootLine : Line Unbounded.extSignature n gBase),
        (topAnd = true → ∃ ar, rootLine.op = .ac (.and ar)) ∧
        (topAnd = false → ∃ ar, rootLine.op = .ac (.or ar)) ∧
        gBase + 1 ≤ treeSizeBound n r fanin ∧
        (Program.gate base rootLine).wireDepthsWith extGateCost (.gate (Fin.last gBase)) ≤ r ∧
        ∀ (extra : (m : ℕ) → BooleanFunction m) (x : BitString n),
          (Program.gate base rootLine).trace (Unbounded.extInterpretation extra) x
            (.gate (Fin.last gBase)) = evalTreeSpace leafMap topAnd fanin ω x
  | 0, hr, _, _, _ => by omega
  | 1, _, topAnd, fanin, ω => by
    refine ⟨n, notInputsProg n n le_rfl, compileLeafGate hn topAnd (fun t => leafMap (ω t)),
      (compileLeafGate_isOp hn topAnd _).1, (compileLeafGate_isOp hn topAnd _).2,
      le_rfl, compileLeafGate_depth hn topAnd _, fun extra x => ?_⟩
    exact compileLeafGate_eval hn extra topAnd (fun t => leafMap (ω t)) x
  | r + 2, _, topAnd, fanin, ω => by
    let w := fanin (Fin.last (r + 1))
    let fanin' : Fin (r + 1) → ℕ := fun s => fanin s.castSucc
    have hsub : ∀ t : Fin w,
        ∃ (gBase : ℕ) (base : Program Unbounded.extSignature n gBase)
          (rootLine : Line Unbounded.extSignature n gBase),
          gBase + 1 ≤ treeSizeBound n (r + 1) fanin' ∧
          (Program.gate base rootLine).wireDepthsWith extGateCost (.gate (Fin.last gBase)) ≤ r + 1 ∧
          ∀ (extra : (m : ℕ) → BooleanFunction m) (x : BitString n),
            (Program.gate base rootLine).trace (Unbounded.extInterpretation extra) x
              (.gate (Fin.last gBase)) = evalTreeSpace leafMap (!topAnd) fanin' (ω t) x := by
      intro t
      obtain ⟨gB, b, rl, _, _, hsz, hdep, hev⟩ :=
        compile_treeSpace hn leafMap (r + 1) (by omega) (!topAnd) fanin' (ω t)
      exact ⟨gB, b, rl, hsz, hdep, hev⟩
    choose gB base rl hsz hdep hev using hsub
    obtain ⟨Pcat, emb, hcat_tr, hcat_dep⟩ :=
      exists_concatExtPrograms (fun t : Fin w => gB t + 1) (fun t => Program.gate (base t) (rl t))
    have hsum : ∑ t : Fin w, (gB t + 1) ≤ w * treeSizeBound n (r + 1) fanin' := by
      calc ∑ t : Fin w, (gB t + 1)
          ≤ ∑ _t : Fin w, treeSizeBound n (r + 1) fanin' := Finset.sum_le_sum fun t _ => hsz t
        _ = w * treeSizeBound n (r + 1) fanin' := by simp
    have hsz_tot : (∑ t : Fin w, (gB t + 1)) + 1 ≤ treeSizeBound n (r + 2) fanin :=
      Nat.succ_le_succ hsum |>.trans_eq (by simp [treeSizeBound, w, fanin', Nat.add_comm])
    cases topAnd
    · let rootLine : Line Unbounded.extSignature n (∑ t : Fin w, (gB t + 1)) :=
        ⟨.ac (.or w), fun t => emb t (.gate (Fin.last (gB t)))⟩
      refine ⟨∑ t : Fin w, (gB t + 1), Pcat, rootLine,
        fun ht => False.elim (Bool.false_ne_true ht), fun _ => ⟨w, rfl⟩, hsz_tot, ?_,
        fun extra x => ?_⟩
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ (r + 1) fun t => ?_).trans ?_
        · rw [hcat_dep]; exact hdep t
        · simp [rootLine]
      · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
        rw [evalTreeSpace]
        simp only [rootLine, Line.eval, Unbounded.extInterpretation_ac,
          Unbounded.interpretation_or, Bool.false_eq_true, ↓reduceIte]
        congr 1; ext
        exact exists_congr fun t => by
          change Pcat.trace (Unbounded.extInterpretation extra) x
            (emb t (.gate (Fin.last (gB t)))) = true ↔ _
          have h1 := hcat_tr extra x t (.gate (Fin.last (gB t)))
          have h2 := hev t extra x
          simp only [Bool.not_false] at h2
          rw [h1, h2]
    · let rootLine : Line Unbounded.extSignature n (∑ t : Fin w, (gB t + 1)) :=
        ⟨.ac (.and w), fun t => emb t (.gate (Fin.last (gB t)))⟩
      refine ⟨∑ t : Fin w, (gB t + 1), Pcat, rootLine,
        fun _ => ⟨w, rfl⟩, fun hf => False.elim (Bool.false_ne_true.symm hf), hsz_tot, ?_,
        fun extra x => ?_⟩
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ (r + 1) fun t => ?_).trans ?_
        · rw [hcat_dep]; exact hdep t
        · simp [rootLine]
      · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
        rw [evalTreeSpace]
        simp only [rootLine, Line.eval, Unbounded.extInterpretation_ac,
          Unbounded.interpretation_and, ↓reduceIte]
        congr 1; ext
        exact forall_congr' fun t => by
          change Pcat.trace (Unbounded.extInterpretation extra) x
            (emb t (.gate (Fin.last (gB t)))) = true ↔ _
          have h1 := hcat_tr extra x t (.gate (Fin.last (gB t)))
          have h2 := hev t extra x
          simp only [Bool.not_true] at h2
          rw [h1, h2]

/-! ### Part 5: Recentered Leaf Distribution and Analytic Amplification Bounds -/

/-- Recentered leaf map on `Fin (4 * n)` for distinguishing Hamming weight `i` from `j` (`i ≠ j`):
gives acceptance probability `1 / 2 + |i - j| / (4 * n)` on weight `i` and
`1 / 2 - |i - j| / (4 * n)` on weight `j`. -/
public def recenteredLeafMap {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) : Fin (4 * n) → CoinLeaf n :=
  let flip := decide (i < j)
  let μNum := if flip then (n - i) + (n - j) else i + j
  fun idx =>
    if h1 : idx.val < 2 * n then
      let k : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩
      if flip then .negLit k else .posLit k
    else
      if idx.val - 2 * n < 2 * n - μNum then .constTrue else .constFalse

public theorem acceptProb_recenteredLeafMap {n : ℕ} (hn : 1 ≤ n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    let Δ : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
    let ε : ℝ := (Δ : ℝ) / (4 * (n : ℝ))
    (∀ x : BitString n, BitString.weight x = i →
      acceptProb (Fin (4 * n)) (fun u => (recenteredLeafMap hn i j u).eval x) = 1 / 2 + ε) ∧
    (∀ x : BitString n, BitString.weight x = j →
      acceptProb (Fin (4 * n)) (fun u => (recenteredLeafMap hn i j u).eval x) = 1 / 2 - ε) := by
  intro Δ ε
  let flip := decide (i < j)
  let μNum := if flip then (n - i) + (n - j) else i + j
  -- Count `true` outcomes for any `x : BitString n`.
  have hcount : ∀ x : BitString n,
      #(Finset.univ.filter fun u : Fin (4 * n) => (recenteredLeafMap hn i j u).eval x = true) =
        2 * (if flip then n - BitString.weight x else BitString.weight x) + (2 * n - μNum) := by
    intro x
    let S1 : Finset (Fin (4 * n)) := Finset.univ.filter fun u => u.val < 2 * n
    let S2 : Finset (Fin (4 * n)) := Finset.univ.filter fun u => ¬ (u.val < 2 * n)
    have hsplit : (Finset.univ.filter fun u : Fin (4 * n) =>
          (recenteredLeafMap hn i j u).eval x = true) =
        (S1.filter fun u => (recenteredLeafMap hn i j u).eval x = true) ∪
        (S2.filter fun u => (recenteredLeafMap hn i j u).eval x = true) := by
      ext u; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and]
      by_cases h : u.val < 2 * n <;> simp [h]
    have hdisj : Disjoint (S1.filter fun u => (recenteredLeafMap hn i j u).eval x = true)
        (S2.filter fun u => (recenteredLeafMap hn i j u).eval x = true) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (mem_filter.1 (mem_filter.1 hu2).1).2 (mem_filter.1 (mem_filter.1 hu1).1).2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hlit_count : #(Finset.univ.filter fun k : Fin n =>
          (if flip then !x k else x k) = true) =
        if flip then n - BitString.weight x else BitString.weight x := by
      cases hfl : flip
      · simp [BitString.weight]
      · have htot : #(Finset.univ.filter fun k : Fin n => (!x k) = true) +
            #(Finset.univ.filter fun k : Fin n => x k = true) = n := by
          have hd : Disjoint (Finset.univ.filter fun k : Fin n => (!x k) = true)
              (Finset.univ.filter fun k : Fin n => x k = true) := by
            rw [Finset.disjoint_filter]; intro k _ h1 h2; cases h : x k <;> simp_all
          have hu : (Finset.univ.filter fun k : Fin n => (!x k) = true) ∪
              (Finset.univ.filter fun k : Fin n => x k = true) = Finset.univ := by
            ext k; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
            cases x k <;> simp
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hw : BitString.weight x = #(Finset.univ.filter fun k : Fin n => x k = true) := by
          simp [BitString.weight]
        simp only [↓reduceIte]
        omega
    have h1 : #(S1.filter fun u => (recenteredLeafMap hn i j u).eval x = true) =
        2 * (if flip then n - BitString.weight x else BitString.weight x) := by
      rw [← hlit_count]
      let e1 : (Fin 2 × Fin n) ↪ Fin (4 * n) :=
        ⟨fun p => ⟨n * p.1.val + p.2.val, by
          have hp1 : p.1.val ≤ 1 := by omega
          have hp2 : p.2.val < n := p.2.isLt
          nlinarith⟩, by
          intro p q hpq
          have hval : n * p.1.val + p.2.val = n * q.1.val + q.2.val := congrArg Fin.val hpq
          have hdiv : p.1.val = q.1.val := by
            have h1 := congrArg (· / n) hval
            rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt] at h1
            omega
          have hmod : p.2.val = q.2.val := by nlinarith
          exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)⟩
      let T : Finset (Fin 2 × Fin n) :=
        Finset.univ.filter fun p => (if flip then !x p.2 else x p.2) = true
      have himg : T.map e1 = S1.filter fun u => (recenteredLeafMap hn i j u).eval x = true := by
        ext u
        simp only [mem_map, mem_filter, mem_univ, true_and, T, S1]
        constructor
        · rintro ⟨⟨b, k⟩, hbk, rfl⟩
          have he1_val : (e1 (b, k)).val = n * b.val + k.val := rfl
          have hlt2 : (e1 (b, k)).val < 2 * n := by
            rw [he1_val]
            have hb : b.val ≤ 1 := by omega
            have hk : k.val < n := k.isLt
            nlinarith
          refine ⟨hlt2, ?_⟩
          have hmod : (e1 (b, k)).val % n = k.val := by
            rw [he1_val, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
          have hkeq : (⟨(e1 (b, k)).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k :=
            Fin.ext hmod
          simp only [recenteredLeafMap, hlt2, ↓reduceDIte, hkeq]
          by_cases hij_lt : i < j
          · simp only [flip, decide_eq_true hij_lt, ↓reduceIte] at hbk ⊢
            exact hbk
          · simp only [flip, decide_eq_false hij_lt, Bool.false_eq_true, ↓reduceIte] at hbk ⊢
            exact hbk
        · rintro ⟨hlt2, hev⟩
          have hq_lt : u.val / n < 2 := Nat.div_lt_of_lt_mul (by omega : u.val < n * 2)
          refine ⟨(⟨u.val / n, hq_lt⟩, ⟨u.val % n, Nat.mod_lt _ (by omega)⟩), ?_, ?_⟩
          · simp only [recenteredLeafMap, hlt2, ↓reduceDIte] at hev
            by_cases hij_lt : i < j
            · simp only [flip, decide_eq_true hij_lt, ↓reduceIte] at hev ⊢
              exact hev
            · simp only [flip, decide_eq_false hij_lt, Bool.false_eq_true, ↓reduceIte] at hev ⊢
              exact hev
          · apply Fin.ext
            change n * (u.val / n) + u.val % n = u.val
            exact Nat.div_add_mod u.val n
      rw [← himg, Finset.card_map]
      have hTcard : #T = 2 * #(Finset.univ.filter fun k : Fin n =>
          (if flip then !x k else x k) = true) := by
        have hTprod : T = (Finset.univ : Finset (Fin 2)) ×ˢ
            (Finset.univ.filter fun k : Fin n => (if flip then !x k else x k) = true) := by
          ext ⟨b, k⟩; simp [T]
        rw [hTprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact hTcard
    have h2 : #(S2.filter fun u => (recenteredLeafMap hn i j u).eval x = true) = 2 * n - μNum := by
      have hμ_le : μNum ≤ 2 * n := by
        dsimp only [μNum]; split_ifs <;> omega
      let e2 : Fin (2 * n - μNum) ↪ Fin (4 * n) :=
        ⟨fun t => ⟨2 * n + t.val, by omega⟩, fun a b h => Fin.ext (by
          have hv : 2 * n + a.val = 2 * n + b.val := congrArg Fin.val h
          omega)⟩
      have himg : (Finset.univ : Finset (Fin (2 * n - μNum))).map e2 =
          S2.filter fun u => (recenteredLeafMap hn i j u).eval x = true := by
        ext u
        simp only [mem_map, mem_univ, true_and, mem_filter, S2]
        constructor
        · rintro ⟨t, rfl⟩
          have he2_val : (e2 t).val = 2 * n + t.val := rfl
          have hge : ¬ ((e2 t).val < 2 * n) := by rw [he2_val]; omega
          refine ⟨hge, ?_⟩
          have hlt : (e2 t).val - 2 * n < 2 * n - μNum := by
            have ht_lt : t.val < 2 * n - μNum := t.isLt
            rw [he2_val]; omega
          simp only [recenteredLeafMap, hge, ↓reduceDIte]
          change (if (e2 t).val - 2 * n < 2 * n - μNum then CoinLeaf.constTrue
            else CoinLeaf.constFalse).eval x = true
          simp only [hlt, ↓reduceIte]; rfl
        · rintro ⟨hge, hev⟩
          simp only [recenteredLeafMap, hge, ↓reduceDIte] at hev
          change (if u.val - 2 * n < 2 * n - μNum then CoinLeaf.constTrue
            else CoinLeaf.constFalse).eval x = true at hev
          by_cases hlt : u.val - 2 * n < 2 * n - μNum
          · refine ⟨⟨u.val - 2 * n, hlt⟩, Fin.ext ?_⟩
            change 2 * n + (u.val - 2 * n) = u.val
            omega
          · simp only [hlt, ↓reduceIte] at hev; cases hev
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hΔ_eq : (if flip then (n - i) - (n - j) else i - j) = Δ ∧
      (if flip then (n - j) < (n - i) else j < i) := by
    dsimp only [flip, Δ]
    by_cases hlt : i < j
    · simp only [hlt, decide_true, ↓reduceIte]
      refine ⟨?_, by omega⟩
      have : (i : ℤ) - (j : ℤ) = -((j - i : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]; omega
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by omega⟩
      have : (i : ℤ) - (j : ℤ) = ((i - j : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_natCast]
  constructor
  · intro x hwx
    unfold acceptProb
    rw [hcount x, hwx, Fintype.card_fin]
    have hnum : 2 * (if flip then n - i else i) + (2 * n - μNum) = 2 * n + Δ := by
      dsimp only [μNum, flip] at *
      by_cases hlt : i < j
      · simp only [hlt, decide_true, ↓reduceIte] at hΔ_eq ⊢; omega
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte] at hΔ_eq ⊢; omega
    rw [hnum]
    dsimp only [ε]
    push_cast
    field_simp
    ring
  · intro x hwx
    unfold acceptProb
    rw [hcount x, hwx, Fintype.card_fin]
    have hnum : 2 * (if flip then n - j else j) + (2 * n - μNum) = 2 * n - Δ := by
      dsimp only [μNum, flip] at *
      by_cases hlt : i < j
      · simp only [hlt, decide_true, ↓reduceIte] at hΔ_eq ⊢; omega
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte] at hΔ_eq ⊢; omega
    have hΔ_le : Δ ≤ 2 * n := by
      dsimp only [Δ]; omega
    rw [hnum, Nat.cast_sub hΔ_le]
    dsimp only [ε]
    push_cast
    field_simp
    ring

/-! ### Part 6: Elementary Real Inequalities for Amano Amplification -/

public theorem exp_sub_le_div_one_sub {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.exp (y - x) ≤ (1 - x) / (1 - y) := by
  have h1y : 0 < 1 - y := by linarith
  have h1x : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1y]
  have h1 : (1 - y) / (1 - x) ≤ Real.exp (-(y - x)) := by
    have hsub : (1 - y) / (1 - x) = 1 - (y - x) / (1 - x) := by field_simp; ring
    rw [hsub]
    have h2 : 1 - (y - x) / (1 - x) ≤ Real.exp (-((y - x) / (1 - x))) := by
      linarith [Real.add_one_le_exp (-((y - x) / (1 - x)))]
    have h3 : (y - x) ≤ (y - x) / (1 - x) :=
      (le_div_iff₀ h1x).2 (by nlinarith)
    exact h2.trans (Real.exp_le_exp.2 (by linarith))
  have h4 : Real.exp (y - x) * ((1 - y) / (1 - x)) ≤ 1 := by
    calc Real.exp (y - x) * ((1 - y) / (1 - x))
        ≤ Real.exp (y - x) * Real.exp (-(y - x)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : Real.exp (y - x) * (1 - y) / (1 - x) ≤ 1 := by
    rw [mul_div_assoc]; exact h4
  exact (div_le_one h1x).1 h5

public theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hprod : 1 ≤ Real.exp (2 * u) * (1 - u) := by
    calc (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by nlinarith
      _ ≤ Real.exp (2 * u) * (1 - u) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-2 * u)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at h2
  have hzero : -2 * u + 2 * u = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul] at h2
  exact h2

public theorem one_sub_exp_neg_ge_min {γ : ℝ} (hγ : 0 ≤ γ) :
    min (1 / 2 : ℝ) (γ / 2) ≤ 1 - Real.exp (-γ) := by
  by_cases h1 : γ ≤ 1
  · refine (min_le_right _ _).trans ?_
    have hge : 1 + γ ≤ Real.exp γ := by linarith [Real.add_one_le_exp γ]
    have hpos : 0 < 1 + γ := by linarith
    have hinv : Real.exp (-γ) ≤ 1 / (1 + γ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hpos hge
    have hle : 1 / (1 + γ) ≤ 1 - γ / 2 := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  · refine (min_le_left _ _).trans ?_
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-γ) ≤ 1 / 2 := by
      calc Real.exp (-γ) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) he
        _ = 1 / 2 := by norm_num
    linarith

public theorem one_sub_mul_le_one_sub_pow {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (w : ℕ) :
    1 - (w : ℝ) * u ≤ (1 - u) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (w : ℝ) * u) * (1 - u) ≤ (1 - u) ^ w * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((w : ℝ) + 1) * u ≤ (1 - (w : ℝ) * u) * (1 - u) := by
      have : 0 ≤ (w : ℝ) * u ^ 2 := by positivity
      nlinarith
    exact h2.trans h1

public theorem three_fourths_pow_four_le_exp_neg_one : (3 / 4 : ℝ) ^ 4 ≤ Real.exp (-1) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [Real.exp_neg]
  calc (3 / 4 : ℝ) ^ 4 ≤ 3⁻¹ := by norm_num
    _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he

public theorem exp_neg_six_le_one_fourth_pow_four : Real.exp (-6) ≤ (1 / 4 : ℝ) ^ 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h256 : (256 : ℝ) ≤ Real.exp 6 := by
    have h3 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (256 : ℝ) ≤ (2.71 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h3 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  calc (Real.exp 6)⁻¹ ≤ (256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h256
    _ = (1 / 4 : ℝ) ^ 4 := by norm_num


end Papers.lipics_itcs_2022_38
