module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Probe Read-Only Trees and Combinatorial Helpers (`[PT2007]`)

This module provides the read-only decision-tree layer (`ReadOnlyTree`) on top of
`Cslib.CellProbe.{Mem, ProbeTree}` together with four elementary combinatorial lemmas used by
the zero-error round-elimination proof in `CellProbeRoundElim.lean`:

* `ReadOnlyTree`: read-only deterministic cell-probe decision trees with `ofProbeTree` compilation
  and `collapseRoot` root-probe elimination.
* `exists_hitting_set`: greedy hitting-set lemma.
* `card_few_good_le`: elementary multiplicative Chernoff bound via `Fintype.prod_sum` and `exp`.
* `exists_dense_fibers`: bipartite fiber-averaging lemma.
* `exists_dense_slice`: pigeonhole density-preservation lemma.
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.CellProbe

/-! ### Section 1: Read-Only Cell-Probe Trees -/

/-- Read-only deterministic cell-probe decision tree on `S` cells of `w`-bit words returning `α`. -/
inductive ReadOnlyTree (S w : ℕ) (α : Type) where
  | leaf (a : α) : ReadOnlyTree S w α
  | probe (cell : Fin S) (next : Fin (2 ^ w) → ReadOnlyTree S w α) : ReadOnlyTree S w α

/-- Evaluate a `ReadOnlyTree` on static memory `mem : Mem S w`. -/
def ReadOnlyTree.eval {S w : ℕ} {α : Type} (mem : Mem S w) : ReadOnlyTree S w α → α
  | .leaf a => a
  | .probe c next => (next (mem c)).eval mem

/-- Worst-case probe depth of a `ReadOnlyTree`. -/
def ReadOnlyTree.depth {S w : ℕ} {α : Type} : ReadOnlyTree S w α → ℕ
  | .leaf _ => 0
  | .probe _ next => 1 + Finset.univ.sup (fun v => (next v).depth)

theorem ReadOnlyTree.depth_leaf {S w : ℕ} {α : Type} (a : α) :
    (ReadOnlyTree.leaf a : ReadOnlyTree S w α).depth = 0 := by rfl

/-- Singleton set containing the root cell probed by a `ReadOnlyTree`, or `∅` for a leaf. -/
def ReadOnlyTree.rootCellSet {S w : ℕ} {α : Type} : ReadOnlyTree S w α → Finset (Fin S)
  | .leaf _ => ∅
  | .probe c _ => {c}

/-- Collapse the root probe of `tr` using the fixed cell assignment `val`. -/
def ReadOnlyTree.collapseRoot {S w : ℕ} {α : Type} (val : Fin S → Fin (2 ^ w)) :
    ReadOnlyTree S w α → ReadOnlyTree S w α
  | .leaf a => .leaf a
  | .probe c next => next (val c)

/-- Compile any `Cslib.CellProbe.ProbeTree` (which may perform writes) into an equivalent
`ReadOnlyTree` of no larger depth by caching writes locally. -/
def ReadOnlyTree.ofProbeTree {S w : ℕ} {α : Type} (cache : Fin S → Option (Fin (2 ^ w))) :
    ProbeTree S w α → ReadOnlyTree S w α
  | .pure a => .leaf a
  | .liftBind (.read i) k =>
    match cache i with
    | some v => ofProbeTree cache (k v)
    | none => .probe i (fun v => ofProbeTree cache (k v))
  | .liftBind (.write i v) k =>
    ofProbeTree (Function.update cache i (some v)) (k PUnit.unit)

theorem ReadOnlyTree.ofProbeTree_depth_le {S w : ℕ} {α : Type}
    (cache : Fin S → Option (Fin (2 ^ w))) (tr : ProbeTree S w α) :
    (ReadOnlyTree.ofProbeTree cache tr).depth ≤ tr.depth := by
  induction tr generalizing cache with
  | pure a => simp [ofProbeTree, depth, ProbeTree.depth]
  | liftBind op k ih =>
    cases op with
    | read i =>
      simp only [ofProbeTree, ProbeTree.depth]
      cases hci : cache i with
      | some v =>
        exact le_trans (ih v cache)
          (le_trans (Finset.le_sup (f := fun r => ProbeTree.depth (k r)) (mem_univ v))
            (Nat.le_succ _))
      | none =>
        simp only [depth]
        have hsup : Finset.univ.sup (fun v => (ofProbeTree cache (k v)).depth) ≤
            Finset.univ.sup (fun v => ProbeTree.depth (k v)) :=
          Finset.sup_le fun v _ =>
            le_trans (ih v cache) (Finset.le_sup (f := fun r => ProbeTree.depth (k r)) (mem_univ v))
        rw [Nat.add_comm 1]
        exact Nat.add_le_add_right hsup 1
    | write i v =>
      simp only [ofProbeTree, ProbeTree.depth]
      exact le_trans (ih PUnit.unit _) (Nat.le_succ _)

theorem ReadOnlyTree.ofProbeTree_eval {S w : ℕ} {α : Type}
    (cache : Fin S → Option (Fin (2 ^ w))) (tr : ProbeTree S w α)
    (mBase mSim : Mem S w)
    (hagree : ∀ i : Fin S, match cache i with
      | some v => mSim i = v
      | none => mSim i = mBase i) :
    (ReadOnlyTree.ofProbeTree cache tr).eval mBase = tr.eval mSim := by
  induction tr generalizing cache mSim with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | read i =>
      simp only [ofProbeTree, ProbeTree.eval, ProbeTree.run]
      have hi := hagree i
      cases hci : cache i with
      | some v =>
        rw [hci] at hi; rw [hi]
        exact ih v cache mSim hagree
      | none =>
        rw [hci] at hi
        simp only [eval]
        rw [hi]
        exact ih (mBase i) cache mSim hagree
    | write i v =>
      simp only [ofProbeTree, ProbeTree.eval, ProbeTree.run]
      refine ih PUnit.unit (Function.update cache i (some v)) (Function.update mSim i v) ?_
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp only [Function.update_of_ne hji]; exact hagree j

theorem ReadOnlyTree.collapseRoot_depth_le {S w : ℕ} {α : Type}
    (val : Fin S → Fin (2 ^ w)) (tr : ReadOnlyTree S w α) :
    (tr.collapseRoot val).depth ≤ tr.depth - 1 := by
  cases tr with
  | leaf a => simp [collapseRoot, depth]
  | probe c next =>
    simp only [collapseRoot, depth]
    have hle := Finset.le_sup (f := fun v => (next v).depth) (mem_univ (val c))
    omega

theorem ReadOnlyTree.collapseRoot_eval {S w : ℕ} {α : Type}
    (val : Fin S → Fin (2 ^ w)) (tr : ReadOnlyTree S w α)
    (H : Finset (Fin S)) (mem : Mem S w)
    (hmem : ∀ c ∈ H, mem c = val c) (hsub : tr.rootCellSet ⊆ H) :
    (tr.collapseRoot val).eval mem = tr.eval mem := by
  cases tr with
  | leaf a => rfl
  | probe c next =>
    simp only [rootCellSet, singleton_subset_iff] at hsub
    simp only [collapseRoot, eval, hmem c hsub]

theorem ReadOnlyTree.rootCellSet_subset_of_mem {S w : ℕ} {α : Type}
    (tr : ReadOnlyTree S w α) {c : Fin S} {H : Finset (Fin S)}
    (hcH : c ∈ H) (hc : c ∈ tr.rootCellSet) :
    tr.rootCellSet ⊆ H := by
  cases tr with
  | leaf _ => simp [rootCellSet] at hc
  | probe c' _ =>
    simp only [rootCellSet, mem_singleton] at hc
    subst hc
    simp [rootCellSet, hcH]

theorem ReadOnlyTree.exists_const_of_depth_zero {S w : ℕ} {α : Type}
    (tr : ReadOnlyTree S w α) (h0 : tr.depth = 0) :
    ∃ a : α, ∀ mem : Mem S w, tr.eval mem = a := by
  cases tr with
  | leaf a => exact ⟨a, fun _ => rfl⟩
  | probe c next => simp [depth] at h0

/-! ### Section 2: Four Elementary Combinatorial Lemmas -/

/-- Partition cardinality of a `Finset` by any decidable predicate `p`. -/
theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hsum : ∑ x ∈ s, ((if p x then 1 else 0) + (if ¬ p x then 1 else 0)) = ∑ _x ∈ s, 1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : p x <;> simp [h]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private theorem exp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) two_le_exp_one

private theorem hitting_one_step {α : Type*} {S D : ℕ}
    (hS : 0 < S) (U : Finset α) (nbr : α → Finset (Fin S))
    (hdeg : ∀ v ∈ U, D ≤ (nbr v).card) :
    ∃ c : Fin S, S * (U.filter (fun v => c ∉ nbr v)).card ≤ (S - D) * U.card := by
  classical
  by_cases hU : U = ∅
  · subst hU; exact ⟨⟨0, hS⟩, by simp⟩
  · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hD_le_S : D ≤ S :=
      le_trans (hdeg v₀ hv₀) (le_trans (Finset.card_le_univ (nbr v₀)) (by simp))
    have hdouble : ∑ c : Fin S, (U.filter (fun v => c ∈ nbr v)).card =
        ∑ v ∈ U, (nbr v).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext c; simp
    have hsum_ge : U.card * D ≤ ∑ c : Fin S, (U.filter (fun v => c ∈ nbr v)).card := by
      rw [hdouble]
      calc U.card * D = ∑ _v ∈ U, D := by simp
        _ ≤ ∑ v ∈ U, (nbr v).card := Finset.sum_le_sum hdeg
    have huniv_ne : (Finset.univ : Finset (Fin S)).Nonempty :=
      ⟨⟨0, hS⟩, mem_univ _⟩
    obtain ⟨cmax, _, hcmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin S))
        (fun c => (U.filter (fun v => c ∈ nbr v)).card) huniv_ne
    have hmax_ge : U.card * D ≤ S * (U.filter (fun v => cmax ∈ nbr v)).card := by
      calc U.card * D ≤ ∑ c : Fin S, (U.filter (fun v => c ∈ nbr v)).card := hsum_ge
        _ ≤ ∑ _c : Fin S, (U.filter (fun v => cmax ∈ nbr v)).card :=
            Finset.sum_le_sum fun c _ => hcmax c (mem_univ c)
        _ = S * (U.filter (fun v => cmax ∈ nbr v)).card := by simp
    have hpart : (U.filter (fun v => cmax ∈ nbr v)).card +
        (U.filter (fun v => cmax ∉ nbr v)).card = U.card :=
      card_filter_add_not U (fun v => cmax ∈ nbr v)
    refine ⟨cmax, ?_⟩
    have hmul_sub : (S - D) * U.card + D * U.card = S * U.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hD_le_S]
    have hmul_part : S * (U.filter (fun v => cmax ∈ nbr v)).card +
        S * (U.filter (fun v => cmax ∉ nbr v)).card = S * U.card := by
      rw [← Nat.mul_add, hpart]
    have hcomm : D * U.card = U.card * D := Nat.mul_comm D U.card
    omega

private theorem hitting_pow_steps {α : Type*} {S D : ℕ}
    (hS : 0 < S) (U : Finset α) (nbr : α → Finset (Fin S))
    (hdeg : ∀ v ∈ U, D ≤ (nbr v).card) :
    ∀ t : ℕ, ∃ H : Finset (Fin S),
      H.card ≤ t ∧
      S ^ t * (U.filter (fun v => ∀ c ∈ H, c ∉ nbr v)).card ≤ (S - D) ^ t * U.card := by
  classical
  intro t
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    obtain ⟨H, hHcard, hHbound⟩ := ih
    let Ut := U.filter (fun v => ∀ c ∈ H, c ∉ nbr v)
    have hdegUt : ∀ v ∈ Ut, D ≤ (nbr v).card := fun v hv => hdeg v (mem_filter.mp hv).1
    obtain ⟨c, hc⟩ := hitting_one_step hS Ut nbr hdegUt
    refine ⟨insert c H, le_trans (Finset.card_insert_le c H) (by omega), ?_⟩
    have hfilt : U.filter (fun v => ∀ x ∈ insert c H, x ∉ nbr v) =
        Ut.filter (fun v => c ∉ nbr v) := by
      ext v
      simp only [Ut, mem_filter, mem_insert]
      constructor
      · rintro ⟨hvU, hall⟩
        exact ⟨⟨hvU, fun x hx => hall x (Or.inr hx)⟩, hall c (Or.inl rfl)⟩
      · rintro ⟨⟨hvU, hall⟩, hnc⟩
        refine ⟨hvU, ?_⟩
        rintro x (rfl | hx)
        · exact hnc
        · exact hall x hx
    rw [hfilt, pow_succ, pow_succ]
    calc S ^ t * S * (Ut.filter (fun v => c ∉ nbr v)).card
        = S ^ t * (S * (Ut.filter (fun v => c ∉ nbr v)).card) := by ring
      _ ≤ S ^ t * ((S - D) * Ut.card) := Nat.mul_le_mul_left _ hc
      _ = (S - D) * (S ^ t * Ut.card) := by ring
      _ ≤ (S - D) * ((S - D) ^ t * U.card) := Nat.mul_le_mul_left _ hHbound
      _ = (S - D) ^ t * (S - D) * U.card := by ring

private theorem hitting_halve {α : Type*} {S D : ℕ}
    (hS : 0 < S) (hD : 1 ≤ D) (U : Finset α) (nbr : α → Finset (Fin S))
    (hdeg : ∀ v ∈ U, D ≤ (nbr v).card) :
    ∃ H : Finset (Fin S),
      H.card ≤ S / D + 1 ∧
      2 * (U.filter (fun v => ∀ c ∈ H, c ∉ nbr v)).card ≤ U.card := by
  classical
  by_cases hU : U = ∅
  · subst hU; exact ⟨∅, by simp⟩
  · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hD_le_S : D ≤ S :=
      le_trans (hdeg v₀ hv₀) (le_trans (Finset.card_le_univ (nbr v₀)) (by simp))
    let q := S / D + 1
    obtain ⟨H, hHcard, hHbound⟩ := hitting_pow_steps hS U nbr hdeg q
    refine ⟨H, hHcard, ?_⟩
    set r := (U.filter (fun v => ∀ c ∈ H, c ∉ nbr v)).card
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hboundR : (S : ℝ) ^ q * (r : ℝ) ≤ ((S - D : ℕ) : ℝ) ^ q * (U.card : ℝ) := by
      exact_mod_cast hHbound
    have hsubR : ((S - D : ℕ) : ℝ) / (S : ℝ) = 1 + (-((D : ℝ) / (S : ℝ))) := by
      rw [Nat.cast_sub hD_le_S]
      field_simp [ne_of_gt hSpos]
      ring
    have hratio_le : ((S - D : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (-((D : ℝ) / (S : ℝ))) := by
      rw [hsubR]
      linarith [Real.add_one_le_exp (-((D : ℝ) / (S : ℝ)))]
    have hpow_le : (((S - D : ℕ) : ℝ) / (S : ℝ)) ^ q ≤
        (Real.exp (-((D : ℝ) / (S : ℝ)))) ^ q :=
      pow_le_pow_left₀ (by positivity) hratio_le q
    rw [← Real.exp_nat_mul] at hpow_le
    have hDq : S < D * q := by
      dsimp only [q]
      exact Nat.lt_mul_div_succ S hD
    have hDqR : (S : ℝ) ≤ (D : ℝ) * (q : ℝ) := by exact_mod_cast le_of_lt hDq
    have hexp_arg : (q : ℝ) * (-((D : ℝ) / (S : ℝ))) ≤ -1 := by
      have h1 : 1 ≤ ((D : ℝ) * (q : ℝ)) / (S : ℝ) := (one_le_div hSpos).mpr hDqR
      have h2 : (q : ℝ) * (-((D : ℝ) / (S : ℝ))) = -(((D : ℝ) * (q : ℝ)) / (S : ℝ)) := by ring
      linarith
    have hexp_le : Real.exp ((q : ℝ) * (-((D : ℝ) / (S : ℝ)))) ≤ 1 / 2 :=
      le_trans (Real.exp_le_exp.mpr hexp_arg) exp_neg_one_le_half
    have hr_le : (r : ℝ) ≤ (1 / 2 : ℝ) * (U.card : ℝ) := by
      have hdiv : (r : ℝ) ≤ (((S - D : ℕ) : ℝ) / (S : ℝ)) ^ q * (U.card : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hSpos q)]
        linarith
      calc (r : ℝ) ≤ (((S - D : ℕ) : ℝ) / (S : ℝ)) ^ q * (U.card : ℝ) := hdiv
        _ ≤ Real.exp ((q : ℝ) * (-((D : ℝ) / (S : ℝ)))) * (U.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        _ ≤ (1 / 2 : ℝ) * (U.card : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
    have h2r : (2 * r : ℝ) ≤ (U.card : ℝ) := by linarith
    exact_mod_cast h2r

/-- Elementary greedy hitting-set lemma: any family of hyperedges `nbr v ⊆ Fin S` (`v ∈ V`) each
of size `≥ D ≥ 1` has a hitting set of size at most `(S / D + 1) * (Nat.log 2 V.card + 1)`. -/
theorem exists_hitting_set {α : Type*} {S D : ℕ}
    (hS : 0 < S) (hD : 1 ≤ D) (V : Finset α) (nbr : α → Finset (Fin S))
    (hdeg : ∀ v ∈ V, D ≤ (nbr v).card) :
    ∃ H : Finset (Fin S),
      H.card ≤ (S / D + 1) * (Nat.log 2 V.card + 1) ∧
      ∀ v ∈ V, ∃ c ∈ H, c ∈ nbr v := by
  classical
  suffices hgen : ∀ m : ℕ, ∀ U : Finset α, U.card < 2 ^ m →
      (∀ v ∈ U, D ≤ (nbr v).card) →
      ∃ H : Finset (Fin S),
        H.card ≤ (S / D + 1) * m ∧
        ∀ v ∈ U, ∃ c ∈ H, c ∈ nbr v by
    exact hgen (Nat.log 2 V.card + 1) V
      (Nat.lt_pow_succ_log_self (by omega : 1 < 2) V.card) hdeg
  intro m
  induction m with
  | zero =>
    intro U hU _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hU0
    exact ⟨∅, by simp⟩
  | succ m ih =>
    intro U hU hdegU
    obtain ⟨H₁, hH₁card, hH₁half⟩ := hitting_halve hS hD U nbr hdegU
    let U' := U.filter (fun v => ∀ c ∈ H₁, c ∉ nbr v)
    have hU'lt : U'.card < 2 ^ m := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      dsimp only [U']
      omega
    obtain ⟨H₂, hH₂card, hH₂hit⟩ := ih U' hU'lt (fun v hv => hdegU v (mem_filter.mp hv).1)
    refine ⟨H₁ ∪ H₂, ?_, ?_⟩
    · calc (H₁ ∪ H₂).card ≤ H₁.card + H₂.card := Finset.card_union_le H₁ H₂
        _ ≤ (S / D + 1) + (S / D + 1) * m := Nat.add_le_add hH₁card hH₂card
        _ = (S / D + 1) * (m + 1) := by ring
    · intro v hv
      by_cases hhit : ∃ c ∈ H₁, c ∈ nbr v
      · obtain ⟨c, hc1, hc2⟩ := hhit
        exact ⟨c, Finset.mem_union_left H₂ hc1, hc2⟩
      · push Not at hhit
        obtain ⟨c, hc1, hc2⟩ := hH₂hit v (mem_filter.mpr ⟨hv, hhit⟩)
        exact ⟨c, Finset.mem_union_right H₁ hc1, hc2⟩

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hga := hfg a (mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

/-- Elementary Chernoff bound for independent uniform coordinates (`Fin k → α`):
if each coordinate `i` has a "good" subset of density `≥ pNum / pDen` and
`4 * pDen * (P + 1) ≤ pNum * k`, then the set of tuples hitting fewer than `pNum * k / (4 * pDen)`
good coordinates has size at most `(Fintype.card α) ^ k / 2 ^ (P + 1)`. -/
theorem card_few_good_le {α : Type*} [Fintype α] [DecidableEq α]
    {k pNum pDen P : ℕ} (_hpNum : 1 ≤ pNum) (hpDen : 1 ≤ pDen)
    (good : Fin k → Finset α)
    (hgood : ∀ i, pNum * Fintype.card α ≤ pDen * (good i).card)
    (hcond : 4 * pDen * (P + 1) ≤ pNum * k) :
    let Bad : Finset (Fin k → α) := Finset.univ.filter (fun f =>
      4 * pDen * (Finset.univ.filter (fun i : Fin k => f i ∈ good i)).card ≤ pNum * k)
    2 ^ (P + 1) * Bad.card ≤ (Fintype.card α) ^ k := by
  intro Bad
  set N := Fintype.card α
  have hpDenR : (0 : ℝ) < pDen := Nat.cast_pos.mpr (by omega)
  let weight : (Fin k → α) → ℝ := fun f =>
    Real.exp (-((Finset.univ.filter (fun i : Fin k => f i ∈ good i)).card : ℝ))
  have hweight_prod : ∀ f : Fin k → α,
      weight f = ∏ i : Fin k, (if f i ∈ good i then Real.exp (-1 : ℝ) else 1) := by
    intro f
    have hcard : ((Finset.univ.filter (fun i : Fin k => f i ∈ good i)).card : ℝ) =
        ∑ i : Fin k, (if f i ∈ good i then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    dsimp only [weight]
    rw [hcard, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hsum_eq : ∑ f : Fin k → α, weight f =
      ∏ i : Fin k, ∑ a : α, (if a ∈ good i then Real.exp (-1 : ℝ) else 1) := by
    simp_rw [hweight_prod]
    exact (Fintype.prod_sum (fun i a => if a ∈ good i then Real.exp (-1 : ℝ) else 1)).symm
  have hfactor_le : ∀ i : Fin k,
      ∑ a : α, (if a ∈ good i then Real.exp (-1 : ℝ) else 1) ≤
        (N : ℝ) * Real.exp (-((pNum : ℝ) / (2 * (pDen : ℝ)))) := by
    intro i
    have hsum_eval : ∑ a : α, (if a ∈ good i then Real.exp (-1 : ℝ) else 1) =
        ((good i).card : ℝ) * Real.exp (-1 : ℝ) + ((N - (good i).card : ℕ) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hfilt1 : Finset.univ.filter (fun a : α => a ∈ good i) = good i := by
        ext a; simp
      have hpart := card_filter_add_not (Finset.univ : Finset α) (fun a : α => a ∈ good i)
      rw [hfilt1, Finset.card_univ] at hpart
      have hfilt2 : (Finset.univ.filter (fun a : α => a ∉ good i)).card = N - (good i).card := by
        omega
      rw [hfilt1, hfilt2]
    rw [hsum_eval]
    have hcard_le : (good i).card ≤ N := Finset.card_le_univ (good i)
    rw [Nat.cast_sub hcard_le]
    have hstep1 : ((good i).card : ℝ) * Real.exp (-1 : ℝ) + ((N : ℝ) - ((good i).card : ℝ)) ≤
        (N : ℝ) - ((good i).card : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left exp_neg_one_le_half (Nat.cast_nonneg (good i).card)
      linarith
    have hgoodR : (pNum : ℝ) * (N : ℝ) ≤ (pDen : ℝ) * ((good i).card : ℝ) := by
      exact_mod_cast hgood i
    have hstep2 : (N : ℝ) - ((good i).card : ℝ) / 2 ≤
        (N : ℝ) * (1 + (-((pNum : ℝ) / (2 * (pDen : ℝ))))) := by
      have hdiv : (pNum : ℝ) * (N : ℝ) / (2 * (pDen : ℝ)) ≤ ((good i).card : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hrew : (N : ℝ) * (1 + (-((pNum : ℝ) / (2 * (pDen : ℝ))))) =
          (N : ℝ) - (pNum : ℝ) * (N : ℝ) / (2 * (pDen : ℝ)) := by ring
      linarith
    have hstep3 : (N : ℝ) * (1 + (-((pNum : ℝ) / (2 * (pDen : ℝ))))) ≤
        (N : ℝ) * Real.exp (-((pNum : ℝ) / (2 * (pDen : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-((pNum : ℝ) / (2 * (pDen : ℝ))))])
        (Nat.cast_nonneg N)
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  have hprod_le : ∑ f : Fin k → α, weight f ≤
      (N : ℝ) ^ k * Real.exp (-((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ)))) := by
    rw [hsum_eq]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ ∑ a : α, (if a ∈ good i then Real.exp (-1 : ℝ) else 1) := by
      intro i _
      exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
    calc ∏ i : Fin k, ∑ a : α, (if a ∈ good i then Real.exp (-1 : ℝ) else 1)
        ≤ ∏ _i : Fin k, ((N : ℝ) * Real.exp (-((pNum : ℝ) / (2 * (pDen : ℝ))))) :=
          finset_prod_le_prod_real Finset.univ _ _ hnonneg fun i _ => hfactor_le i
      _ = ((N : ℝ) * Real.exp (-((pNum : ℝ) / (2 * (pDen : ℝ))))) ^ k := by simp
      _ = (N : ℝ) ^ k * (Real.exp (-((pNum : ℝ) / (2 * (pDen : ℝ))))) ^ k := mul_pow _ _ _
      _ = (N : ℝ) ^ k * Real.exp (-((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ)))) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hbad_ge : (Bad.card : ℝ) * Real.exp (-((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ)))) ≤
      ∑ f : Fin k → α, weight f := by
    calc (Bad.card : ℝ) * Real.exp (-((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))))
        = ∑ _f ∈ Bad, Real.exp (-((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ)))) := by simp
      _ ≤ ∑ f ∈ Bad, weight f := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hfb := (mem_filter.mp hf).2
          have hfbR : 4 * (pDen : ℝ) *
              ((Finset.univ.filter (fun i : Fin k => f i ∈ good i)).card : ℝ) ≤
              (pNum : ℝ) * (k : ℝ) := by exact_mod_cast hfb
          have harg : -((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) ≤
              -((Finset.univ.filter (fun i : Fin k => f i ∈ good i)).card : ℝ) := by
            have hdiv : ((Finset.univ.filter (fun i : Fin k => f i ∈ good i)).card : ℝ) ≤
                (pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              linarith
            linarith
          exact Real.exp_le_exp.mpr harg
      _ ≤ ∑ f : Fin k → α, weight f :=
          Finset.sum_le_univ_sum_of_nonneg fun f => Real.exp_nonneg _
  have hcomb : (Bad.card : ℝ) * Real.exp ((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) ≤
      (N : ℝ) ^ k := by
    have hmul := le_trans hbad_ge hprod_le
    have hpos : 0 < Real.exp ((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ))) := Real.exp_pos _
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hpos)
    have hlhs : (Bad.card : ℝ) * Real.exp (-((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ)))) *
        Real.exp ((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ))) =
        (Bad.card : ℝ) * Real.exp ((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hrhs : (N : ℝ) ^ k * Real.exp (-((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ)))) *
        Real.exp ((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ))) = (N : ℝ) ^ k := by
      rw [mul_assoc, ← Real.exp_add]
      have : -((pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ))) +
          (pNum : ℝ) * (k : ℝ) / (2 * (pDen : ℝ)) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  have hcondR : ((P + 1 : ℕ) : ℝ) ≤ (pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((4 * pDen * (P + 1) : ℕ) : ℝ) ≤ ((pNum * k : ℕ) : ℝ) := by exact_mod_cast hcond
    have h2 : ((4 * pDen * (P + 1) : ℕ) : ℝ) = ((P + 1 : ℕ) : ℝ) * (4 * (pDen : ℝ)) := by
      push_cast; ring
    have h3 : ((pNum * k : ℕ) : ℝ) = (pNum : ℝ) * (k : ℝ) := by push_cast; ring
    linarith
  have hpow2_le : ((2 : ℝ) ^ (P + 1)) ≤ Real.exp ((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) := by
    calc (2 : ℝ) ^ (P + 1) ≤ (Real.exp 1) ^ (P + 1) :=
          pow_le_pow_left₀ (by norm_num) two_le_exp_one (P + 1)
      _ = Real.exp (((P + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (P + 1)).symm
      _ = Real.exp ((P + 1 : ℕ) : ℝ) := by rw [mul_one]
      _ ≤ Real.exp ((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) := Real.exp_le_exp.mpr hcondR
  have hfinalR : (2 : ℝ) ^ (P + 1) * (Bad.card : ℝ) ≤ (N : ℝ) ^ k := by
    calc (2 : ℝ) ^ (P + 1) * (Bad.card : ℝ)
        ≤ Real.exp ((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) * (Bad.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpow2_le (Nat.cast_nonneg _)
      _ = (Bad.card : ℝ) * Real.exp ((pNum : ℝ) * (k : ℝ) / (4 * (pDen : ℝ))) := mul_comm _ _
      _ ≤ (N : ℝ) ^ k := hcomb
  exact_mod_cast hfinalR

/-- Bipartite averaging: if `U ⊆ A × B` has density `≥ 1 / den` (`den ≥ 1`), then the set of
`a ∈ A` whose fiber `U_a ⊆ B` has density `≥ 1 / (2 * den)` itself has density `≥ 1 / (2 * den)`
in `A`. -/
theorem exists_dense_fibers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {den : ℕ} (hden : 1 ≤ den) (U : Finset (α × β))
    (hU : Fintype.card α * Fintype.card β ≤ U.card * den) :
    let denseA := Finset.univ.filter (fun a : α =>
      Fintype.card β ≤ (Finset.univ.filter (fun b : β => (a, b) ∈ U)).card * (2 * den))
    Fintype.card α ≤ denseA.card * (2 * den) := by
  intro denseA
  let fiber : α → Finset β := fun a => Finset.univ.filter (fun b : β => (a, b) ∈ U)
  have hsum_U : ∑ a : α, (fiber a).card = U.card := by
    have h1 : U.card = ∑ a : α, ∑ b : β, if (a, b) ∈ U then 1 else 0 := by
      rw [← Finset.sum_product']
      have : (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) = Finset.univ :=
        Finset.univ_product_univ
      rw [this, ← Finset.card_filter]
      congr 1; ext p; simp
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hsplit : ∑ a : α, (fiber a).card =
      (∑ a ∈ denseA, (fiber a).card) + (∑ a ∈ Finset.univ \ denseA, (fiber a).card) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ denseA), add_comm]
  have hdense_le : ∑ a ∈ denseA, (fiber a).card ≤ denseA.card * Fintype.card β := by
    calc ∑ a ∈ denseA, (fiber a).card ≤ ∑ _a ∈ denseA, Fintype.card β :=
          Finset.sum_le_sum fun a _ => Finset.card_le_univ (fiber a)
      _ = denseA.card * Fintype.card β := by simp
  have hsparse_le : (∑ a ∈ Finset.univ \ denseA, (fiber a).card) * (2 * den) ≤
      Fintype.card α * Fintype.card β := by
    rw [Finset.sum_mul]
    calc ∑ a ∈ Finset.univ \ denseA, (fiber a).card * (2 * den)
        ≤ ∑ _a ∈ Finset.univ \ denseA, Fintype.card β := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hnot : a ∉ denseA := (mem_sdiff.mp ha).2
          simp only [denseA, mem_filter, mem_univ, true_and, not_le] at hnot
          exact le_of_lt hnot
      _ = (Finset.univ \ denseA).card * Fintype.card β := by simp
      _ ≤ Fintype.card α * Fintype.card β :=
          Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  by_cases hB0 : Fintype.card β = 0
  · have hdense_all : denseA = Finset.univ := by ext a; simp [denseA, hB0]
    rw [hdense_all, Finset.card_univ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have hBpos : 0 < Fintype.card β := Nat.pos_of_ne_zero hB0
    have h2 : 2 * (Fintype.card α * Fintype.card β) ≤ U.card * (2 * den) := by
      have : U.card * (2 * den) = 2 * (U.card * den) := by ring
      omega
    rw [← hsum_U, hsplit, Nat.add_mul] at h2
    have h3 : Fintype.card α * Fintype.card β ≤ (∑ a ∈ denseA, (fiber a).card) * (2 * den) := by
      omega
    have h4 : Fintype.card α * Fintype.card β ≤
        (denseA.card * (2 * den)) * Fintype.card β := by
      calc Fintype.card α * Fintype.card β
          ≤ (∑ a ∈ denseA, (fiber a).card) * (2 * den) := h3
        _ ≤ (denseA.card * Fintype.card β) * (2 * den) := Nat.mul_le_mul_right _ hdense_le
        _ = (denseA.card * (2 * den)) * Fintype.card β := by ring
    exact Nat.le_of_mul_le_mul_right h4 hBpos

/-- Pigeonhole fiber lemma: partitioning `F` by `g : α → β` preserves density up to a factor of
`Fintype.card β`. -/
theorem exists_dense_slice {α β : Type*} [Fintype β] [DecidableEq β]
    {P T : ℕ} (F : Finset α) (g : α → β) (hF : T ≤ 2 ^ P * F.card) (hT : 0 < T) :
    ∃ b : β, T ≤ 2 ^ P * Fintype.card β * (F.filter (fun x => g x = b)).card := by
  classical
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; subst h0; simp at hF; omega
  obtain ⟨x₀, _⟩ := hFne
  have hBne : (Finset.univ : Finset β).Nonempty := ⟨g x₀, mem_univ _⟩
  obtain ⟨bmax, _, hbmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset β)
      (fun b => (F.filter (fun x => g x = b)).card) hBne
  refine ⟨bmax, ?_⟩
  have hpart : F.card = ∑ b : β, (F.filter (fun x => g x = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
  have hle : F.card ≤ Fintype.card β * (F.filter (fun x => g x = bmax)).card := by
    rw [hpart]
    calc ∑ b : β, (F.filter (fun x => g x = b)).card
        ≤ ∑ _b : β, (F.filter (fun x => g x = bmax)).card :=
          Finset.sum_le_sum fun b _ => hbmax b (mem_univ b)
      _ = Fintype.card β * (F.filter (fun x => g x = bmax)).card := by simp
  calc T ≤ 2 ^ P * F.card := hF
    _ ≤ 2 ^ P * (Fintype.card β * (F.filter (fun x => g x = bmax)).card) :=
        Nat.mul_le_mul_left _ hle
    _ = 2 ^ P * Fintype.card β * (F.filter (fun x => g x = bmax)).card := by ring

end Papers.arxiv_2206_10383
