module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open $r$-Spin Selection Rules and Partition Identities

This module formalizes the combinatorial results in Section 4 of Gross, Kelly, and Tessler,
*Mirror Symmetry for open $r$-spin invariants* (`arXiv:2203.02423`), under standard Lean axioms:

- **Theorem 4.1 (`BCT Computation`)**: closed-form formula (`openRSpinInvariant`) and selection
  rule (`openRSpinSelection`) for primary genus-zero open $r$-spin invariants, including the
  boundary cases $l = 0$ and $l = 1$.
- **Proposition 4.2 (`rem:finiteness`)**: upper bounds $k \le r$ and $|I| \le r$ on nonzero
  invariants and finiteness of the support of primary open $r$-spin invariants.
- **Lemma 4.3 (`twist Conditions`)**: characterization of nonvanishing invariants for nonempty
  internal twist multisets $I$ with $a_i \le r - 2$ via $k = r(I)$ and
  $\sum_{i \in I} a_i = r(I) + (|I| - 1) r$.
- **Corollary 4.4 (`Combo Corollary`)**: hereditary twist identity on nonempty submultisets
  $I' \le I$ and additivity $\sum_{j=1}^h r(I_j) = r(I) + (h - 1) r$ for multiset partitions.
- **Multiset Automorphisms & Set-Partition Fiber Identity (Eq. (4.8))**: cardinality
  $|\mathrm{Aut}(I)| = \prod_x m_x!$, orbit-stabilizer counting for tuples, and the exact
  reindexing identity expressing sums over set partitions of $[l]$ in terms of unordered
  multiset partitions of $I$.
-/

public section

namespace Papers.arxiv_2203_02423

open scoped BigOperators Nat

/-! ### Theorem 4.1: Open $r$-Spin Selection Rule and Closed Formula -/

/-- Selection rule for primary genus-zero open $r$-spin invariants with $k + 1$ boundary
marked points of twist $r - 2$ and internal twist multiset `a` (Theorem 4.1 of
Gross–Kelly–Tessler, `arXiv:2203.02423`). -/
@[expose] def openRSpinSelection (r k : ℕ) (a : Multiset ℕ) : Prop :=
  (∀ x ∈ a, x ≤ r - 1) ∧
    ((r - 2 : ℤ) * k + 2 * (a.sum : ℤ) = (r : ℤ) * (2 * (a.card : ℤ) + k - 2))

lemma openRSpinSelection_def (r k : ℕ) (a : Multiset ℕ) :
    openRSpinSelection r k a ↔
      (∀ x ∈ a, x ≤ r - 1) ∧
        ((r - 2 : ℤ) * k + 2 * (a.sum : ℤ) = (r : ℤ) * (2 * (a.card : ℤ) + k - 2)) :=
  Iff.rfl

private lemma sum_le_mul_card_of_forall_le {r : ℕ} {a : Multiset ℕ} (ha : ∀ x ∈ a, x ≤ r) :
    a.sum ≤ r * a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ha
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_add, mul_one]
    have := ih ha.2
    omega

private lemma sum_add_card_le_of_le {r : ℕ} (hr : 1 ≤ r) {a : Multiset ℕ}
    (ha : ∀ x ∈ a, x ≤ r - 1) :
    a.sum + a.card ≤ r * a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ha
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_add, mul_one]
    have := ih ha.2
    omega

/-- Algebraic reformulation of the open $r$-spin selection constraint (Eq. (4.3)):
`(r - 2) * k + 2 * a.sum = r * (2 * a.card + k - 2)` is equivalent to
`r = (r * a.card - a.sum) + k` whenever `∀ x ∈ a, x ≤ r - 1`. -/
lemma openRSpinSelection_iff_nat {r k : ℕ} {a : Multiset ℕ} :
    openRSpinSelection r k a ↔
      (∀ x ∈ a, x ≤ r - 1) ∧ r = (r * a.card - a.sum) + k := by
  unfold openRSpinSelection
  refine and_congr_right fun ha ↦ ?_
  have hle : a.sum ≤ r * a.card := sum_le_mul_card_of_forall_le fun x hx ↦
    le_trans (ha x hx) (Nat.sub_le r 1)
  have hle_z : (a.sum : ℤ) ≤ (r : ℤ) * (a.card : ℤ) := by exact_mod_cast hle
  constructor
  · intro heq
    have hz : (r : ℤ) = (r : ℤ) * (a.card : ℤ) - (a.sum : ℤ) + (k : ℤ) := by linarith
    omega
  · intro hnat
    have hz : (r : ℤ) = (r : ℤ) * (a.card : ℤ) - (a.sum : ℤ) + (k : ℤ) := by omega
    linarith

instance instDecidableOpenRSpinSelection (r k : ℕ) (a : Multiset ℕ) :
    Decidable (openRSpinSelection r k a) :=
  decidable_of_iff _ (openRSpinSelection_def r k a).symm

/-- Closed formula for the primary genus-zero open $r$-spin invariant
$\langle \prod_{i=1}^l \tau_0^{a_i} \sigma^{k+1} \rangle^{\frac{1}{r}, o}$
(Theorem 4.1 of Gross–Kelly–Tessler, `arXiv:2203.02423`, after Buryak–Clader–Tessler). -/
@[expose] def openRSpinInvariant (r k : ℕ) (a : Multiset ℕ) : ℚ :=
  if openRSpinSelection r k a then
    ((k + a.card - 1).factorial : ℚ) / ((- (r : ℚ)) ^ ((a.card : ℤ) - 1))
  else 0

lemma openRSpinInvariant_def (r k : ℕ) (a : Multiset ℕ) :
    openRSpinInvariant r k a =
      if openRSpinSelection r k a then
        ((k + a.card - 1).factorial : ℚ) / ((- (r : ℚ)) ^ ((a.card : ℤ) - 1))
      else 0 :=
  rfl

lemma openRSpinInvariant_of_not_selection {r k : ℕ} {a : Multiset ℕ}
    (h : ¬ openRSpinSelection r k a) : openRSpinInvariant r k a = 0 := by
  classical
  rw [openRSpinInvariant_def, ite_eq_right_iff]
  exact fun hp ↦ absurd hp h

/-- Boundary case $l = 0$ of Theorem 4.1: with no internal marked points, the invariant is
$-r!$ when $k = r$ and $0$ otherwise. -/
theorem openRSpinInvariant_empty {r k : ℕ} (hr : 2 ≤ r) :
    openRSpinInvariant r k 0 = if k = r then -(r.factorial : ℚ) else 0 := by
  classical
  simp only [openRSpinInvariant_def, openRSpinSelection_iff_nat, Multiset.notMem_zero,
    IsEmpty.forall_iff, implies_true, Multiset.card_zero, mul_zero, Multiset.sum_zero,
    Nat.sub_zero, zero_add, true_and, eq_comm (a := r)]
  split_ifs with hk
  · subst k
    have hsub : r + 0 - 1 = r - 1 := by omega
    have hfac : r * (r - 1).factorial = r.factorial := by
      cases r with
      | zero => omega
      | succ n => simp [Nat.factorial_succ]
    rw [hsub]
    simp only [Nat.cast_zero, zero_sub, zpow_neg_one, div_inv_eq_mul]
    have hq : ((r - 1).factorial : ℚ) * -(r : ℚ) = -((r * (r - 1).factorial : ℕ) : ℚ) := by
      push_cast; ring
    rw [hq, hfac]
  · rfl

/-- Boundary case $l = 1$ of Theorem 4.1: for a single internal marked point of twist $a$,
the invariant equals $a!$ when $a \le r - 1$ and $k = a$, and $0$ otherwise. -/
theorem openRSpinInvariant_singleton {r k a : ℕ} (hr : 2 ≤ r) :
    openRSpinInvariant r k {a} = if a ≤ r - 1 ∧ k = a then (a.factorial : ℚ) else 0 := by
  classical
  simp only [openRSpinInvariant_def, openRSpinSelection_iff_nat, Multiset.mem_singleton,
    forall_eq, Multiset.card_singleton, mul_one, Multiset.sum_singleton]
  have hcond : (a ≤ r - 1 ∧ r = r - a + k) ↔ (a ≤ r - 1 ∧ k = a) := by omega
  simp only [hcond]
  split_ifs with h
  · obtain ⟨_, rfl⟩ := h
    simp
  · rfl

/-- Specialization of `openRSpinInvariant_singleton` when $a \le r - 2$ (as in Eq. (4.5)). -/
theorem openRSpinInvariant_singleton_of_le {r k a : ℕ} (hr : 2 ≤ r) (ha : a ≤ r - 2) :
    openRSpinInvariant r k {a} = if k = a then (a.factorial : ℚ) else 0 := by
  rw [openRSpinInvariant_singleton hr]
  have ha' : a ≤ r - 1 := by omega
  simp [ha']

/-! ### Proposition 4.2: Finiteness of Primary Open $r$-Spin Invariants -/

/-- Proposition 4.2 of Gross–Kelly–Tessler (`arXiv:2203.02423`): for $r \ge 2$, if the open
$r$-spin invariant is nonzero, then $k \le r$ and $|a| \le r$. -/
theorem openRSpinInvariant_ne_zero_bounds {r k : ℕ} {a : Multiset ℕ} (hr : 2 ≤ r)
    (h : openRSpinInvariant r k a ≠ 0) : k ≤ r ∧ a.card ≤ r := by
  have hsel : openRSpinSelection r k a := by
    by_contra hns
    exact h (openRSpinInvariant_of_not_selection hns)
  rw [openRSpinSelection_iff_nat] at hsel
  obtain ⟨ha, heq⟩ := hsel
  have hcard_le := sum_add_card_le_of_le (by omega) ha
  omega

/-- Multiset induced by a finite tuple `a : Fin l → α`. -/
@[expose] def multisetOfFn {l : ℕ} {α : Type*} (a : Fin l → α) : Multiset α :=
  Finset.univ.val.map a

lemma multisetOfFn_def {l : ℕ} {α : Type*} (a : Fin l → α) :
    multisetOfFn a = Finset.univ.val.map a :=
  rfl

lemma multisetOfFn_eq_coe_listOfFn {l : ℕ} {α : Type*} (a : Fin l → α) :
    multisetOfFn a = (List.ofFn a : Multiset α) := by
  unfold multisetOfFn
  rw [Fin.univ_def, Multiset.map_coe, List.ofFn_eq_map]

@[simp]
lemma card_multisetOfFn {l : ℕ} {α : Type*} (a : Fin l → α) :
    (multisetOfFn a).card = l := by
  rw [multisetOfFn_eq_coe_listOfFn, Multiset.coe_card, List.length_ofFn]

/-- Proposition 4.2 (second sentence): for fixed $r \ge 2$, only finitely many pairs $(k, a)$
have nonzero primary open $r$-spin invariant. -/
theorem openRSpinInvariant_finite_support {r : ℕ} (hr : 2 ≤ r) :
    Set.Finite {p : ℕ × Multiset ℕ | openRSpinInvariant r p.1 p.2 ≠ 0} := by
  let allowedMultisets : Finset (Multiset ℕ) :=
    (Finset.range (r + 1)).biUnion fun m ↦
      Finset.univ.image fun f : Fin m → Fin (r + 1) ↦ (multisetOfFn f).map Fin.val
  have hsub : {p : ℕ × Multiset ℕ | openRSpinInvariant r p.1 p.2 ≠ 0} ⊆
      (Finset.Iic r : Set ℕ) ×ˢ (allowedMultisets : Set (Multiset ℕ)) := by
    rintro ⟨k, a⟩ hp
    obtain ⟨hk, hcard⟩ := openRSpinInvariant_ne_zero_bounds hr hp
    have hsel : openRSpinSelection r k a := by
      by_contra hns
      exact hp (openRSpinInvariant_of_not_selection hns)
    refine ⟨Finset.mem_Iic.mpr hk, Finset.mem_coe.mpr ?_⟩
    obtain ⟨xs, hxs_eq⟩ := Quotient.exists_rep a
    have ha_eq : a = (xs : Multiset ℕ) := hxs_eq.symm
    rw [ha_eq] at hcard hsel ⊢
    have hlen : xs.length ≤ r := by simpa using hcard
    have hxs : ∀ x ∈ xs, x ≤ r := fun x hx ↦
      le_trans (hsel.1 x (Multiset.mem_coe.mpr hx)) (Nat.sub_le r 1)
    let f : Fin xs.length → Fin (r + 1) := fun i ↦
      ⟨xs[i.1], Nat.lt_succ_of_le (hxs _ (List.getElem_mem i.2))⟩
    refine Finset.mem_biUnion.mpr ⟨xs.length, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    rw [multisetOfFn_eq_coe_listOfFn, Multiset.map_coe]
    apply Multiset.coe_eq_coe.mpr
    apply List.Perm.of_eq
    apply List.ext_getElem <;> simp [f]
  exact (Finset.finite_toSet _).prod (Finset.finite_toSet _) |>.subset hsub

/-! ### Lemma 4.3 & Corollary 4.4: Twist Selection Rules and Submultiset / Partition Identities -/

/-- Remainder $r(I) \in \{0, \dots, r-1\}$ of the sum of twists $\sum_{a \in I} a \bmod r$
(Lemma 4.3 of Gross–Kelly–Tessler, `arXiv:2203.02423`). -/
@[expose] def twistRem (r : ℕ) (I : Multiset ℕ) : ℕ := I.sum % r

lemma twistRem_def (r : ℕ) (I : Multiset ℕ) : twistRem r I = I.sum % r := rfl

lemma twistRem_lt {r : ℕ} (hr : 0 < r) (I : Multiset ℕ) : twistRem r I < r :=
  Nat.mod_lt _ hr

private lemma sum_add_two_card_le_of_le {r : ℕ} (hr : 2 ≤ r) {I : Multiset ℕ}
    (hI : ∀ x ∈ I, x ≤ r - 2) :
    I.sum + 2 * I.card ≤ r * I.card := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hI
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_add, mul_one]
    have := ih hI.2
    omega

/-- Lemma 4.3 of Gross–Kelly–Tessler (`arXiv:2203.02423`): for a nonempty multiset `I` of
internal twists $0 \le a_i \le r - 2$, the open $r$-spin invariant is nonzero if and only if
$k = r(I)$ and $\sum_{i \in I} a_i = r(I) + (|I| - 1) r$. -/
theorem openRSpinInvariant_ne_zero_iff {r k : ℕ} {I : Multiset ℕ} (hr : 2 ≤ r) (hI : I ≠ 0)
    (hI_le : ∀ x ∈ I, x ≤ r - 2) :
    openRSpinInvariant r k I ≠ 0 ↔
      k = twistRem r I ∧ I.sum = twistRem r I + (I.card - 1) * r := by
  classical
  have hcard_pos : 1 ≤ I.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hI)
  have hbound : I.sum + 2 * I.card ≤ r * I.card := sum_add_two_card_le_of_le hr hI_le
  have hle_r1 : ∀ x ∈ I, x ≤ r - 1 := fun x hx ↦ le_trans (hI_le x hx) (by omega)
  have hrc : r * I.card = (I.card - 1) * r + r := by
    cases h : I.card with
    | zero => omega
    | succ m =>
      change r * (m + 1) = m * r + r
      ring
  constructor
  · intro hne
    have hsel : openRSpinSelection r k I := by
      by_contra hns
      exact hne (openRSpinInvariant_of_not_selection hns)
    rw [openRSpinSelection_iff_nat] at hsel
    have hsum : I.sum = k + (I.card - 1) * r := by omega
    have hk_lt : k < r := by omega
    have hk_eq : twistRem r I = k := by
      rw [twistRem_def, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_lt]
    exact ⟨hk_eq.symm, by rw [hk_eq]; exact hsum⟩
  · rintro ⟨rfl, hsum⟩
    have hlt : twistRem r I < r := twistRem_lt (by omega) I
    have hsel : openRSpinSelection r (twistRem r I) I := by
      rw [openRSpinSelection_iff_nat]
      exact ⟨hle_r1, by omega⟩
    rw [openRSpinInvariant_def, ite_eq_left_iff.mpr (fun hp ↦ absurd hsel hp)]
    apply div_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · apply zpow_ne_zero
      have : (r : ℚ) ≠ 0 := by positivity
      exact neg_ne_zero.mpr this

/-- Corollary 4.4(a) of Gross–Kelly–Tessler (`arXiv:2203.02423`): if `I` satisfies the twist
selection identity $\sum_{i \in I} a_i = r(I) + (|I| - 1) r$, then every nonempty submultiset
$I' \le I$ satisfies $\sum_{i \in I'} a_i = r(I') + (|I'| - 1) r$ and admits a unique
$k \in \{0, \dots, r - 1\}$ with nonvanishing open $r$-spin invariant (namely $k = r(I')$). -/
theorem combo_corollary_submultiset {r : ℕ} {I I' : Multiset ℕ} (hr : 2 ≤ r) (hI : I ≠ 0)
    (hI_le : ∀ x ∈ I, x ≤ r - 2) (hI_sum : I.sum = twistRem r I + (I.card - 1) * r)
    (hI' : I' ≤ I) (hI'_ne : I' ≠ 0) :
    I'.sum = twistRem r I' + (I'.card - 1) * r ∧
      ∃! k, k ≤ r - 1 ∧ openRSpinInvariant r k I' ≠ 0 := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hI'
  have hI'_le : ∀ x ∈ I', x ≤ r - 2 := fun x hx ↦ hI_le x (Multiset.mem_add.mpr (Or.inl hx))
  have hD_le : ∀ x ∈ D, x ≤ r - 2 := fun x hx ↦ hI_le x (Multiset.mem_add.mpr (Or.inr hx))
  have hI'_card : 1 ≤ I'.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hI'_ne)
  have hI'_b : I'.sum + 2 * I'.card ≤ r * I'.card := sum_add_two_card_le_of_le hr hI'_le
  have hD_b : D.sum + 2 * D.card ≤ r * D.card := sum_add_two_card_le_of_le hr hD_le
  have htot_card : (I' + D).card = I'.card + D.card := Multiset.card_add I' D
  have htot_sum : (I' + D).sum = I'.sum + D.sum := Multiset.sum_add I' D
  have hrem_lt : twistRem r (I' + D) < r := twistRem_lt (by omega) (I' + D)
  have hrc_tot : r * (I' + D).card = ((I' + D).card - 1) * r + r := by
    cases h : (I' + D).card with
    | zero => omega
    | succ m =>
      change r * (m + 1) = m * r + r
      ring
  have hrc_I' : r * I'.card = (I'.card - 1) * r + r := by
    cases h : I'.card with
    | zero => omega
    | succ m =>
      change r * (m + 1) = m * r + r
      ring
  have hr_mul_add : r * (I'.card + D.card) = r * I'.card + r * D.card := Nat.mul_add r _ _
  rw [htot_card, htot_sum] at hI_sum
  rw [htot_card] at hrc_tot
  have hb_I' : r * I'.card - I'.sum ≤ r := by omega
  have hb_I'_pos : 1 ≤ r * I'.card - I'.sum := by omega
  set c := r - (r * I'.card - I'.sum)
  have hc_lt : c < r := by omega
  have hsum_c : I'.sum = c + (I'.card - 1) * r := by omega
  have hrem_eq : twistRem r I' = c := by
    rw [twistRem_def, hsum_c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  have hsub_eq : I'.sum = twistRem r I' + (I'.card - 1) * r := by rw [hrem_eq]; exact hsum_c
  refine ⟨hsub_eq, twistRem r I', ⟨?_, ?_⟩, ?_⟩
  · exact Nat.le_sub_one_of_lt (twistRem_lt (by omega) I')
  · exact (openRSpinInvariant_ne_zero_iff hr hI'_ne hI'_le).mpr ⟨rfl, hsub_eq⟩
  · intro k ⟨_, hk⟩
    exact ((openRSpinInvariant_ne_zero_iff hr hI'_ne hI'_le).mp hk).1

/-- Corollary 4.4(b) of Gross–Kelly–Tessler (`arXiv:2203.02423`): for any multiset partition
$I = I_1 + \dots + I_h$ into nonempty parts, $\sum_{j=1}^h r(I_j) = r(I) + (h - 1) r$. -/
theorem combo_corollary_partition {r : ℕ} {I : Multiset ℕ} (hr : 2 ≤ r) (hI : I ≠ 0)
    (hI_le : ∀ x ∈ I, x ≤ r - 2) (hI_sum : I.sum = twistRem r I + (I.card - 1) * r)
    (parts : Multiset (Multiset ℕ)) (hparts_ne : ∀ J ∈ parts, J ≠ 0)
    (hparts_sum : parts.sum = I) :
    (parts.map (twistRem r)).sum = twistRem r I + (parts.card - 1) * r := by
  have hparts_ne0 : parts ≠ 0 := by
    rintro rfl
    simp at hparts_sum
    exact hI hparts_sum.symm
  have hparts_card : 1 ≤ parts.card :=
    Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hparts_ne0)
  have hpart_eq : ∀ J ∈ parts, J.sum + r = twistRem r J + J.card * r := by
    intro J hJ
    have hJ_le : J ≤ I := hparts_sum ▸ Multiset.le_sum_of_mem hJ
    have hJ_sum := (combo_corollary_submultiset hr hI hI_le hI_sum hJ_le (hparts_ne J hJ)).1
    have hJ_card : 1 ≤ J.card :=
      Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp (hparts_ne J hJ))
    have hrc : J.card * r = (J.card - 1) * r + r := by
      cases h : J.card with
      | zero => omega
      | succ m =>
        change (m + 1) * r = m * r + r
        ring
    omega
  have hsum_parts :
      (parts.map Multiset.sum).sum + parts.card * r =
        (parts.map (twistRem r)).sum + (parts.map Multiset.card).sum * r := by
    clear hI hI_le hI_sum hparts_sum hparts_ne0 hparts_card hparts_ne
    induction parts using Multiset.induction_on with
    | empty => simp
    | cons J ps ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hpart_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      have := ih hpart_eq.2
      have := hpart_eq.1
      linarith
  have hmap_sum : (parts.map Multiset.sum).sum = parts.sum.sum := by
    clear hI hI_le hI_sum hparts_sum hparts_ne0 hparts_card hparts_ne hpart_eq hsum_parts
    induction parts using Multiset.induction_on with
    | empty => simp
    | cons J ps ih => simp [Multiset.map_cons, Multiset.sum_cons, ih]
  have hmap_card : (parts.map Multiset.card).sum = parts.sum.card := by
    clear hI hI_le hI_sum hparts_sum hparts_ne0 hparts_card hparts_ne hpart_eq hsum_parts hmap_sum
    induction parts using Multiset.induction_on with
    | empty => simp
    | cons J ps ih => simp [Multiset.map_cons, ih]
  rw [hmap_sum, hmap_card, hparts_sum] at hsum_parts
  have hI_card : 1 ≤ I.card :=
    Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hI)
  have hrc_I : I.card * r = (I.card - 1) * r + r := by
    cases h : I.card with
    | zero => omega
    | succ m =>
      change (m + 1) * r = m * r + r
      ring
  have hrc_p : parts.card * r = (parts.card - 1) * r + r := by
    cases h : parts.card with
    | zero => omega
    | succ m =>
      change (m + 1) * r = m * r + r
      ring
  omega

/-! ### Multiset Automorphisms and Set-Partition Fiber Identity (Eq. (4.8)) -/

/-- Order of the automorphism group of a multiset $I$, defined as
$|\mathrm{Aut}(I)| = \prod_{x \in \mathrm{supp}(I)} (\mathrm{count}(x, I))!$
(Section 4 of Gross–Kelly–Tessler, `arXiv:2203.02423`, lines 672–677). -/
@[expose] def autCard {α : Type*} [DecidableEq α] (I : Multiset α) : ℕ :=
  ∏ x ∈ I.toFinset, (I.count x)!

lemma autCard_def {α : Type*} [DecidableEq α] (I : Multiset α) :
    autCard I = ∏ x ∈ I.toFinset, (I.count x)! :=
  rfl

lemma autCard_pos {α : Type*} [DecidableEq α] (I : Multiset α) : 0 < autCard I :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Subgroup of permutations of a finite index type `ι` preserving a labeling `f : ι → α`. -/
def permAutSubgroup {ι α : Type*} (f : ι → α) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∀ i, f (σ i) = f i}
  mul_mem' {σ τ} hσ hτ i := by
    change f (σ (τ i)) = f i
    rw [hσ (τ i), hτ i]
  one_mem' _ := rfl
  inv_mem' {σ} hσ i := by
    have h := hσ (Equiv.symm σ i)
    rw [σ.apply_symm_apply] at h
    exact h.symm

lemma mem_permAutSubgroup_iff {ι α : Type*} {f : ι → α} {σ : Equiv.Perm ι} :
    σ ∈ permAutSubgroup f ↔ ∀ i, f (σ i) = f i :=
  Iff.rfl

/-- Automorphism subgroup $\mathrm{Aut}(a) \le \mathfrak{S}_l$ of a tuple
$a : \mathrm{Fin}\,l \to \mathbb{N}$ consisting of permutations $\sigma$ with
$a_{\sigma(i)} = a_i$ for all $i$. -/
def tupleAutSubgroup {l : ℕ} (a : Fin l → ℕ) : Subgroup (Equiv.Perm (Fin l)) :=
  permAutSubgroup a

private lemma count_map_eq_card_filter {ι α : Type*} [DecidableEq α]
    (s : Multiset ι) (f : ι → α) (x : α) :
    (s.map f).count x = (s.filter (fun i ↦ f i = x)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : f a = x
    · simp [Multiset.map_cons, h, ih]
    · simp [Multiset.map_cons, h, Ne.symm h, ih]

private lemma count_map_univ_eq_card_filter {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (x : α) :
    (Finset.univ.val.map f).count x = (Finset.univ.filter (fun i ↦ f i = x)).card :=
  count_map_eq_card_filter Finset.univ.val f x

private lemma apply_fiber_perm_val {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (S : Finset α)
    (τ : ∀ x : S, Equiv.Perm (Finset.univ.filter (fun i : ι ↦ f i = x.1)))
    {x y : S} (hxy : x = y)
    (a : Finset.univ.filter (fun i : ι ↦ f i = x.1))
    (b : Finset.univ.filter (fun i : ι ↦ f i = y.1))
    (hab : a.1 = b.1) : (τ x a).1 = (τ y b).1 := by
  subst hxy
  have : a = b := Subtype.ext hab
  subst this
  rfl

private def permFiberEquiv {ι α : Type*} [Fintype ι] [DecidableEq α] (f : ι → α) :
    permAutSubgroup f ≃
      ∀ x : (Finset.univ.val.map f).toFinset,
        Equiv.Perm (Finset.univ.filter (fun i : ι ↦ f i = x.1)) where
  toFun σ x :=
    { toFun := fun i ↦ ⟨σ.1 i.1, by
        have hi : f i.1 = x.1 := (Finset.mem_filter.mp i.2).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_permAutSubgroup_iff.mp σ.2 i.1).trans hi⟩⟩
      invFun := fun i ↦ ⟨σ.1⁻¹ i.1, by
        have hi : f i.1 = x.1 := (Finset.mem_filter.mp i.2).2
        have hinv : f (σ.1⁻¹ i.1) = f i.1 := by
          simpa using (mem_permAutSubgroup_iff.mp σ.2 (σ.1⁻¹ i.1)).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv.trans hi⟩⟩
      left_inv := fun i ↦ Subtype.ext (σ.1.symm_apply_apply i.1)
      right_inv := fun i ↦ Subtype.ext (σ.1.apply_symm_apply i.1) }
  invFun τ :=
    let hmem_S : ∀ i : ι, f i ∈ (Finset.univ.val.map f).toFinset := fun i ↦
      Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    ⟨{ toFun := fun i ↦
         (τ ⟨f i, hmem_S i⟩ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).1
       invFun := fun i ↦
         ((τ ⟨f i, hmem_S i⟩)⁻¹ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).1
       left_inv := fun i ↦ by
         set x : (Finset.univ.val.map f).toFinset := ⟨f i, hmem_S i⟩
         set a : Finset.univ.filter (fun j : ι ↦ f j = x.1) :=
           ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
         have hfx : f (τ x a).1 = f i := (Finset.mem_filter.mp (τ x a).2).2
         have hx_eq : (⟨f (τ x a).1, hmem_S _⟩ : (Finset.univ.val.map f).toFinset) = x :=
           Subtype.ext hfx
         have hstep := apply_fiber_perm_val f (Finset.univ.val.map f).toFinset
           (fun y ↦ (τ y)⁻¹) hx_eq
           ⟨(τ x a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ (τ x a) rfl
         dsimp only [Equiv.coe_fn_mk]
         rw [hstep]
         exact congrArg Subtype.val ((τ x).symm_apply_apply a)
       right_inv := fun i ↦ by
         set x : (Finset.univ.val.map f).toFinset := ⟨f i, hmem_S i⟩
         set a : Finset.univ.filter (fun j : ι ↦ f j = x.1) :=
           ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
         have hfx : f ((τ x)⁻¹ a).1 = f i := (Finset.mem_filter.mp ((τ x)⁻¹ a).2).2
         have hx_eq : (⟨f ((τ x)⁻¹ a).1, hmem_S _⟩ : (Finset.univ.val.map f).toFinset) = x :=
           Subtype.ext hfx
         have hstep := apply_fiber_perm_val f (Finset.univ.val.map f).toFinset τ hx_eq
           ⟨((τ x)⁻¹ a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ((τ x)⁻¹ a) rfl
         dsimp only [Equiv.coe_fn_mk]
         rw [hstep]
         exact congrArg Subtype.val ((τ x).apply_symm_apply a) },
     mem_permAutSubgroup_iff.mpr fun i ↦ by
       have hmem := (τ ⟨f i, hmem_S i⟩ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).2
       exact (Finset.mem_filter.mp hmem).2⟩
  left_inv σ := by ext i; rfl
  right_inv τ := by
    ext x i
    have hi : f i.1 = x.1 := (Finset.mem_filter.mp i.2).2
    have hmem_S : f i.1 ∈ (Finset.univ.val.map f).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i.1, Finset.mem_univ i.1, rfl⟩)
    have hx_eq : (⟨f i.1, hmem_S⟩ : (Finset.univ.val.map f).toFinset) = x := Subtype.ext hi
    exact apply_fiber_perm_val f (Finset.univ.val.map f).toFinset τ hx_eq
      ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, rfl⟩⟩ i rfl

/-- Cardinality of the stabilizer subgroup `permAutSubgroup f` equals `autCard` of the image
multiset `Finset.univ.val.map f`. -/
theorem card_permAutSubgroup {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) [Fintype (permAutSubgroup f)] :
    Fintype.card (permAutSubgroup f) = autCard (Finset.univ.val.map f) := by
  classical
  have h1 : Fintype.card (permAutSubgroup f) =
      Fintype.card (∀ x : (Finset.univ.val.map f).toFinset,
        Equiv.Perm (Finset.univ.filter (fun i : ι ↦ f i = x.1))) :=
    Fintype.card_congr (permFiberEquiv f)
  have hprod : ∏ x : (Finset.univ.val.map f).toFinset,
      (Finset.univ.filter (fun i : ι ↦ f i = x.1)).card ! =
      ∏ x ∈ (Finset.univ.val.map f).toFinset,
        (Finset.univ.filter (fun i : ι ↦ f i = x)).card ! :=
    Finset.prod_coe_sort (Finset.univ.val.map f).toFinset
      (fun x ↦ (Finset.univ.filter (fun i ↦ f i = x)).card !)
  refine h1.trans ?_
  rw [Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_coe]
  refine hprod.trans ?_
  unfold autCard
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [count_map_univ_eq_card_filter]

/-- For a tuple $a : \mathrm{Fin}\,l \to \mathbb{N}$,
$|\mathrm{Aut}(a)| = |\mathrm{Aut}(\mathrm{multisetOfFn}\,a)|$. -/
theorem card_tupleAutSubgroup {l : ℕ} (a : Fin l → ℕ) [Fintype (tupleAutSubgroup a)] :
    Fintype.card (tupleAutSubgroup a) = autCard (multisetOfFn a) := by
  unfold tupleAutSubgroup at *
  exact card_permAutSubgroup a

/-- Two labelings of finite index sets induce the same multiset if and only if they differ by a
bijection between the index sets. -/
lemma exists_equiv_of_map_univ_eq {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : ι₁ → α} {g : ι₂ → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : ι₁ ≃ ι₂, ∀ i, g (σ i) = f i := by
  classical
  have hfib : ∀ x : α, Fintype.card {i : ι₁ // f i = x} = Fintype.card {i : ι₂ // g i = x} := by
    intro x
    simp only [Fintype.card_subtype]
    rw [← count_map_univ_eq_card_filter f x, ← count_map_univ_eq_card_filter g x, h]
  let e : ∀ x : α, {i : ι₁ // f i = x} ≃ {i : ι₂ // g i = x} :=
    fun x ↦ Fintype.equivOfCardEq (hfib x)
  let σ : ι₁ ≃ ι₂ :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, fun i ↦ ?_⟩
  simp only [σ, Equiv.trans_apply]
  have h1 : (Equiv.sigmaFiberEquiv f).symm i = ⟨f i, ⟨i, rfl⟩⟩ := rfl
  rw [h1, Equiv.sigmaCongrRight_apply]
  exact (e (f i) ⟨i, rfl⟩).2

/-- Two labelings of a finite index set induce the same multiset if and only if they lie in the
same orbit of `Equiv.Perm ι`. -/
lemma exists_perm_of_map_univ_eq {ι α : Type*} [Fintype ι]
    {f g : ι → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm ι, ∀ i, g (σ i) = f i :=
  exists_equiv_of_map_univ_eq h

@[instance_reducible]
private def permFunAction {ι α : Type*} : MulAction (Equiv.Perm ι) (ι → α) where
  smul σ f := fun i ↦ f (σ⁻¹ i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Orbit-stabilizer cardinality formula for tuples $a : \mathrm{Fin}\,l \to \alpha$: the number of
ordered tuples having the same multiset as $a$ times $|\mathrm{Aut}(\mathrm{multisetOfFn}\,a)|$
equals $l!$. -/
theorem card_fiber_ofFn {l : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (a : Fin l → α) :
    (Finset.univ.filter (fun b : Fin l → α ↦ multisetOfFn b = multisetOfFn a)).card *
        autCard (multisetOfFn a) = l.factorial := by
  classical
  let _ : MulAction (Equiv.Perm (Fin l)) (Fin l → α) := permFunAction
  have horb : ∀ b : Fin l → α,
      b ∈ MulAction.orbit (Equiv.Perm (Fin l)) a ↔ multisetOfFn b = multisetOfFn a := by
    intro b
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      unfold multisetOfFn
      change Finset.univ.val.map (fun i ↦ a (σ⁻¹ i)) = Finset.univ.val.map a
      have huniv : Finset.univ.val.map (fun i ↦ σ⁻¹ i) = Finset.univ.val :=
        congrArg Finset.val (Finset.map_univ_equiv σ⁻¹)
      calc
        Finset.univ.val.map (fun i ↦ a (σ⁻¹ i))
            = (Finset.univ.val.map (fun i ↦ σ⁻¹ i)).map a := by rw [Multiset.map_map]; rfl
        _ = Finset.univ.val.map a := by rw [huniv]
    · intro hb
      obtain ⟨σ, hσ⟩ := exists_perm_of_map_univ_eq hb
      refine ⟨σ⁻¹, funext fun i ↦ ?_⟩
      change a ((σ⁻¹)⁻¹ i) = b i
      rw [inv_inv]
      exact hσ i
  have hcard_orb :
      Fintype.card (MulAction.orbit (Equiv.Perm (Fin l)) a) =
        (Finset.univ.filter (fun b : Fin l → α ↦ multisetOfFn b = multisetOfFn a)).card := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun b ↦ multisetOfFn b = multisetOfFn a))]
    intro b
    simp [horb]
  have hcard_stab :
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin l)) a) = autCard (multisetOfFn a) := by
    change Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin l)) a) =
      autCard (Finset.univ.val.map a)
    rw [← card_permAutSubgroup a]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [MulAction.mem_stabilizer_iff, mem_permAutSubgroup_iff]
    exact ⟨fun h i ↦ by
        have hi := congrFun h (σ i)
        change a (σ⁻¹ (σ i)) = a (σ i) at hi
        simpa using hi.symm,
      fun h ↦ funext fun i ↦ by
        change a (σ⁻¹ i) = a i
        exact (h (σ⁻¹ i)).symm.trans (congrArg a (σ.apply_symm_apply i))⟩
  have hos :=
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := Equiv.Perm (Fin l)) a
  rw [hcard_orb, hcard_stab, Fintype.card_perm, Fintype.card_fin] at hos
  exact hos

/-- Orbit-counting reindexing identity between unordered multisets of size `l` weighted by
`1 / autCard I` and ordered tuples `a : Fin l → α` divided by `l!`. -/
theorem sum_multiset_div_autCard {l : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Multiset α)) (hS : ∀ I ∈ S, I.card = l) (f : Multiset α → ℚ) :
    ∑ I ∈ S, f I / (autCard I : ℚ) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a ∈ S),
        f (multisetOfFn a)) / (l.factorial : ℚ) := by
  have hfib :
      ∑ a ∈ Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a ∈ S), f (multisetOfFn a) =
        ∑ I ∈ S, ∑ a ∈ (Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a ∈ S)).filter
          (fun a ↦ multisetOfFn a = I), f (multisetOfFn a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := multisetOfFn)]
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  rw [hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hcard_I : I.card = l := hS I hI
  obtain ⟨xs, hxs⟩ := Quotient.exists_rep I
  have hI_eq : I = (xs : Multiset α) := hxs.symm
  rw [hI_eq] at hI hcard_I ⊢
  have hlen : xs.length = l := by simpa using hcard_I
  let a₀ : Fin l → α := fun i ↦ xs[i.1]'(by omega)
  have ha₀ : multisetOfFn a₀ = (xs : Multiset α) := by
    rw [multisetOfFn_eq_coe_listOfFn]
    apply Multiset.coe_eq_coe.mpr
    apply List.Perm.of_eq
    apply List.ext_getElem <;> simp [a₀, hlen]
  have hfilter_eq :
      (Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a ∈ S)).filter
          (fun a ↦ multisetOfFn a = (xs : Multiset α)) =
        Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a = multisetOfFn a₀) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha₀]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hI, h⟩⟩
  rw [hfilter_eq]
  have hsum_const :
      ∑ a ∈ Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a = multisetOfFn a₀),
          f (multisetOfFn a) =
        ((Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a = multisetOfFn a₀)).card : ℚ) *
          f (multisetOfFn a₀) := by
    rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2])]
    simp
  rw [hsum_const, ha₀]
  have hcard_q :
      ((Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a = multisetOfFn a₀)).card : ℚ) *
        (autCard (multisetOfFn a₀) : ℚ) = (l.factorial : ℚ) := by
    exact_mod_cast card_fiber_ofFn a₀
  rw [ha₀] at hcard_q
  have haut_ne : (autCard (xs : Multiset α) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos _))
  have hfac_ne : (l.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [haut_ne, hfac_ne]
  let fib := Finset.univ.filter (fun a : Fin l → α ↦ multisetOfFn a = (xs : Multiset α))
  calc
    f (xs : Multiset α) * (l.factorial : ℚ)
      = f (xs : Multiset α) * ((fib.card : ℚ) * (autCard (xs : Multiset α) : ℚ)) := by
          rw [hcard_q]
    _ = f (xs : Multiset α) * (autCard (xs : Multiset α) : ℚ) * (fib.card : ℚ) := by ring

/-- Specialization of `sum_multiset_div_autCard` to all multisets of size `l` over a finite
alphabet `α`. -/
theorem sum_image_ofFn_div_autCard {l : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : Multiset α → ℚ) :
    ∑ I ∈ Finset.univ.image (multisetOfFn : (Fin l → α) → Multiset α),
        f I / (autCard I : ℚ) =
      (∑ a : Fin l → α, f (multisetOfFn a)) / (l.factorial : ℚ) := by
  rw [sum_multiset_div_autCard]
  · congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    exfalso
    apply ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  · intro I hI
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hI
    simp

/-- Induced unordered multiset partition ${\bf a}(\{Q_1, \dots, Q_h\}) = \{I_1, \dots, I_h\}$
associated to a set partition `P` of `Fin l` and tuple `a : Fin l → ℕ` (Section 4 of
Gross–Kelly–Tessler, `arXiv:2203.02423`, lines 768–771). -/
@[expose] def inducedMultisetPart {l : ℕ} (a : Fin l → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin l))) : Multiset (Multiset ℕ) :=
  P.parts.val.map (fun Q ↦ Q.val.map a)

lemma inducedMultisetPart_def {l : ℕ} (a : Fin l → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    inducedMultisetPart a P = P.parts.val.map (fun Q ↦ Q.val.map a) :=
  rfl

private def finsetUnivEquiv (ι : Type*) [Fintype ι] : (Finset.univ : Finset ι) ≃ ι where
  toFun x := x.1
  invFun i := ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma univ_subtype_map_val {ι α : Type*} (s : Finset ι) (f : ι → α) :
    (Finset.univ : Finset s).val.map (fun x : s ↦ f x.1) = s.val.map f := by
  change s.attach.val.map (f ∘ Subtype.val) = s.val.map f
  rw [← Multiset.map_map]
  congr 1
  exact Multiset.attach_map_val s.val

private lemma equivSigmaParts_mk {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P : Finpartition s) {Q : P.parts} (x : Q.1) :
    P.equivSigmaParts ⟨x.1, P.le Q.2 x.2⟩ = ⟨Q, x⟩ := by
  have h1 : (P.equivSigmaParts ⟨x.1, P.le Q.2 x.2⟩).1 = Q :=
    Subtype.ext (P.part_eq_of_mem Q.2 x.2)
  apply Sigma.ext h1
  rw [Subtype.heq_iff_coe_eq (fun _ ↦ by rw [h1])]
  rfl

private def permFinsetOrderIso {ι : Type*} (σ : Equiv.Perm ι) :
    Finset ι ≃o Finset ι where
  toFun Q := Q.map σ.toEmbedding
  invFun Q := Q.map σ⁻¹.toEmbedding
  left_inv Q := by
    ext i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
      have hu' : σ⁻¹ (σ u) ∈ Q := by simpa using hu
      exact h ▸ hu',
      fun hi ↦ ⟨σ i, ⟨i, hi, rfl⟩, by simp⟩⟩
  right_inv Q := by
    ext i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
      have hu' : σ (σ⁻¹ u) ∈ Q := by simpa using hu
      exact h ▸ hu',
      fun hi ↦ ⟨σ⁻¹ i, ⟨i, hi, rfl⟩, by simp⟩⟩
  map_rel_iff' := Finset.map_subset_map

private def permFinpartition {l : ℕ} (σ : Equiv.Perm (Fin l))
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    Finpartition (Finset.univ : Finset (Fin l)) :=
  (P.map (permFinsetOrderIso σ)).copy (by
    ext i
    simp only [permFinsetOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Finset.mem_map,
      Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨σ⁻¹ i, by simp⟩)

private lemma parts_permFinpartition {l : ℕ} (σ : Equiv.Perm (Fin l))
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    (permFinpartition σ P).parts = P.parts.map (permFinsetOrderIso σ).toEmbedding := rfl

@[instance_reducible]
private def permFinpartitionAction {l : ℕ} :
    MulAction (Equiv.Perm (Fin l)) (Finpartition (Finset.univ : Finset (Fin l))) where
  smul := permFinpartition
  one_smul P := by
    ext Q
    change Q ∈ P.parts.map (permFinsetOrderIso 1).toEmbedding ↔ Q ∈ P.parts
    rw [Finset.mem_map]
    exact ⟨fun ⟨R, hR, hRQ⟩ ↦ by
      have h : R = Q := by
        ext i
        have hi := Finset.ext_iff.mp hRQ i
        simp only [permFinsetOrderIso, Equiv.coe_fn_mk, Finset.mem_map,
          Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right] at hi
        exact hi
      exact h ▸ hR,
      fun hQ ↦ ⟨Q, hQ, by
        ext i
        simp only [permFinsetOrderIso, Equiv.coe_fn_mk, Finset.mem_map,
          Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right]⟩⟩
  mul_smul σ τ P := by
    have hmap : ∀ R : Finset (Fin l),
        (permFinsetOrderIso (σ * τ)) R =
          (permFinsetOrderIso σ) ((permFinsetOrderIso τ) R) := by
      intro R
      ext i
      simp [permFinsetOrderIso]
      rfl
    ext Q
    change Q ∈ P.parts.map (permFinsetOrderIso (σ * τ)).toEmbedding ↔
      Q ∈ (P.parts.map (permFinsetOrderIso τ).toEmbedding).map (permFinsetOrderIso σ).toEmbedding
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨(permFinsetOrderIso τ) R, ⟨R, hR, rfl⟩, (hmap R).symm⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
      exact ⟨R, hR, hmap R⟩

private def gluePartsPerm {l : ℕ}
    (P₀ P₁ : Finpartition (Finset.univ : Finset (Fin l)))
    (τ : P₀.parts ≃ P₁.parts) (φ : ∀ Q : P₀.parts, Q.1 ≃ (τ Q).1) :
    Equiv.Perm (Fin l) :=
  (finsetUnivEquiv (Fin l)).symm.trans
    (P₀.equivSigmaParts.trans
      ((Equiv.sigmaCongr τ φ).trans
        (P₁.equivSigmaParts.symm.trans (finsetUnivEquiv (Fin l)))))

private lemma gluePartsPerm_apply {l : ℕ}
    (P₀ P₁ : Finpartition (Finset.univ : Finset (Fin l)))
    (τ : P₀.parts ≃ P₁.parts) (φ : ∀ Q : P₀.parts, Q.1 ≃ (τ Q).1)
    (Q : P₀.parts) (x : Q.1) :
    gluePartsPerm P₀ P₁ τ φ x.1 = (φ Q x).1 := by
  dsimp only [gluePartsPerm, finsetUnivEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  rw [equivSigmaParts_mk P₀ x]
  rfl

private lemma coe_mem_of_subtype_eq {α : Type*} {p : Finset α → Prop}
    {x y : {s : Finset α // p s}} (h : x = y) {z : α} (hz : z ∈ x.1) : z ∈ y.1 := by
  subst h
  exact hz

private lemma permFinpartition_gluePartsPerm {l : ℕ}
    (P₀ P₁ : Finpartition (Finset.univ : Finset (Fin l)))
    (τ : P₀.parts ≃ P₁.parts) (φ : ∀ Q : P₀.parts, Q.1 ≃ (τ Q).1) :
    permFinpartition (gluePartsPerm P₀ P₁ τ φ) P₀ = P₁ := by
  ext Q
  simp only [parts_permFinpartition, Finset.mem_map, permFinsetOrderIso]
  constructor
  · rintro ⟨R, hR, rfl⟩
    have hmap : R.map (gluePartsPerm P₀ P₁ τ φ).toEmbedding = (τ ⟨R, hR⟩).1 := by
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [gluePartsPerm_apply P₀ P₁ τ φ ⟨R, hR⟩ ⟨w, hw⟩]
        exact (φ ⟨R, hR⟩ ⟨w, hw⟩).2
      · intro hz
        obtain ⟨w, hw⟩ := (φ ⟨R, hR⟩).surjective ⟨z, hz⟩
        refine ⟨w.1, w.2, ?_⟩
        rw [gluePartsPerm_apply P₀ P₁ τ φ ⟨R, hR⟩ w, congrArg Subtype.val hw]
    change R.map (gluePartsPerm P₀ P₁ τ φ).toEmbedding ∈ P₁.parts
    rw [hmap]
    exact (τ ⟨R, hR⟩).2
  · intro hQ
    obtain ⟨R, hR⟩ := τ.surjective ⟨Q, hQ⟩
    refine ⟨R.1, R.2, ?_⟩
    change R.1.map (gluePartsPerm P₀ P₁ τ φ).toEmbedding = Q
    ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [gluePartsPerm_apply P₀ P₁ τ φ R ⟨w, hw⟩]
      exact coe_mem_of_subtype_eq hR (φ R ⟨w, hw⟩).2
    · intro hz
      have hz' : z ∈ (τ R).1 := by rw [hR]; exact hz
      obtain ⟨w, hw⟩ := (φ R).surjective ⟨z, hz'⟩
      refine ⟨w.1, w.2, ?_⟩
      rw [gluePartsPerm_apply P₀ P₁ τ φ R w, congrArg Subtype.val hw]

private lemma orbit_eq_fiber_inducedMultisetPart {l : ℕ} (a : Fin l → ℕ)
    (P₀ P : Finpartition (Finset.univ : Finset (Fin l))) :
    let _ : MulAction (Equiv.Perm (Fin l)) (Finpartition (Finset.univ : Finset (Fin l))) :=
      permFinpartitionAction
    let _ : MulAction (tupleAutSubgroup a) (Finpartition (Finset.univ : Finset (Fin l))) :=
      MulAction.compHom _ (tupleAutSubgroup a).subtype
    P ∈ MulAction.orbit (tupleAutSubgroup a) P₀ ↔
      inducedMultisetPart a P = inducedMultisetPart a P₀ := by
  intro _ _
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    change inducedMultisetPart a (permFinpartition σ.1 P₀) = inducedMultisetPart a P₀
    rw [inducedMultisetPart, inducedMultisetPart, parts_permFinpartition]
    have hval : (P₀.parts.map (permFinsetOrderIso σ.1).toEmbedding).val =
        P₀.parts.val.map (permFinsetOrderIso σ.1).toEmbedding := rfl
    rw [hval, Multiset.map_map]
    refine Multiset.map_congr rfl fun Q _ ↦ ?_
    change (Q.val.map σ.1.toEmbedding).map a = Q.val.map a
    rw [Multiset.map_map]
    congr 1
    ext i
    exact mem_permAutSubgroup_iff.mp σ.2 i
  · intro hP
    have hcard_parts : P₀.parts.card = P.parts.card := by
      have hc := congrArg Multiset.card hP
      simpa [inducedMultisetPart] using hc.symm
    let e₀ : Fin P₀.parts.card ≃ P₀.parts := P₀.parts.equivFin.symm
    let e₁ : Fin P₀.parts.card ≃ P.parts :=
      (finCongr hcard_parts).trans P.parts.equivFin.symm
    let f₀ : Fin P₀.parts.card → Multiset ℕ := fun j ↦ (e₀ j).1.val.map a
    let f₁ : Fin P₀.parts.card → Multiset ℕ := fun j ↦ (e₁ j).1.val.map a
    have hf_eq : Finset.univ.val.map f₀ = Finset.univ.val.map f₁ := by
      have huniv₀ : Finset.univ.val.map e₀ = (Finset.univ : Finset P₀.parts).val :=
        congrArg Finset.val (Finset.map_univ_equiv e₀)
      have huniv₁ : Finset.univ.val.map e₁ = (Finset.univ : Finset P.parts).val :=
        congrArg Finset.val (Finset.map_univ_equiv e₁)
      have h0 : Finset.univ.val.map f₀ = inducedMultisetPart a P₀ := by
        change Finset.univ.val.map ((fun Q : P₀.parts ↦ Q.1.val.map a) ∘ e₀) = _
        rw [← Multiset.map_map, huniv₀, univ_subtype_map_val P₀.parts (fun Q ↦ Q.val.map a)]
        rfl
      have h1 : Finset.univ.val.map f₁ = inducedMultisetPart a P := by
        change Finset.univ.val.map ((fun Q : P.parts ↦ Q.1.val.map a) ∘ e₁) = _
        rw [← Multiset.map_map, huniv₁, univ_subtype_map_val P.parts (fun Q ↦ Q.val.map a)]
        rfl
      rw [h0, h1, hP]
    obtain ⟨τ, hτ⟩ := exists_perm_of_map_univ_eq hf_eq
    let τ_parts : P₀.parts ≃ P.parts := e₀.symm.trans (τ.trans e₁)
    have hpart_match : ∀ Q : P₀.parts,
        (Finset.univ : Finset Q.1).val.map (fun x : Q.1 ↦ a x.1) =
          (Finset.univ : Finset (τ_parts Q).1).val.map (fun x : (τ_parts Q).1 ↦ a x.1) := by
      intro Q
      rw [univ_subtype_map_val, univ_subtype_map_val]
      obtain ⟨j, rfl⟩ := e₀.surjective Q
      have hτQ : τ_parts (e₀ j) = e₁ (τ j) := by
        dsimp only [τ_parts, Equiv.trans_apply]
        rw [e₀.symm_apply_apply]
      rw [hτQ]
      exact (hτ j).symm
    choose φ hφ using fun Q ↦
      exists_equiv_of_map_univ_eq (f := fun x : Q.1 ↦ a x.1)
        (g := fun x : (τ_parts Q).1 ↦ a x.1) (hpart_match Q)
    let σ := gluePartsPerm P₀ P τ_parts φ
    have hσ_G : σ ∈ tupleAutSubgroup a := mem_permAutSubgroup_iff.mpr fun i ↦ by
      obtain ⟨Q, hQ, hiQ⟩ := P₀.exists_mem (Finset.mem_univ i)
      rw [gluePartsPerm_apply P₀ P τ_parts φ ⟨Q, hQ⟩ ⟨i, hiQ⟩]
      exact hφ ⟨Q, hQ⟩ ⟨i, hiQ⟩
    exact ⟨⟨σ, hσ_G⟩, permFinpartition_gluePartsPerm P₀ P τ_parts φ⟩

private noncomputable def partStabilizerHom {l : ℕ} (a : Fin l → ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin l))) :
    let _ : MulAction (Equiv.Perm (Fin l)) (Finpartition (Finset.univ : Finset (Fin l))) :=
      permFinpartitionAction
    let _ : MulAction (tupleAutSubgroup a) (Finpartition (Finset.univ : Finset (Fin l))) :=
      MulAction.compHom _ (tupleAutSubgroup a).subtype
    MulAction.stabilizer (tupleAutSubgroup a) P₀ →*
      permAutSubgroup (fun Q : P₀.parts ↦ Q.1.val.map a) := by
  intro _ _
  refine
    { toFun := fun σ ↦
        ⟨{ toFun := fun Q ↦ ⟨Q.1.map σ.1.1.toEmbedding, by
             have hmem : Q.1.map σ.1.1.toEmbedding ∈ (permFinpartition σ.1.1 P₀).parts :=
               Finset.mem_map.mpr ⟨Q.1, Q.2, rfl⟩
             have hstab : permFinpartition σ.1.1 P₀ = P₀ := σ.2
             rwa [hstab] at hmem⟩
           invFun := fun Q ↦ ⟨Q.1.map σ.1.1⁻¹.toEmbedding, by
             have hstab : permFinpartition σ.1.1 P₀ = P₀ := σ.2
             have hmem : Q.1 ∈ (permFinpartition σ.1.1 P₀).parts := hstab.symm ▸ Q.2
             rw [parts_permFinpartition, Finset.mem_map] at hmem
             obtain ⟨R, hR, hRQ⟩ := hmem
             change R.map σ.1.1.toEmbedding = Q.1 at hRQ
             have hR_eq : Q.1.map σ.1.1⁻¹.toEmbedding = R := by
               ext i
               simp only [Finset.mem_map, Equiv.coe_toEmbedding]
               rw [← hRQ]
               simp only [Finset.mem_map, Equiv.coe_toEmbedding]
               exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
                 have hu' : (σ.1.1)⁻¹ (σ.1.1 u) ∈ R := by simpa using hu
                 exact h ▸ hu',
                 fun hi ↦ ⟨σ.1.1 i, ⟨i, hi, rfl⟩, by simp⟩⟩
             rwa [hR_eq]⟩
           left_inv := fun Q ↦ Subtype.ext (by
             ext i
             simp only [Finset.mem_map, Equiv.coe_toEmbedding]
             exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
               have hu' : (σ.1.1)⁻¹ (σ.1.1 u) ∈ Q.1 := by simpa using hu
               exact h ▸ hu',
               fun hi ↦ ⟨σ.1.1 i, ⟨i, hi, rfl⟩, by simp⟩⟩)
           right_inv := fun Q ↦ Subtype.ext (by
             ext i
             simp only [Finset.mem_map, Equiv.coe_toEmbedding]
             exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
               have hu' : σ.1.1 ((σ.1.1)⁻¹ u) ∈ Q.1 := by simpa using hu
               exact h ▸ hu',
               fun hi ↦ ⟨σ.1.1⁻¹ i, ⟨i, hi, rfl⟩, by simp⟩⟩) },
         mem_permAutSubgroup_iff.mpr fun Q ↦ by
           change (Q.1.val.map σ.1.1.toEmbedding).map a = Q.1.val.map a
           rw [Multiset.map_map]
           congr 1
           ext i
           exact mem_permAutSubgroup_iff.mp σ.1.2 i⟩
      map_one' := Subtype.ext (Equiv.ext fun Q ↦ Subtype.ext (by
        ext i
        simp only [Subgroup.coe_one, Equiv.Perm.coe_one, Finset.mem_map,
          Equiv.coe_toEmbedding, id_eq, exists_eq_right, Equiv.coe_fn_mk]))
      map_mul' := fun σ τ ↦ Subtype.ext (Equiv.ext fun Q ↦ Subtype.ext (by
        ext i
        simp only [MulMemClass.coe_mul, Equiv.Perm.coe_mul, Finset.mem_map,
          Equiv.coe_toEmbedding, Function.comp_apply, Equiv.coe_fn_mk]
        exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨τ.1.1 u, ⟨u, hu, rfl⟩, h⟩,
          fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩⟩)) }

private lemma partStabilizerHom_surjective {l : ℕ} (a : Fin l → ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin l))) :
    Function.Surjective (partStabilizerHom a P₀) := by
  intro π
  have hmatch : ∀ Q : P₀.parts,
      (Finset.univ : Finset Q.1).val.map (fun x : Q.1 ↦ a x.1) =
        (Finset.univ : Finset (π.1 Q).1).val.map (fun x : (π.1 Q).1 ↦ a x.1) := by
    intro Q
    rw [univ_subtype_map_val, univ_subtype_map_val]
    exact (mem_permAutSubgroup_iff.mp π.2 Q).symm
  choose ψ hψ using fun Q ↦
    exists_equiv_of_map_univ_eq (f := fun x : Q.1 ↦ a x.1)
      (g := fun x : (π.1 Q).1 ↦ a x.1) (hmatch Q)
  let σ := gluePartsPerm P₀ P₀ π.1 ψ
  have hσ_G : σ ∈ tupleAutSubgroup a := mem_permAutSubgroup_iff.mpr fun i ↦ by
    obtain ⟨Q, hQ, hiQ⟩ := P₀.exists_mem (Finset.mem_univ i)
    rw [gluePartsPerm_apply P₀ P₀ π.1 ψ ⟨Q, hQ⟩ ⟨i, hiQ⟩]
    exact hψ ⟨Q, hQ⟩ ⟨i, hiQ⟩
  have hσ_stab : permFinpartition σ P₀ = P₀ :=
    permFinpartition_gluePartsPerm P₀ P₀ π.1 ψ
  refine ⟨⟨⟨σ, hσ_G⟩, hσ_stab⟩, ?_⟩
  ext Q z
  simp only [partStabilizerHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
    Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [gluePartsPerm_apply P₀ P₀ π.1 ψ Q ⟨w, hw⟩]
    exact (ψ Q ⟨w, hw⟩).2
  · intro hz
    obtain ⟨w, hw⟩ := (ψ Q).surjective ⟨z, hz⟩
    refine ⟨w.1, w.2, ?_⟩
    rw [gluePartsPerm_apply P₀ P₀ π.1 ψ Q w, congrArg Subtype.val hw]

private noncomputable def kerInvStabilizer {l : ℕ} (a : Fin l → ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin l)))
    (ψ : ∀ Q : P₀.parts, permAutSubgroup (fun x : Q.1 ↦ a x.1)) :
    (partStabilizerHom a P₀).ker :=
  ⟨⟨⟨gluePartsPerm P₀ P₀ (Equiv.refl _) (fun Q ↦ (ψ Q).1),
      mem_permAutSubgroup_iff.mpr fun i ↦ by
        obtain ⟨Q, hQ, hiQ⟩ := P₀.exists_mem (Finset.mem_univ i)
        rw [gluePartsPerm_apply P₀ P₀ (Equiv.refl _) (fun Q ↦ (ψ Q).1) ⟨Q, hQ⟩ ⟨i, hiQ⟩]
        exact mem_permAutSubgroup_iff.mp (ψ ⟨Q, hQ⟩).2 ⟨i, hiQ⟩⟩,
    permFinpartition_gluePartsPerm P₀ P₀ (Equiv.refl _) (fun Q ↦ (ψ Q).1)⟩, by
    rw [MonoidHom.mem_ker]
    ext Q z
    simp only [partStabilizerHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
      Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [gluePartsPerm_apply P₀ P₀ (Equiv.refl _) (fun Q ↦ (ψ Q).1) Q ⟨w, hw⟩]
      exact ((ψ Q).1 ⟨w, hw⟩).2
    · intro hz
      obtain ⟨w, hw⟩ := (ψ Q).1.surjective ⟨z, hz⟩
      refine ⟨w.1, w.2, ?_⟩
      rw [gluePartsPerm_apply P₀ P₀ (Equiv.refl _) (fun Q ↦ (ψ Q).1) Q w]
      exact congrArg Subtype.val hw⟩

private lemma card_ker_partStabilizerHom {l : ℕ} (a : Fin l → ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin l)))
    [Fintype (partStabilizerHom a P₀).ker] :
    Fintype.card (partStabilizerHom a P₀).ker =
      ((inducedMultisetPart a P₀).map autCard).prod := by
  classical
  let Φ := partStabilizerHom a P₀
  let partFixPerm (σ : Φ.ker) (Q : P₀.parts) : permAutSubgroup (fun x : Q.1 ↦ a x.1) :=
    ⟨{ toFun := fun x ↦ ⟨σ.1.1.1 x.1, by
         have hQ : Q.1.map σ.1.1.1.toEmbedding = Q.1 :=
           congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg Subtype.val σ.2) Q)
         have hx_map : σ.1.1.1 x.1 ∈ Q.1.map σ.1.1.1.toEmbedding :=
           Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
         rwa [hQ] at hx_map⟩
       invFun := fun x ↦ ⟨σ.1.1.1⁻¹ x.1, by
         have hQ : Q.1.map σ.1.1.1.toEmbedding = Q.1 :=
           congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg Subtype.val σ.2) Q)
         have hx' : x.1 ∈ Q.1.map σ.1.1.1.toEmbedding := hQ.symm ▸ x.2
         obtain ⟨w, hw, hwx⟩ := Finset.mem_map.mp hx'
         have hwinv : σ.1.1.1⁻¹ x.1 = w := σ.1.1.1.symm_apply_eq.mpr hwx.symm
         rwa [hwinv]⟩
       left_inv := fun x ↦ Subtype.ext (σ.1.1.1.symm_apply_apply x.1)
       right_inv := fun x ↦ Subtype.ext (σ.1.1.1.apply_symm_apply x.1) },
     mem_permAutSubgroup_iff.mpr fun x ↦ mem_permAutSubgroup_iff.mp σ.1.1.2 x.1⟩
  let kerEquiv : Φ.ker ≃ ∀ Q : P₀.parts, permAutSubgroup (fun x : Q.1 ↦ a x.1) :=
    { toFun := partFixPerm
      invFun := kerInvStabilizer a P₀
      left_inv := fun σ ↦ by
        ext i
        obtain ⟨Q, hQ, hiQ⟩ := P₀.exists_mem (Finset.mem_univ i)
        dsimp only [kerInvStabilizer, partFixPerm]
        exact congrArg Fin.val
          (gluePartsPerm_apply P₀ P₀ (Equiv.refl _) (fun R ↦ (partFixPerm σ R).1)
            ⟨Q, hQ⟩ ⟨i, hiQ⟩)
      right_inv := fun ψ ↦ funext fun Q ↦ Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (by
        dsimp only [kerInvStabilizer, partFixPerm]
        exact gluePartsPerm_apply P₀ P₀ (Equiv.refl _) (fun R ↦ (ψ R).1) Q x)) }
  have hprod_parts :
      ∏ Q : P₀.parts, autCard (Q.1.val.map a) =
        ∏ Q ∈ P₀.parts, autCard (Q.val.map a) :=
    Finset.prod_coe_sort P₀.parts (fun Q ↦ autCard (Q.val.map a))
  rw [Fintype.card_congr kerEquiv, Fintype.card_pi]
  simp only [card_permAutSubgroup, univ_subtype_map_val]
  rw [hprod_parts]
  unfold inducedMultisetPart
  rw [Multiset.map_map]
  rfl

/-- Exact automorphism fiber identity Eq. (4.8) of Gross–Kelly–Tessler (`arXiv:2203.02423`):
for a tuple $a : \mathrm{Fin}\,l \to \mathbb{N}$ with multiset $I = \mathrm{multisetOfFn}\,a$ and
set partition $P_0$ of $\mathrm{Fin}\,l$ inducing $M = {\bf a}(P_0)$,
$$|\mathrm{Aut}(I)| = |{\bf a}^{-1}(M)| \cdot |\mathrm{Aut}(M)| \cdot
\prod_{J \in M} |\mathrm{Aut}(J)|.$$ -/
theorem card_fiber_inducedMultisetPart {l : ℕ} (a : Fin l → ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin l))) :
    (Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
        inducedMultisetPart a P = inducedMultisetPart a P₀)).card *
      autCard (inducedMultisetPart a P₀) *
      ((inducedMultisetPart a P₀).map autCard).prod =
    autCard (multisetOfFn a) := by
  classical
  let G := tupleAutSubgroup a
  let _ : MulAction (Equiv.Perm (Fin l)) (Finpartition (Finset.univ : Finset (Fin l))) :=
    permFinpartitionAction
  let _ : MulAction G (Finpartition (Finset.univ : Finset (Fin l))) :=
    MulAction.compHom _ G.subtype
  let Φ := partStabilizerHom a P₀
  have hcard_H₀ :
      Fintype.card (permAutSubgroup (fun Q : P₀.parts ↦ Q.1.val.map a)) =
        autCard (inducedMultisetPart a P₀) := by
    rw [card_permAutSubgroup (fun Q : P₀.parts ↦ Q.1.val.map a),
      univ_subtype_map_val P₀.parts (fun Q ↦ Q.val.map a)]
    rfl
  have hcard_stab :
      Fintype.card (MulAction.stabilizer G P₀) =
        autCard (inducedMultisetPart a P₀) * ((inducedMultisetPart a P₀).map autCard).prod := by
    have hq := Fintype.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective Φ (partStabilizerHom_surjective a P₀)).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [hlag, hq, hcard_H₀, card_ker_partStabilizerHom a P₀]
  have hcard_orb :
      Fintype.card (MulAction.orbit G P₀) =
        (Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          inducedMultisetPart a P = inducedMultisetPart a P₀)).card := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun P ↦
      inducedMultisetPart a P = inducedMultisetPart a P₀))]
    intro P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (orbit_eq_fiber_inducedMultisetPart a P₀ P).symm
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) P₀
  rw [hcard_orb, hcard_stab, card_tupleAutSubgroup a] at hos
  linarith

/-- Reindexing identity (Eq. (4.8) / Eq. (4.11) of Gross–Kelly–Tessler, `arXiv:2203.02423`):
summing any function $F$ of the induced multiset partition ${\bf a}(P)$ over all set partitions
$P$ of $\mathrm{Fin}\,l$ equals $|\mathrm{Aut}(I)|$ times the sum over unordered multiset
partitions $M = \{I_1, \dots, I_h\}$ weighted by
$\bigl(|\mathrm{Aut}(M)| \prod_{j=1}^h |\mathrm{Aut}(I_j)|\bigr)^{-1}$. -/
theorem sum_finpartition_eq_sum_multisetPart {l : ℕ} (a : Fin l → ℕ)
    (F : Multiset (Multiset ℕ) → ℚ) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin l)), F (inducedMultisetPart a P) =
      (autCard (multisetOfFn a) : ℚ) *
        ∑ M ∈ Finset.image (inducedMultisetPart a) Finset.univ,
          F M / ((autCard M : ℚ) * (M.map (fun J ↦ (autCard J : ℚ))).prod) := by
  have hfib :
      ∑ P : Finpartition (Finset.univ : Finset (Fin l)), F (inducedMultisetPart a P) =
        ∑ M ∈ Finset.image (inducedMultisetPart a) Finset.univ,
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
            inducedMultisetPart a P = M), F (inducedMultisetPart a P) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := inducedMultisetPart a)]
    intro P _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ P)
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  obtain ⟨P₀, _, rfl⟩ := Finset.mem_image.mp hM
  have hsum_const :
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          inducedMultisetPart a P = inducedMultisetPart a P₀), F (inducedMultisetPart a P) =
        ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          inducedMultisetPart a P = inducedMultisetPart a P₀)).card : ℚ) *
          F (inducedMultisetPart a P₀) := by
    rw [Finset.sum_congr rfl (fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2])]
    simp
  rw [hsum_const]
  have hcard_q :
      ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          inducedMultisetPart a P = inducedMultisetPart a P₀)).card : ℚ) *
        (autCard (inducedMultisetPart a P₀) : ℚ) *
        (((inducedMultisetPart a P₀).map autCard).prod : ℚ) =
      (autCard (multisetOfFn a) : ℚ) := by
    exact_mod_cast card_fiber_inducedMultisetPart a P₀
  have hprod_cast :
      (((inducedMultisetPart a P₀).map autCard).prod : ℚ) =
        ((inducedMultisetPart a P₀).map (fun J ↦ (autCard J : ℚ))).prod := by
    rw [Nat.cast_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod_cast] at hcard_q
  have hautM : (autCard (inducedMultisetPart a P₀) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos _))
  have hprod_ne : ((inducedMultisetPart a P₀).map (fun J ↦ (autCard J : ℚ))).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hx
    obtain ⟨J, _, hJ⟩ := Multiset.mem_map.mp hx
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCard_pos J)) hJ
  calc
    ((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
        inducedMultisetPart a P = inducedMultisetPart a P₀)).card : ℚ) *
      F (inducedMultisetPart a P₀)
      = (((Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin l)) ↦
          inducedMultisetPart a P = inducedMultisetPart a P₀)).card : ℚ) *
          (autCard (inducedMultisetPart a P₀) : ℚ) *
          ((inducedMultisetPart a P₀).map (fun J ↦ (autCard J : ℚ))).prod) *
        (F (inducedMultisetPart a P₀) /
          ((autCard (inducedMultisetPart a P₀) : ℚ) *
            ((inducedMultisetPart a P₀).map (fun J ↦ (autCard J : ℚ))).prod)) := by
        field_simp [hautM, hprod_ne]
    _ = (autCard (multisetOfFn a) : ℚ) *
        (F (inducedMultisetPart a P₀) /
          ((autCard (inducedMultisetPart a P₀) : ℚ) *
            ((inducedMultisetPart a P₀).map (fun J ↦ (autCard J : ℚ))).prod)) := by
        rw [hcard_q]

end Papers.arxiv_2203_02423
