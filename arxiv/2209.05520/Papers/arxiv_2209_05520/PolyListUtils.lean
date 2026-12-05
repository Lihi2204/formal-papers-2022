module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.BoundedDistance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusable Polynomial-Time List Sorting, Adaptive Grouping, Enumeration, and Realization

Provides reusable polynomial-time list utilities supporting Sections 4 and 5:

- `sortByKey`: filter-based insertion sort by a rational key `key : α → ℚ` with `sortByKey_perm`,
  `sortByKey_pairwise`, and `computableInPolyTime_sortByKey` (used in `alg:big-terminals` and
  `alg:fewtours`).
- `groupStart`, `groupSize`, `takeGroup`: adaptive-rounding partition into `G` groups matching
  the footnote at `main.tex:352` (no rounding when `m < G`, equal/almost-equal sizes when
  `m ≥ G`).
- `allTourTypes`, `boundedVecs`, `realizeTours`: fixed-parameter tour-type enumeration,
  polynomial count-vector enumeration in unary coordinates, and stateless bucket realization.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Reusable Polynomial-Time Sort by Rational Key -/

/-- Insert `a` into `l` placing elements with `¬ lt a x` before `a` and `lt a x` after `a`. -/
@[expose] def insertBy {α : Type} (lt : α → α → Bool) (l : List α) (a : α) : List α :=
  (l.filter fun x => !lt a x) ++ a :: (l.filter fun x => lt a x)

/-- Stable filter-based insertion sort by rational key `key : α → ℚ`. -/
@[expose] def sortByKey {α : Type} (key : α → ℚ) (l : List α) : List α :=
  l.foldl (insertBy fun x y => decide (key x < key y)) []

private theorem perm_filter_not_append_filter {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
    · exact ih.cons a
    · exact List.perm_middle.trans (ih.cons a)

theorem insertBy_perm {α : Type} (lt : α → α → Bool) (l : List α) (a : α) :
    (insertBy lt l a).Perm (a :: l) := by
  unfold insertBy
  exact List.perm_middle.trans ((perm_filter_not_append_filter l (lt a)).cons a)

theorem sortByKey_perm {α : Type} (key : α → ℚ) (l : List α) :
    (sortByKey key l).Perm l := by
  unfold sortByKey
  suffices h : ∀ (t acc : List α),
      (t.foldl (insertBy fun x y => decide (key x < key y)) acc).Perm (t ++ acc) by
    simpa using h l []
  intro t
  induction t with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons, List.cons_append]
    refine (ih _).trans ?_
    exact (List.Perm.append_left as (insertBy_perm _ acc a)).trans List.perm_middle

theorem insertBy_pairwise {α : Type} (key : α → ℚ) {l : List α}
    (hl : l.Pairwise fun x y => key x ≤ key y) (a : α) :
    (insertBy (fun x y => decide (key x < key y)) l a).Pairwise fun x y => key x ≤ key y := by
  unfold insertBy
  rw [List.pairwise_append]
  refine ⟨hl.filter _, List.pairwise_cons.mpr ⟨?_, hl.filter _⟩, ?_⟩
  · intro y hy
    exact (of_decide_eq_true (List.mem_filter.mp hy).2).le
  · intro x hx y hy
    have hxle : key x ≤ key a := by
      have hnb := (List.mem_filter.mp hx).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hnb
      exact hnb
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxle
    · exact hxle.trans (of_decide_eq_true (List.mem_filter.mp hy').2).le

theorem sortByKey_pairwise {α : Type} (key : α → ℚ) (l : List α) :
    (sortByKey key l).Pairwise fun x y => key x ≤ key y := by
  unfold sortByKey
  suffices h : ∀ (t acc : List α),
      (acc.Pairwise fun x y => key x ≤ key y) →
      (t.foldl (insertBy fun x y => decide (key x < key y)) acc).Pairwise
        fun x y => key x ≤ key y by
    exact h l [] List.Pairwise.nil
  intro t
  induction t with
  | nil => intro acc hacc; exact hacc
  | cons a as ih =>
    intro acc hacc
    exact ih _ (insertBy_pairwise key hacc a)

private theorem length_encList_perm {α : Type*} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  rw [length_encList, length_encList]
  exact (hp.map _).sum_eq

/-- Sorting any list in polynomial time by a polytime rational key `key : α → ℚ`. -/
theorem computableInPolyTime_sortByKey {α : Type} {encA : α ↪ List Bool}
    {key : α → ℚ} (hkey : ComputableInPolyTime key encA encRat) :
    ComputableInPolyTime (sortByKey key) (encList encA) (encList encA) := by
  let encL := encList encA
  have hlt : ComputableInPolyTime (fun p : α × α => decide (key p.1 < key p.2))
      (encPair encA encA) encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.rat_lt.comp
        ((hkey.comp (ComputableInPolyTime.fst encA encA)).prod
          (hkey.comp (ComputableInPolyTime.snd encA encA))))
      fun _ => rfl
  have hnlt : ComputableInPolyTime (fun p : α × α => !decide (key p.1 < key p.2))
      (encPair encA encA) encBool :=
    computableInPolyTime_congr (ComputableInPolyTime.bool_not.comp hlt) fun _ => rfl
  let encStep := encPair (encPair encBool encL) encA
  have hacc := (ComputableInPolyTime.snd encBool encL).comp
    (ComputableInPolyTime.fst (encPair encBool encL) encA)
  have ha := ComputableInPolyTime.snd (encPair encBool encL) encA
  have hleft := ComputableInPolyTime.filterWith hnlt ha hacc
  have hright := ComputableInPolyTime.filterWith hlt ha hacc
  have hstep_raw := (ComputableInPolyTime.listAppend encA).comp
    (hleft.prod ((ComputableInPolyTime.cons encA).comp (ha.prod hright)))
  have hstep : ComputableInPolyTime
      (fun p : (Bool × List α) × α =>
        insertBy (fun x y => decide (key x < key y)) p.1.2 p.2)
      encStep encL :=
    computableInPolyTime_congr hstep_raw fun _ => rfl
  have hpoly : PolyBounded (fun l : List α => (encL l).length)
      (fun l : List α => 2 * (encL l).length + 1) :=
    (PolyBounded.const 2).mul (ComputableInPolyTime.id' (encIn := encL)).polyBounded_length
      |>.add (PolyBounded.const 1)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encL) (encP := encBool) (encA := encA) (encB := encL) (encL := encL)
    (par := fun _ : List α => false)
    (list := id)
    (init := fun _ : List α => ([] : List α))
    (step := fun _ state a => insertBy (fun x y => decide (key x < key y)) state a)
    (ComputableInPolyTime.const (encIn := encL) (encOut := encBool) false)
    (ComputableInPolyTime.id' (encIn := encL))
    (ComputableInPolyTime.const (encIn := encL) (encOut := encL) [])
    hstep
    hpoly
    (fun l state a ha_mem => by
      dsimp only [encL, id] at ha_mem ⊢
      rw [length_encList_perm encA (insertBy_perm _ state a), length_encList, List.map_cons,
        List.sum_cons, ← length_encList]
      have hle := length_le_encList_of_mem encA ha_mem
      omega)
  exact computableInPolyTime_congr hfold fun _ => rfl

/-! ### Adaptive-Rounding Group Partition (`main.tex:337-342, 352`) -/

/-- Starting index of group `g` when partitioning `m` sorted terminals into `G` groups
(`main.tex:352`: when `m < G`, each terminal is its own singleton group with no rounding;
when `m ≥ G`, the first `G - m % G` groups have size `m / G` and the last `m % G` groups have
size `m / G + 1`). -/
@[expose] def groupStart (G m g : ℕ) : ℕ :=
  if m < G then g
  else
    let q := m / G
    let r := m % G
    let small := G - r
    if g < small then g * q else small * q + (g - small) * (q + 1)

/-- Cardinality of group `g` when partitioning `m` sorted terminals into `G` groups. -/
@[expose] def groupSize (G m g : ℕ) : ℕ :=
  if m < G then (if g < m then 1 else 0)
  else
    let q := m / G
    let r := m % G
    let small := G - r
    if g < small then q else q + 1

theorem groupSize_of_lt {G m g : ℕ} (hm : m < G) :
    groupSize G m g = if g < m then 1 else 0 := by
  unfold groupSize; simp [hm]

/-- Group `g` extracted from sorted list `l` under `G`-group adaptive partitioning. -/
@[expose] def takeGroup {α : Type} (G : ℕ) (l : List α) (g : ℕ) : List α :=
  (l.drop (groupStart G l.length g)).take (groupSize G l.length g)

theorem groupStart_zero (G m : ℕ) : groupStart G m 0 = 0 := by
  unfold groupStart
  by_cases hm : m < G
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    by_cases hs : 0 < G - m % G
    · simp [hs]
    · have h0 : G - m % G = 0 := by omega
      simp [h0]

theorem groupStart_add_size {G m g : ℕ} (hm : G ≤ m) :
    groupStart G m g + groupSize G m g = groupStart G m (g + 1) := by
  unfold groupStart groupSize
  have hnot : ¬ m < G := by omega
  simp only [hnot, ↓reduceIte]
  set q := m / G
  set small := G - m % G
  by_cases h1 : g < small
  · by_cases h2 : g + 1 < small
    · simp only [h1, h2, ↓reduceIte]; ring
    · have heq : g + 1 = small := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [← heq, Nat.sub_self, zero_mul, add_zero]; ring
  · have h2 : ¬ g + 1 < small := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub : g + 1 - small = (g - small) + 1 := by omega
    rw [hsub]; ring

theorem groupStart_end {G m : ℕ} (hG : 1 ≤ G) (hm : G ≤ m) :
    groupStart G m G = m := by
  unfold groupStart
  have hnot : ¬ m < G := by omega
  simp only [hnot, ↓reduceIte]
  have hr : m % G < G := Nat.mod_lt m (by omega)
  have hnot2 : ¬ G < G - m % G := by omega
  simp only [hnot2, ↓reduceIte]
  have hsub : G - (G - m % G) = m % G := by omega
  rw [hsub]
  have hdiv := Nat.div_add_mod m G
  zify [show m % G ≤ G by omega] at hdiv ⊢
  linarith

theorem groupStart_le_end {G m g : ℕ} (hG : 1 ≤ G) (hg : g ≤ G) (hm : G ≤ m) :
    groupStart G m g ≤ m := by
  have step : ∀ j, groupStart G m j ≤ groupStart G m (j + 1) := fun j => by
    rw [← groupStart_add_size hm]; omega
  suffices h : ∀ d, groupStart G m g ≤ groupStart G m (g + d) by
    have h1 := h (G - g)
    rw [show g + (G - g) = G by omega, groupStart_end hG hm] at h1
    exact h1
  intro d
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (step (g + d))

theorem groupSize_mono {G m g : ℕ} (hm : G ≤ m) :
    groupSize G m g ≤ groupSize G m (g + 1) := by
  unfold groupSize
  have hnot : ¬ m < G := by omega
  simp only [hnot, ↓reduceIte]
  split_ifs <;> omega

theorem groupSize_last_le {G m : ℕ} (hm : G ≤ m) :
    groupSize G m (G - 1) ≤ m / G + 1 := by
  unfold groupSize
  have hnot : ¬ m < G := by omega
  simp only [hnot, ↓reduceIte]
  split_ifs <;> omega

theorem groupSize_last_real_le {G m : ℕ} (hG : 1 ≤ G) (hm : G ≤ m) :
    (groupSize G m (G - 1) : ℝ) ≤ 2 * (m : ℝ) / (G : ℝ) := by
  have h1 : groupSize G m (G - 1) ≤ m / G + 1 := groupSize_last_le hm
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hdiv : (m / G : ℕ) * G ≤ m := Nat.div_mul_le_self m G
  have hdivR : ((m / G : ℕ) : ℝ) * (G : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdiv
  have hmR : (G : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1R : (groupSize G m (G - 1) : ℝ) ≤ ((m / G : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  rw [le_div_iff₀ hGpos]
  nlinarith

theorem takeGroup_length {α : Type} {G : ℕ} (hG : 1 ≤ G) (l : List α) {g : ℕ} (hg : g < G) :
    (takeGroup G l g).length = groupSize G l.length g := by
  unfold takeGroup
  rw [List.length_take, List.length_drop]
  by_cases hm : l.length < G
  · unfold groupStart groupSize
    simp only [hm, ↓reduceIte]
    by_cases hgm : g < l.length
    · simp [hgm]; omega
    · simp [hgm]
  · have hsum := groupStart_add_size (g := g) (by omega : G ≤ l.length)
    have hle := groupStart_le_end hG (by omega : g + 1 ≤ G) (by omega : G ≤ l.length)
    omega

theorem takeGroup_flatten_eq {α : Type} {G : ℕ} (hG : 1 ≤ G) (l : List α) :
    ((List.range G).map (takeGroup G l)).flatten = l := by
  have hprefix : ∀ k ≤ G,
      ((List.range k).map (takeGroup G l)).flatten =
        l.take (if l.length < G then min k l.length else groupStart G l.length k) := by
    intro k hk
    induction k with
    | zero => simp [groupStart_zero]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, ih (by omega)]
      by_cases hm : l.length < G
      · simp only [hm, ↓reduceIte]
        unfold takeGroup groupStart groupSize
        simp only [hm, ↓reduceIte]
        by_cases hkl : k < l.length
        · rw [Nat.min_eq_left hkl.le, Nat.min_eq_left hkl]
          simp only [hkl, ↓reduceIte]
          exact (List.take_add (i := k) (j := 1) (l := l)).symm
        · rw [Nat.min_eq_right (by omega : l.length ≤ k),
            Nat.min_eq_right (by omega : l.length ≤ k + 1)]
          simp only [hkl, ↓reduceIte, List.take_zero, List.append_nil]
      · simp only [hm, ↓reduceIte]
        unfold takeGroup
        rw [← groupStart_add_size (g := k) (by omega : G ≤ l.length), List.take_add]
  have hfull := hprefix G le_rfl
  by_cases hm : l.length < G
  · simp only [hm, ↓reduceIte, Nat.min_eq_right hm.le, List.take_length] at hfull; exact hfull
  · simp only [hm, ↓reduceIte, groupStart_end hG (by omega : G ≤ l.length),
      List.take_length] at hfull
    exact hfull

theorem takeGroup_getElem {α : Type} {G : ℕ} (hG : 1 ≤ G) (l : List α) {g i : ℕ}
    (hg : g < G) (hi : i < (takeGroup G l g).length) :
    ∃ hlt : groupStart G l.length g + i < l.length,
      (takeGroup G l g)[i]'hi = l[groupStart G l.length g + i]'hlt := by
  have hi' : i < groupSize G l.length g := by rwa [takeGroup_length hG l hg] at hi
  have hlt : groupStart G l.length g + i < l.length := by
    by_cases hm : l.length < G
    · unfold groupStart
      unfold groupSize at hi'
      simp only [hm, ↓reduceIte] at hi' ⊢
      split_ifs at hi' with hgm <;> omega
    · have hsum := groupStart_add_size (g := g) (by omega : G ≤ l.length)
      have hle := groupStart_le_end hG (by omega : g + 1 ≤ G) (by omega : G ≤ l.length)
      omega
  refine ⟨hlt, ?_⟩
  simp only [takeGroup, List.getElem_take, List.getElem_drop]

private theorem getLastD_eq_getElem {α : Type} {l : List α} (hne : l ≠ []) (d : α) :
    l.getLastD d = l[l.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs a => simp

theorem takeGroup_le_getLast {α : Type} {G : ℕ} {key : α → ℚ} {l : List α}
    (hsort : l.Pairwise fun x y => key x ≤ key y) {g : ℕ} (a : α)
    (ha : a ∈ takeGroup G l g) (d : α) :
    key a ≤ key ((takeGroup G l g).getLastD d) := by
  have hne : takeGroup G l g ≠ [] := List.ne_nil_of_mem ha
  rw [getLastD_eq_getElem hne d]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hp : (takeGroup G l g).Pairwise fun x y => key x ≤ key y := hsort.drop.take
  by_cases heq : i = (takeGroup G l g).length - 1
  · subst heq; exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i ((takeGroup G l g).length - 1) hi (by omega) (by omega)

theorem takeGroup_getLast_le_next {α : Type} {G : ℕ} (hG : 1 ≤ G) {key : α → ℚ} {l : List α}
    (hsort : l.Pairwise fun x y => key x ≤ key y) {g : ℕ} (hg : g + 1 < G)
    (hm : G ≤ l.length) (hne : takeGroup G l g ≠ []) (d : α)
    {b : α} (hb : b ∈ takeGroup G l (g + 1)) :
    key ((takeGroup G l g).getLastD d) ≤ key b := by
  rw [getLastD_eq_getElem hne d]
  have hpos1 : 0 < (takeGroup G l g).length := List.length_pos_of_ne_nil hne
  obtain ⟨h1lt, h1eq⟩ := takeGroup_getElem hG l (g := g) (i := (takeGroup G l g).length - 1)
    (by omega) (by omega)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨h2lt, h2eq⟩ := takeGroup_getElem hG l hg hj
  rw [h1eq, h2eq]
  have hlen1 := takeGroup_length hG l (by omega : g < G)
  have hstep := groupStart_add_size (g := g) hm
  exact List.pairwise_iff_getElem.mp hsort _ _ h1lt h2lt (by omega)

theorem computableInPolyTime_takeGroup {α : Type} {encA : α ↪ List Bool} (G g : ℕ) :
    ComputableInPolyTime (fun l : List α => takeGroup G l g) (encList encA) (encList encA) := by
  let encL := encList encA
  have hid := ComputableInPolyTime.id' (encIn := encL)
  have hm := ComputableInPolyTime.length_list encA
  have hG_u := ComputableInPolyTime.const (encIn := encL) (encOut := encUnary) G
  have hg_u := ComputableInPolyTime.const (encIn := encL) (encOut := encUnary) g
  have hq := (ComputableInPolyTime.unary_div_const G).comp hm
  have hr := ComputableInPolyTime.unary_mod' hm hG_u
  have hsmall := ComputableInPolyTime.unary_sub' hG_u hr
  have hmltG := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hm)
    (ComputableInPolyTime.const (encIn := encL) (encOut := encNat) G)
  have hgltm := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.const (encIn := encL) (encOut := encNat) g)
    (ComputableInPolyTime.unary_to_binary.comp hm)
  have hgltsm := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.const (encIn := encL) (encOut := encNat) g)
    (ComputableInPolyTime.unary_to_binary.comp hsmall)
  have hstart_ge := ComputableInPolyTime.ite' hgltsm
    (ComputableInPolyTime.unary_mul' hg_u hq)
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hsmall hq)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_sub' hg_u hsmall)
        (ComputableInPolyTime.unary_add' hq
          (ComputableInPolyTime.const (encIn := encL) (encOut := encUnary) 1))))
  have hstart := ComputableInPolyTime.ite' hmltG hg_u hstart_ge
  have hsize_lt := ComputableInPolyTime.ite' hgltm
    (ComputableInPolyTime.const (encIn := encL) (encOut := encUnary) 1)
    (ComputableInPolyTime.const (encIn := encL) (encOut := encUnary) 0)
  have hsize_ge := ComputableInPolyTime.ite' hgltsm hq
    (ComputableInPolyTime.unary_add' hq
      (ComputableInPolyTime.const (encIn := encL) (encOut := encUnary) 1))
  have hsize := ComputableInPolyTime.ite' hmltG hsize_lt hsize_ge
  have hdrop := ComputableInPolyTime.listDropWithInput hid hstart
  have htake := ComputableInPolyTime.listTakeWithInput hdrop hsize
  exact computableInPolyTime_congr htake fun l => by
    unfold takeGroup groupStart groupSize
    simp only [Function.comp_apply, decide_eq_true_eq]

/-! ### Fixed-Parameter Tour-Type Enumeration and Polynomial Count-Vector Enumeration -/

/-- All length-`k` sequences with entries in `{0, ..., T - 1}`. -/
@[expose] def listsOfLen (T : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range T).flatMap fun a => (listsOfLen T k).map (a :: ·)

/-- All nonempty tour types of length `1 ≤ len ≤ L` over `T` terminal types. -/
@[expose] def allTourTypes (T L : ℕ) : List (List ℕ) :=
  ((List.range L).map (· + 1)).flatMap (listsOfLen T)

theorem mem_listsOfLen {T k : ℕ} {w : List ℕ} :
    w ∈ listsOfLen T k ↔ w.length = k ∧ ∀ a ∈ w, a < T := by
  induction k generalizing w with
  | zero =>
    simp only [listsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp ht
      refine ⟨by simp [hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hmem x hx'
    · rintro ⟨hlen, hmem⟩
      cases w with
      | nil => simp at hlen
      | cons a t =>
        refine ⟨a, hmem a List.mem_cons_self, t, ?_, rfl⟩
        exact ih.mpr ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩

theorem nodup_listsOfLen (T k : ℕ) : (listsOfLen T k).Nodup := by
  induction k with
  | zero => simp [listsOfLen]
  | succ k ih =>
    simp only [listsOfLen]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (List.nodup_range (n := T)).pairwise_of_forall_ne fun a _ b _ hab => by
      intro w hwa hwb
      obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hwa
      obtain ⟨t₂, _, h2⟩ := List.mem_map.mp hwb
      exact hab (List.cons.inj h2).1.symm

theorem mem_allTourTypes {T L : ℕ} {w : List ℕ} :
    w ∈ allTourTypes T L ↔ 1 ≤ w.length ∧ w.length ≤ L ∧ ∀ a ∈ w, a < T := by
  unfold allTourTypes
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, ⟨j, hj, rfl⟩, hw⟩
    obtain ⟨hlen, hmem⟩ := mem_listsOfLen.mp hw
    exact ⟨by omega, by omega, hmem⟩
  · rintro ⟨h1, h2, hmem⟩
    refine ⟨w.length, ⟨w.length - 1, by omega, by omega⟩, mem_listsOfLen.mpr ⟨rfl, hmem⟩⟩

theorem nodup_allTourTypes (T L : ℕ) : (allTourTypes T L).Nodup := by
  unfold allTourTypes
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => nodup_listsOfLen T k, ?_⟩
  have hnd : ((List.range L).map (· + 1)).Nodup :=
    (List.nodup_range (n := L)).map fun _ _ h => by omega
  exact hnd.pairwise_of_forall_ne fun k₁ _ k₂ _ hne => by
    intro w h1 h2
    have l1 := (mem_listsOfLen.mp h1).1
    have l2 := (mem_listsOfLen.mp h2).1
    exact hne (l1.symm.trans l2)

/-- All length-`k` natural-number vectors with every coordinate in `{0, ..., n}`. -/
@[expose] def boundedVecs (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range (n + 1)).flatMap fun a => (boundedVecs n k).map (a :: ·)

theorem mem_boundedVecs {n k : ℕ} {v : List ℕ} :
    v ∈ boundedVecs n k ↔ v.length = k ∧ ∀ a ∈ v, a ≤ n := by
  induction k generalizing v with
  | zero =>
    simp only [boundedVecs, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [boundedVecs, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp ht
      refine ⟨by simp [hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmem x hx'
    · rintro ⟨hlen, hmem⟩
      cases v with
      | nil => simp at hlen
      | cons a t =>
        refine ⟨a, by have := hmem a List.mem_cons_self; omega, t, ?_, rfl⟩
        exact ih.mpr ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩

/-- Polynomial-time enumeration of `{0, ..., n}^k` in unary coordinates for any fixed `k : ℕ`. -/
theorem computableInPolyTime_boundedVecs (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => boundedVecs n k) encUnary (encList (encList encUnary)) := by
  induction k with
  | zero =>
    exact ComputableInPolyTime.const (encIn := encUnary)
      (encOut := encList (encList encUnary)) [[]]
  | succ k ih =>
    have hrng := ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1))
    let encP := encPair (encList (encList encUnary)) encUnary
    have hmap : ComputableInPolyTime
        (fun p : List (List ℕ) × ℕ => p.1.map (p.2 :: ·))
        encP (encList (encList encUnary)) := by
      have hcons := (ComputableInPolyTime.cons encUnary).comp
        ((ComputableInPolyTime.fst encUnary (encList encUnary)).prod
          (ComputableInPolyTime.snd encUnary (encList encUnary)))
      exact computableInPolyTime_congr
        (ComputableInPolyTime.mapWith hcons
          (ComputableInPolyTime.snd (encList (encList encUnary)) encUnary)
          (ComputableInPolyTime.fst (encList (encList encUnary)) encUnary))
        fun _ => rfl
    have hfm := ComputableInPolyTime.flatMapWith hmap ih hrng
    exact computableInPolyTime_congr hfm fun _ => rfl

/-! ### Stateless Tour-Type Realization -/

/-- Tag every entry of a list of tour types with its global flattened index while preserving
tour boundaries. -/
@[expose] def tagFlatPos (tours : List (List ℕ)) : List (List (ℕ × ℕ)) :=
  (tours.zipIdx).map fun p =>
    let offset := ((tours.take p.2).map List.length).sum
    (p.1.zipIdx).map fun q => (offset + q.2, q.1)

/-- Realize a list of tour types `chosenTours` into original terminal indices by taking, for
each occurrence of type `τ`, the next unused terminal index from `buckets[τ]`. -/
@[expose] def realizeTours (buckets : List (List ℕ)) (chosenTours : List (List ℕ)) :
    CVRPSolution :=
  let flat := chosenTours.flatten
  (tagFlatPos chosenTours).map fun t =>
    t.map fun p =>
      let rank := ((flat.take p.1).filter fun x => decide (x = p.2)).length
      (buckets.getD p.2 []).getD rank 0

theorem tagFlatPos_length (tours : List (List ℕ)) :
    (tagFlatPos tours).length = tours.length := by
  simp [tagFlatPos]

theorem tagFlatPos_getElem_length (tours : List (List ℕ)) {k : ℕ} (hk : k < tours.length) :
    ((tagFlatPos tours)[k]'(by simpa [tagFlatPos] using hk)).length = tours[k].length := by
  simp [tagFlatPos]

theorem tagFlatPos_flatten (tours : List (List ℕ)) :
    (tagFlatPos tours).flatten = (tours.flatten.zipIdx).map Prod.swap := by
  suffices h : ∀ (L : List (List ℕ)) (base : ℕ),
      ((L.zipIdx base).map fun p =>
        let offset := ((L.take (p.2 - base)).map List.length).sum
        (p.1.zipIdx).map fun q => (offset + q.2, q.1)).flatten =
        (L.flatten.zipIdx).map Prod.swap by
    simpa [tagFlatPos] using h tours 0
  intro L
  induction L with
  | nil => intro _; simp
  | cons t ts ih =>
    intro base
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, Nat.sub_self, List.take_zero,
      List.map_nil, List.sum_nil, zero_add]
    have hshift : ((ts.zipIdx (base + 1)).map fun p =>
          (((t :: ts).take (p.2 - base)).map List.length).sum |> fun offset =>
            (p.1.zipIdx).map fun q => (offset + q.2, q.1)).flatten =
        (((ts.zipIdx (base + 1)).map fun p =>
          ((ts.take (p.2 - (base + 1))).map List.length).sum |> fun offset =>
            (p.1.zipIdx).map fun q => (offset + q.2, q.1)).flatten).map
          fun r => (t.length + r.1, r.2) := by
      have hgen : ∀ (A : List (List ℕ × ℕ)),
          (∀ p ∈ A, base + 1 ≤ p.2) →
          (A.map fun p =>
            (((t :: ts).take (p.2 - base)).map List.length).sum |> fun offset =>
              (p.1.zipIdx).map fun q => (offset + q.2, q.1)).flatten =
          ((A.map fun p =>
            ((ts.take (p.2 - (base + 1))).map List.length).sum |> fun offset =>
              (p.1.zipIdx).map fun q => (offset + q.2, q.1)).flatten).map
            fun r => (t.length + r.1, r.2) := by
        intro A hA
        induction A with
        | nil => simp
        | cons p ps ihA =>
          have hp : base + 1 ≤ p.2 := hA p List.mem_cons_self
          have hsub : p.2 - base = (p.2 - (base + 1)) + 1 := by omega
          simp only [List.map_cons, List.flatten_cons, List.map_append,
            ihA (fun q hq => hA q (List.mem_cons_of_mem _ hq)), hsub, List.take_succ_cons,
            List.sum_cons, List.map_map]
          congr 1
          refine List.map_congr_left fun q _ => ?_
          simp [Nat.add_assoc]
      refine hgen _ fun p hp => ?_
      have := List.mem_zipIdx hp
      omega
    rw [hshift, ih (base + 1), List.zipIdx_append, List.map_append, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp [Nat.add_comm]

theorem realizeTours_length (buckets chosenTours : List (List ℕ)) :
    (realizeTours buckets chosenTours).length = chosenTours.length := by
  simp [realizeTours, tagFlatPos]

theorem realizeTours_getElem_length (buckets chosenTours : List (List ℕ)) {k : ℕ}
    (hk : k < chosenTours.length) :
    ((realizeTours buckets chosenTours)[k]'(by
      rwa [realizeTours_length])).length = chosenTours[k].length := by
  simp [realizeTours, tagFlatPos]

theorem realizeTours_getElem_mem (buckets chosenTours : List (List ℕ))
    (hcnt : ∀ τ < buckets.length, chosenTours.flatten.count τ = (buckets.getD τ []).length)
    (hlt : ∀ τ ∈ chosenTours.flatten, τ < buckets.length)
    {k r : ℕ} (hk : k < chosenTours.length) (hr : r < chosenTours[k].length) :
    ((realizeTours buckets chosenTours)[k]'(by rwa [realizeTours_length]))[r]'(by
      rw [realizeTours_getElem_length]; exact hr) ∈ buckets.getD (chosenTours[k][r]) [] := by
  set flat := chosenTours.flatten
  set off := ((chosenTours.take k).map List.length).sum
  set τ := chosenTours[k][r]
  have hsplit : chosenTours =
      chosenTours.take k ++ chosenTours[k] :: chosenTours.drop (k + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hoff_lt : off + r < flat.length := by
    have hlen : flat.length = off + chosenTours[k].length +
        ((chosenTours.drop (k + 1)).map List.length).sum := by
      calc flat.length
          = (chosenTours.take k ++ chosenTours[k] :: chosenTours.drop (k + 1)).flatten.length :=
            congrArg (fun L : List (List ℕ) => L.flatten.length) hsplit
        _ = off + chosenTours[k].length + ((chosenTours.drop (k + 1)).map List.length).sum := by
            simp only [off, List.flatten_append, List.flatten_cons, List.length_append,
              List.length_flatten, Nat.add_assoc]
    omega
  have hflat_get : flat[off + r]'hoff_lt = τ := by
    have hfl : flat = (chosenTours.take k).flatten ++ chosenTours[k] ++
        (chosenTours.drop (k + 1)).flatten := by
      calc flat
          = (chosenTours.take k ++ chosenTours[k] :: chosenTours.drop (k + 1)).flatten :=
            congrArg List.flatten hsplit
        _ = (chosenTours.take k).flatten ++ chosenTours[k] ++
            (chosenTours.drop (k + 1)).flatten := by
            simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
    have hlen1 : (chosenTours.take k).flatten.length = off := by
      simp [off, List.length_flatten]
    have hlen2 : ((chosenTours.take k).flatten ++ chosenTours[k]).length =
        off + chosenTours[k].length := by simp [hlen1]
    have hlt12 : off + r < ((chosenTours.take k).flatten ++ chosenTours[k]).length := by omega
    rw [List.getElem_of_eq hfl hoff_lt, List.getElem_append_left hlt12,
      List.getElem_append_right (by omega : (chosenTours.take k).flatten.length ≤ off + r)]
    simp [hlen1, τ]
  have hτ_lt : τ < buckets.length := hlt τ (hflat_get ▸ List.getElem_mem hoff_lt)
  set rank := ((flat.take (off + r)).filter fun x => decide (x = τ)).length
  have hrank_lt : rank < (buckets.getD τ []).length := by
    rw [← hcnt τ hτ_lt]
    have htake_succ : flat.take (off + r + 1) = flat.take (off + r) ++ [τ] := by
      rw [List.take_succ_eq_append_getElem hoff_lt, hflat_get]
    have hsub : (flat.take (off + r + 1)).Sublist flat := List.take_sublist _ _
    have hle : ((flat.take (off + r + 1)).filter fun x => decide (x = τ)).length ≤
        (flat.filter fun x => decide (x = τ)).length := (hsub.filter _).length_le
    rw [htake_succ, List.filter_append, List.length_append] at hle
    have hcnt_eq : flat.count τ = (flat.filter fun x => decide (x = τ)).length := by
      rw [List.count_eq_length_filter]
      congr 1
    rw [hcnt_eq]
    have h1 : ([τ].filter fun x => decide (x = τ)).length = 1 := by simp
    omega
  have hval : ((realizeTours buckets chosenTours)[k]'(by rwa [realizeTours_length]))[r]'(by
      rw [realizeTours_getElem_length]; exact hr) = (buckets.getD τ []).getD rank 0 := by
    simp only [realizeTours, tagFlatPos, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rfl
  rw [hval, getD_of_lt _ _ hrank_lt]
  exact List.getElem_mem hrank_lt

theorem realizeTours_flatten_perm (buckets chosenTours : List (List ℕ))
    (hcnt : ∀ τ < buckets.length, chosenTours.flatten.count τ = (buckets.getD τ []).length)
    (hlt : ∀ τ ∈ chosenTours.flatten, τ < buckets.length) :
    (realizeTours buckets chosenTours).flatten.Perm buckets.flatten := by
  set flat := chosenTours.flatten
  have hflat_eq : (realizeTours buckets chosenTours).flatten =
      (flat.zipIdx).map fun q =>
        let rank := ((flat.take q.2).filter fun x => decide (x = q.1)).length
        (buckets.getD q.1 []).getD rank 0 := by
    unfold realizeTours
    have hfm : ∀ {α β : Type} (g : α → β) (L : List (List α)),
        (L.map (List.map g)).flatten = L.flatten.map g := by
      intro α β g L; induction L with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    rw [hfm, tagFlatPos_flatten, List.map_map]
    rfl
  rw [hflat_eq]
  have hpart : ∀ (L : List (ℕ × ℕ)), (∀ q ∈ L, q.1 < buckets.length) →
      L.Perm ((List.range buckets.length).flatMap fun τ => L.filter fun q => decide (q.1 = τ)) := by
    intro L hL
    rw [List.perm_iff_count]
    intro q
    have hsum : ∀ (R : List ℕ),
        (R.flatMap fun τ => L.filter fun x => decide (x.1 = τ)).count q =
          (R.map fun τ => (L.filter fun x => decide (x.1 = τ)).count q).sum := by
      intro R; induction R with
      | nil => simp
      | cons a as ih => simp [List.count_append, ih]
    rw [hsum]
    by_cases hq : q ∈ L
    · have hqlt : q.1 < buckets.length := hL q hq
      have hterm : ∀ τ ∈ List.range buckets.length,
          (L.filter fun x => decide (x.1 = τ)).count q = if τ = q.1 then L.count q else 0 := by
        intro τ _
        by_cases h1 : τ = q.1
        · subst h1; simp [List.count_filter]
        · simp only [h1, ↓reduceIte, List.count_eq_zero]
          intro hmem
          exact h1 (of_decide_eq_true (List.mem_filter.mp hmem).2).symm
      rw [← List.sum_toFinset _ List.nodup_range,
        Finset.sum_congr rfl (fun τ hτ => hterm τ (List.mem_toFinset.mp hτ)),
        Finset.sum_ite_eq' (List.range buckets.length).toFinset q.1]
      simp [List.mem_toFinset, hqlt]
    · have hzero : ∀ τ ∈ List.range buckets.length,
          (L.filter fun x => decide (x.1 = τ)).count q = 0 := fun τ _ =>
        List.count_eq_zero.mpr fun hmem => hq (List.mem_filter.mp hmem).1
      rw [← List.sum_toFinset _ List.nodup_range,
        Finset.sum_congr rfl (fun τ hτ => hzero τ (List.mem_toFinset.mp hτ)),
        Finset.sum_const_zero, List.count_eq_zero.mpr hq]
  have hzip_lt : ∀ q ∈ flat.zipIdx, q.1 < buckets.length := fun q hq => by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hq
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx] at hget
    have hq1 : q.1 = flat[i]'hi := by rw [← hget]
    exact hlt q.1 (hq1 ▸ List.getElem_mem hi)
  let f : ℕ × ℕ → ℕ := fun q =>
    let rank := ((flat.take q.2).filter fun x => decide (x = q.1)).length
    (buckets.getD q.1 []).getD rank 0
  have hperm1 := (hpart flat.zipIdx hzip_lt).map f
  rw [List.map_flatMap] at hperm1
  have hbucket_map : ∀ τ < buckets.length,
      ((flat.zipIdx.filter fun q => decide (q.1 = τ)).map f) = buckets.getD τ [] := by
    intro τ hτ
    have hrank_list : ∀ m ≤ flat.length,
        (((flat.take m).zipIdx.filter fun q => decide (q.1 = τ)).map
          fun q => ((flat.take q.2).filter fun x => decide (x = τ)).length) =
          List.range (((flat.take m).filter fun x => decide (x = τ)).length) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hltm : m < flat.length := by omega
        have hts : flat.take (m + 1) = flat.take m ++ [flat[m]'hltm] :=
          List.take_succ_eq_append_getElem hltm
        rw [hts, List.zipIdx_append, List.filter_append, List.map_append, ih (by omega)]
        simp only [List.length_take_of_le (by omega : m ≤ flat.length), List.zipIdx_cons,
          List.zipIdx_nil, List.filter_cons, List.filter_nil]
        by_cases heq : flat[m]'hltm = τ
        · simp only [heq, decide_true, ↓reduceIte, List.map_cons, List.map_nil, Nat.zero_add,
            List.filter_append, List.filter_cons, List.filter_nil, List.length_append,
            List.length_singleton, List.range_succ]
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
            List.append_nil, List.filter_append, List.filter_cons, List.filter_nil]
    have hfull := hrank_list flat.length le_rfl
    rw [List.take_length] at hfull
    have hcnt_eq : (flat.filter fun x => decide (x = τ)).length = (buckets.getD τ []).length := by
      rw [← hcnt τ hτ, List.count_eq_length_filter]
      congr 1
    rw [hcnt_eq] at hfull
    have heq_f : ((flat.zipIdx.filter fun q => decide (q.1 = τ)).map f) =
        (((flat.zipIdx.filter fun q => decide (q.1 = τ)).map
          fun q => ((flat.take q.2).filter fun x => decide (x = τ)).length).map
          fun r => (buckets.getD τ []).getD r 0) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have hq1 : q.1 = τ := of_decide_eq_true (List.mem_filter.mp hq).2
      simp [f, hq1]
    rw [heq_f, hfull]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact getD_of_lt _ _ hi2
  have hflat_buckets :
      ((List.range buckets.length).flatMap fun τ =>
        (flat.zipIdx.filter fun q => decide (q.1 = τ)).map f) = buckets.flatten := by
    have h1 : ((List.range buckets.length).flatMap fun τ =>
        (flat.zipIdx.filter fun q => decide (q.1 = τ)).map f) =
        ((List.range buckets.length).map fun τ => buckets.getD τ []).flatten := by
      rw [List.flatten_eq_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun τ hτ => hbucket_map τ (List.mem_range.mp hτ)
    rw [h1]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact getD_of_lt _ _ hi2
  exact hperm1.trans (by rw [hflat_buckets])

theorem computableInPolyTime_realizeTours :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => realizeTours p.1 p.2)
      (encPair (encList (encList encNat)) (encList (encList encNat))) encCVRPSolution := by
  let encL := encList (encList encNat)
  have hbuckets := ComputableInPolyTime.fst encL encL
  have htours := ComputableInPolyTime.snd encL encL
  have htag_inner : ComputableInPolyTime
      (fun q : List (List ℕ) × (List ℕ × ℕ) =>
        let offset := ((q.1.take q.2.2).map List.length).sum
        (q.2.1.zipIdx).map fun r => (offset + r.2, r.1))
      (encPair encL (encPair (encList encNat) encUnary))
      (encList (encPair encUnary encNat)) := by
    let encQ := encPair encL (encPair (encList encNat) encUnary)
    have hq1 := ComputableInPolyTime.fst encL (encPair (encList encNat) encUnary)
    have hq21 := (ComputableInPolyTime.fst (encList encNat) encUnary).comp
      (ComputableInPolyTime.snd encL (encPair (encList encNat) encUnary))
    have hq22 := (ComputableInPolyTime.snd (encList encNat) encUnary).comp
      (ComputableInPolyTime.snd encL (encPair (encList encNat) encUnary))
    have htake := ComputableInPolyTime.listTakeWithInput hq1 hq22
    have hlens := ComputableInPolyTime.map
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_list encNat))
      |>.comp htake
    have hoff_bin := ComputableInPolyTime.binary_sum.comp hlens
    have hflat_len := (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.flatten encNat).comp hq1)
    have hoff_u : ComputableInPolyTime
        (fun q : List (List ℕ) × (List ℕ × ℕ) => ((q.1.take q.2.2).map List.length).sum)
        encQ encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded
        (computableInPolyTime_congr hoff_bin fun _ => rfl)
        (computableInPolyTime_congr hflat_len fun _ => rfl)
        (fun q => by
          simp only [Function.comp_apply]
          rw [List.length_flatten]
          have htd := List.take_append_drop q.2.2 q.1
          have hs : (q.1.map List.length).sum =
              ((q.1.take q.2.2).map List.length).sum + ((q.1.drop q.2.2).map List.length).sum := by
            rw [← List.sum_append, ← List.map_append, htd]
          omega)
    have hzi := (ComputableInPolyTime.zipIdx encNat).comp hq21
    have hpair_add := (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.fst encUnary (encPair encNat encUnary))
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encNat encUnary)))).prod
      ((ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encNat encUnary)))
    exact computableInPolyTime_congr
      (ComputableInPolyTime.mapWith hpair_add hoff_u hzi) fun _ => rfl
  have htag := ComputableInPolyTime.mapWith htag_inner htours
    ((ComputableInPolyTime.zipIdx (encList encNat)).comp htours)
  have hflat := (ComputableInPolyTime.flatten encNat).comp htours
  let encCtx := encPair encL (encList encNat)
  have hlookup_pt : ComputableInPolyTime
      (fun r : (List (List ℕ) × List ℕ) × (ℕ × ℕ) =>
        let rank := ((r.1.2.take r.2.1).filter fun x => decide (x = r.2.2)).length
        (r.1.1.getD r.2.2 []).getD rank 0)
      (encPair encCtx (encPair encUnary encNat)) encNat := by
    have hb := (ComputableInPolyTime.fst encL (encList encNat)).comp
      (ComputableInPolyTime.fst encCtx (encPair encUnary encNat))
    have hfl := (ComputableInPolyTime.snd encL (encList encNat)).comp
      (ComputableInPolyTime.fst encCtx (encPair encUnary encNat))
    have hpos := (ComputableInPolyTime.fst encUnary encNat).comp
      (ComputableInPolyTime.snd encCtx (encPair encUnary encNat))
    have htau := (ComputableInPolyTime.snd encUnary encNat).comp
      (ComputableInPolyTime.snd encCtx (encPair encUnary encNat))
    have hpref := ComputableInPolyTime.listTakeWithInput hfl hpos
    have heq_test := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat)
    have hflt := ComputableInPolyTime.filterWith heq_test htau hpref
    have hrank := (ComputableInPolyTime.length_list encNat).comp hflt
    have hbucket := ComputableInPolyTime.listGetD_binary (encA := encList encNat)
      (encL := encL) [] hb htau
    have hres := ComputableInPolyTime.listGetDWithInput hbucket hrank 0
    exact computableInPolyTime_congr hres fun _ => rfl
  have hlookup_tour := ComputableInPolyTime.mapWith hlookup_pt
    (ComputableInPolyTime.fst encCtx (encList (encPair encUnary encNat)))
    (ComputableInPolyTime.snd encCtx (encList (encPair encUnary encNat)))
  have hreal := ComputableInPolyTime.mapWith hlookup_tour (hbuckets.prod hflat) htag
  exact computableInPolyTime_congr hreal fun _ => rfl

end Papers.arxiv_2209_05520
