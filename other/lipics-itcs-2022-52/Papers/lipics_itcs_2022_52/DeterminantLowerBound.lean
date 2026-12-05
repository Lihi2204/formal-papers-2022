module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.BijectionGames
public import Papers.lipics_itcs_2022_52.CFIDeterminant
public import Papers.lipics_itcs_2022_52.RankSwitching
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Sections 5.3–5.4: Duplicator Strategy on CFI Graphs and Determinant Lower Bound

This module formalizes Sections 5.3 and 5.4 of the paper:
* **Cycle Existence Lemma** (`exists_simple_cycle_of_isWellConnected`): if `Γ` is `k`-well-connected
  and `Q` is a vertex subset of size `< k`, then `Γ \ Q` contains a simple cycle `C` of length `≥ 3`
  (hence even length `≥ 4`).
* **Cycle Automorphisms** (`cycleAut`): any simple cycle `C` of `Γ` lifts to an automorphism
  `(βX, βY) ∈ Aut(Γ̂) ∩ (Alt_X × Alt_Y)` fixing all gadget vertices outside `C` and swapping the two
  outer copies along every edge of `C`.
* **Lemma 28** (`duplicatorStrategy_cfi_det`): if `Γ` is `k`-well-connected (`1 ≤ k`,
  `k + 3 ≤ 10m`), then Duplicator has a winning strategy for the
  `(Alt_{10m} × Alt_{10m}, k)`-bijection game on `(cfiMatrixFin K Γ, cfiMatrixFinTwist K Γ)`.
* **Theorem 19** (`no_subexp_altProd_circuits_det`, `no_subexp_detSubgroup_circuits_det`):
  over any characteristic-zero commutative ring `K` (in particular any characteristic-zero field),
  there is no subexponential-size family of `Alt_n × Alt_n`-symmetric (or `D_n`-symmetric)
  circuits computing the determinant.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv

public section

/-! ### Part 1: Lifting Condition for `matrixAltIndexedSet` -/

/-- If `k + 3 ≤ n` and `(r, c)` lies in the lift of the pebbled set of a `k`-pebble position
under `matrixAltIndexedSet n`, then both `Sum.inl r` and `Sum.inr c` are pebbled. -/
theorem mem_lift_matrixAltIndexedSet_imp {n k : ℕ} (hkn : k + 3 ≤ n)
    (pos : Fin k → Option ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)))
    {ij : Fin n × Fin n}
    (hij : ij ∈ (matrixAltIndexedSet n).lift (pebbledLeft pos)) :
    Sum.inl ij.1 ∈ pebbledLeft pos ∧ Sum.inr ij.2 ∈ pebbledLeft pos := by
  classical
  have hcard_peb : ∀ f : Fin n → Fin n ⊕ Fin n, Function.Injective f →
      (Finset.univ.filter fun x : Fin n => f x ∈ pebbledLeft pos).card ≤ k := by
    intro f hf
    let S := Finset.univ.filter fun x : Fin n => f x ∈ pebbledLeft pos
    let g : Fin k → Option (Fin n) := fun j =>
      match pos j with
      | none => none
      | some (a, _) =>
          if h : ∃ x : Fin n, f x = a then some h.choose else none
    have hsub : S ⊆ Finset.univ.biUnion fun j : Fin k =>
        match g j with
        | none => ∅
        | some x => {x} := by
      intro x hx
      obtain ⟨j, b, hj⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      have hex : ∃ y : Fin n, f y = f x := ⟨x, rfl⟩
      have hch : hex.choose = x := hf hex.choose_spec
      simp only [g, hj, hex, ↓reduceDIte, hch, Finset.mem_singleton]
    calc S.card
        ≤ (Finset.univ.biUnion fun j : Fin k =>
            match g j with | none => ∅ | some x => {x}).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin k, (match g j with | none => (∅ : Finset (Fin n)) | some x => {x}).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, 1 := by
            apply Finset.sum_le_sum
            intro j _
            cases g j <;> simp
      _ = k := by simp
  have hex_two : ∀ (f : Fin n → Fin n ⊕ Fin n), Function.Injective f →
      ∀ a : Fin n, f a ∉ pebbledLeft pos →
      ∃ b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        f b ∉ pebbledLeft pos ∧ f c ∉ pebbledLeft pos := by
    intro f hf a ha
    let P := Finset.univ.filter fun x : Fin n => f x ∈ pebbledLeft pos
    let U := (Finset.univ.filter fun x : Fin n => f x ∉ pebbledLeft pos).erase a
    have hPc : P.card ≤ k := hcard_peb f hf
    have hpart : P.card + (Finset.univ.filter fun x : Fin n => f x ∉ pebbledLeft pos).card = n := by
      simpa [P] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun x => f x ∈ pebbledLeft pos)
    have haU : a ∈ Finset.univ.filter fun x : Fin n => f x ∉ pebbledLeft pos :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    have hUc : 2 ≤ U.card := by
      rw [Finset.card_erase_of_mem haU]; omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hca : c ≠ a := (Finset.mem_erase.mp hc).1
    exact ⟨b, c, hba.symm, hca.symm, hbc,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2⟩
  constructor
  · by_contra hr
    obtain ⟨r₁, r₂, hne1, hne2, hne12, hr₁, hr₂⟩ := hex_two Sum.inl Sum.inl_injective ij.1 hr
    let σ : Perm (Fin n) := Equiv.swap ij.1 r₁ * Equiv.swap r₁ r₂
    have hσ_sign : Perm.sign σ = 1 := by
      simp [σ, Perm.sign_swap hne1, Perm.sign_swap hne12]
    let p : altProdSubgroup n := ⟨(σ, 1),
      ⟨Perm.mem_alternatingGroup.mpr hσ_sign, Perm.mem_alternatingGroup.mpr (by simp)⟩⟩
    let π := altProdEquiv n p
    have hfix : ∀ a ∈ pebbledLeft pos, π.1 a = a := by
      intro a ha
      rcases a with x | y
      · change Sum.inl (σ x) = Sum.inl x
        congr 1
        have hx0 : x ≠ ij.1 := fun h => hr (h ▸ ha)
        have hx1 : x ≠ r₁ := fun h => hr₁ (h ▸ ha)
        have hx2 : x ≠ r₂ := fun h => hr₂ (h ▸ ha)
        simp [σ, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      · rfl
    have heq := hij π hfix
    rw [matrixAltIndexedSet_smul] at heq
    have h1 : σ ij.1 = ij.1 := (Prod.mk.inj heq).1
    have h2 : σ ij.1 = r₁ := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact hne1 (h1.symm.trans h2)
  · by_contra hc
    obtain ⟨c₁, c₂, hne1, hne2, hne12, hc₁, hc₂⟩ := hex_two Sum.inr Sum.inr_injective ij.2 hc
    let τ : Perm (Fin n) := Equiv.swap ij.2 c₁ * Equiv.swap c₁ c₂
    have hτ_sign : Perm.sign τ = 1 := by
      simp [τ, Perm.sign_swap hne1, Perm.sign_swap hne12]
    let p : altProdSubgroup n := ⟨(1, τ),
      ⟨Perm.mem_alternatingGroup.mpr (by simp), Perm.mem_alternatingGroup.mpr hτ_sign⟩⟩
    let π := altProdEquiv n p
    have hfix : ∀ a ∈ pebbledLeft pos, π.1 a = a := by
      intro a ha
      rcases a with x | y
      · rfl
      · change Sum.inr (τ y) = Sum.inr y
        congr 1
        have hy0 : y ≠ ij.2 := fun h => hc (h ▸ ha)
        have hy1 : y ≠ c₁ := fun h => hc₁ (h ▸ ha)
        have hy2 : y ≠ c₂ := fun h => hc₂ (h ▸ ha)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
    have heq := hij π hfix
    rw [matrixAltIndexedSet_smul] at heq
    have h1 : τ ij.2 = ij.2 := (Prod.mk.inj heq).2
    have h2 : τ ij.2 = c₁ := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact hne1 (h1.symm.trans h2)

/-! ### Part 2: Simple Paths and the Cycle Existence Lemma -/

/-- A simple cycle in `Γ \ Q`: a duplicate-free list `L` of length `≥ 3` disjoint from `Q`
with consecutive (cyclic) vertices adjacent in `Γ.bipAdj`. -/
structure SimpleCycle {m : ℕ} (Γ : CubicBipartiteGraph m) (Q : Finset (Fin m ⊕ Fin m)) where
  /-- The ordered list of distinct vertices along the cycle. -/
  verts : List (Fin m ⊕ Fin m)
  /-- The cycle has length at least 3. -/
  length_ge : 3 ≤ verts.length
  /-- All vertices on the cycle are pairwise distinct. -/
  nodup : verts.Nodup
  /-- Every vertex on the cycle avoids the deleted set `Q`. -/
  disjoint_Q : ∀ w ∈ verts, w ∉ Q
  /-- Consecutive vertices (wrapping cyclically) are adjacent in `Γ`. -/
  adj_next : ∀ i : Fin verts.length,
    Γ.bipAdj (verts[i.val]) (verts[(i.val + 1) % verts.length]'(Nat.mod_lt _ (by omega))) = true

private lemma exists_nodup_path_of_reflTransGen {α : Type*}
    {R : α → α → Prop} {x y : α} (h : Relation.ReflTransGen R x y) :
    ∃ p : List α, p.Nodup ∧ ∃ hne : p ≠ [], p.head hne = x ∧ p.getLast hne = y ∧
      ∀ (i : ℕ) (hi : i + 1 < p.length), R (p[i]) (p[i + 1]) := by
  classical
  induction h with
  | refl =>
    refine ⟨[x], List.nodup_singleton x, List.cons_ne_nil _ _, rfl, rfl, ?_⟩
    intro i hi; simp at hi
  | @tail b c _ hbc ih =>
    obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ := ih
    by_cases hc : c ∈ p
    · -- Truncate `p` at `c`.
      obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hc
      let q := p.take (k + 1)
      have hqlen : q.length = k + 1 := List.length_take_of_le (by omega)
      have hqne : q ≠ [] := by intro h0; rw [h0] at hqlen; simp at hqlen
      have hqnd : q.Nodup := hnd.sublist (List.take_sublist _ _)
      have hqhead : q.head hqne = x := by
        rw [← hhead, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        exact List.getElem_take
      have hqlast : q.getLast hqne = c := by
        rw [List.getLast_eq_getElem]
        simp only [q, hqlen, Nat.add_sub_cancel, List.getElem_take, hpk]
      refine ⟨q, hqnd, hqne, hqhead, hqlast, fun i hi => ?_⟩
      simp only [q, List.getElem_take]
      exact hadj i (by rw [hqlen] at hi; omega)
    · -- Append `c` to `p`.
      let q := p ++ [c]
      have hqne : q ≠ [] := by simp [q]
      have hqnd : q.Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton c, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hc (h ▸ ha)⟩
      have hqhead : q.head hqne = x := by
        rw [List.head_append_of_ne_nil hne, hhead]
      have hqlast : q.getLast hqne = c := by simp [q]
      refine ⟨q, hqnd, hqne, hqhead, hqlast, fun i hi => ?_⟩
      have hqlen : q.length = p.length + 1 := by simp [q]
      by_cases hi' : i + 1 < p.length
      · simp only [q, List.getElem_append_left (by omega : i < p.length),
          List.getElem_append_left hi']
        exact hadj i hi'
      · have hieq : i = p.length - 1 := by omega
        have hi1 : i + 1 = p.length := by omega
        have hppos : 0 < p.length := List.length_pos_of_ne_nil hne
        have hpi : q[i]'(by omega) = b := by
          rw [List.getElem_append_left (by omega : i < p.length)]
          simpa [hieq, List.getLast_eq_getElem] using hlast
        have hpi1 : q[i + 1]'hi = c := by
          have : q[p.length]'(by omega) = c := by simp [q]
          simpa [hi1] using this
        rw [hpi, hpi1]; exact hbc

/-- **Cycle Existence Lemma**: If `Γ` is `k`-well-connected and `Q.card < k`, then `Γ \ Q`
contains a simple cycle. -/
theorem exists_simple_cycle_of_isWellConnected {m k : ℕ}
    (Γ : CubicBipartiteGraph m) (hwc : IsWellConnected Γ k)
    {Q : Finset (Fin m ⊕ Fin m)} (hQ : Q.card < k) :
    Nonempty (SimpleCycle Γ Q) := by
  classical
  by_contra hno
  -- Since `Q.card < k`, `Q` is not a balanced separator, so `Γ \ Q` has a giant component `K`.
  have hnotsep : ¬ IsBalancedSeparator Γ Q := fun hsep => by
    have := hwc Q hsep; omega
  rw [isBalancedSeparator_iff] at hnotsep
  push Not at hnotsep
  obtain ⟨x₀, hx₀, hKgt⟩ := hnotsep
  let K : Finset (Fin m ⊕ Fin m) := Qᶜ.filter fun y => Γ.ReachableIn Qᶜ x₀ y
  have hKsub : K ⊆ Qᶜ := Finset.filter_subset _ _
  have hKcard : m < K.card := hKgt
  have hKconn : ∀ a ∈ K, ∀ b ∈ K, Γ.ReachableIn K a b := by
    intro a ha b hb
    have hax : Γ.ReachableIn Qᶜ a x₀ := Γ.reachableIn_symm Qᶜ (Finset.mem_filter.mp ha).2
    have hxb : Γ.ReachableIn Qᶜ x₀ b := (Finset.mem_filter.mp hb).2
    have hab : Γ.ReachableIn Qᶜ a b := Γ.reachableIn_trans Qᶜ hax hxb
    have hlift : ∀ {u v}, Γ.ReachableIn Qᶜ u v → u ∈ K → Γ.ReachableIn K u v := by
      intro u v huv
      induction huv with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail y z huy hyz ih =>
        intro huK
        have hyK : y ∈ K := Finset.mem_filter.mpr
          ⟨hyz.1, Γ.reachableIn_trans Qᶜ (Finset.mem_filter.mp huK).2 huy⟩
        have hzK : z ∈ K := Finset.mem_filter.mpr
          ⟨hyz.2.1, Γ.reachableIn_trans Qᶜ (Finset.mem_filter.mp hyK).2
            (Relation.ReflTransGen.single hyz)⟩
        exact Relation.ReflTransGen.tail (ih huK) ⟨hyK, hzK, hyz.2.2⟩
    exact hlift hab ha
  -- Define reachability in `K` avoiding the undirected edge `{a, b}`.
  let stepNo (a b u v : Fin m ⊕ Fin m) : Prop :=
    u ∈ K ∧ v ∈ K ∧ Γ.bipAdj u v = true ∧ ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a)
  let rNo (a b : Fin m ⊕ Fin m) : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Prop :=
    Relation.ReflTransGen (stepNo a b)
  have hrNo_symm : ∀ a b u v, rNo a b u v → rNo a b v u := by
    intro a b u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      refine Relation.ReflTransGen.head ?_ ih
      exact ⟨hs.2.1, hs.1, by rw [Γ.bipAdj_symm]; exact hs.2.2.1,
        fun h => hs.2.2.2.2 ⟨h.2, h.1⟩, fun h => hs.2.2.2.1 ⟨h.2, h.1⟩⟩
  -- Key acyclicity consequence: cutting an edge `{a, b}` disconnects `a` from `b` in `K`.
  have hno_bypass : ∀ a ∈ K, ∀ b ∈ K, Γ.bipAdj a b = true → ¬ rNo a b b a := by
    intro a ha b hb hab hpath
    obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ := exists_nodup_path_of_reflTransGen hpath
    have hne_ab : a ≠ b := fun h => by rw [h, Γ.bipAdj_irrefl] at hab; exact Bool.false_ne_true hab
    have hlen3 : 3 ≤ p.length := by
      have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
      by_contra hlt
      rcases (show p.length = 1 ∨ p.length = 2 by omega) with hlen | hlen
      · have h0 : p[0]'(by omega) = b := by simpa [List.head_eq_getElem_zero] using hhead
        have h1 : p[0]'(by omega) = a := by simpa [List.getLast_eq_getElem, hlen] using hlast
        exact hne_ab (h1.symm.trans h0)
      · have h0 : p[0]'(by omega) = b := by simpa [List.head_eq_getElem_zero] using hhead
        have h1 : p[1]'(by omega) = a := by simpa [List.getLast_eq_getElem, hlen] using hlast
        have hs := hadj 0 (by omega)
        rw [h0, h1] at hs
        exact hs.2.2.2.2 ⟨rfl, rfl⟩
    have hdisjQ : ∀ w ∈ p, w ∉ Q := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hwK : p[j] ∈ K := by
        by_cases hj1 : j + 1 < p.length
        · exact (hadj j hj1).1
        · have hj0 : 0 < j := by omega
          have hjm : j - 1 + 1 < p.length := by omega
          have := (hadj (j - 1) hjm).2.1
          simpa [Nat.sub_add_cancel hj0] using this
      exact Finset.mem_compl.mp (hKsub hwK)
    have hcyc : SimpleCycle Γ Q :=
      { verts := p
        length_ge := hlen3
        nodup := hnd
        disjoint_Q := hdisjQ
        adj_next := fun i => by
          by_cases hi : i.val + 1 < p.length
          · have hmod : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt hi
            simpa [hmod] using (hadj i.val hi).2.2.1
          · have hieq : i.val = p.length - 1 := by omega
            have hmod : (i.val + 1) % p.length = 0 := by
              rw [show i.val + 1 = p.length by omega, Nat.mod_self]
            have hlast' : p[i.val] = a := by
              simpa [hieq, List.getLast_eq_getElem] using hlast
            have hhead' : p[0]'(by omega) = b := by
              simpa [List.head_eq_getElem_zero] using hhead
            simp only [hmod, hlast', hhead', hab] }
    exact hno ⟨hcyc⟩
  -- For an edge `a ~ b` in `K`, define `Side a b` = vertices reachable from `b` without `{a, b}`.
  let Side (a b : Fin m ⊕ Fin m) : Finset (Fin m ⊕ Fin m) :=
    K.filter fun z => rNo a b b z
  have hSide_disj : ∀ a ∈ K, ∀ b ∈ K, Γ.bipAdj a b = true → Disjoint (Side a b) (Side b a) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 : rNo a b b z := (Finset.mem_filter.mp hz1).2
    have h2 : rNo b a a z := (Finset.mem_filter.mp hz2).2
    have h2' : rNo a b z a := by
      have hswap : ∀ x y, rNo b a x y → rNo a b x y := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v _ hs ih =>
          exact Relation.ReflTransGen.tail ih ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2, hs.2.2.2.1⟩
      exact hrNo_symm a b a z (hswap a z h2)
    exact hno_bypass a ha b hb hab (Relation.ReflTransGen.trans h1 h2')
  have hSide_sum_le : ∀ a ∈ K, ∀ b ∈ K, Γ.bipAdj a b = true →
      (Side a b).card + (Side b a).card ≤ 2 * m := by
    intro a ha b hb hab
    have hsub : Side a b ∪ Side b a ⊆ Finset.univ := Finset.subset_univ _
    have hcard : (Side a b ∪ Side b a).card ≤ 2 * m := by
      calc (Side a b ∪ Side b a).card
          ≤ (Finset.univ : Finset (Fin m ⊕ Fin m)).card := Finset.card_le_card hsub
        _ = 2 * m := by simp [two_mul]
    rwa [Finset.card_union_of_disjoint (hSide_disj a ha b hb hab)] at hcard
  -- Key monotonicity: if `a ~ b ~ c` in `K` with `c ≠ a`, then `Side b c ⊂ Side a b`.
  have hSide_strict : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      Γ.bipAdj a b = true → Γ.bipAdj b c = true → c ≠ a →
      (Side b c).card < (Side a b).card := by
    intro a ha b hb c hc hab hbc hca
    have hsub : Side b c ⊆ (Side a b).erase b := by
      intro z hz
      obtain ⟨hzK, hcz⟩ := Finset.mem_filter.mp hz
      have hzb : z ≠ b := fun hzEq => by
        rw [hzEq] at hcz; exact hno_bypass b hb c hc hbc hcz
      refine Finset.mem_erase.mpr ⟨hzb, Finset.mem_filter.mpr ⟨hzK, ?_⟩⟩
      have hstep_bc : stepNo a b b c :=
        ⟨hb, hc, hbc,
         fun h => by rw [h.1, Γ.bipAdj_irrefl] at hab; exact Bool.false_ne_true hab,
         fun h => hca h.2⟩
      have hcz' : rNo a b c z := by
        -- Any `rNo b c` path `c → z` avoids `{a, b}` (else it reaches `b` in `rNo b c`).
        have hlift : ∀ {w}, rNo b c c w → rNo a b c w := by
          intro w hw
          induction hw with
          | refl => exact Relation.ReflTransGen.refl
          | @tail u v hcu huv ih =>
            refine Relation.ReflTransGen.tail ih ⟨huv.1, huv.2.1, huv.2.2.1, ?_, ?_⟩
            · rintro ⟨_, hv⟩
              rw [hv] at huv
              exact hno_bypass b hb c hc hbc (Relation.ReflTransGen.tail hcu huv)
            · rintro ⟨hu, _⟩
              rw [hu] at hcu
              exact hno_bypass b hb c hc hbc hcu
        exact hlift hcz
      exact Relation.ReflTransGen.head hstep_bc hcz'
    have hbmem : b ∈ Side a b := Finset.mem_filter.mpr ⟨hb, Relation.ReflTransGen.refl⟩
    calc (Side b c).card
        ≤ ((Side a b).erase b).card := Finset.card_le_card hsub
      _ < (Side a b).card := Finset.card_erase_lt_of_mem hbmem
  -- Find a centroid `c ∈ K` with `(Side c w).card ≤ m` for every neighbor `w ∈ K` of `c`.
  let Heavy : Finset ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) :=
    (K ×ˢ K).filter fun e => Γ.bipAdj e.1 e.2 = true ∧ m < (Side e.1 e.2).card
  have hex_centroid : ∃ c ∈ K, ∀ w ∈ K, Γ.bipAdj c w = true → (Side c w).card ≤ m := by
    by_cases hH : Heavy.Nonempty
    · obtain ⟨e, heH, hmin⟩ := Heavy.exists_min_image (fun e => (Side e.1 e.2).card) hH
      obtain ⟨heKK, headj, hegt⟩ := Finset.mem_filter.mp heH
      obtain ⟨he1, he2⟩ := Finset.mem_product.mp heKK
      refine ⟨e.2, he2, fun w hw hbw => ?_⟩
      by_contra hgt
      push Not at hgt
      by_cases hwa : w = e.1
      · subst hwa
        have hsum := hSide_sum_le e.1 he1 e.2 he2 headj
        omega
      · have hwH : (e.2, w) ∈ Heavy := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨he2, hw⟩, hbw, hgt⟩
        have hle : (Side e.1 e.2).card ≤ (Side e.2 w).card := hmin (e.2, w) hwH
        have hlt := hSide_strict e.1 he1 e.2 he2 w hw headj hbw hwa
        omega
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      refine ⟨v, hv, fun w hw hvw => ?_⟩
      by_contra hgt; push Not at hgt
      exact hH ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hvw, hgt⟩⟩
  obtain ⟨c, hcK, hcent⟩ := hex_centroid
  -- Show `Q ∪ {c}` is a balanced separator of size `≤ k`, contradicting `IsWellConnected Γ k`.
  let Q' : Finset (Fin m ⊕ Fin m) := insert c Q
  have hQ'sep : IsBalancedSeparator Γ Q' := by
    intro z hz
    have hzQ : z ∈ Qᶜ := Finset.mem_compl.mpr fun h =>
      Finset.mem_compl.mp hz (Finset.mem_insert_of_mem h)
    have hzc : z ≠ c := fun h => Finset.mem_compl.mp hz (h ▸ Finset.mem_insert_self c Q)
    by_cases hzK : z ∈ K
    · -- `z ∈ K \ {c}`: take a `Nodup` path `c → z` in `K`; its first step is a neighbor `w`.
      obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ :=
        exists_nodup_path_of_reflTransGen (hKconn c hcK z hzK)
      have hlen2 : 2 ≤ p.length := by
        have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
        by_contra hlt
        have hlen1 : p.length = 1 := by omega
        have h0 : p[0] = c := by simpa [List.head_eq_getElem_zero] using hhead
        have h1 : p[0] = z := by simpa [List.getLast_eq_getElem, hlen1] using hlast
        exact hzc (h1.symm.trans h0)
      let w := p[1]'(by omega)
      have h0 : p[0]'(by omega) = c := by simpa [List.head_eq_getElem_zero] using hhead
      have hcw_step := hadj 0 (by omega)
      rw [h0] at hcw_step
      have hwK : w ∈ K := hcw_step.2.1
      have hcw_adj : Γ.bipAdj c w = true := hcw_step.2.2
      -- `z ∈ Side c w`, because `p[1..]` avoids `c` (by `p.Nodup`).
      have hz_side : rNo c w w z := by
        have hwalk : ∀ j : ℕ, (hj : j + 1 < p.length) → rNo c w w (p[j + 1]'hj) := by
          intro j
          induction j with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ j ih =>
            intro hj
            have hstep := hadj (j + 1) hj
            have hne1 : p[j + 1]'(by omega) ≠ c := by
              rw [← h0]; exact fun heq => by
                have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
            have hne2 : p[j + 2]'hj ≠ c := by
              rw [← h0]; exact fun heq => by
                have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
            exact Relation.ReflTransGen.tail (ih (by omega))
              ⟨hstep.1, hstep.2.1, hstep.2.2, fun h => hne1 h.1, fun h => hne2 h.2⟩
        have hlast_idx : p[p.length - 1]'(by omega) = z := by
          simpa [List.getLast_eq_getElem] using hlast
        have := hwalk (p.length - 2) (by omega)
        simpa [show p.length - 2 + 1 = p.length - 1 by omega, hlast_idx] using this
      -- Any vertex reachable from `z` in `Q'ᶜ` stays in `K` and avoids `c`, so lies in `Side c w`.
      have hcomp_sub : (Q'ᶜ.filter fun y => Γ.ReachableIn Q'ᶜ z y) ⊆ Side c w := by
        intro y hy
        obtain ⟨hyQ', hzy⟩ := Finset.mem_filter.mp hy
        have hlift : ∀ {u}, Γ.ReachableIn Q'ᶜ z u → u ∈ K ∧ rNo c w z u := by
          intro u hzu
          induction hzu with
          | refl => exact ⟨hzK, Relation.ReflTransGen.refl⟩
          | @tail a b hza hab ih =>
            have haQ : a ∈ Qᶜ := Finset.mem_compl.mpr fun h =>
              Finset.mem_compl.mp hab.1 (Finset.mem_insert_of_mem h)
            have hbQ : b ∈ Qᶜ := Finset.mem_compl.mpr fun h =>
              Finset.mem_compl.mp hab.2.1 (Finset.mem_insert_of_mem h)
            have haK : a ∈ K := ih.1
            have hbK : b ∈ K := Finset.mem_filter.mpr ⟨hbQ,
              Γ.reachableIn_trans Qᶜ (Finset.mem_filter.mp haK).2
                (Relation.ReflTransGen.single ⟨haQ, hbQ, hab.2.2⟩)⟩
            have hac : a ≠ c := fun h => Finset.mem_compl.mp hab.1 (h ▸ Finset.mem_insert_self c Q)
            have hbc : b ≠ c := fun h =>
              Finset.mem_compl.mp hab.2.1 (h ▸ Finset.mem_insert_self c Q)
            exact ⟨hbK, Relation.ReflTransGen.tail ih.2
              ⟨haK, hbK, hab.2.2, fun h => hac h.1, fun h => hbc h.2⟩⟩
        have ⟨hyK, hzy_no⟩ := hlift hzy
        exact Finset.mem_filter.mpr ⟨hyK, Relation.ReflTransGen.trans hz_side hzy_no⟩
      exact (Finset.card_le_card hcomp_sub).trans (hcent w hwK hcw_adj)
    · -- `z ∉ K`: its component in `Q'ᶜ` is disjoint from `K`, so size `≤ 2m - |K| < m`.
      have hdisj : Disjoint (Q'ᶜ.filter fun y => Γ.ReachableIn Q'ᶜ z y) K := by
        rw [Finset.disjoint_left]
        intro y hy hyK
        have hzy : Γ.ReachableIn Qᶜ z y := by
          have hliftQ : ∀ w, Γ.ReachableIn Q'ᶜ z w → Γ.ReachableIn Qᶜ z w := by
            intro w h0
            induction h0 with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hs ih =>
              exact Relation.ReflTransGen.tail ih
                ⟨Finset.mem_compl.mpr fun h =>
                  Finset.mem_compl.mp hs.1 (Finset.mem_insert_of_mem h),
                 Finset.mem_compl.mpr fun h =>
                  Finset.mem_compl.mp hs.2.1 (Finset.mem_insert_of_mem h),
                 hs.2.2⟩
          exact hliftQ y (Finset.mem_filter.mp hy).2
        have hxz : Γ.ReachableIn Qᶜ x₀ z :=
          Γ.reachableIn_trans Qᶜ (Finset.mem_filter.mp hyK).2 (Γ.reachableIn_symm Qᶜ hzy)
        exact hzK (Finset.mem_filter.mpr ⟨hzQ, hxz⟩)
      have htot : (Q'ᶜ.filter fun y => Γ.ReachableIn Q'ᶜ z y).card + K.card ≤ 2 * m := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc ((Q'ᶜ.filter fun y => Γ.ReachableIn Q'ᶜ z y) ∪ K).card
            ≤ (Finset.univ : Finset (Fin m ⊕ Fin m)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 2 * m := by simp [two_mul]
      omega
  have hgt := hwc Q' hQ'sep
  have hQ'le : Q'.card ≤ Q.card + 1 := Finset.card_insert_le c Q
  omega

/-! ### Part 3: Block Permutations and Cycle Automorphisms of `Γ̂` -/

/-- Base vertex in `Γ` (`Fin m ⊕ Fin m`) corresponding to a left (`X`) vertex of `Γ̂`:
inner vertices `inl (u, s)` belong to `Sum.inl u` and outer vertices `inr (v, j, b)` belong to
`Sum.inr v`. -/
@[expose] def baseVertexX {m : ℕ} : CfiV m → Fin m ⊕ Fin m
  | Sum.inl (u, _) => Sum.inl u
  | Sum.inr (v, _, _) => Sum.inr v

/-- Base vertex in `Γ` (`Fin m ⊕ Fin m`) corresponding to a right (`Y`) vertex of `Γ̂`:
inner vertices `inl (v, s)` belong to `Sum.inr v` and outer vertices `inr (u, j, b)` belong to
`Sum.inl u`. -/
@[expose] def baseVertexY {m : ℕ} : CfiV m → Fin m ⊕ Fin m
  | Sum.inl (v, _) => Sum.inr v
  | Sum.inr (u, _, _) => Sum.inl u

/-- Base vertex in `Γ` corresponding to a vertex of `CfiV m ⊕ CfiV m` (row or column of `Γ̂`). -/
@[expose] def baseVertex {m : ℕ} : CfiV m ⊕ CfiV m → Fin m ⊕ Fin m
  | Sum.inl x => baseVertexX x
  | Sum.inr y => baseVertexY y

/-- Block-diagonal permutation of `CfiV m` acting by `σI w` on the `w`-th inner block `Fin 4`
and by `σO w` on the `w`-th outer block `Fin 3 × Bool`. -/
@[expose] def blockPermCfiV {m : ℕ}
    (σI : Fin m → Perm (Fin 4)) (σO : Fin m → Perm (Fin 3 × Bool)) : Perm (CfiV m) where
  toFun
    | Sum.inl (w, s) => Sum.inl (w, σI w s)
    | Sum.inr (w, o) => Sum.inr (w, σO w o)
  invFun
    | Sum.inl (w, s) => Sum.inl (w, (σI w)⁻¹ s)
    | Sum.inr (w, o) => Sum.inr (w, (σO w)⁻¹ o)
  left_inv := by
    rintro (⟨w, s⟩ | ⟨w, o⟩)
    · exact congrArg (fun t => Sum.inl (w, t)) ((σI w).symm_apply_apply s)
    · exact congrArg (fun t => Sum.inr (w, t)) ((σO w).symm_apply_apply o)
  right_inv := by
    rintro (⟨w, s⟩ | ⟨w, o⟩)
    · exact congrArg (fun t => Sum.inl (w, t)) ((σI w).apply_symm_apply s)
    · exact congrArg (fun t => Sum.inr (w, t)) ((σO w).apply_symm_apply o)

private def liftInnerBlock {m : ℕ} (w₀ : Fin m) (σ : Perm (Fin 4)) : Perm (CfiV m) :=
  blockPermCfiV (fun w => if w = w₀ then σ else 1) (fun _ => 1)

private def liftOuterBlock {m : ℕ} (w₀ : Fin m) (τ : Perm (Fin 3 × Bool)) : Perm (CfiV m) :=
  blockPermCfiV (fun _ => 1) (fun w => if w = w₀ then τ else 1)

private lemma sign_liftInnerBlock {m : ℕ} (w₀ : Fin m) (σ : Perm (Fin 4)) :
    Perm.sign (liftInnerBlock w₀ σ) = Perm.sign σ := by
  classical
  let f : Fin 4 ↪ CfiV m :=
    ⟨fun s => Sum.inl (w₀, s), fun _ _ h => by injection h with h; exact (Prod.mk.inj h).2⟩
  have heq : liftInnerBlock w₀ σ = Perm.extendDomain σ (Equiv.ofInjective f f.injective) := by
    ext x
    rcases x with ⟨w, s⟩ | ⟨w, o⟩
    · by_cases hw : w = w₀
      · subst hw
        have h1 : (Equiv.ofInjective f f.injective s : CfiV m) = Sum.inl (w, s) := rfl
        rw [← h1, Perm.extendDomain_apply_image σ (Equiv.ofInjective f f.injective) s]
        change Sum.inl (w, (if w = w then σ else 1) s) = Sum.inl (w, σ s)
        simp
      · have hnot : Sum.inl (w, s) ∉ Set.range f := by
          rintro ⟨s', hs'⟩; exact hw (Prod.mk.inj (Sum.inl.inj hs')).1.symm
        rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
        simp [liftInnerBlock, blockPermCfiV, hw]
    · have hnot : Sum.inr (w, o) ∉ Set.range f := by rintro ⟨s', hs'⟩; exact Sum.inl_ne_inr hs'
      rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
      simp [liftInnerBlock, blockPermCfiV]
  rw [heq, Perm.sign_extendDomain]

private lemma sign_liftOuterBlock {m : ℕ} (w₀ : Fin m) (τ : Perm (Fin 3 × Bool)) :
    Perm.sign (liftOuterBlock w₀ τ) = Perm.sign τ := by
  classical
  let f : Fin 3 × Bool ↪ CfiV m :=
    ⟨fun o => Sum.inr (w₀, o), fun _ _ h => by injection h with h; exact (Prod.mk.inj h).2⟩
  have heq : liftOuterBlock w₀ τ = Perm.extendDomain τ (Equiv.ofInjective f f.injective) := by
    ext x
    rcases x with ⟨w, s⟩ | ⟨w, o⟩
    · have hnot : Sum.inl (w, s) ∉ Set.range f := by rintro ⟨o', ho'⟩; exact Sum.inr_ne_inl ho'
      rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
      simp [liftOuterBlock, blockPermCfiV]
    · by_cases hw : w = w₀
      · subst hw
        have h1 : (Equiv.ofInjective f f.injective o : CfiV m) = Sum.inr (w, o) := rfl
        rw [← h1, Perm.extendDomain_apply_image τ (Equiv.ofInjective f f.injective) o]
        change Sum.inr (w, (if w = w then τ else 1) o) = Sum.inr (w, τ o)
        simp
      · have hnot : Sum.inr (w, o) ∉ Set.range f := by
          rintro ⟨o', ho'⟩; exact hw (Prod.mk.inj (Sum.inr.inj ho')).1.symm
        rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
        simp [liftOuterBlock, blockPermCfiV, hw]
  rw [heq, Perm.sign_extendDomain]

/-- If every inner block permutation and every outer block permutation is even, then
`blockPermCfiV σI σO` is even. -/
theorem sign_blockPermCfiV {m : ℕ}
    (σI : Fin m → Perm (Fin 4)) (σO : Fin m → Perm (Fin 3 × Bool))
    (hI : ∀ w, Perm.sign (σI w) = 1) (hO : ∀ w, Perm.sign (σO w) = 1) :
    Perm.sign (blockPermCfiV σI σO) = 1 := by
  classical
  have hprod : ∀ S : Finset (Fin m),
      Perm.sign (blockPermCfiV (fun w => if w ∈ S then σI w else 1)
        (fun w => if w ∈ S then σO w else 1)) = 1 := fun S => by
    induction S using Finset.induction with
    | empty =>
      have h1 : blockPermCfiV (fun _ : Fin m => (1 : Perm (Fin 4)))
          (fun _ : Fin m => (1 : Perm (Fin 3 × Bool))) = 1 := by
        ext (⟨w, s⟩ | ⟨w, o⟩) <;> rfl
      simpa using (congrArg Perm.sign h1).trans (map_one Perm.sign)
    | @insert w₀ s hw₀ ih =>
      have hmul : blockPermCfiV (fun w => if w ∈ insert w₀ s then σI w else 1)
          (fun w => if w ∈ insert w₀ s then σO w else 1) =
          liftInnerBlock w₀ (σI w₀) * liftOuterBlock w₀ (σO w₀) *
          blockPermCfiV (fun w => if w ∈ s then σI w else 1)
            (fun w => if w ∈ s then σO w else 1) := by
        ext (⟨w, a⟩ | ⟨w, o⟩)
        · simp only [Perm.mul_apply, liftInnerBlock, liftOuterBlock, blockPermCfiV,
            Finset.mem_insert]
          by_cases hw : w = w₀
          · subst hw; simp [hw₀]
          · simp [hw]
        · simp only [Perm.mul_apply, liftInnerBlock, liftOuterBlock, blockPermCfiV,
            Finset.mem_insert]
          by_cases hw : w = w₀
          · subst hw; simp [hw₀]
          · simp [hw]
      rw [hmul, map_mul, map_mul, sign_liftInnerBlock, sign_liftOuterBlock, hI w₀, hO w₀, ih]
      simp
  simpa using hprod Finset.univ

/-- Any simple cycle `C` in `Γ \ Q` yields an even automorphism `(βX, βY)` of `Γ̂` that fixes
every vertex with base vertex outside `C.verts` and swaps the two outer copies `(u, ju, false)`
and `(u, ju, true)` on every cycle edge `{u, v}`. -/
theorem exists_cycleAut {m : ℕ} (Γ : CubicBipartiteGraph m) {Q : Finset (Fin m ⊕ Fin m)}
    (C : SimpleCycle Γ Q) :
    ∃ (βX βY : Perm (CfiV m)),
      Perm.sign βX = 1 ∧ Perm.sign βY = 1 ∧
      (∀ x y : CfiV m, cfiAdj Γ (βX x) (βY y) = cfiAdj Γ x y) ∧
      (∀ x : CfiV m, baseVertexX x ∉ C.verts → βX x = x) ∧
      (∀ y : CfiV m, baseVertexY y ∉ C.verts → βY y = y) ∧
      (∀ (i : Fin C.verts.length) (u v : Fin m),
        C.verts[i.val] = Sum.inl u →
        C.verts[(i.val + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.length_ge; omega)) =
          Sum.inr v →
        ∀ (huv : Γ.adj u v = true) (b : Bool),
          βY (Sum.inr (u, Γ.leftSlot u v huv, b)) = Sum.inr (u, Γ.leftSlot u v huv, !b)) := by
  classical
  have hlen : 3 ≤ C.verts.length := C.length_ge
  have hpos : 0 < C.verts.length := by omega
  let prevIdx (i : Fin C.verts.length) : Fin C.verts.length :=
    ⟨(i.val + C.verts.length - 1) % C.verts.length, Nat.mod_lt _ hpos⟩
  let nextIdx (i : Fin C.verts.length) : Fin C.verts.length :=
    ⟨(i.val + 1) % C.verts.length, Nat.mod_lt _ hpos⟩
  have hnext_prev : ∀ i : Fin C.verts.length, nextIdx (prevIdx i) = i := by
    intro ⟨i, hi⟩
    apply Fin.ext
    simp only [nextIdx, prevIdx]
    by_cases hi0 : i = 0
    · subst hi0; simp [Nat.mod_eq_of_lt (by omega : C.verts.length - 1 < C.verts.length),
        show C.verts.length - 1 + 1 = C.verts.length by omega]
    · have h1 : i + C.verts.length - 1 = (i - 1) + C.verts.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < C.verts.length),
        show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  have hprev_next : ∀ i : Fin C.verts.length, prevIdx (nextIdx i) = i := by
    intro ⟨i, hi⟩
    apply Fin.ext
    simp only [nextIdx, prevIdx]
    by_cases hil : i + 1 = C.verts.length
    · rw [hil, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < C.verts.length),
        show i + 1 + C.verts.length - 1 = i + C.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hprev_ne_next : ∀ i : Fin C.verts.length, prevIdx i ≠ nextIdx i := by
    intro ⟨i, hi⟩ h
    have hv := congrArg Fin.val h
    simp only [prevIdx, nextIdx] at hv
    have hmod : (i + C.verts.length - 1) % C.verts.length = (i + 1) % C.verts.length := hv
    have hlt1 : ∀ x, x < C.verts.length → x % C.verts.length = x := fun _ => Nat.mod_eq_of_lt
    by_cases hi0 : i = 0
    · subst hi0
      rw [zero_add, zero_add, hlt1 (C.verts.length - 1) (by omega), hlt1 1 (by omega)] at hmod
      omega
    · by_cases hil : i + 1 = C.verts.length
      · rw [hil, Nat.mod_self, show i + C.verts.length - 1 = (i - 1) + C.verts.length by omega,
          Nat.add_mod_right, hlt1 (i - 1) (by omega)] at hmod; omega
      · rw [show i + C.verts.length - 1 = (i - 1) + C.verts.length by omega,
          Nat.add_mod_right, hlt1 (i - 1) (by omega), hlt1 (i + 1) (by omega)] at hmod; omega
  have hadj_prev : ∀ i : Fin C.verts.length,
      Γ.bipAdj (C.verts[i.val]) (C.verts[(prevIdx i).val]) = true := by
    intro i
    rw [Γ.bipAdj_symm]
    have h := C.adj_next (prevIdx i)
    have hnp : ((prevIdx i).val + 1) % C.verts.length = i.val := congrArg Fin.val (hnext_prev i)
    simpa [hnp] using h
  have hadj_next : ∀ i : Fin C.verts.length,
      Γ.bipAdj (C.verts[i.val]) (C.verts[(nextIdx i).val]) = true := fun i => C.adj_next i
  -- For each `u : Fin m` with `Sum.inl u ∈ C.verts`, extract its two distinct cycle neighbor slots.
  have hLslots : ∀ u : Fin m, (h : Sum.inl u ∈ C.verts) →
      ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
        ∀ v : Fin m, ∀ huv : Γ.adj u v = true,
          (Γ.leftSlot u v huv = j₁ ∨ Γ.leftSlot u v huv = j₂) ↔
            ∃ i : Fin C.verts.length, C.verts[i.val] = Sum.inl u ∧
              (C.verts[(prevIdx i).val] = Sum.inr v ∨ C.verts[(nextIdx i).val] = Sum.inr v) := by
    intro u hu
    obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu
    let i : Fin C.verts.length := ⟨k, hk⟩
    have hprev_adj := hadj_prev i
    have hnext_adj := hadj_next i
    rw [show C.verts[i.val] = Sum.inl u from hku] at hprev_adj hnext_adj
    rcases hp : C.verts[(prevIdx i).val] with u1 | v1
    · rw [hp] at hprev_adj; simp at hprev_adj
    rcases hn : C.verts[(nextIdx i).val] with u2 | v2
    · rw [hn] at hnext_adj; simp at hnext_adj
    rw [hp] at hprev_adj; rw [hn] at hnext_adj
    have hv1 : Γ.adj u v1 = true := by simpa using hprev_adj
    have hv2 : Γ.adj u v2 = true := by simpa using hnext_adj
    have hne_v : v1 ≠ v2 := fun h =>
      hprev_ne_next i (Fin.ext ((List.Nodup.getElem_inj_iff C.nodup).mp (by rw [hp, hn, h])))
    let j₁ := Γ.leftSlot u v1 hv1
    let j₂ := Γ.leftSlot u v2 hv2
    have hne_j : j₁ ≠ j₂ := fun h => hne_v (by
      rw [← Γ.leftNbr_leftSlot hv1, ← Γ.leftNbr_leftSlot hv2]
      exact congrArg (Γ.leftNbr u) h)
    refine ⟨j₁, j₂, hne_j, fun v huv => ⟨fun hslot => ⟨i, hku, ?_⟩, ?_⟩⟩
    · rcases hslot with h1 | h2
      · left; rw [hp]; congr 1
        rw [← Γ.leftNbr_leftSlot huv, h1, Γ.leftNbr_leftSlot hv1]
      · right; rw [hn]; congr 1
        rw [← Γ.leftNbr_leftSlot huv, h2, Γ.leftNbr_leftSlot hv2]
    · rintro ⟨i', hi', hpn⟩
      have hi_eq : i' = i := Fin.ext ((List.Nodup.getElem_inj_iff C.nodup).mp (hi'.trans hku.symm))
      subst hi_eq
      rcases hpn with h1 | h2
      · left; have : v1 = v := Sum.inr.inj (hp.symm.trans h1); subst this; rfl
      · right; have : v2 = v := Sum.inr.inj (hn.symm.trans h2); subst this; rfl
  -- Symmetric slot extraction for `v : Fin m` with `Sum.inr v ∈ C.verts`.
  have hRslots : ∀ v : Fin m, (h : Sum.inr v ∈ C.verts) →
      ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
        ∀ u : Fin m, ∀ huv : Γ.adj u v = true,
          (Γ.rightSlot u v huv = j₁ ∨ Γ.rightSlot u v huv = j₂) ↔
            ∃ i : Fin C.verts.length, C.verts[i.val] = Sum.inr v ∧
              (C.verts[(prevIdx i).val] = Sum.inl u ∨ C.verts[(nextIdx i).val] = Sum.inl u) := by
    intro v hv
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
    let i : Fin C.verts.length := ⟨k, hk⟩
    have hprev_adj := hadj_prev i
    have hnext_adj := hadj_next i
    rw [show C.verts[i.val] = Sum.inr v from hkv] at hprev_adj hnext_adj
    rcases hp : C.verts[(prevIdx i).val] with u1 | v1
    · rcases hn : C.verts[(nextIdx i).val] with u2 | v2
      · rw [hp] at hprev_adj; rw [hn] at hnext_adj
        have hu1 : Γ.adj u1 v = true := by simpa using hprev_adj
        have hu2 : Γ.adj u2 v = true := by simpa using hnext_adj
        have hne_u : u1 ≠ u2 := fun h => hprev_ne_next i
          (Fin.ext ((List.Nodup.getElem_inj_iff C.nodup).mp (by rw [hp, hn, h])))
        let j₁ := Γ.rightSlot u1 v hu1
        let j₂ := Γ.rightSlot u2 v hu2
        have hne_j : j₁ ≠ j₂ := fun h => hne_u (by
          rw [← Γ.rightNbr_rightSlot hu1, ← Γ.rightNbr_rightSlot hu2]
          exact congrArg (Γ.rightNbr v) h)
        refine ⟨j₁, j₂, hne_j, fun u huv => ⟨fun hslot => ⟨i, hkv, ?_⟩, ?_⟩⟩
        · rcases hslot with h1 | h2
          · left; rw [hp]; congr 1
            rw [← Γ.rightNbr_rightSlot huv, h1, Γ.rightNbr_rightSlot hu1]
          · right; rw [hn]; congr 1
            rw [← Γ.rightNbr_rightSlot huv, h2, Γ.rightNbr_rightSlot hu2]
        · rintro ⟨i', hi', hpn⟩
          have hi_eq : i' = i :=
            Fin.ext ((List.Nodup.getElem_inj_iff C.nodup).mp (hi'.trans hkv.symm))
          subst hi_eq
          rcases hpn with h1 | h2
          · left; have : u1 = u := Sum.inl.inj (hp.symm.trans h1); subst this; rfl
          · right; have : u2 = u := Sum.inl.inj (hn.symm.trans h2); subst this; rfl
      · rw [hn] at hnext_adj; simp at hnext_adj
    · rw [hp] at hprev_adj; simp at hprev_adj
  -- Build `(βX, βY)` via `blockPermCfiV`.
  let σIX : Fin m → Perm (Fin 4) := fun u =>
    if hu : Sum.inl u ∈ C.verts then
      gadgetFlipInner (hLslots u hu).choose (hLslots u hu).choose_spec.choose
    else 1
  let σOX : Fin m → Perm (Fin 3 × Bool) := fun v =>
    if hv : Sum.inr v ∈ C.verts then
      gadgetFlipOuter (hRslots v hv).choose (hRslots v hv).choose_spec.choose
    else 1
  let σIY : Fin m → Perm (Fin 4) := fun v =>
    if hv : Sum.inr v ∈ C.verts then
      gadgetFlipInner (hRslots v hv).choose (hRslots v hv).choose_spec.choose
    else 1
  let σOY : Fin m → Perm (Fin 3 × Bool) := fun u =>
    if hu : Sum.inl u ∈ C.verts then
      gadgetFlipOuter (hLslots u hu).choose (hLslots u hu).choose_spec.choose
    else 1
  let βX := blockPermCfiV σIX σOX
  let βY := blockPermCfiV σIY σOY
  have hsignX : Perm.sign βX = 1 := sign_blockPermCfiV σIX σOX
    (fun u => by
      dsimp only [σIX]; split_ifs with hu
      · exact sign_gadgetFlipInner _ _
      · simp)
    (fun v => by
      dsimp only [σOX]; split_ifs with hv
      · exact sign_gadgetFlipOuter (hRslots v hv).choose_spec.choose_spec.1
      · simp)
  have hsignY : Perm.sign βY = 1 := sign_blockPermCfiV σIY σOY
    (fun v => by
      dsimp only [σIY]; split_ifs with hv
      · exact sign_gadgetFlipInner _ _
      · simp)
    (fun u => by
      dsimp only [σOY]; split_ifs with hu
      · exact sign_gadgetFlipOuter (hLslots u hu).choose_spec.choose_spec.1
      · simp)
  -- Helper: edge `(u, v)` is in `C` from `u`'s side iff it is in `C` from `v`'s side.
  have hedge_symm : ∀ (u v : Fin m),
      (∃ i : Fin C.verts.length, C.verts[i.val] = Sum.inl u ∧
        (C.verts[(prevIdx i).val] = Sum.inr v ∨ C.verts[(nextIdx i).val] = Sum.inr v)) ↔
      (∃ j : Fin C.verts.length, C.verts[j.val] = Sum.inr v ∧
        (C.verts[(prevIdx j).val] = Sum.inl u ∨ C.verts[(nextIdx j).val] = Sum.inl u)) := by
    intro u v
    constructor
    · rintro ⟨i, hi, hp | hn⟩
      · exact ⟨prevIdx i, hp, Or.inr (by rw [hnext_prev]; exact hi)⟩
      · exact ⟨nextIdx i, hn, Or.inl (by rw [hprev_next]; exact hi)⟩
    · rintro ⟨j, hj, hp | hn⟩
      · exact ⟨prevIdx j, hp, Or.inr (by rw [hnext_prev]; exact hj)⟩
      · exact ⟨nextIdx j, hn, Or.inl (by rw [hprev_next]; exact hj)⟩
  refine ⟨βX, βY, hsignX, hsignY, ?_, ?_, ?_, ?_⟩
  · intro x y
    rcases x with ⟨u, s⟩ | ⟨v, jv, bv⟩ <;> rcases y with ⟨v', s'⟩ | ⟨u', ju, bu⟩
    · rfl
    · simp only [βX, βY, blockPermCfiV, Equiv.coe_fn_mk, cfiAdj_inl_inr]
      by_cases hu : u = u'
      · subst hu
        simp only [beq_self_eq_true, Bool.true_and, σIX, σOY]
        split_ifs with hmem
        · exact gadgetAdj_flip (hLslots u hmem).choose_spec.choose_spec.1 s (ju, bu)
        · rfl
      · have hbeq : (u == u') = false := beq_false_of_ne hu
        simp [hbeq]
    · simp only [βX, βY, blockPermCfiV, Equiv.coe_fn_mk, cfiAdj_inr_inl]
      by_cases hv : v = v'
      · subst hv
        simp only [beq_self_eq_true, Bool.true_and, σOX, σIY]
        split_ifs with hmem
        · exact gadgetAdj_flip (hRslots v hmem).choose_spec.choose_spec.1 s' (jv, bv)
        · rfl
      · have hbeq : (v == v') = false := beq_false_of_ne hv
        simp [hbeq]
    · simp only [βX, βY, blockPermCfiV, Equiv.coe_fn_mk]
      -- Both `σOX v` and `σOY u'` preserve slot index `jv`, `ju`.
      have hOX_fst : (σOX v (jv, bv)).1 = jv := by
        dsimp only [σOX]; split_ifs <;> rfl
      have hOY_fst : (σOY u' (ju, bu)).1 = ju := by
        dsimp only [σOY]; split_ifs <;> rfl
      rcases hox : σOX v (jv, bv) with ⟨jv', bv'⟩
      rcases hoy : σOY u' (ju, bu) with ⟨ju', bu'⟩
      have hjv : jv' = jv := by rw [← hOX_fst, hox]
      have hju : ju' = ju := by rw [← hOY_fst, hoy]
      subst jv' ju'
      simp only [cfiAdj_inr_inr]
      by_cases h1 : Γ.rightNbr v jv = u' ∧ Γ.leftNbr u' ju = v
      · obtain ⟨hrn, hln⟩ := h1
        have huv : Γ.adj u' v = true := by rw [← hln]; exact Γ.adj_leftNbr u' ju
        have hju_eq : ju = Γ.leftSlot u' v huv :=
          (Γ.leftNbr u').injective (by rw [hln, Γ.leftNbr_leftSlot])
        have hjv_eq : jv = Γ.rightSlot u' v huv :=
          (Γ.rightNbr v).injective (by rw [hrn, Γ.rightNbr_rightSlot])
        have hflipL : (bu' = !bu) ↔
            ∃ i : Fin C.verts.length, C.verts[i.val] = Sum.inl u' ∧
              (C.verts[(prevIdx i).val] = Sum.inr v ∨ C.verts[(nextIdx i).val] = Sum.inr v) := by
          dsimp only [σOY] at hoy
          by_cases hmem : Sum.inl u' ∈ C.verts
          · simp only [hmem, ↓reduceDIte, gadgetFlipOuter_apply, Prod.mk.injEq] at hoy
            have hbu' := hoy.2
            rw [← hbu', hju_eq]
            have hiff := (hLslots u' hmem).choose_spec.choose_spec.2 v huv
            rw [← hiff]
            by_cases hc : Γ.leftSlot u' v huv = (hLslots u' hmem).choose ∨
                Γ.leftSlot u' v huv = (hLslots u' hmem).choose_spec.choose
            · simp [hc]
            · simp [hc]
          · simp only [hmem, ↓reduceDIte, Perm.one_apply, Prod.mk.injEq] at hoy
            rw [← hoy.2]
            constructor
            · intro h; cases bu <;> simp at h
            · rintro ⟨i, hi, _⟩; exact absurd (hi ▸ List.getElem_mem i.isLt) hmem
        have hflipR : (bv' = !bv) ↔
            ∃ j : Fin C.verts.length, C.verts[j.val] = Sum.inr v ∧
              (C.verts[(prevIdx j).val] = Sum.inl u' ∨ C.verts[(nextIdx j).val] = Sum.inl u') := by
          dsimp only [σOX] at hox
          by_cases hmem : Sum.inr v ∈ C.verts
          · simp only [hmem, ↓reduceDIte, gadgetFlipOuter_apply, Prod.mk.injEq] at hox
            have hbv' := hox.2
            rw [← hbv', hjv_eq]
            have hiff := (hRslots v hmem).choose_spec.choose_spec.2 u' huv
            rw [← hiff]
            by_cases hc : Γ.rightSlot u' v huv = (hRslots v hmem).choose ∨
                Γ.rightSlot u' v huv = (hRslots v hmem).choose_spec.choose
            · simp [hc]
            · simp [hc]
          · simp only [hmem, ↓reduceDIte, Perm.one_apply, Prod.mk.injEq] at hox
            rw [← hox.2]
            constructor
            · intro h; cases bv <;> simp at h
            · rintro ⟨j, hj, _⟩; exact absurd (hj ▸ List.getElem_mem j.isLt) hmem
        have hsame : (bv' = !bv) ↔ (bu' = !bu) :=
          hflipR.trans ((hedge_symm u' v).symm.trans hflipL.symm)
        have hbv_cases : bv' = bv ∨ bv' = !bv := by cases bv' <;> cases bv <;> decide
        have hbu_cases : bu' = bu ∨ bu' = !bu := by cases bu' <;> cases bu <;> decide
        have hbeq : (bv' == bu') = (bv == bu) := by
          by_cases hfl : bv' = !bv
          · have hfl' : bu' = !bu := hsame.mp hfl
            rw [hfl, hfl']; cases bv <;> cases bu <;> decide
          · have hfl' : ¬ (bu' = !bu) := fun h => hfl (hsame.mpr h)
            have hb1 : bv' = bv := hbv_cases.resolve_right hfl
            have hb2 : bu' = bu := hbu_cases.resolve_right hfl'
            rw [hb1, hb2]
        simp [hbeq]
      · have hfalse : ((Γ.rightNbr v jv == u') && (Γ.leftNbr u' ju == v)) = false := by
          cases hA : (Γ.rightNbr v jv == u') <;> cases hB : (Γ.leftNbr u' ju == v) <;>
            simp_all
        simp [hfalse]
  · intro x hx
    rcases x with ⟨u, s⟩ | ⟨v, o⟩
    · simp only [baseVertexX] at hx
      simp [βX, blockPermCfiV, σIX, hx]
    · simp only [baseVertexX] at hx
      simp [βX, blockPermCfiV, σOX, hx]
  · intro y hy
    rcases y with ⟨v, s⟩ | ⟨u, o⟩
    · simp only [baseVertexY] at hy
      simp [βY, blockPermCfiV, σIY, hy]
    · simp only [baseVertexY] at hy
      simp [βY, blockPermCfiV, σOY, hy]
  · intro i u v hiu hiv huv b
    have hu : Sum.inl u ∈ C.verts := hiu ▸ List.getElem_mem i.isLt
    have hslot : Γ.leftSlot u v huv = (hLslots u hu).choose ∨
        Γ.leftSlot u v huv = (hLslots u hu).choose_spec.choose :=
      ((hLslots u hu).choose_spec.choose_spec.2 v huv).mpr ⟨i, hiu, Or.inr hiv⟩
    simp [βY, blockPermCfiV, σOY, hu, gadgetFlipOuter_apply, hslot]

/-! ### Part 4: Lemma 28 — Duplicator Strategy on `(cfiMatrixFin, cfiMatrixFinTwist)` -/

/-- A fixed column transposition on `CfiV m` (for `1 ≤ m`): swaps the two outer copies
`Sum.inr (0, 0, false)` and `Sum.inr (0, 0, true)`. -/
@[expose] def cfiTwistSwap (m : ℕ) (hm : 1 ≤ m) : Perm (CfiV m) :=
  Equiv.swap (Sum.inr (⟨0, hm⟩, (0 : Fin 3), false)) (Sum.inr (⟨0, hm⟩, (0 : Fin 3), true))

theorem sign_cfiTwistSwap (m : ℕ) (hm : 1 ≤ m) : Perm.sign (cfiTwistSwap m hm) = -1 := by
  refine Perm.sign_swap ?_
  intro h
  have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
  exact Bool.false_ne_true this

/-- The corresponding column transposition on `Fin (10 * m)`. -/
@[expose] def cfiTwistSwapFin (m : ℕ) (hm : 1 ≤ m) : Perm (Fin (10 * m)) :=
  (cfiVEquiv m).symm.trans ((cfiTwistSwap m hm).trans (cfiVEquiv m))

theorem sign_cfiTwistSwapFin (m : ℕ) (hm : 1 ≤ m) : Perm.sign (cfiTwistSwapFin m hm) = -1 := by
  have h : cfiTwistSwapFin m hm = Equiv.permCongr (cfiVEquiv m) (cfiTwistSwap m hm) := rfl
  rw [h, Perm.sign_permCongr, sign_cfiTwistSwap]

/-- The column-swapped CFI biadjacency matrix `N` obtained from `cfiMatrixFin K Γ` by applying
the single odd column transposition `cfiTwistSwapFin m hm`. -/
@[expose] def cfiMatrixFinTwist (K : Type*) [Semiring K] {m : ℕ} (hm : 1 ≤ m)
    (Γ : CubicBipartiteGraph m) : Matrix (Fin (10 * m)) (Fin (10 * m)) K :=
  (cfiMatrixFin K Γ).submatrix id (cfiTwistSwapFin m hm)

theorem det_cfiMatrixFinTwist (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m)
    (Γ : CubicBipartiteGraph m) :
    (cfiMatrixFinTwist K hm Γ).det = -(cfiMatrixFin K Γ).det := by
  rw [cfiMatrixFinTwist, Matrix.det_permute', sign_cfiTwistSwapFin]
  simp

private def conjCfiV {m : ℕ} (σ : Perm (CfiV m)) : Perm (Fin (10 * m)) :=
  Equiv.permCongr (cfiVEquiv m) σ

private lemma conjCfiV_apply {m : ℕ} (σ : Perm (CfiV m)) (i : Fin (10 * m)) :
    conjCfiV σ i = cfiVEquiv m (σ ((cfiVEquiv m).symm i)) := rfl

private lemma sign_conjCfiV {m : ℕ} (σ : Perm (CfiV m)) :
    Perm.sign (conjCfiV σ) = Perm.sign σ := Perm.sign_permCongr _ _

/-- **Lemma 28**: If `Γ : CubicBipartiteGraph m` is `k`-well-connected with `1 ≤ k`, `1 ≤ m`,
and `k + 3 ≤ 10 * m`, then Duplicator has a winning strategy for the
`(Alt_{10m} × Alt_{10m}, k)`-bijection game on `(cfiMatrixFin K Γ, cfiMatrixFinTwist K hm Γ)`. -/
theorem duplicatorStrategy_cfi_det {K : Type*} [Semiring K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k + 3 ≤ 10 * m)
    (Γ : CubicBipartiteGraph m) (hwc : IsWellConnected Γ k) :
    Nonempty (DuplicatorStrategy
      (cosetBijections (matrixAltIndexedSet (10 * m)).G (Equiv.refl _)) k
      (canonicalWin (matrixAltIndexedSet (10 * m))
        (fun ij => cfiMatrixFin K Γ ij.1 ij.2)
        (fun ij => cfiMatrixFinTwist K hm Γ ij.1 ij.2))) := by
  classical
  let e := cfiVEquiv m
  let α : Perm (CfiV m) := cfiTwistSwap m hm
  have hα_sign : Perm.sign α = -1 := sign_cfiTwistSwap m hm
  have hα_sq : ∀ y : CfiV m, α (α y) = y := fun y => Equiv.swap_apply_self _ _ y
  let M : Fin (10 * m) × Fin (10 * m) → K := fun ij => cfiMatrixFin K Γ ij.1 ij.2
  let N : Fin (10 * m) × Fin (10 * m) → K := fun ij => cfiMatrixFinTwist K hm Γ ij.1 ij.2
  -- Map `Fin (10 * m) ⊕ Fin (10 * m)` to `CfiV m ⊕ CfiV m` via `e.symm`.
  let toCfi : Fin (10 * m) ⊕ Fin (10 * m) ≃ CfiV m ⊕ CfiV m := Equiv.sumCongr e.symm e.symm
  -- Helper: given a simple cycle `C` in `Γ \ Q`, extract an edge `(u, v)` on `C`.
  have hex_edge : ∀ {Q : Finset (Fin m ⊕ Fin m)} (C : SimpleCycle Γ Q),
      ∃ (i : Fin C.verts.length) (u v : Fin m) (huv : Γ.adj u v = true),
        C.verts[i.val] = Sum.inl u ∧
        C.verts[(i.val + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.length_ge; omega)) =
          Sum.inr v := by
    intro Q C
    have hpos : 0 < C.verts.length := by have := C.length_ge; omega
    let i0 : Fin C.verts.length := ⟨0, hpos⟩
    have hadj0 := C.adj_next i0
    rcases h0 : C.verts[0] with u | v
    · rcases h1 : C.verts[(0 + 1) % C.verts.length]'(Nat.mod_lt _ hpos) with u' | v'
      · simp only [i0, h0, h1, CubicBipartiteGraph.bipAdj_inl_inl] at hadj0
        exact absurd hadj0 (by decide)
      · have huv : Γ.adj u v' = true := by
          simpa [i0, h0, h1] using hadj0
        exact ⟨i0, u, v', huv, h0, h1⟩
    · -- `C.verts[0] = Sum.inr v`, so `C.verts[1] = Sum.inl u` and `C.verts[2] = Sum.inr v'`.
      have h1lt : 1 < C.verts.length := by have := C.length_ge; omega
      have hmod1 : (0 + 1) % C.verts.length = 1 := Nat.mod_eq_of_lt h1lt
      rcases h1 : C.verts[1] with u | v'
      · let i1 : Fin C.verts.length := ⟨1, h1lt⟩
        have hadj1 := C.adj_next i1
        rcases h2 : C.verts[(1 + 1) % C.verts.length]'(Nat.mod_lt _ hpos) with u2 | v2
        · simp only [i1, h1, h2, CubicBipartiteGraph.bipAdj_inl_inl] at hadj1
          exact absurd hadj1 (by decide)
        · have huv : Γ.adj u v2 = true := by
            simpa [i1, h1, h2] using hadj1
          exact ⟨i1, u, v2, huv, h1, h2⟩
      · simp only [i0, h0, hmod1, h1, CubicBipartiteGraph.bipAdj_inr_inr] at hadj0
        exact absurd hadj0 (by decide)
  -- Helper: build `π ∈ (matrixAltIndexedSet (10 * m)).G` from `(πX, πY)` and an edge `(u, v)`.
  let mkBij (πX πY : Perm (CfiV m)) (u : Fin m) (ju : Fin 3) :
      Perm (Fin (10 * m) ⊕ Fin (10 * m)) :=
    let y₀ : CfiV m := Sum.inr (u, ju, false)
    let y₁ : CfiV m := Sum.inr (u, ju, true)
    sumPermHom (10 * m) (conjCfiV πX, conjCfiV (α * πY * Equiv.swap y₀ y₁))
  have hmkBij_mem : ∀ (πX πY : Perm (CfiV m)) (u : Fin m) (ju : Fin 3),
      Perm.sign πX = 1 → Perm.sign πY = 1 →
      mkBij πX πY u ju ∈ (matrixAltIndexedSet (10 * m)).G := by
    intro πX πY u ju hX hY
    let y₀ : CfiV m := Sum.inr (u, ju, false)
    let y₁ : CfiV m := Sum.inr (u, ju, true)
    have hne : y₀ ≠ y₁ := fun h => by
      have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
      exact Bool.false_ne_true this
    have hsignY : Perm.sign (conjCfiV (α * πY * Equiv.swap y₀ y₁)) = 1 := by
      rw [sign_conjCfiV, map_mul, map_mul, hα_sign, hY, Perm.sign_swap hne]
      decide
    refine ⟨(conjCfiV πX, conjCfiV (α * πY * Equiv.swap y₀ y₁)), ?_, rfl⟩
    exact ⟨Perm.mem_alternatingGroup.mpr (by rw [sign_conjCfiV, hX]),
      Perm.mem_alternatingGroup.mpr hsignY⟩
  -- Define Duplicator's invariant `Inv`.
  let Inv : (Fin k → Option ((Fin (10 * m) ⊕ Fin (10 * m)) × (Fin (10 * m) ⊕ Fin (10 * m)))) →
      Prop := fun pos =>
    ∃ (πX πY : Perm (CfiV m)) (Q : Finset (Fin m ⊕ Fin m)) (C : SimpleCycle Γ Q)
      (i : Fin C.verts.length) (u v : Fin m) (huv : Γ.adj u v = true)
      (a₀ : Option (Fin (10 * m) ⊕ Fin (10 * m))),
      Perm.sign πX = 1 ∧ Perm.sign πY = 1 ∧
      (∀ x y : CfiV m, cfiAdj Γ (πX x) (πY y) = cfiAdj Γ x y) ∧
      Q.card < k ∧
      C.verts[i.val] = Sum.inl u ∧
      C.verts[(i.val + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.length_ge; omega)) =
        Sum.inr v ∧
      (∀ j : Fin k, ∀ p, pos j = some p → mkBij πX πY u (Γ.leftSlot u v huv) p.1 = p.2) ∧
      (∀ j : Fin k, ∀ p, pos j = some p → baseVertex (toCfi p.1) ∈ Q ∨ some p.1 = a₀)
  refine ⟨⟨Inv, ?_, ?_, ?_⟩⟩
  · -- `init`: empty position, `Q = ∅`, `(πX, πY) = (1, 1)`.
    obtain ⟨C⟩ := exists_simple_cycle_of_isWellConnected Γ hwc (Q := ∅)
      (by simp only [Finset.card_empty]; omega)
    obtain ⟨i, u, v, huv, hiu, hiv⟩ := hex_edge C
    exact ⟨1, 1, ∅, C, i, u, v, huv, none, by simp, by simp, fun _ _ => rfl,
      by simp only [Finset.card_empty]; omega, hiu, hiv,
      fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  · -- `sound`: `Inv pos → canonicalWin ... pos`.
    intro pos hpos
    obtain ⟨πX, πY, Q, C, i, u, v, huv, a₀, hX, hY, haut, hQk, hiu, hiv, hagree, hcov⟩ := hpos
    let ju := Γ.leftSlot u v huv
    let y₀ : CfiV m := Sum.inr (u, ju, false)
    let y₁ : CfiV m := Sum.inr (u, ju, true)
    let γ : (matrixAltIndexedSet (10 * m)).G := ⟨mkBij πX πY u ju, hmkBij_mem πX πY u ju hX hY⟩
    refine ⟨γ, hagree, fun ⟨r, c⟩ hrc => ?_⟩
    obtain ⟨hr, hc⟩ := mem_lift_matrixAltIndexedSet_imp hkm pos hrc
    -- Action of `γ` on `(r, c)`.
    have hsmul : (matrixAltIndexedSet (10 * m)).smul γ (r, c) =
        (conjCfiV πX r, conjCfiV (α * πY * Equiv.swap y₀ y₁) c) := by
      have hγ_eq : γ = altProdEquiv (10 * m)
          ⟨(conjCfiV πX, conjCfiV (α * πY * Equiv.swap y₀ y₁)),
            ⟨Perm.mem_alternatingGroup.mpr (by rw [sign_conjCfiV, hX]),
             Perm.mem_alternatingGroup.mpr (by
              have hne : y₀ ≠ y₁ := fun h => by
                have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
                exact Bool.false_ne_true this
              rw [sign_conjCfiV, map_mul, map_mul, hα_sign, hY, Perm.sign_swap hne]; decide)⟩⟩ :=
        Subtype.ext rfl
      rw [hγ_eq, matrixAltIndexedSet_smul]
    rw [hsmul]
    let x := e.symm r
    let y := e.symm c
    have hM_eq : M (r, c) = if cfiAdj Γ x y = true then (1 : K) else 0 := by
      simp [M, cfiMatrixFin_apply, cfiMatrix_apply, e, x, y]
    have hN_eq : N (conjCfiV πX r, conjCfiV (α * πY * Equiv.swap y₀ y₁) c) =
        if cfiAdj Γ x (Equiv.swap y₀ y₁ y) = true then (1 : K) else 0 := by
      have h1 : e.symm (conjCfiV πX r) = πX x := by simp [conjCfiV, e, x]
      have h2 : e.symm (cfiTwistSwapFin m hm (conjCfiV (α * πY * Equiv.swap y₀ y₁) c)) =
          πY (Equiv.swap y₀ y₁ y) := by
        simp only [cfiTwistSwapFin, conjCfiV, Equiv.permCongr_apply, Equiv.trans_apply,
          Equiv.symm_apply_apply, Perm.mul_apply, e, α, y]
        exact hα_sq _
      simp only [N, cfiMatrixFinTwist, Matrix.submatrix_apply, id_eq, cfiMatrixFin_apply,
        cfiMatrix_apply]
      rw [show (cfiVEquiv m).symm (conjCfiV πX r) = πX x from h1,
        show (cfiVEquiv m).symm (cfiTwistSwapFin m hm (conjCfiV (α * πY * Equiv.swap y₀ y₁) c)) =
          πY (Equiv.swap y₀ y₁ y) from h2, haut]
    change M (r, c) = N (conjCfiV πX r, conjCfiV (α * πY * Equiv.swap y₀ y₁) c)
    rw [hM_eq, hN_eq]
    -- Show `cfiAdj Γ x (Equiv.swap y₀ y₁ y) = cfiAdj Γ x y`.
    obtain ⟨jr, br, hjr⟩ := hr
    obtain ⟨jc, bc, hjc⟩ := hc
    have hcr := hcov jr (Sum.inl r, br) hjr
    have hcc := hcov jc (Sum.inr c, bc) hjc
    have huQ : Sum.inl u ∉ Q := C.disjoint_Q (Sum.inl u) (hiu ▸ List.getElem_mem i.isLt)
    have hvQ : Sum.inr v ∉ Q :=
      C.disjoint_Q (Sum.inr v)
        (hiv ▸ List.getElem_mem (Nat.mod_lt _ (by have := C.length_ge; omega)))
    -- Since `Sum.inl r ≠ Sum.inr c`, at least one of `baseVertexX x ∈ Q` or `baseVertexY y ∈ Q`.
    have hor : baseVertexX x ∈ Q ∨ baseVertexY y ∈ Q := by
      rcases hcr with h1 | h1
      · exact Or.inl h1
      · rcases hcc with h2 | h2
        · exact Or.inr h2
        · exfalso; exact Sum.inl_ne_inr (Option.some.inj (h1.trans h2.symm))
    have hadj_eq : cfiAdj Γ x (Equiv.swap y₀ y₁ y) = cfiAdj Γ x y := by
      by_cases hy : y = y₀ ∨ y = y₁
      · have hyu : baseVertexY y = Sum.inl u := by
          rcases hy with h | h <;> rw [h] <;> rfl
        have hxQ : baseVertexX x ∈ Q := hor.resolve_right (by rw [hyu]; exact huQ)
        have hfalse : ∀ b : Bool, cfiAdj Γ x (Sum.inr (u, ju, b)) = false := by
          intro b
          rcases x with ⟨u', s'⟩ | ⟨v', jv', bv'⟩
          · have hne : u' ≠ u := fun h => huQ (h ▸ hxQ)
            simp [cfiAdj_inl_inr, hne]
          · have hne : v' ≠ v := fun h => hvQ (h ▸ hxQ)
            have hln : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot huv
            simp only [cfiAdj_inr_inr, hln]
            have hbeq : (v == v') = false := beq_false_of_ne hne.symm
            simp [hbeq]
        rcases hy with hy0 | hy1
        · rw [hy0]; simp [y₀, y₁, hfalse]
        · rw [hy1]; simp [y₀, y₁, hfalse]
      · push Not at hy
        rw [Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
    rw [hadj_eq]
  · -- `step`: lift pebble `iPeb` and construct `γ'`.
    intro pos hpos iPeb
    obtain ⟨πX, πY, Q, C, i, u, v, huv, a₀, hX, hY, haut, hQk, hiu, hiv, hagree, hcov⟩ := hpos
    let ju := Γ.leftSlot u v huv
    let y₀ : CfiV m := Sum.inr (u, ju, false)
    let y₁ : CfiV m := Sum.inr (u, ju, true)
    -- Remaining base vertices `P_rem` of pebbles `j ≠ iPeb`: card `≤ k - 1 < k`.
    let P_rem : Finset (Fin m ⊕ Fin m) :=
      (Finset.univ.erase iPeb).biUnion fun j =>
        match pos j with
        | none => ∅
        | some p => {baseVertex (toCfi p.1)}
    have hPrem_lt : P_rem.card < k := by
      have h1 : P_rem.card ≤ ∑ j ∈ Finset.univ.erase iPeb,
          (match pos j with
           | none => (∅ : Finset (Fin m ⊕ Fin m))
           | some p => {baseVertex (toCfi p.1)}).card :=
        Finset.card_biUnion_le
      have h2 : ∑ j ∈ Finset.univ.erase iPeb,
          (match pos j with
           | none => (∅ : Finset (Fin m ⊕ Fin m))
           | some p => {baseVertex (toCfi p.1)}).card ≤
          (Finset.univ.erase iPeb).card := by
        calc _ ≤ ∑ _j ∈ Finset.univ.erase iPeb, 1 := Finset.sum_le_sum fun j _ => by
              cases pos j <;> simp
          _ = (Finset.univ.erase iPeb).card := by simp
      have h3 : (Finset.univ.erase iPeb).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ iPeb), Finset.card_univ, Fintype.card_fin]
      omega
    have hPrem_mem : ∀ j : Fin k, j ≠ iPeb → ∀ p, pos j = some p →
        baseVertex (toCfi p.1) ∈ P_rem := by
      intro j hj p hp
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, ?_⟩
      simp [hp]
    -- Find a new simple cycle `C'` in `Γ \ P_rem` and edge `(u', v')` on `C'`.
    obtain ⟨C'⟩ := exists_simple_cycle_of_isWellConnected Γ hwc hPrem_lt
    obtain ⟨i', u', v', huv', hiu', hiv'⟩ := hex_edge C'
    let ju' := Γ.leftSlot u' v' huv'
    let y₀' : CfiV m := Sum.inr (u', ju', false)
    let y₁' : CfiV m := Sum.inr (u', ju', true)
    have hu'_not_Prem : Sum.inl u' ∉ P_rem :=
      C'.disjoint_Q (Sum.inl u') (hiu' ▸ List.getElem_mem i'.isLt)
    -- Every remaining pebble avoids `{Sum.inr (e y₀'), Sum.inr (e y₁')}`.
    have hrem_ne' : ∀ j : Fin k, j ≠ iPeb → ∀ p, pos j = some p →
        ∀ y : CfiV m, p.1 = Sum.inr (e y) → y ≠ y₀' ∧ y ≠ y₁' := by
      intro j hj p hp y hy
      have hmem := hPrem_mem j hj p hp
      rw [hy] at hmem
      have hbv : baseVertex (toCfi (Sum.inr (e y))) = baseVertexY y := by
        simp [toCfi, baseVertex]
      rw [hbv] at hmem
      exact ⟨fun h => hu'_not_Prem (by rw [h] at hmem; exact hmem),
        fun h => hu'_not_Prem (by rw [h] at hmem; exact hmem)⟩
    by_cases hhit : ∃ j : Fin k, j ≠ iPeb ∧ ∃ p, pos j = some p ∧
        (p.1 = Sum.inr (e y₀) ∨ p.1 = Sum.inr (e y₁))
    · -- Case 2: a remaining pebble sits on `{y₀, y₁}`; compose `(πX, πY)` with `cycleAut Γ C`.
      obtain ⟨jstar, hjstar_ne, pstar, hpstar, hpstar_eq⟩ := hhit
      obtain ⟨βX, βY, hβX, hβY, hβaut, hβfixX, hβfixY, hβswap⟩ := exists_cycleAut Γ C
      have huQ : Sum.inl u ∉ Q := C.disjoint_Q (Sum.inl u) (hiu ▸ List.getElem_mem i.isLt)
      have hpstar_a0 : some pstar.1 = a₀ := by
        have hc := hcov jstar pstar hpstar
        refine hc.resolve_left ?_
        rcases hpstar_eq with h | h <;> rw [h] <;>
          simpa [toCfi, baseVertex, baseVertexY, y₀, y₁] using huQ
      let πX' := πX * βX
      let πY' := πY * βY
      have hX' : Perm.sign πX' = 1 := by rw [map_mul, hX, hβX, mul_one]
      have hY' : Perm.sign πY' = 1 := by rw [map_mul, hY, hβY, mul_one]
      have haut' : ∀ x y : CfiV m, cfiAdj Γ (πX' x) (πY' y) = cfiAdj Γ x y := by
        intro x y; simp only [πX', πY', Perm.mul_apply, haut, hβaut]
      have hsame_rem2 : ∀ j : Fin k, j ≠ iPeb → ∀ p, pos j = some p →
          mkBij πX' πY' u' ju' p.1 = p.2 := by
        intro j hj p hp
        rw [← hagree j p hp]
        rcases hp1 : p.1 with r | c
        · -- Row pebble: `p.1 = Sum.inl r ≠ pstar.1`, so `baseVertexX (e.symm r) ∈ Q`.
          have hne_star : p.1 ≠ pstar.1 := by
            rw [hp1]; rcases hpstar_eq with h | h <;> rw [h] <;> exact Sum.inl_ne_inr
          have hQmem : baseVertexX (e.symm r) ∈ Q := by
            have hc := hcov j p hp
            have h1 := hc.resolve_right
              (fun h => hne_star (Option.some.inj (h.trans hpstar_a0.symm)))
            rw [hp1] at h1; simpa [toCfi, baseVertex] using h1
          have hnotC : baseVertexX (e.symm r) ∉ C.verts := fun h => C.disjoint_Q _ h hQmem
          change Sum.inl (e (πX (βX (e.symm r)))) = Sum.inl (e (πX (e.symm r)))
          rw [hβfixX _ hnotC]
        · -- Column pebble `p.1 = Sum.inr c`: either on `{y₀, y₁}` or in `Q`.
          let y := e.symm c
          have hcy : c = e y := (e.apply_symm_apply c).symm
          have hne' := hrem_ne' j hj p hp y (hp1.trans (congrArg Sum.inr hcy))
          change Sum.inr (e (α (πY (βY (Equiv.swap y₀' y₁' y))))) =
            Sum.inr (e (α (πY (Equiv.swap y₀ y₁ y))))
          rw [Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2]
          by_cases hy : y = y₀ ∨ y = y₁
          · rcases hy with hy0 | hy1
            · rw [hy0]
              have hsw := hβswap i u v hiu hiv huv false
              change Sum.inr (e (α (πY (βY y₀)))) = Sum.inr (e (α (πY (Equiv.swap y₀ y₁ y₀))))
              rw [Equiv.swap_apply_left, show βY y₀ = y₁ from hsw]
            · rw [hy1]
              have hsw := hβswap i u v hiu hiv huv true
              change Sum.inr (e (α (πY (βY y₁)))) = Sum.inr (e (α (πY (Equiv.swap y₀ y₁ y₁))))
              rw [Equiv.swap_apply_right, show βY y₁ = y₀ from hsw]
          · push Not at hy
            have hne_star : p.1 ≠ pstar.1 := by
              intro heq
              rcases hpstar_eq with h | h
              · exact hy.1 (e.injective (Sum.inr.inj (by rw [← hcy, ← hp1, heq, h])))
              · exact hy.2 (e.injective (Sum.inr.inj (by rw [← hcy, ← hp1, heq, h])))
            have hQmem : baseVertexY y ∈ Q := by
              have hc := hcov j p hp
              have h1 := hc.resolve_right
                (fun h => hne_star (Option.some.inj (h.trans hpstar_a0.symm)))
              rw [hp1] at h1; simpa [toCfi, baseVertex, y] using h1
            have hnotC : baseVertexY y ∉ C.verts := fun h => C.disjoint_Q _ h hQmem
            rw [hβfixY y hnotC, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
      refine ⟨mkBij πX' πY' u' ju',
        mem_cosetBijections_refl.mpr (hmkBij_mem πX' πY' u' ju' hX' hY'), hsame_rem2, fun a => ?_⟩
      refine ⟨πX', πY', P_rem, C', i', u', v', huv', some a, hX', hY', haut', hPrem_lt, hiu', hiv',
        ?_, ?_⟩
      · intro j p hp
        by_cases hj : j = iPeb
        · subst hj; simp only [Function.update_self, Option.some.injEq] at hp; rw [← hp]
        · rw [Function.update_of_ne hj] at hp; exact hsame_rem2 j hj p hp
      · intro j p hp
        by_cases hj : j = iPeb
        · subst hj; simp only [Function.update_self, Option.some.injEq] at hp
          exact Or.inr (congrArg some (congrArg Prod.fst hp.symm))
        · rw [Function.update_of_ne hj] at hp
          exact Or.inl (hPrem_mem j hj p hp)
    · -- Case 1: no remaining pebble sits on `{y₀, y₁}`; keep `(πX, πY)` and switch to `(u', v')`.
      push Not at hhit
      have hsame_rem : ∀ j : Fin k, j ≠ iPeb → ∀ p, pos j = some p →
          mkBij πX πY u' ju' p.1 = p.2 := by
        intro j hj p hp
        rw [← hagree j p hp]
        rcases hp1 : p.1 with r | c
        · rfl
        · let y := e.symm c
          have hcy : c = e y := (e.apply_symm_apply c).symm
          have hne' := hrem_ne' j hj p hp y (hp1.trans (congrArg Sum.inr hcy))
          have hne_old := hhit j hj p hp
          have hy0 : y ≠ y₀ :=
            fun h => hne_old.1 (hp1.trans (congrArg Sum.inr (hcy.trans (congrArg e h))))
          have hy1 : y ≠ y₁ :=
            fun h => hne_old.2 (hp1.trans (congrArg Sum.inr (hcy.trans (congrArg e h))))
          change Sum.inr (e (α (πY (Equiv.swap y₀' y₁' y)))) =
            Sum.inr (e (α (πY (Equiv.swap y₀ y₁ y))))
          rw [Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2,
            Equiv.swap_apply_of_ne_of_ne hy0 hy1]
      refine ⟨mkBij πX πY u' ju',
        mem_cosetBijections_refl.mpr (hmkBij_mem πX πY u' ju' hX hY), hsame_rem, fun a => ?_⟩
      refine ⟨πX, πY, P_rem, C', i', u', v', huv', some a, hX, hY, haut, hPrem_lt, hiu', hiv',
        ?_, ?_⟩
      · intro j p hp
        by_cases hj : j = iPeb
        · subst hj; simp only [Function.update_self, Option.some.injEq] at hp; rw [← hp]
        · rw [Function.update_of_ne hj] at hp; exact hsame_rem j hj p hp
      · intro j p hp
        by_cases hj : j = iPeb
        · subst hj; simp only [Function.update_self, Option.some.injEq] at hp
          exact Or.inr (congrArg some (congrArg Prod.fst hp.symm))
        · rw [Function.update_of_ne hj] at hp; exact Or.inl (hPrem_mem j hj p hp)

/-! ### Part 5: Theorem 19 — Exponential Lower Bound for Symmetric Determinant Circuits -/

/-- **Theorem 19 (`Alt_n × Alt_n` form)**: Over any characteristic-zero commutative ring `K`
(in particular `ℤ`, `ℚ`, `ℝ`, `ℂ`, or any characteristic-zero field) and any gate basis `B` with
symmetric interpretation `interp`, there is no family of `Alt_n × Alt_n`-symmetric circuits of
size `2^{o(n)}` computing the `n × n` determinant. -/
theorem no_subexp_altProd_circuits_det {B K : Type*} [CommRing K] [CharZero K]
    (interp : B → Multiset K → K) :
    ¬ ∃ (C : ∀ n, Circuit B (Fin n × Fin n) K),
        (∀ n, @Circuit.IsSymmetric (altProdSubgroup n) B (Fin n × Fin n) K _
          (subgroupMatrixAct (altProdSubgroup n)) (C n)) ∧
        (∀ n, (C n).Computes interp (fun M : Fin n × Fin n → K => (funToMatrix M).det)) ∧
        IsSubexp (fun n => (C n).size) := by
  obtain ⟨c, hcpos, hexΓ⟩ := exists_wellConnected_odd_matchings
  let C₀ : ℕ := Nat.ceil (1 / c) + 1
  have hC0_pos : 1 ≤ C₀ := by omega
  have hC0_mul : (1 : ℝ) ≤ c * (C₀ : ℝ) := by
    have h1 : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / c) : ℝ) ≤ (C₀ : ℝ) := by
      simp only [C₀, Nat.cast_add, Nat.cast_one]; linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hcpos.le
    rwa [mul_one_div_cancel hcpos.ne'] at h3
  let mFun : ℕ → ℕ := fun n => if n = 0 then 0 else max 4 (C₀ * (n + 1))
  let t : ℕ → ℕ := fun n => 10 * mFun n
  have ht_le : ∀ n : ℕ, t n ≤ (10 * (4 + 2 * C₀)) * n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [t, mFun]
    · have hn1 : 1 ≤ n := by omega
      simp only [t, mFun, hn, ↓reduceIte]
      have hmax : max 4 (C₀ * (n + 1)) ≤ (4 + 2 * C₀) * n := by
        apply max_le
        · nlinarith
        · nlinarith
      nlinarith
  refine no_subexp_altProd_circuits_of_bijectionGame interp
    (fun n M => (funToMatrix M).det) ht_le ?_
  intro n hn
  have hn0 : n ≠ 0 := by omega
  set m : ℕ := mFun n
  have hm4 : 4 ≤ m := by simp only [m, mFun, hn0, ↓reduceIte]; exact le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  have hm_ge : C₀ * (n + 1) ≤ m := by simp only [m, mFun, hn0, ↓reduceIte]; exact le_max_right _ _
  obtain ⟨Γ, hodd, hwc_fl⟩ := hexΓ m hm4
  have hn_le_fl : n ≤ Nat.floor (c * (m : ℝ)) := by
    refine Nat.le_floor ?_
    have hm_r : (C₀ : ℝ) * ((n : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h2 : (n : ℝ) ≤ c * (C₀ : ℝ) * ((n : ℝ) + 1) := by nlinarith
    have h3 : c * (C₀ : ℝ) * ((n : ℝ) + 1) ≤ c * (m : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_r hcpos.le
    exact h2.trans h3
  have hwc : IsWellConnected Γ n := fun S hS => lt_of_le_of_lt hn_le_fl (hwc_fl S hS)
  have hnm : n + 3 ≤ 10 * m := by
    have : n + 1 ≤ m := le_trans (by nlinarith) hm_ge
    omega
  refine ⟨fun ij => cfiMatrixFin K Γ ij.1 ij.2,
    fun ij => cfiMatrixFinTwist K hm1 Γ ij.1 ij.2, ?_,
    duplicatorStrategy_cfi_det hm1 hn hnm Γ hwc⟩
  -- Determinants are distinct: `det(M) - det(N) = 2 * det(cfiMatrixFin ℤ Γ) ≠ 0` in `K`.
  have hM : funToMatrix (fun ij : Fin (t n) × Fin (t n) => cfiMatrixFin K Γ ij.1 ij.2) =
      cfiMatrixFin K Γ := by ext i j; rfl
  have hN : funToMatrix (fun ij : Fin (t n) × Fin (t n) => cfiMatrixFinTwist K hm1 Γ ij.1 ij.2) =
      cfiMatrixFinTwist K hm1 Γ := by ext i j; rfl
  rw [hM, hN, det_cfiMatrixFinTwist]
  intro heq
  have h2det : (2 : K) * (cfiMatrixFin K Γ).det = 0 := by
    calc (2 : K) * (cfiMatrixFin K Γ).det
        = (cfiMatrixFin K Γ).det + (cfiMatrixFin K Γ).det := two_mul _
      _ = (cfiMatrixFin K Γ).det + -(cfiMatrixFin K Γ).det := by rw [← heq]
      _ = 0 := add_neg_cancel _
  have hmap : (Int.castRingHom K).mapMatrix (cfiMatrixFin ℤ Γ) = cfiMatrixFin K Γ := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, cfiMatrixFin_apply,
      cfiMatrix_apply]
    split_ifs <;> simp
  have hdet_cast : ((cfiMatrixFin ℤ Γ).det : K) = (cfiMatrixFin K Γ).det := by
    rw [← hmap, ← RingHom.map_det]; rfl
  have hcast : ((2 * (cfiMatrixFin ℤ Γ).det : ℤ) : K) = 0 := by
    rw [Int.cast_mul, Int.cast_ofNat, hdet_cast]
    exact h2det
  have hZ0 : (2 : ℤ) * (cfiMatrixFin ℤ Γ).det = 0 := Int.cast_eq_zero.mp hcast
  have hdetZ_ne : (cfiMatrixFin ℤ Γ).det ≠ 0 := (det_cfiMatrix_ne_zero (K := ℤ) Γ hodd).2
  exact mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hdetZ_ne hZ0

/-- **Theorem 19 (`D_n` form)**: Over any characteristic-zero commutative ring `K` and any gate
basis `B` with interpretation `interp`, there is no subexponential-size (`2^{o(n)}`) family of
`D_n`-symmetric circuits computing the `n × n` determinant. -/
theorem no_subexp_detSubgroup_circuits_det {B K : Type*} [CommRing K] [CharZero K]
    (interp : B → Multiset K → K) :
    ¬ ∃ (C : ∀ n, Circuit B (Fin n × Fin n) K),
        (∀ n, @Circuit.IsSymmetric (detSubgroup n) B (Fin n × Fin n) K _
          (subgroupMatrixAct (detSubgroup n)) (C n)) ∧
        (∀ n, (C n).Computes interp (fun M : Fin n × Fin n → K => (funToMatrix M).det)) ∧
        IsSubexp (fun n => (C n).size) := by
  rintro ⟨C, hsym, hcomp, hsize⟩
  refine no_subexp_altProd_circuits_det interp ⟨C, fun n p => ?_, hcomp, hsize⟩
  exact hsym n ⟨p.1, altProdSubgroup_le_detSubgroup n p.2⟩

end

end Papers.lipics_itcs_2022_52
