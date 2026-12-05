module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09373.Defs

import CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Cut Vertex Ordering (Lemma `l:order`)

Formalization of Lemma `l:order` (`main.tex:322-371`) of Zeev Nutov,
*A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths*
(`arXiv:2208.09373`).

## Main definitions

* `prefixSet`: the prefix set $C_i = \{v_1, \ldots, v_i\}$ induced by a vertex ordering
  `e : Fin n ≃ V` (`main.tex:325, 375`).

## Main results

* `exists_minCut_ordering_network`: **Lemma `l:order`** for integral-capacity directed networks.
* `exists_minCut_ordering_multidigraph`: **Lemma `l:order`** for finite directed multigraphs.
* `exists_minCut_ordering_digraph`: **Lemma `l:order`** for finite directed graphs `Digraph V`.
-/

public section

namespace Papers.arxiv_2208_09373

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-- The prefix set $C_i = \{e(0), \ldots, e(i)\}$ of a vertex ordering `e : Fin n ≃ V`
(`main.tex:325, 375`). -/
def prefixSet {V : Type*} {n : ℕ} (e : Fin n ≃ V) (i : Fin n) : Finset V :=
  (Finset.univ.filter fun j : Fin n ↦ j.val ≤ i.val).map e.toEmbedding

@[simp]
theorem mem_prefixSet {V : Type*} {n : ℕ} (e : Fin n ≃ V) (i : Fin n) {v : V} :
    v ∈ prefixSet e i ↔ (e.symm v).val ≤ i.val := by
  simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hv
    exact ⟨e.symm v, hv, e.apply_symm_apply v⟩

section LemmaOrder

variable {V : Type*}

private theorem pathArcs_eq_zip_tail' : ∀ p : List V, pathArcs p = p.zip p.tail
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by simp [pathArcs_cons_cons, pathArcs_eq_zip_tail' (v :: rest)]

private theorem not_mem_pathArcs_snd_head {p : List V} (hnd : p.Nodup) {s : V}
    (hs : p.head? = some s) (u : V) :
    (u, s) ∉ pathArcs p := by
  cases p with
  | nil => simp at hs
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    obtain ⟨hxs, -⟩ := List.nodup_cons.mp hnd
    cases xs with
    | nil => simp
    | cons y ys =>
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have hys : y = x := (Prod.mk.inj heq).2.symm
        exact hxs (hys ▸ List.mem_cons_self)
      · exact hxs (snd_mem_of_mem_pathArcs hmem')

private theorem not_mem_pathArcs_fst_last {p : List V} (hnd : p.Nodup) {t : V}
    (ht : p.getLast? = some t) (v : V) :
    (t, v) ∉ pathArcs p := by
  induction p with
  | nil => simp at ht
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hxs, hndxs⟩ := List.nodup_cons.mp hnd
      have ht' : (y :: ys).getLast? = some t := by simpa using ht
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have htx : x = t := (Prod.mk.inj heq).1.symm
        have htmem : t ∈ y :: ys := List.mem_of_getLast? ht'
        exact hxs (htx ▸ htmem)
      · exact ih hndxs ht' hmem'

/-- Structural consequences of minimality on an integral-capacity network (`main.tex:342-353`). -/
private theorem minimallyConnected_structure [Fintype V] [DecidableEq V] {N : Network V}
    {k : ℕ} (hst : N.s ≠ N.t) (hmin : NetworkIsMinimallyConnected N k) :
    (∀ u, N.cap u N.s = 0) ∧
    (∀ v, N.cap N.t v = 0) ∧
    (∀ v, N.cap v v = 0) ∧
    (∀ v, v ≠ N.s → v ≠ N.t → ∑ u, N.cap u v = ∑ w, N.cap v w) ∧
    (∑ w, N.cap N.s w = k) ∧
    (∀ S : Finset V, N.IsCut S →
      (N.cutCapacity S : ℤ) - (networkInCapacity N S : ℤ) = k) := by
  obtain ⟨hpaths, hdel⟩ := networkIsMinimallyConnected_iff.mp hmin
  obtain ⟨P, hP, hcap⟩ := networkHasPaths_iff.mp hpaths
  let gFun : V → V → ℕ := fun u v ↦
    (Finset.univ.filter fun i : Fin k ↦ (u, v) ∈ pathArcs (P i)).card
  have hg_le : ∀ u v, gFun u v ≤ N.cap u v := fun u v ↦ by
    simpa [gFun, pathArcs_eq_zip_tail'] using hcap u v
  have hg_s : ∀ u, gFun u N.s = 0 := fun u ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact not_mem_pathArcs_snd_head (hP i).1 (hP i).2.1 u
  have hg_t : ∀ v, gFun N.t v = 0 := fun v ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact not_mem_pathArcs_fst_last (hP i).1 (hP i).2.2.1 v
  have hg_diag : ∀ v, gFun v v = 0 := fun v ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hmem
    exact ne_of_mem_pathArcs (hP i).1 hmem rfl
  have hg_bal : ∀ v : V, (∑ w : V, (gFun v w : ℤ)) - (∑ u : V, (gFun u v : ℤ)) =
      (if N.s = v then (k : ℤ) else 0) - (if N.t = v then (k : ℤ) else 0) := by
    intro v
    have hrewrite : ∀ a b : V, (gFun a b : ℤ) =
        ∑ i : Fin k, if (a, b) ∈ pathArcs (P i) then (1 : ℤ) else 0 := by
      intro a b
      dsimp [gFun]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hrewrite]
    have hsum1 : (∑ w : V, ∑ i : Fin k, if (v, w) ∈ pathArcs (P i) then (1 : ℤ) else 0) =
        ∑ i : Fin k, ∑ w : V, if (v, w) ∈ pathArcs (P i) then (1 : ℤ) else 0 := Finset.sum_comm
    have hsum2 : (∑ u : V, ∑ i : Fin k, if (u, v) ∈ pathArcs (P i) then (1 : ℤ) else 0) =
        ∑ i : Fin k, ∑ u : V, if (u, v) ∈ pathArcs (P i) then (1 : ℤ) else 0 := Finset.sum_comm
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin k, ((∑ w : V, if (v, w) ∈ pathArcs (P i) then (1 : ℤ) else 0) -
            (∑ u : V, if (u, v) ∈ pathArcs (P i) then (1 : ℤ) else 0))
        = ∑ _i : Fin k, ((if N.s = v then (1 : ℤ) else 0) - (if N.t = v then (1 : ℤ) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact sum_pathArcs_sign (hP i).1 (hP i).2.1 (hP i).2.2.1 v
      _ = (if N.s = v then (k : ℤ) else 0) - (if N.t = v then (k : ℤ) else 0) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          split_ifs <;> ring
  let gFlow : N.Flow :=
    { toFun := gFun
      le_cap := hg_le
      conserve := fun v hvs hvt ↦ by
        have hb := hg_bal v
        simp only [Ne.symm hvs, Ne.symm hvt, ↓reduceIte, sub_self] at hb
        have hcast : ((∑ u : V, gFun u v : ℕ) : ℤ) = ((∑ w : V, gFun v w : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Nat.cast_sum]
          omega
        exact Int.ofNat.inj hcast }
  have hg_val : gFlow.value = k := by
    have hb := hg_bal N.s
    simp only [↓reduceIte, hst.symm, sub_zero] at hb
    exact hb
  have hg_eq : ∀ u v, gFun u v = N.cap u v := by
    intro u v
    by_contra hne
    have hlt : gFun u v < N.cap u v := lt_of_le_of_ne (hg_le u v) hne
    have hpos : 0 < N.cap u v := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    let gDec : (networkDecCap N u v).Flow :=
      { toFun := gFun
        le_cap := fun a b ↦ by
          rw [networkDecCap_cap]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h
            omega
          · exact hg_le a b
        conserve := gFlow.conserve }
    have hdecVal : gDec.value = k := hg_val
    have hcuts : ∀ S : Finset V, (networkDecCap N u v).IsCut S →
        k ≤ (networkDecCap N u v).cutCapacity S := by
      intro S hS
      have hle := gDec.value_le_cutCapacity hS
      rw [hdecVal] at hle
      exact_mod_cast hle
    exact hdel u v hpos ((networkHasPaths_iff_forall_isCut _ k).mpr hcuts)
  refine ⟨fun u ↦ by rw [← hg_eq]; exact hg_s u,
    fun v ↦ by rw [← hg_eq]; exact hg_t v,
    fun v ↦ by rw [← hg_eq]; exact hg_diag v,
    fun v hvs hvt ↦ by
      simp_rw [← hg_eq]
      exact gFlow.conserve v hvs hvt,
    ?_, ?_⟩
  · have hb := hg_bal N.s
    simp only [↓reduceIte, hst.symm, sub_zero] at hb
    have h0 : (∑ u : V, (gFun u N.s : ℤ)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [hg_s u]
    rw [h0, sub_zero] at hb
    simp_rw [← hg_eq]
    have hcast : ((∑ w : V, gFun N.s w : ℕ) : ℤ) = k := by
      rw [Nat.cast_sum]
      exact hb
    exact Int.ofNat.inj hcast
  · intro S hS
    have hcut := gFlow.value_eq_netFlow_across_cut hS
    rw [hg_val] at hcut
    have hout : (N.cutCapacity S : ℤ) =
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (gFlow u v : ℤ) := by
      simp only [Network.cutCapacity, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      change (N.cap u v : ℤ) = (gFun u v : ℤ)
      rw [hg_eq]
    have hin : (networkInCapacity N S : ℤ) =
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (gFlow v u : ℤ) := by
      rw [networkInCapacity_eq_sum, Nat.cast_sum]
      simp_rw [Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      change (N.cap v u : ℤ) = (gFun v u : ℤ)
      rw [hg_eq]
    omega

/-- Minimally `k`-connected integral-capacity networks are acyclic (`main.tex:351-352`). -/
private theorem minimallyConnected_acyclic [Finite V] [DecidableEq V] {N : Network V} {k : ℕ}
    (hst : N.s ≠ N.t) (hmin : NetworkIsMinimallyConnected N k) {a b : V} (hab : 0 < N.cap a b) :
    ¬ Relation.ReflTransGen (fun x y ↦ 0 < N.cap x y) b a := by
  let _ : Fintype V := Fintype.ofFinite V
  intro hreach
  obtain ⟨hcap_s, -, hcap_diag, hconserve, houts, -⟩ :=
    minimallyConnected_structure hst hmin
  have hne : a ≠ b := by
    intro h
    subst h
    have := hcap_diag a
    omega
  obtain ⟨q, hqnd, hqs, hqt, hqpos⟩ := exists_nodup_list_of_reflTransGen hreach
  have hab_not_mem : (a, b) ∉ pathArcs q := not_mem_pathArcs_snd_head hqnd hqs a
  let C : List (V × V) := (a, b) :: pathArcs q
  have hC_pos : ∀ e ∈ C, 0 < N.cap e.1 e.2 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hab
    · exact hqpos e he'
  let fFun : V → V → ℕ := fun u v ↦ if (u, v) ∈ C then N.cap u v - 1 else N.cap u v
  have hf_bal : ∀ v : V,
      (∑ w : V, (fFun v w : ℤ)) - (∑ u : V, (fFun u v : ℤ)) =
        (∑ w : V, (N.cap v w : ℤ)) - (∑ u : V, (N.cap u v : ℤ)) := by
    intro v
    have hsub : ∀ x y : V, (fFun x y : ℤ) =
        (N.cap x y : ℤ) - (if (x, y) ∈ C then (1 : ℤ) else 0) := by
      intro x y
      dsimp [fFun]
      split_ifs with h
      · have hpos : 1 ≤ N.cap x y := Nat.succ_le_of_lt (hC_pos (x, y) h)
        rw [Nat.cast_sub hpos, Nat.cast_one]
      · simp
    simp_rw [hsub, Finset.sum_sub_distrib]
    have hcyc : (∑ w : V, if (v, w) ∈ C then (1 : ℤ) else 0) -
        (∑ u : V, if (u, v) ∈ C then (1 : ℤ) else 0) = 0 := by
      have hsplit : ∀ x y : V, (if (x, y) ∈ C then (1 : ℤ) else 0) =
          (if x = a ∧ y = b then (1 : ℤ) else 0) +
          (if (x, y) ∈ pathArcs q then (1 : ℤ) else 0) := by
        intro x y
        by_cases h1 : x = a ∧ y = b
        · obtain ⟨rfl, rfl⟩ := h1
          simp [C, hab_not_mem]
        · have hne' : (x, y) ≠ (a, b) := fun h ↦ h1 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
          simp [C, hne', h1]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hp := sum_pathArcs_sign hqnd hqs hqt v
      rw [Finset.sum_sub_distrib] at hp
      have h1 : (∑ w : V, if v = a ∧ w = b then (1 : ℤ) else 0) = if v = a then 1 else 0 := by
        by_cases hva : v = a
        · subst hva; simp
        · simp [hva]
      have h2 : (∑ u : V, if u = a ∧ v = b then (1 : ℤ) else 0) = if v = b then 1 else 0 := by
        by_cases hvb : v = b
        · subst hvb; simp
        · simp [hvb]
      rw [h1, h2]
      by_cases hva : v = a
      · subst hva
        simp only [↓reduceIte, hne, hne.symm] at hp ⊢
        omega
      · by_cases hvb : v = b
        · subst hvb
          simp only [↓reduceIte, hne, hne.symm] at hp ⊢
          omega
        · have hba : b ≠ v := fun h ↦ hvb h.symm
          have haa : a ≠ v := fun h ↦ hva h.symm
          simp only [hva, hvb, hba, haa, ↓reduceIte] at hp ⊢
          omega
    linarith
  let fDec : (networkDecCap N a b).Flow :=
    { toFun := fFun
      le_cap := fun u v ↦ by
        rw [networkDecCap_cap]
        dsimp [fFun]
        by_cases hC : (u, v) ∈ C
        · simp only [hC, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact Nat.sub_le _ _
        · simp only [hC, ↓reduceIte]
          by_cases hab' : u = a ∧ v = b
          · obtain ⟨rfl, rfl⟩ := hab'
            exact absurd List.mem_cons_self hC
          · simp [hab']
      conserve := fun v hvs hvt ↦ by
        have hb := hf_bal v
        have hc := congrArg (Nat.cast (R := ℤ)) (hconserve v hvs hvt)
        rw [Nat.cast_sum, Nat.cast_sum] at hc
        have hcast : ((∑ u : V, fFun u v : ℕ) : ℤ) = ((∑ w : V, fFun v w : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Nat.cast_sum]
          omega
        exact Int.ofNat.inj hcast }
  have hf_val : fDec.value = k := by
    have hval_eq : fDec.value = (∑ w : V, (fFun N.s w : ℤ)) - (∑ u : V, (fFun u N.s : ℤ)) := by
      simp [Network.Flow.value, Network.Flow.netOut, fDec]
    rw [hval_eq, hf_bal N.s]
    have h0 : (∑ u : V, (N.cap u N.s : ℤ)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [hcap_s u]
    rw [h0, sub_zero, ← Nat.cast_sum, houts]
  have hcuts : ∀ S : Finset V, (networkDecCap N a b).IsCut S →
      k ≤ (networkDecCap N a b).cutCapacity S := by
    intro S hS
    have hle := fDec.value_le_cutCapacity hS
    rw [hf_val] at hle
    exact_mod_cast hle
  exact (networkIsMinimallyConnected_iff.mp hmin).2 a b hab
    ((networkHasPaths_iff_forall_isCut _ k).mpr hcuts)

/-- Every finite nonempty acyclic directed graph has a source. -/
private theorem exists_source_of_acyclic {r : V → V → Prop}
    (hacyc : ∀ a b, r a b → ¬ Relation.ReflTransGen r b a) {S : Finset V} (hS : S.Nonempty) :
    ∃ z ∈ S, ∀ u ∈ S, ¬ r u z := by
  classical
  suffices ∀ n : ℕ, ∀ S : Finset V, S.card = n → S.Nonempty →
      ∃ z ∈ S, ∀ u ∈ S, ¬ r u z from
    this S.card S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hne
    obtain ⟨x, hx⟩ := hne
    by_cases hsrc : ∀ u ∈ S, ¬ r u x
    · exact ⟨x, hx, hsrc⟩
    · push Not at hsrc
      obtain ⟨u₀, hu₀, hru₀x⟩ := hsrc
      let S' : Finset V := S.filter fun w ↦ Relation.ReflTransGen r w u₀
      have hS'ne : S'.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, Relation.ReflTransGen.refl⟩⟩
      have hx_not : x ∉ S' := by
        intro hx'
        exact hacyc u₀ x hru₀x (Finset.mem_filter.mp hx').2
      have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ S, fun heq ↦ hx_not (heq ▸ hx)⟩
      have hlt : S'.card < n := hcard ▸ Finset.card_lt_card hss
      obtain ⟨z, hzS', hzsrc⟩ := ih S'.card hlt S' rfl hS'ne
      obtain ⟨hzS, hzu₀⟩ := Finset.mem_filter.mp hzS'
      refine ⟨z, hzS, fun w hwS hrwz ↦ ?_⟩
      have hwS' : w ∈ S' := Finset.mem_filter.mpr ⟨hwS, Relation.ReflTransGen.head hrwz hzu₀⟩
      exact hzsrc w hwS' hrwz

/-- Contract a vertex `z ∉ {N.s, N.t}` into `N.s` and delete loops (`main.tex:334, 357`). -/
private def contractIntoSource [DecidableEq V] (N : Network V) (z : V)
    (hzs : z ≠ N.s) (hzt : z ≠ N.t) : Network {x : V // x ≠ z} where
  cap x y :=
    if x.1 = N.s then
      if y.1 = N.s then 0 else N.cap N.s y.1 + N.cap z y.1
    else
      if y.1 = N.s then N.cap x.1 N.s + N.cap x.1 z else N.cap x.1 y.1
  s := ⟨N.s, hzs.symm⟩
  t := ⟨N.t, hzt.symm⟩

/-- Lifting a cut `R'` containing `s'` in the contracted network to `R = insert z (R'.image val)`
preserves both `cutCapacity` and `networkInCapacity`. -/
private theorem contractIntoSource_cut_eq [Fintype V] [DecidableEq V] (N : Network V)
    {z : V} (hzs : z ≠ N.s) (hzt : z ≠ N.t) (R' : Finset {x : V // x ≠ z})
    (hsR' : (⟨N.s, hzs.symm⟩ : {x : V // x ≠ z}) ∈ R') :
    let R : Finset V := insert z (R'.image Subtype.val)
    (contractIntoSource N z hzs hzt).cutCapacity R' = N.cutCapacity R ∧
    networkInCapacity (contractIntoSource N z hzs hzt) R' = networkInCapacity N R := by
  intro R
  let N' := contractIntoSource N z hzs hzt
  let s' : {x : V // x ≠ z} := ⟨N.s, hzs.symm⟩
  have hcompl : Finset.univ \ R = (Finset.univ \ R').image Subtype.val := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, R, Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨hvz, hvnot⟩
      refine ⟨⟨v, hvz⟩, fun hmem ↦ hvnot ⟨⟨v, hvz⟩, hmem, rfl⟩, rfl⟩
    · rintro ⟨x, hxnot, rfl⟩
      refine ⟨x.2, ?_⟩
      rintro ⟨y, hy, hyx⟩
      exact hxnot (Subtype.ext hyx ▸ hy)
  have hcompl_inj : Set.InjOn (Subtype.val : {x : V // x ≠ z} → V)
      ((Finset.univ \ R' : Finset {x : V // x ≠ z}) : Set {x : V // x ≠ z}) :=
    fun _ _ _ _ h ↦ Subtype.ext h
  have hnot_s : ∀ y ∈ Finset.univ \ R', y.1 ≠ N.s := by
    intro y hy hys
    have hys' : y = s' := Subtype.ext hys
    exact (Finset.mem_sdiff.mp hy).2 (hys' ▸ hsR')
  have hR_eq : R = insert z (insert N.s ((R'.erase s').image Subtype.val)) := by
    simp only [R]
    congr 1
    have h1 : insert N.s ((R'.erase s').image Subtype.val) =
        (insert s' (R'.erase s')).image Subtype.val := by
      rw [Finset.image_insert]
    rw [h1, Finset.insert_erase hsR']
  have hz_not : z ∉ insert N.s ((R'.erase s').image Subtype.val) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hzs, fun x _ hx ↦ x.2 hx⟩
  have hs_not : N.s ∉ (R'.erase s').image Subtype.val := by
    simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
    intro x hxs hxeq
    exact hxs.1 (Subtype.ext hxeq)
  constructor
  · have hR'_split : N'.cutCapacity R' =
        (∑ y ∈ Finset.univ \ R', N'.cap s' y) +
          ∑ x ∈ R'.erase s', ∑ y ∈ Finset.univ \ R', N'.cap x y := by
      unfold Network.cutCapacity
      rw [← Finset.add_sum_erase R' _ hsR']
    have hR_split : N.cutCapacity R =
        (∑ v ∈ Finset.univ \ R, N.cap z v) +
          (∑ v ∈ Finset.univ \ R, N.cap N.s v) +
          ∑ u ∈ (R'.erase s').image Subtype.val, ∑ v ∈ Finset.univ \ R, N.cap u v := by
      unfold Network.cutCapacity
      rw [hR_eq, Finset.sum_insert hz_not, Finset.sum_insert hs_not, add_assoc]
    rw [hR'_split, hR_split]
    have hfirst : (∑ y ∈ Finset.univ \ R', N'.cap s' y) =
        (∑ v ∈ Finset.univ \ R, N.cap z v) + (∑ v ∈ Finset.univ \ R, N.cap N.s v) := by
      rw [hcompl, Finset.sum_image hcompl_inj, Finset.sum_image hcompl_inj,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hys : y.1 ≠ N.s := hnot_s y hy
      simp [N', contractIntoSource, s', hys, add_comm]
    have hrest : (∑ x ∈ R'.erase s', ∑ y ∈ Finset.univ \ R', N'.cap x y) =
        ∑ u ∈ (R'.erase s').image Subtype.val, ∑ v ∈ Finset.univ \ R, N.cap u v := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxs : x.1 ≠ N.s := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      rw [hcompl, Finset.sum_image hcompl_inj]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hys : y.1 ≠ N.s := hnot_s y hy
      simp [N', contractIntoSource, hxs, hys]
    omega
  · rw [networkInCapacity_eq_sum, networkInCapacity_eq_sum, hcompl, Finset.sum_image hcompl_inj]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hys : y.1 ≠ N.s := hnot_s y hy
    rw [← Finset.add_sum_erase R' _ hsR', hR_eq, Finset.sum_insert hz_not,
      Finset.sum_insert hs_not, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    have hhead : N'.cap y s' = N.cap y.1 z + N.cap y.1 N.s := by
      simp [N', contractIntoSource, s', hys, add_comm]
    have htail : (∑ x ∈ R'.erase s', N'.cap y x) = ∑ x ∈ R'.erase s', N.cap y.1 x.1 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxs : x.1 ≠ N.s := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      simp [N', contractIntoSource, hys, hxs]
    change N'.cap y s' + ∑ x ∈ R'.erase s', N'.cap y x =
      N.cap y.1 z + (N.cap y.1 N.s + ∑ x ∈ R'.erase s', N.cap y.1 x.1)
    omega

/-- Adding a source-only-entered vertex `z ∉ R` to a minimum `s`-`t` cut `R` preserves
`cutCapacity` (`main.tex:364-369`). -/
private theorem cutCapacity_insert_eq [Fintype V] [DecidableEq V] {N : Network V} {k : ℕ}
    (hst : N.s ≠ N.t) (hmin : NetworkIsMinimallyConnected N k)
    {z : V} (hzs : z ≠ N.s) (hzt : z ≠ N.t)
    (hin_z : ∀ u, 0 < N.cap u z → u = N.s)
    {R : Finset V} (hR : N.IsCut R) (hRk : N.cutCapacity R = k) (hzR : z ∉ R) :
    N.cutCapacity (insert z R) = k := by
  obtain ⟨-, -, hcap_diag, hconserve, -, hnetcut⟩ := minimallyConnected_structure hst hmin
  have hinR0 : networkInCapacity N R = 0 := by
    have := hnetcut R hR
    omega
  have hno_in_R : ∀ u ∉ R, ∀ v ∈ R, N.cap u v = 0 := by
    intro u hu v hv
    have hle : N.cap u v ≤ networkInCapacity N R := by
      rw [networkInCapacity_eq_sum]
      have h1 : N.cap u v ≤ ∑ v' ∈ R, N.cap u v' :=
        Finset.single_le_sum (f := fun v' ↦ N.cap u v') (fun _ _ ↦ Nat.zero_le _) hv
      have h2 : (∑ v' ∈ R, N.cap u v') ≤ ∑ u' ∈ Finset.univ \ R, ∑ v' ∈ R, N.cap u' v' :=
        Finset.single_le_sum (f := fun u' ↦ ∑ v' ∈ R, N.cap u' v') (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
      exact h1.trans h2
    omega
  have hcompl_eq : Finset.univ \ insert z R = (Finset.univ \ R).erase z := by
    ext v
    simp
  have hz_compl : z ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzR⟩
  have h1 : N.cutCapacity (insert z R) =
      (∑ v ∈ (Finset.univ \ R).erase z, N.cap z v) +
        ∑ u ∈ R, ∑ v ∈ (Finset.univ \ R).erase z, N.cap u v := by
    unfold Network.cutCapacity
    rw [hcompl_eq, Finset.sum_insert hzR]
  have h2 : ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, N.cap u v =
      (∑ u ∈ R, N.cap u z) + ∑ u ∈ R, ∑ v ∈ (Finset.univ \ R).erase z, N.cap u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.add_sum_erase _ _ hz_compl]
  have hz_out : ∑ v ∈ (Finset.univ \ R).erase z, N.cap z v = ∑ v : V, N.cap z v := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    by_cases hvz : v = z
    · subst hvz; exact hcap_diag v
    · have hvR : v ∈ R := by
        by_contra hnot
        exact hv (Finset.mem_erase.mpr ⟨hvz, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩⟩)
      exact hno_in_R z hzR v hvR
  have hz_in : ∑ u ∈ R, N.cap u z = ∑ u : V, N.cap u z := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    by_contra hne
    have hpos : 0 < N.cap u z := Nat.pos_of_ne_zero hne
    exact hu (hin_z u hpos ▸ hR.1)
  have hbal_z : ∑ u : V, N.cap u z = ∑ v : V, N.cap z v := hconserve z hzs hzt
  have hRk' : ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, N.cap u v = k := hRk
  omega

/-- Contracting a source-only-entered vertex `z ∉ {s, t}` preserves minimal `k`-connectivity
(`main.tex:357-370`). -/
private theorem minimallyConnected_contractIntoSource [Finite V] [DecidableEq V] {N : Network V}
    {k : ℕ} (hst : N.s ≠ N.t) (hmin : NetworkIsMinimallyConnected N k)
    {z : V} (hzs : z ≠ N.s) (hzt : z ≠ N.t)
    (hin_z : ∀ u, 0 < N.cap u z → u = N.s) :
    NetworkIsMinimallyConnected (contractIntoSource N z hzs hzt) k := by
  let _ : Fintype V := Fintype.ofFinite V
  let N' := contractIntoSource N z hzs hzt
  obtain ⟨hcap_s, -, -, -, -, -⟩ := minimallyConnected_structure hst hmin
  obtain ⟨hNpaths, hNdel⟩ := networkIsMinimallyConnected_iff.mp hmin
  rw [networkIsMinimallyConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [networkHasPaths_iff_forall_isCut]
    intro R' hR'
    have hcutEq := (contractIntoSource_cut_eq N hzs hzt R' hR'.1).1
    rw [hcutEq]
    have hR : N.IsCut (insert z (R'.image Subtype.val)) := by
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨N'.s, hR'.1, rfl⟩), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨hzt.symm, fun x hx hxt ↦ ?_⟩
      have hx' : x = N'.t := Subtype.ext hxt
      exact hR'.2 (hx' ▸ hx)
    exact (networkHasPaths_iff_forall_isCut N k).mp hNpaths _ hR
  · intro x y hxy_pos hpaths
    have hys : y.1 ≠ N.s := by
      intro hys
      by_cases hxs : x.1 = N.s
      · simp [contractIntoSource, hxs, hys] at hxy_pos
      · have h0s : N.cap x.1 N.s = 0 := hcap_s x.1
        have h0z : N.cap x.1 z = 0 := by
          by_contra hne
          exact hxs (hin_z x.1 (Nat.pos_of_ne_zero hne))
        simp [contractIntoSource, hxs, hys, h0s, h0z] at hxy_pos
    have hex_arc : ∃ a : V, (a = x.1 ∨ (x.1 = N.s ∧ a = z)) ∧ 0 < N.cap a y.1 := by
      by_cases hxs : x.1 = N.s
      · simp only [contractIntoSource, hxs, hys, ↓reduceIte] at hxy_pos
        by_cases h1 : 0 < N.cap N.s y.1
        · exact ⟨N.s, Or.inl hxs.symm, h1⟩
        · exact ⟨z, Or.inr ⟨hxs, rfl⟩, by omega⟩
      · simp only [contractIntoSource, hxs, hys, ↓reduceIte] at hxy_pos
        exact ⟨x.1, Or.inl rfl, hxy_pos⟩
    obtain ⟨a, ha_eq, hab_pos⟩ := hex_arc
    have hnot : ¬ ∀ R : Finset V, (networkDecCap N a y.1).IsCut R →
        k ≤ (networkDecCap N a y.1).cutCapacity R := by
      intro hall
      exact hNdel a y.1 hab_pos ((networkHasPaths_iff_forall_isCut _ k).mpr hall)
    push Not at hnot
    obtain ⟨R, hR, hRlt⟩ := hnot
    have hRN : N.IsCut R := hR
    have hRge : k ≤ N.cutCapacity R := (networkHasPaths_iff_forall_isCut N k).mp hNpaths R hRN
    have hdec_eq := cutCapacity_networkDecCap N hab_pos R
    have habR : a ∈ R ∧ y.1 ∉ R := by
      by_contra hnot'
      simp only [hnot', ↓reduceIte, add_zero] at hdec_eq
      omega
    have hRk : N.cutCapacity R = k := by
      simp only [habR.1, habR.2, not_false_eq_true, and_self, ↓reduceIte] at hdec_eq
      omega
    let Rstar : Finset V := insert z R
    have hRstar_cap : N.cutCapacity Rstar = k := by
      by_cases hzR : z ∈ R
      · have : Rstar = R := Finset.insert_eq_of_mem hzR
        rw [this, hRk]
      · exact cutCapacity_insert_eq hst hmin hzs hzt hin_z hRN hRk hzR
    let R' : Finset {w : V // w ≠ z} := Finset.univ.filter fun w ↦ w.1 ∈ Rstar
    have hsR' : N'.s ∈ R' := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hRN.1⟩
    have htR' : N'.t ∉ R' := by
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and, Rstar, Finset.mem_insert,
        not_or]
      exact ⟨hzt.symm, hRN.2⟩
    have hxR' : x ∈ R' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases ha_eq with rfl | ⟨hxs, _⟩
      · exact Finset.mem_insert_of_mem habR.1
      · exact Finset.mem_insert_of_mem (hxs ▸ hRN.1)
    have hyR' : y ∉ R' := by
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and, Rstar, Finset.mem_insert,
        not_or]
      exact ⟨y.2, habR.2⟩
    have hRstar_eq : insert z (R'.image Subtype.val) = Rstar := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_image, R', Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact Finset.mem_insert_self v R
        · exact hw
      · intro hv
        by_cases hvz : v = z
        · exact Or.inl hvz
        · exact Or.inr ⟨⟨v, hvz⟩, hv, rfl⟩
    have hR'cap : N'.cutCapacity R' = k := by
      have hEq := (contractIntoSource_cut_eq N hzs hzt R' hsR').1
      rw [hRstar_eq] at hEq
      exact hEq.trans hRstar_cap
    have hdrop := cutCapacity_networkDecCap N' hxy_pos R'
    simp only [hxR', hyR', not_false_eq_true, and_self, ↓reduceIte] at hdrop
    have hge := (networkHasPaths_iff_forall_isCut _ k).mp hpaths R' ⟨hsR', htR'⟩
    change k ≤ (networkDecCap N' x y).cutCapacity R' at hge
    omega

/-- **Lemma `l:order` (integral-capacity network form)** (`main.tex:322-327`):
every minimally $k$-$st$-connected directed multigraph (capacity network) on $n \ge 2$ vertices
($s \ne t$) admits an ordering $s = v_1, \ldots, v_n = t$ such that every prefix
$C_i = \{v_1, \ldots, v_i\}$ ($i \le n - 1$) is a minimum $st$-cut of capacity $k$ with
$d^{\sf in}(C_i) = 0$. -/
theorem exists_minCut_ordering_network [Fintype V] [DecidableEq V] (N : Network V) {k : ℕ}
    (hst : N.s ≠ N.t) (hmin : NetworkIsMinimallyConnected N k) :
    ∃ (e : Fin (Fintype.card V) ≃ V) (hn : 2 ≤ Fintype.card V),
      e ⟨0, by omega⟩ = N.s ∧
      e ⟨Fintype.card V - 1, by omega⟩ = N.t ∧
      ∀ i : Fin (Fintype.card V), i.val + 1 < Fintype.card V →
        N.IsMinCut (prefixSet e i) ∧
        N.cutCapacity (prefixSet e i) = k ∧
        networkInCapacity N (prefixSet e i) = 0 := by
  suffices ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W] (M : Network W),
      Fintype.card W = n → M.s ≠ M.t → NetworkIsMinimallyConnected M k →
      ∃ (e : Fin n ≃ W) (hn : 2 ≤ n),
        e ⟨0, by omega⟩ = M.s ∧
        e ⟨n - 1, by omega⟩ = M.t ∧
        ∀ i : Fin n, i.val + 1 < n →
          M.IsMinCut (prefixSet e i) ∧
          M.cutCapacity (prefixSet e i) = k ∧
          networkInCapacity M (prefixSet e i) = 0 by
    exact this (Fintype.card V) V N rfl hst hmin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ M hcard hstM hminM
    have h2 : 2 ≤ n := by
      have hpair : ({M.s, M.t} : Finset W).card = 2 := Finset.card_pair hstM
      have hle : ({M.s, M.t} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
      omega
    obtain ⟨hcap_s, hcap_t, hcap_diag, -, houts, -⟩ :=
      minimallyConnected_structure hstM hminM
    have hMpaths : NetworkHasPaths M k := (networkIsMinimallyConnected_iff.mp hminM).1
    by_cases hn2 : n = 2
    · subst hn2
      have hst_univ : ({M.s, M.t} : Finset W) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hstM, hcard])
      let e : Fin 2 ≃ W :=
        { toFun := fun i ↦ if i.val = 0 then M.s else M.t
          invFun := fun w ↦ if w = M.s then ⟨0, by omega⟩ else ⟨1, by omega⟩
          left_inv := fun i ↦ by fin_cases i <;> simp [hstM.symm]
          right_inv := fun w ↦ by
            have hw : w ∈ ({M.s, M.t} : Finset W) := hst_univ.symm ▸ Finset.mem_univ w
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp
            · rw [Finset.mem_singleton.mp hw']
              simp [hstM.symm] }
      refine ⟨e, le_rfl, rfl, rfl, fun i hi ↦ ?_⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi0]
      have hpref : prefixSet e ⟨0, by omega⟩ = {M.s} := by
        ext w
        simp only [mem_prefixSet, Finset.mem_singleton]
        constructor
        · intro hle
          by_cases hws : w = M.s
          · exact hws
          · simp [e, hws] at hle
        · rintro rfl
          simp [e]
      rw [hpref]
      have hcut : M.IsCut {M.s} := ⟨Finset.mem_singleton_self _, by simp [hstM.symm]⟩
      have hcap_eq : M.cutCapacity {M.s} = k := by
        unfold Network.cutCapacity
        simp only [Finset.sum_singleton]
        have hcomp : ∑ v ∈ Finset.univ \ {M.s}, M.cap M.s v = ∑ v : W, M.cap M.s v := by
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
          have hvs : v = M.s := by
            by_contra hne
            exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne]⟩)
          subst hvs
          exact hcap_diag M.s
        rw [hcomp, houts]
      have hin_eq : networkInCapacity M {M.s} = 0 := by
        rw [networkInCapacity_eq_sum]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        simp [hcap_s u]
      refine ⟨⟨hcut, fun T hT ↦ ?_⟩, hcap_eq, hin_eq⟩
      rw [hcap_eq]
      exact (networkHasPaths_iff_forall_isCut M k).mp hMpaths T hT
    · have hn3 : 3 ≤ n := by omega
      let S : Finset W := Finset.univ \ {M.s, M.t}
      have hScard : S.card = n - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, Finset.card_pair hstM]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hacyc : ∀ a b : W, 0 < M.cap a b →
          ¬ Relation.ReflTransGen (fun x y ↦ 0 < M.cap x y) b a :=
        fun _ _ h ↦ minimallyConnected_acyclic hstM hminM h
      obtain ⟨z, hzS, hzsrc⟩ := exists_source_of_acyclic hacyc hSne
      have hzs : z ≠ M.s := fun h ↦
        (Finset.mem_sdiff.mp hzS).2 (h ▸ Finset.mem_insert_self _ _)
      have hzt : z ≠ M.t := fun h ↦
        (Finset.mem_sdiff.mp hzS).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hin_z : ∀ u : W, 0 < M.cap u z → u = M.s := by
        intro u huz
        by_contra hus
        by_cases hut : u = M.t
        · subst hut; have := hcap_t z; omega
        · have huS : u ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hus, hut]⟩
          exact hzsrc u huS huz
      let W' := {x : W // x ≠ z}
      let M' := contractIntoSource M z hzs hzt
      have hcard' : Fintype.card W' = n - 1 := by
        have h1 : Fintype.card {x : W // x = z} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl (fun x : W ↦ x = z), h1, hcard]
      have hst' : M'.s ≠ M'.t := fun h ↦ hstM (congrArg Subtype.val h)
      have hmin' : NetworkIsMinimallyConnected M' k :=
        minimallyConnected_contractIntoSource hstM hminM hzs hzt hin_z
      obtain ⟨e', hn', he'0, he'last, hpref'⟩ :=
        ih (n - 1) (by omega) W' M' hcard' hst' hmin'
      let toF : Fin n → W := fun i ↦
        if h0 : i.val = 0 then M.s
        else if h1 : i.val = 1 then z
        else (e' ⟨i.val - 1, by omega⟩).1
      let invF : W → Fin n := fun w ↦
        if hw : w = z then ⟨1, by omega⟩
        else
          let j := e'.symm ⟨w, hw⟩
          if j.val = 0 then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩
      have he'symm_s : e'.symm M'.s = ⟨0, by omega⟩ := by
        rw [← he'0, Equiv.symm_apply_apply]
      have hleft : Function.LeftInverse invF toF := by
        intro i
        dsimp [toF, invF]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte, hzs.symm]
          have hsym : e'.symm ⟨M.s, hzs.symm⟩ = ⟨0, by omega⟩ := he'symm_s
          simp only [hsym, ↓reduceIte]
          exact Fin.ext h0.symm
        · by_cases h1 : i.val = 1
          · simp only [h0, ↓reduceDIte]
            simp only [h1, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          · simp only [h0, h1, ↓reduceDIte]
            have hne_z : (e' ⟨i.val - 1, by omega⟩).1 ≠ z := (e' ⟨i.val - 1, by omega⟩).2
            simp only [hne_z, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            have hpos : ¬ (⟨i.val - 1, by omega⟩ : Fin (n - 1)).val = 0 := by dsimp; omega
            simp only [hpos, ↓reduceIte]
            exact Fin.ext (by dsimp; omega)
      have hright : Function.RightInverse invF toF := by
        intro w
        by_cases hwz : w = z
        · have hi : invF w = ⟨1, by omega⟩ := by dsimp [invF]; simp [hwz]
          rw [hi]
          exact hwz.symm
        · by_cases hj0 : (e'.symm ⟨w, hwz⟩).val = 0
          · have hi : invF w = ⟨0, by omega⟩ := by dsimp [invF]; simp [hwz, hj0]
            rw [hi]
            dsimp [toF]
            have hj_eq : e'.symm ⟨w, hwz⟩ = ⟨0, by omega⟩ := Fin.ext hj0
            have h' : e' (e'.symm ⟨w, hwz⟩) = ⟨w, hwz⟩ := e'.apply_symm_apply ⟨w, hwz⟩
            rw [hj_eq, he'0] at h'
            exact congrArg Subtype.val h'
          · have hi : invF w = ⟨(e'.symm ⟨w, hwz⟩).val + 1, by omega⟩ := by
              dsimp [invF]; simp [hwz, hj0]
            rw [hi]
            have hne1 : ¬ (e'.symm ⟨w, hwz⟩).val + 1 = 1 := by omega
            dsimp [toF]
            simp only [hne1, ↓reduceIte]
            exact congrArg Subtype.val (e'.apply_symm_apply ⟨w, hwz⟩)
      let e : Fin n ≃ W := ⟨toF, invF, hleft, hright⟩
      have he0 : e ⟨0, by omega⟩ = M.s := by simp [e, toF]
      have helast : e ⟨n - 1, by omega⟩ = M.t := by
        have h1 : ¬ n - 1 = 0 := by omega
        have h2 : ¬ n - 1 = 1 := by omega
        simp only [e, Equiv.coe_fn_mk, toF, h1, h2, ↓reduceDIte]
        exact congrArg Subtype.val he'last
      refine ⟨e, h2, he0, helast, fun i hi ↦ ?_⟩
      by_cases hi0 : i.val = 0
      · have hpref0 : prefixSet e i = {M.s} := by
          ext w
          rw [mem_prefixSet, Finset.mem_singleton]
          constructor
          · intro hle
            have hw0 : e.symm w = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have := congrArg e hw0
            simpa [he0] using this
          · rintro rfl
            have hsym : e.symm M.s = ⟨0, by omega⟩ := by rw [← he0, Equiv.symm_apply_apply]
            rw [hsym]
            exact Nat.zero_le _
        rw [hpref0]
        have hcut : M.IsCut {M.s} := ⟨Finset.mem_singleton_self _, by simp [hstM.symm]⟩
        have hcap_eq : M.cutCapacity {M.s} = k := by
          unfold Network.cutCapacity
          simp only [Finset.sum_singleton]
          have hcomp : ∑ v ∈ Finset.univ \ {M.s}, M.cap M.s v = ∑ v : W, M.cap M.s v := by
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
            have hvs : v = M.s := by
              by_contra hne
              exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne]⟩)
            subst hvs
            exact hcap_diag M.s
          rw [hcomp, houts]
        have hin_eq : networkInCapacity M {M.s} = 0 := by
          rw [networkInCapacity_eq_sum]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp [hcap_s u]
        refine ⟨⟨hcut, fun T hT ↦ ?_⟩, hcap_eq, hin_eq⟩
        rw [hcap_eq]
        exact (networkHasPaths_iff_forall_isCut M k).mp hMpaths T hT
      · let i' : Fin (n - 1) := ⟨i.val - 1, by omega⟩
        have hi'lt : i'.val + 1 < n - 1 := by dsimp [i']; omega
        obtain ⟨hminCut', hcap', hin'⟩ := hpref' i' hi'lt
        have hpref_lift : prefixSet e i = insert z ((prefixSet e' i').image Subtype.val) := by
          ext w
          simp only [mem_prefixSet, Finset.mem_insert, Finset.mem_image]
          by_cases hwz : w = z
          · rw [hwz]
            have hz1 : (e.symm z).val = 1 := by simp [e, invF]
            rw [hz1]
            simp only [true_or, iff_true]
            omega
          · simp only [hwz, false_or]
            have hsym_eq : (e.symm w).val =
                if (e'.symm ⟨w, hwz⟩).val = 0 then 0 else (e'.symm ⟨w, hwz⟩).val + 1 := by
              change (invF w).val = _
              dsimp [invF]
              simp only [hwz, ↓reduceDIte]
              split_ifs <;> rfl
            rw [hsym_eq]
            constructor
            · intro hle
              refine ⟨⟨w, hwz⟩, ?_, rfl⟩
              change (e'.symm ⟨w, hwz⟩).val ≤ i.val - 1
              split_ifs at hle with hj0 <;> omega
            · rintro ⟨x, hx, rfl⟩
              have hx' : (e'.symm x).val ≤ i.val - 1 := hx
              have hx_eq : x = ⟨x.1, hwz⟩ := rfl
              rw [← hx_eq]
              split_ifs with hj0 <;> omega
        have hsR' : M'.s ∈ prefixSet e' i' := hminCut'.1.1
        have hbridge := contractIntoSource_cut_eq M hzs hzt (prefixSet e' i') hsR'
        rw [hpref_lift]
        have hcut_eq : M.cutCapacity (insert z ((prefixSet e' i').image Subtype.val)) = k := by
          rw [← hbridge.1, hcap']
        have hin_eq : networkInCapacity M (insert z ((prefixSet e' i').image Subtype.val)) = 0 := by
          rw [← hbridge.2, hin']
        have hcutM : M.IsCut (insert z ((prefixSet e' i').image Subtype.val)) := by
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨M'.s, hsR', rfl⟩), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
          refine ⟨hzt.symm, fun x hx hxt ↦ ?_⟩
          have hx' : x = M'.t := Subtype.ext hxt
          exact hminCut'.1.2 (hx' ▸ hx)
        refine ⟨⟨hcutM, fun T hT ↦ ?_⟩, hcut_eq, hin_eq⟩
        rw [hcut_eq]
        exact (networkHasPaths_iff_forall_isCut M k).mp hMpaths T hT

/-- **Lemma `l:order` (directed multigraph form)** (`main.tex:322-327`):
every minimally $k$-$st$-arc-connected finite multidigraph with $s \ne t$ admits an ordering
$s = v_1, \ldots, v_n = t$ whose prefixes $C_i$ ($i \le n - 1$) are minimum $st$-cuts with
$d^{\sf out}(C_i) = k$ and $d^{\sf in}(C_i) = 0$. -/
theorem exists_minCut_ordering_multidigraph [Fintype V] {E : Type*} [Fintype E]
    (src tgt : E → V) {s t : V} {k : ℕ} (hst : s ≠ t)
    (hmin : MultidigraphIsMinimallyArcConnected src tgt s t k) :
    ∃ (e : Fin (Fintype.card V) ≃ V) (hn : 2 ≤ Fintype.card V),
      e ⟨0, by omega⟩ = s ∧
      e ⟨Fintype.card V - 1, by omega⟩ = t ∧
      ∀ i : Fin (Fintype.card V), i.val + 1 < Fintype.card V →
        multidigraphOutDeg src tgt (prefixSet e i) = k ∧
        multidigraphInDeg src tgt (prefixSet e i) = 0 ∧
        ∀ R : Finset V, s ∈ R → t ∉ R → k ≤ multidigraphOutDeg src tgt R := by
  classical
  obtain ⟨hMpaths, hMdel⟩ := multidigraphIsMinimallyArcConnected_iff.mp hmin
  let N : Network V :=
    { cap := fun u v ↦ (Finset.univ.filter fun e : E ↦ src e = u ∧ tgt e = v).card
      s := s
      t := t }
  have hcut_eq : ∀ R : Finset V, N.cutCapacity R = multidigraphOutDeg src tgt R := by
    intro R
    rw [Network.cutCapacity, multidigraphOutDeg_eq_card_filter]
    have hunion : (Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R) =
        R.biUnion fun u ↦ (Finset.univ \ R).biUnion fun v ↦
          Finset.univ.filter fun e : E ↦ src e = u ∧ tgt e = v := by
      ext e
      simp
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ (Finset.card_biUnion fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_).symm
      simp only [Finset.mem_filter] at he₁ he₂
      exact he₁.2.2.symm.trans he₂.2.2
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter] at he₁ he₂
      obtain ⟨_, _, _, hu₁, _⟩ := he₁
      obtain ⟨_, _, _, hu₂, _⟩ := he₂
      exact hne (hu₁.symm.trans hu₂)
  have hin_eq : ∀ R : Finset V, networkInCapacity N R = multidigraphInDeg src tgt R := by
    intro R
    rw [networkInCapacity_eq_sum, multidigraphInDeg_eq_card_filter]
    have hunion : (Finset.univ.filter fun e : E ↦ src e ∉ R ∧ tgt e ∈ R) =
        (Finset.univ \ R).biUnion fun u ↦ R.biUnion fun v ↦
          Finset.univ.filter fun e : E ↦ src e = u ∧ tgt e = v := by
      ext e
      simp
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ (Finset.card_biUnion fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_).symm
      simp only [Finset.mem_filter] at he₁ he₂
      exact he₁.2.2.symm.trans he₂.2.2
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter] at he₁ he₂
      obtain ⟨_, _, _, hu₁, _⟩ := he₁
      obtain ⟨_, _, _, hu₂, _⟩ := he₂
      exact hne (hu₁.symm.trans hu₂)
  have hminN : NetworkIsMinimallyConnected N k := by
    rw [networkIsMinimallyConnected_iff]
    refine ⟨?_, ?_⟩
    · rw [networkHasPaths_iff_forall_isCut]
      intro R hR
      rw [hcut_eq R, multidigraphOutDeg_eq_card_filter]
      have hcutM := Cslib.Multidigraph.isArcCut_outArcs src tgt hR.1 hR.2
      have hle := (exists_multidigraph_arcDisjoint_iff_forall_isArcCut src tgt s t k).mp
        (multidigraphHasArcDisjointPaths_iff.mp hMpaths)
        (Cslib.Multidigraph.outArcs src tgt R) hcutM
      have hout_eq : Cslib.Multidigraph.outArcs src tgt R =
          Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R := by
        ext e
        simp [Cslib.Multidigraph.mem_outArcs]
      simpa [hout_eq] using hle
    · intro a b hab hdec
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hab
      obtain ⟨-, ha, hb⟩ := Finset.mem_filter.mp he₀
      have hsub : MultidigraphHasArcDisjointPaths
          (fun e : {e : E // e ≠ e₀} ↦ src e.1) (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) s t k := by
        rw [multidigraphHasArcDisjointPaths_iff,
          exists_multidigraph_arcDisjoint_iff_forall_isArcCut]
        intro C hC
        obtain ⟨R, hsR, htR, Q, hQ, hdisj⟩ := exists_multidigraph_arcDisjoint_eq_outArcs
          (fun e : {e : E // e ≠ e₀} ↦ src e.1) (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) hst
        have hC_ge : (Cslib.Multidigraph.outArcs
            (fun e : {e : E // e ≠ e₀} ↦ src e.1)
            (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) R).card ≤ C.card :=
          Cslib.Multidigraph.card_le_card_of_disjoint_of_isArcCut _ _ hQ hdisj hC
        have hRcap : (networkDecCap N a b).cutCapacity R =
            (Cslib.Multidigraph.outArcs
              (fun e : {e : E // e ≠ e₀} ↦ src e.1)
              (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) R).card := by
          have hout_sub : (Cslib.Multidigraph.outArcs
              (fun e : {e : E // e ≠ e₀} ↦ src e.1)
              (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) R).card =
              ((Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R).erase e₀).card := by
            refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
            · rw [Cslib.Multidigraph.mem_outArcs] at he
              exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
            · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
              refine ⟨⟨e, hne⟩, ?_, rfl⟩
              rw [Cslib.Multidigraph.mem_outArcs]
              exact (Finset.mem_filter.mp hmem).2
          rw [hout_sub]
          have hdec_eq := cutCapacity_networkDecCap N hab R
          have h3 := hcut_eq R
          rw [multidigraphOutDeg_eq_card_filter] at h3
          split_ifs at hdec_eq with habR
          · have he₀_mem : e₀ ∈ Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm ▸ habR.1, hb.symm ▸ habR.2⟩
            have h1 := Finset.card_erase_add_one he₀_mem
            omega
          · have he₀_not : e₀ ∉ Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha, hb]
              exact habR
            rw [Finset.erase_eq_of_notMem he₀_not]
            omega
        have hge := (networkHasPaths_iff_forall_isCut _ k).mp hdec R ⟨hsR, htR⟩
        omega
      exact hMdel e₀ hsub
  obtain ⟨e, hn, he0, helast, hord⟩ := exists_minCut_ordering_network N hst hminN
  refine ⟨e, hn, he0, helast, fun i hi ↦ ?_⟩
  obtain ⟨-, hcap, hin⟩ := hord i hi
  refine ⟨by rw [← hcut_eq, hcap], by rw [← hin_eq, hin], fun R hsR htR ↦ ?_⟩
  rw [← hcut_eq]
  exact (networkHasPaths_iff_forall_isCut N k).mp
    (networkIsMinimallyConnected_iff.mp hminN).1 R ⟨hsR, htR⟩

/-- **Lemma `l:order` (directed graph form)** (`main.tex:322-327`):
every minimally $k$-$st$-arc-connected directed graph `D : Digraph V` with $s \ne t$ admits an
ordering $s = v_1, \ldots, v_n = t$ whose prefixes $C_i$ ($i \le n - 1$) are minimum $st$-cuts
with $d_D^{\sf out}(C_i) = k$ and $d_D^{\sf in}(C_i) = 0$. -/
theorem exists_minCut_ordering_digraph [Fintype V] (D : Digraph V) {s t : V}
    {k : ℕ} (hst : s ≠ t) (hmin : DigraphIsMinimallyArcConnected D s t k) :
    ∃ (e : Fin (Fintype.card V) ≃ V) (hn : 2 ≤ Fintype.card V),
      e ⟨0, by omega⟩ = s ∧
      e ⟨Fintype.card V - 1, by omega⟩ = t ∧
      ∀ i : Fin (Fintype.card V), i.val + 1 < Fintype.card V →
        digraphOutDeg D (prefixSet e i) = k ∧
        digraphInDeg D (prefixSet e i) = 0 ∧
        ∀ R : Finset V, s ∈ R → t ∉ R → k ≤ digraphOutDeg D R := by
  classical
  obtain ⟨hDpaths, hDdel⟩ := digraphIsMinimallyArcConnected_iff.mp hmin
  let N : Network V :=
    { cap := fun u v ↦ if D.Adj u v then 1 else 0
      s := s
      t := t }
  have hpos_eq : N.posCapDigraph = D := by
    ext u v
    simp only [Network.posCapDigraph, N]
    split_ifs with h <;> simp [h]
  have hcut_eq : ∀ R : Finset V, N.cutCapacity R = digraphOutDeg D R := by
    intro R
    rw [Network.cutCapacity, digraphOutDeg_eq_card_filter]
    simp only [N]
    have hfilt : ((digraphArcFinset D).filter fun p : V × V ↦ p.1 ∈ R ∧ p.2 ∉ R) =
        (R ×ˢ (Finset.univ \ R)).filter fun p : V × V ↦ D.Adj p.1 p.2 := by
      ext p
      simp only [Finset.mem_filter, mem_digraphArcFinset, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    rw [hfilt, Finset.card_filter, Finset.sum_product]
  have hin_eq : ∀ R : Finset V, networkInCapacity N R = digraphInDeg D R := by
    intro R
    rw [networkInCapacity_eq_sum, digraphInDeg_eq_card_filter]
    simp only [N]
    have hfilt : ((digraphArcFinset D).filter fun p : V × V ↦ p.1 ∉ R ∧ p.2 ∈ R) =
        ((Finset.univ \ R) ×ˢ R).filter fun p : V × V ↦ D.Adj p.1 p.2 := by
      ext p
      simp only [Finset.mem_filter, mem_digraphArcFinset, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    rw [hfilt, Finset.card_filter, Finset.sum_product]
  have hminN : NetworkIsMinimallyConnected N k := by
    rw [networkIsMinimallyConnected_iff]
    refine ⟨?_, ?_⟩
    · rw [networkHasPaths_iff]
      obtain ⟨P, hP, hdisj⟩ := digraphHasArcDisjointPaths_iff.mp hDpaths
      refine ⟨P, fun i ↦ by rw [hpos_eq]; exact hP i, fun u v ↦ ?_⟩
      by_cases huv : D.Adj u v
      · simp only [N, huv, ↓reduceIte]
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        by_contra hne
        exact hdisj hne (u, v) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      · simp only [N, huv, ↓reduceIte]
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hmem
        exact huv (Digraph.isChain_iff_forall_mem_zip_tail.mp (hP i).2.2.2 (u, v) hmem)
    · intro a b hab hdec
      have habD : D.Adj a b := by
        by_contra h
        simp [N, h] at hab
      let D' : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ ¬ (u = a ∧ v = b)⟩
      have hpos' : (networkDecCap N a b).posCapDigraph = D' := by
        ext u v
        simp only [Network.posCapDigraph, networkDecCap_cap, N, D']
        by_cases h1 : u = a ∧ v = b
        · rcases h1 with ⟨rfl, rfl⟩
          simp [habD]
        · by_cases h2 : D.Adj u v <;> simp [h1, h2]
      obtain ⟨P, hP, hcap⟩ := networkHasPaths_iff.mp hdec
      have hpathsD' : DigraphHasArcDisjointPaths D' s t k := by
        rw [digraphHasArcDisjointPaths_iff]
        refine ⟨P, fun i ↦ by rw [← hpos']; exact hP i, fun i j hij ⟨u, v⟩ hei hej ↦ ?_⟩
        have hle1 : (networkDecCap N a b).cap u v ≤ 1 := by
          rw [networkDecCap_cap]
          dsimp [N]
          split_ifs <;> omega
        have hcard2 :
            2 ≤ (Finset.univ.filter fun l : Fin k ↦ (u, v) ∈ (P l).zip (P l).tail).card := by
          have hsub : ({i, j} : Finset (Fin k)) ⊆
              Finset.univ.filter fun l : Fin k ↦ (u, v) ∈ (P l).zip (P l).tail := by
            intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hl'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩
            · rw [Finset.mem_singleton.mp hl']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩
          calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
            _ ≤ _ := Finset.card_le_card hsub
        have hle := hcap u v
        omega
      exact hDdel D' (fun _ _ h ↦ h.1) ⟨a, b, habD, fun h ↦ h.2 ⟨rfl, rfl⟩⟩ hpathsD'
  obtain ⟨e, hn, he0, helast, hord⟩ := exists_minCut_ordering_network N hst hminN
  refine ⟨e, hn, he0, helast, fun i hi ↦ ?_⟩
  obtain ⟨-, hcap, hin⟩ := hord i hi
  refine ⟨by rw [← hcut_eq, hcap], by rw [← hin_eq, hin], fun R hsR htR ↦ ?_⟩
  rw [← hcut_eq]
  exact (networkHasPaths_iff_forall_isCut N k).mp
    (networkIsMinimallyConnected_iff.mp hminN).1 R ⟨hsR, htR⟩

end LemmaOrder

end Papers.arxiv_2208_09373
