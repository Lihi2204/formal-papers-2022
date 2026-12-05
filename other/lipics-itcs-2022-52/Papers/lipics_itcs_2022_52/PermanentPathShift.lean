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
public import Papers.lipics_itcs_2022_52.PermanentGadget
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Section 6 (Part 2): Giant 2-Connected Core and Path-Shift Isomorphisms for the Permanent

This module provides the structural graph-theoretic and automorphism lemmas used in the
Duplicator winning strategy for the permanent (Section 6, Theorem 29):

* **Support Lifting** (`mem_lift_alt_imp`): every matrix entry in the lifted support of a
  `k`-pebble configuration (`k + 3 ≤ n`) has both its row and column pebbled.
* **Giant 2-Connected Core** (`exists_left_two_core_nbrs`): in any `(k + 1)`-well-connected
  3-regular bipartite graph `Γ` on `(m, m)` vertices (`1 ≤ m`) and any separator `Q` of size `≤ k`,
  the giant 2-connected core `Core(Q)` contains a left vertex `Sum.inl u` with two distinct right
  neighbors `Sum.inr v₁, Sum.inr v₂ ∈ Core(Q)`.
* **Path-Shift Isomorphisms** (`exists_pathShift`): any simple path `p` in `Γ` from `Sum.inl u` to
  `Sum.inl u'` lifts to an even isomorphism `(βL, βR) ∈ Alt(PermL m) × Alt(PermR m)` transforming
  `permAdjTwist Γ (u, ju)` into `permAdjTwist Γ (u', ju')`, fixing all cap vertices, all blocks
  outside `p`, all edges outside `p`, and (when the first edge of `p` has slot `ju`) fixing the
  inner block `I_u`.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv

public section

/-! ### Part 1: Lifting Support and Simple Paths -/

/-- Every matrix entry `(i, j)` in the `Alt_n × Alt_n`-lifted support of `pebbledLeft pos`
(`k + 3 ≤ n`) has both `Sum.inl i` and `Sum.inr j` pebbled. -/
theorem mem_lift_alt_imp {n k : ℕ} (hkn : k + 3 ≤ n)
    (pos : Fin k → Option ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))) {ij : Fin n × Fin n}
    (hij : ij ∈ (matrixAltIndexedSet n).lift (pebbledLeft pos)) :
    Sum.inl ij.1 ∈ pebbledLeft pos ∧ Sum.inr ij.2 ∈ pebbledLeft pos := by
  classical
  have hcard_le : ∀ (ι : Fin n → Fin n ⊕ Fin n), Function.Injective ι →
      (Finset.univ.filter fun x : Fin n => ι x ∈ pebbledLeft pos).card ≤ k := by
    intro ι hinj
    let img : Finset (Fin n ⊕ Fin n) := Finset.univ.biUnion fun j : Fin k =>
      match pos j with | none => ∅ | some p => {p.1}
    have hsub : (Finset.univ.filter fun x : Fin n => ι x ∈ pebbledLeft pos).image ι ⊆ img := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, b, hj⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
    have himg_le : img.card ≤ k := by
      calc img.card
          ≤ ∑ j : Fin k, (match pos j with
              | none => (∅ : Finset (Fin n ⊕ Fin n)) | some p => {p.1}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin k, 1 := by
            apply Finset.sum_le_sum
            intro j _
            cases pos j <;> simp
        _ = k := by simp
    calc (Finset.univ.filter fun x : Fin n => ι x ∈ pebbledLeft pos).card
        = ((Finset.univ.filter fun x : Fin n => ι x ∈ pebbledLeft pos).image ι).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ img.card := Finset.card_le_card hsub
      _ ≤ k := himg_le
  have hex_two : ∀ (ι : Fin n → Fin n ⊕ Fin n) (hinj : Function.Injective ι) (x₀ : Fin n),
      ι x₀ ∉ pebbledLeft pos →
      ∃ x₁ x₂ : Fin n, x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
        ι x₁ ∉ pebbledLeft pos ∧ ι x₂ ∉ pebbledLeft pos := by
    intro ι hinj x₀ hx₀
    let U := (Finset.univ.filter fun x : Fin n => ι x ∉ pebbledLeft pos).erase x₀
    have hU : 2 ≤ U.card := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun x => ι x ∈ pebbledLeft pos)
      have hle := hcard_le ι hinj
      have hmem : x₀ ∈ Finset.univ.filter (fun x : Fin n => ι x ∉ pebbledLeft pos) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
      have heq := Finset.card_erase_of_mem hmem
      simp only [Finset.card_univ, Fintype.card_fin] at hsplit
      dsimp only [U]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    exact ⟨a, b, (Finset.mem_erase.mp ha).1.symm, (Finset.mem_erase.mp hb).1.symm, hab,
      (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2⟩
  constructor
  · by_contra hr
    obtain ⟨r₁, r₂, hne1, hne2, hne12, hr₁, hr₂⟩ := hex_two Sum.inl Sum.inl_injective ij.1 hr
    let σ : Perm (Fin n) := Equiv.swap ij.1 r₁ * Equiv.swap r₁ r₂
    have hσ_sign : Perm.sign σ = 1 := by simp [σ, Perm.sign_swap hne1, Perm.sign_swap hne12]
    let p : altProdSubgroup n := ⟨(σ, 1),
      ⟨Perm.mem_alternatingGroup.mpr hσ_sign, Perm.mem_alternatingGroup.mpr (by simp)⟩⟩
    let π := altProdEquiv n p
    have hfix : ∀ a ∈ pebbledLeft pos, π.1 a = a := by
      intro a ha
      rcases a with x | y
      · change Sum.inl (σ x) = Sum.inl x; congr 1
        have hx0 : x ≠ ij.1 := fun h => hr (h ▸ ha)
        have hx1 : x ≠ r₁ := fun h => hr₁ (h ▸ ha)
        have hx2 : x ≠ r₂ := fun h => hr₂ (h ▸ ha)
        simp [σ, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      · rfl
    have heq := hij π hfix
    rw [matrixAltIndexedSet_smul] at heq
    have h1 : σ ij.1 = ij.1 := (Prod.mk.inj heq).1
    have h2 : σ ij.1 = r₁ := by simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact hne1 (h1.symm.trans h2)
  · by_contra hc
    obtain ⟨c₁, c₂, hne1, hne2, hne12, hc₁, hc₂⟩ := hex_two Sum.inr Sum.inr_injective ij.2 hc
    let τ : Perm (Fin n) := Equiv.swap ij.2 c₁ * Equiv.swap c₁ c₂
    have hτ_sign : Perm.sign τ = 1 := by simp [τ, Perm.sign_swap hne1, Perm.sign_swap hne12]
    let p : altProdSubgroup n := ⟨(1, τ),
      ⟨Perm.mem_alternatingGroup.mpr (by simp), Perm.mem_alternatingGroup.mpr hτ_sign⟩⟩
    let π := altProdEquiv n p
    have hfix : ∀ a ∈ pebbledLeft pos, π.1 a = a := by
      intro a ha
      rcases a with x | y
      · rfl
      · change Sum.inr (τ y) = Sum.inr y; congr 1
        have hy0 : y ≠ ij.2 := fun h => hc (h ▸ ha)
        have hy1 : y ≠ c₁ := fun h => hc₁ (h ▸ ha)
        have hy2 : y ≠ c₂ := fun h => hc₂ (h ▸ ha)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
    have heq := hij π hfix
    rw [matrixAltIndexedSet_smul] at heq
    have h1 : τ ij.2 = ij.2 := (Prod.mk.inj heq).2
    have h2 : τ ij.2 = c₁ := by simp [τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact hne1 (h1.symm.trans h2)

/-- Any reflexive-transitive path `Relation.ReflTransGen R x y` shortens to a `Nodup` list path. -/
theorem exists_nodup_path {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) :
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
    · obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
      let p' := p.take (k + 1)
      have hlen : p'.length = k + 1 := List.length_take_of_le (by omega)
      have hne' : p' ≠ [] := by intro h0; have := congrArg List.length h0; simp [hlen] at this
      refine ⟨p', hnd.sublist (List.take_sublist _ _), hne', ?_, ?_, ?_⟩
      · have h0 : p'[0]'(by omega) = p[0]'(by omega) := List.getElem_take
        rw [List.head_eq_getElem_zero, h0, ← List.head_eq_getElem_zero hne, hhead]
      · rw [List.getLast_eq_getElem]
        have hk' : p'.length - 1 = k := by omega
        simp only [hk', p', List.getElem_take, hkc]
      · intro i hi
        have hi' : i + 1 < p.length := by omega
        simpa [p', List.getElem_take] using hadj i hi'
    · let p' := p ++ [c]
      have hne' : p' ≠ [] := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _)
      refine ⟨p', List.nodup_append.mpr ⟨hnd, List.nodup_singleton c, fun a ha a' ha' => by
        rw [List.mem_singleton.mp ha']; exact fun heq => hc (heq ▸ ha)⟩, hne', ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hne, hhead]
      · exact List.getLast_concat
      · intro i hi
        have hlen : p'.length = p.length + 1 := by simp [p']
        by_cases hilt : i + 1 < p.length
        · have h1 : p'[i]'(by omega) = p[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : p'[i + 1]'hi = p[i + 1]'hilt := List.getElem_append_left hilt
          rw [h1, h2]; exact hadj i hilt
        · have hieq : i = p.length - 1 := by omega
          have hppos : 0 < p.length := List.length_pos_of_ne_nil hne
          have h1 : p'[i]'(by omega) = b := by
            rw [List.getElem_append_left (by omega)]
            simpa [hieq, List.getLast_eq_getElem] using hlast
          have h2 : p'[i + 1]'hi = c := by
            have heq : i + 1 = p.length := by omega
            simp only [p', heq, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
          rw [h1, h2]; exact hbc

/-! ### Part 2: Giant Component and Giant 2-Connected Core -/

/-- `inGiant Γ S x` holds when `x ∉ S` lies in a connected component of `Γ \ S` of size `> m`. -/
@[expose] def inGiant {m : ℕ} (Γ : CubicBipartiteGraph m) (S : Finset (Fin m ⊕ Fin m))
    (x : Fin m ⊕ Fin m) : Prop :=
  x ∈ Sᶜ ∧
    m < (@Finset.filter _ (fun y => Γ.ReachableIn Sᶜ x y)
      (fun _ => Classical.propDecidable _) Sᶜ).card

private lemma inGiant_nonempty {m k : ℕ} (Γ : CubicBipartiteGraph m)
    (hwc : IsWellConnected Γ (k + 1)) {S : Finset (Fin m ⊕ Fin m)} (hS : S.card ≤ k + 1) :
    ∃ x : Fin m ⊕ Fin m, inGiant Γ S x := by
  classical
  have hnotsep : ¬ IsBalancedSeparator Γ S := fun hsep => by have := hwc S hsep; omega
  rw [isBalancedSeparator_iff] at hnotsep
  push Not at hnotsep
  obtain ⟨x, hx, hgt⟩ := hnotsep
  exact ⟨x, hx, hgt⟩

/-- Any two vertices in `inGiant Γ S` are mutually reachable in `Sᶜ`. -/
theorem inGiant_reachable {m : ℕ} (Γ : CubicBipartiteGraph m) (S : Finset (Fin m ⊕ Fin m))
    {x y : Fin m ⊕ Fin m} (hx : inGiant Γ S x) (hy : inGiant Γ S y) :
    Γ.ReachableIn Sᶜ x y := by
  classical
  by_contra hnr
  let Cx := Sᶜ.filter fun z => Γ.ReachableIn Sᶜ x z
  let Cy := Sᶜ.filter fun z => Γ.ReachableIn Sᶜ y z
  have hdisj : Disjoint Cx Cy := Finset.disjoint_left.mpr fun z hzx hzy =>
    hnr (Γ.reachableIn_trans Sᶜ (Finset.mem_filter.mp hzx).2
      (Γ.reachableIn_symm Sᶜ (Finset.mem_filter.mp hzy).2))
  have hcard : Cx.card + Cy.card ≤ 2 * m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (Cx ∪ Cy).card ≤ (Finset.univ : Finset (Fin m ⊕ Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * m := by simp [two_mul]
  have h1 : m < Cx.card := hx.2
  have h2 : m < Cy.card := hy.2
  omega

private lemma inGiant_of_reachable {m : ℕ} (Γ : CubicBipartiteGraph m) (S : Finset (Fin m ⊕ Fin m))
    {x y : Fin m ⊕ Fin m} (hx : inGiant Γ S x) (hy : y ∈ Sᶜ) (hxy : Γ.ReachableIn Sᶜ x y) :
    inGiant Γ S y := by
  classical
  refine ⟨hy, ?_⟩
  have hEq : (Sᶜ.filter fun z => Γ.ReachableIn Sᶜ y z) =
      (Sᶜ.filter fun z => Γ.ReachableIn Sᶜ x z) := by
    ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hyz⟩ => ⟨hz, Γ.reachableIn_trans Sᶜ hxy hyz⟩,
      fun ⟨hz, hxz⟩ => ⟨hz, Γ.reachableIn_trans Sᶜ (Γ.reachableIn_symm Sᶜ hxy) hxz⟩⟩
  rw [hEq]; exact hx.2

/-- Monotonicity of `inGiant`: shrinking the deleted set preserves membership in the giant
component. -/
theorem inGiant_mono {m : ℕ} (Γ : CubicBipartiteGraph m)
    {S₁ S₂ : Finset (Fin m ⊕ Fin m)} (hsub : S₁ ⊆ S₂) {x : Fin m ⊕ Fin m}
    (hx : inGiant Γ S₂ x) : inGiant Γ S₁ x := by
  classical
  have hcompl : S₂ᶜ ⊆ S₁ᶜ := Finset.compl_subset_compl.mpr hsub
  have hlift : ∀ z, Γ.ReachableIn S₂ᶜ x z → Γ.ReachableIn S₁ᶜ x z := by
    intro z hxz
    induction hxz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hs ih =>
      exact Relation.ReflTransGen.tail ih ⟨hcompl hs.1, hcompl hs.2.1, hs.2.2⟩
  refine ⟨hcompl hx.1, lt_of_lt_of_le hx.2 (Finset.card_le_card fun z hz => ?_)⟩
  obtain ⟨hz2, hxz⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hcompl hz2, hlift z hxz⟩

/-- The giant 2-connected core `Core(Q)`: vertices `x ∈ Giant(Q)` that remain in `Giant(Q ∪ {w})`
for every single vertex `w ≠ x` deleted from `Qᶜ`. -/
@[expose] def inCore {m : ℕ} (Γ : CubicBipartiteGraph m) (Q : Finset (Fin m ⊕ Fin m))
    (x : Fin m ⊕ Fin m) : Prop :=
  inGiant Γ Q x ∧ ∀ w : Fin m ⊕ Fin m, w ≠ x → inGiant Γ (insert w Q) x

private lemma inCore_iff_giant {m : ℕ} (Γ : CubicBipartiteGraph m) (Q : Finset (Fin m ⊕ Fin m))
    {x : Fin m ⊕ Fin m} (hx : inGiant Γ Q x) :
    inCore Γ Q x ↔ ∀ w, inGiant Γ Q w → w ≠ x → inGiant Γ (insert w Q) x := by
  classical
  constructor
  · intro h w _ hne; exact h.2 w hne
  · intro h
    refine ⟨hx, fun w hne => ?_⟩
    by_cases hwG : inGiant Γ Q w
    · exact h w hwG hne
    · -- `w ∉ Giant(Q)`: `Giant(Q)` avoids `w`, so it stays connected in `(insert w Q)ᶜ`.
      have hx_ne : x ∈ (insert w Q)ᶜ := Finset.mem_compl.mpr fun hm => by
        rcases Finset.mem_insert.mp hm with rfl | hmQ
        · exact hne rfl
        · exact Finset.mem_compl.mp hx.1 hmQ
      refine ⟨hx_ne, lt_of_lt_of_le hx.2 (Finset.card_le_card fun z hz => ?_)⟩
      obtain ⟨hzQ, hxz⟩ := Finset.mem_filter.mp hz
      have hnotw : ∀ u, u ∈ Qᶜ → Γ.ReachableIn Qᶜ x u → u ≠ w := fun u huQ hxu heq =>
        hwG (heq ▸ inGiant_of_reachable Γ Q hx huQ hxu)
      have hlift : ∀ {u}, Γ.ReachableIn Qᶜ x u → u ∈ Qᶜ → Γ.ReachableIn (insert w Q)ᶜ x u := by
        intro u hxu _
        induction hxu with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hxa hab ih =>
          have ha_notw : a ≠ w := hnotw a hab.1 hxa
          have hb_notw : b ≠ w := hnotw b hab.2.1 (Relation.ReflTransGen.tail hxa hab)
          refine Relation.ReflTransGen.tail (ih hab.1) ⟨?_, ?_, hab.2.2⟩
          · exact Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_insert.mp hm with rfl | hQ
              · exact ha_notw rfl
              · exact Finset.mem_compl.mp hab.1 hQ
          · exact Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_insert.mp hm with rfl | hQ
              · exact hb_notw rfl
              · exact Finset.mem_compl.mp hab.2.1 hQ
      have hz_in : z ∈ (insert w Q)ᶜ := Finset.mem_compl.mpr fun hm => by
        rcases Finset.mem_insert.mp hm with rfl | hmQ
        · exact hnotw z hzQ hxz rfl
        · exact Finset.mem_compl.mp hzQ hmQ
      exact Finset.mem_filter.mpr ⟨hz_in, hlift hxz hzQ⟩

private lemma exists_nbr_in_giant_insert {m k : ℕ} (Γ : CubicBipartiteGraph m)
    (hwc : IsWellConnected Γ (k + 1)) {Q : Finset (Fin m ⊕ Fin m)} (hQ : Q.card ≤ k)
    {w : Fin m ⊕ Fin m} (hw : inGiant Γ Q w) :
    ∃ u : Fin m ⊕ Fin m, inGiant Γ (insert w Q) u ∧ Γ.bipAdj u w = true := by
  classical
  have hcard : (insert w Q).card ≤ k + 1 := (Finset.card_insert_le w Q).trans (by omega)
  obtain ⟨u₀, hu₀⟩ := inGiant_nonempty Γ hwc hcard
  have hu₀Q : inGiant Γ Q u₀ := inGiant_mono Γ (Finset.subset_insert w Q) hu₀
  have hreach : Γ.ReachableIn Qᶜ u₀ w := inGiant_reachable Γ Q hu₀Q hw
  obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ := exists_nodup_path hreach
  have hne_uw : u₀ ≠ w := fun heq =>
    Finset.mem_compl.mp hu₀.1 (heq ▸ Finset.mem_insert_self w Q)
  have hlen2 : 2 ≤ p.length := by
    have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
    by_contra hlt
    have h1 : p.length = 1 := by omega
    have e0 : p[0]'(by omega) = u₀ := by simpa [List.head_eq_getElem_zero] using hhead
    have e1 : p[0]'(by omega) = w := by simpa [List.getLast_eq_getElem, h1] using hlast
    exact hne_uw (e0.symm.trans e1)
  let u := p[p.length - 2]'(by omega)
  have hu_reach : Γ.ReachableIn (insert w Q)ᶜ u₀ u := by
    have hwalk : ∀ j : ℕ, (hj : j ≤ p.length - 2) →
        Γ.ReachableIn (insert w Q)ᶜ u₀ (p[j]'(by omega)) := by
      intro j; induction j with
      | zero =>
        intro _
        have e0 : p[0]'(by omega) = u₀ := by simpa [List.head_eq_getElem_zero] using hhead
        rw [e0]; exact Relation.ReflTransGen.refl
      | succ j ih =>
        intro hj
        have hstep := hadj j (by omega)
        have hlast_eq : p[p.length - 1]'(by omega) = w := by
          simpa [List.getLast_eq_getElem] using hlast
        have ha_ne : p[j]'(by omega) ≠ w := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast_eq.symm); omega
        have hb_ne : p[j + 1]'(by omega) ≠ w := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast_eq.symm); omega
        refine Relation.ReflTransGen.tail (ih (by omega)) ⟨?_, ?_, hstep.2.2⟩
        · exact Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact ha_ne h1
            · exact Finset.mem_compl.mp hstep.1 h2
        · exact Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hb_ne h1
            · exact Finset.mem_compl.mp hstep.2.1 h2
    exact hwalk (p.length - 2) (le_refl _)
  have hstep_last := hadj (p.length - 2) (by omega)
  have hlast_eq : p[p.length - 1]'(by omega) = w := by simpa [List.getLast_eq_getElem] using hlast
  have hu_adj : Γ.bipAdj u w = true := by
    simpa [u, show p.length - 2 + 1 = p.length - 1 by omega, hlast_eq] using hstep_last.2.2
  have hu_in : u ∈ (insert w Q)ᶜ := Finset.mem_compl.mpr fun hm => by
    rcases Finset.mem_insert.mp hm with h1 | h2
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans hlast_eq.symm); omega
    · exact Finset.mem_compl.mp hstep_last.1 h2
  exact ⟨u, inGiant_of_reachable Γ (insert w Q) hu₀ hu_in hu_reach, hu_adj⟩

/-- Key monotonicity lemma: if `w, y ∈ Giant(Q)` with `y ≠ w` and `y ∉ Giant(Q ∪ {w})`, then
`|Giant(Q ∪ {w})| < |Giant(Q ∪ {y})|`. -/
private lemma card_giant_insert_lt {m k : ℕ} (Γ : CubicBipartiteGraph m)
    (hwc : IsWellConnected Γ (k + 1)) {Q : Finset (Fin m ⊕ Fin m)} (hQ : Q.card ≤ k)
    {w y : Fin m ⊕ Fin m} (hw : inGiant Γ Q w) (hy : inGiant Γ Q y) (hne : y ≠ w)
    (hnot : ¬ inGiant Γ (insert w Q) y)
    [DecidablePred fun z => inGiant Γ (insert w Q) z]
    [DecidablePred fun z => inGiant Γ (insert y Q) z] :
    (Finset.univ.filter fun z => inGiant Γ (insert w Q) z).card <
    (Finset.univ.filter fun z => inGiant Γ (insert y Q) z).card := by
  let Bw := Finset.univ.filter fun z => inGiant Γ (insert w Q) z
  let By := Finset.univ.filter fun z => inGiant Γ (insert y Q) z
  classical
  have hcard_w : (insert w Q).card ≤ k + 1 := (Finset.card_insert_le w Q).trans (by omega)
  obtain ⟨u₀, hu₀⟩ := inGiant_nonempty Γ hwc hcard_w
  -- Every `z ∈ Bw` satisfies `z ∈ By` (since `Bw` stays connected in `(insert y Q)ᶜ` and `> m`).
  have hBw_sub : Bw ⊆ By := by
    have hsub_comp : Bw ⊆ (insert y Q)ᶜ.filter fun z => Γ.ReachableIn (insert y Q)ᶜ u₀ z := by
      intro z hz
      have hzG : inGiant Γ (insert w Q) z := (Finset.mem_filter.mp hz).2
      have hreach : Γ.ReachableIn (insert w Q)ᶜ u₀ z := inGiant_reachable Γ (insert w Q) hu₀ hzG
      have hz_in : z ∈ (insert y Q)ᶜ := Finset.mem_compl.mpr fun hm => by
        rcases Finset.mem_insert.mp hm with rfl | hmQ
        · exact hnot hzG
        · exact Finset.mem_compl.mp hzG.1 (Finset.mem_insert_of_mem hmQ)
      have hlift : ∀ u, Γ.ReachableIn (insert w Q)ᶜ u₀ u →
          Γ.ReachableIn (insert y Q)ᶜ u₀ u := by
        intro u hu
        induction hu with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hua hab ih =>
          have haG : inGiant Γ (insert w Q) a :=
            inGiant_of_reachable Γ (insert w Q) hu₀ hab.1 hua
          have hbG : inGiant Γ (insert w Q) b :=
            inGiant_of_reachable Γ (insert w Q) hu₀ hab.2.1 (Relation.ReflTransGen.tail hua hab)
          refine Relation.ReflTransGen.tail ih ⟨?_, ?_, hab.2.2⟩
          · exact Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_insert.mp hm with rfl | hmQ
              · exact hnot haG
              · exact Finset.mem_compl.mp hab.1 (Finset.mem_insert_of_mem hmQ)
          · exact Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_insert.mp hm with rfl | hmQ
              · exact hnot hbG
              · exact Finset.mem_compl.mp hab.2.1 (Finset.mem_insert_of_mem hmQ)
      exact Finset.mem_filter.mpr ⟨hz_in, hlift z hreach⟩
    have hBw_card : m < Bw.card := by
      have hsub2 : ((insert w Q)ᶜ.filter fun z => Γ.ReachableIn (insert w Q)ᶜ u₀ z) ⊆ Bw := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          inGiant_of_reachable Γ (insert w Q) hu₀ hz1 hz2⟩
      exact lt_of_lt_of_le hu₀.2 (Finset.card_le_card hsub2)
    have hu₀_in : u₀ ∈ (insert y Q)ᶜ := Finset.mem_compl.mpr fun hm => by
      rcases Finset.mem_insert.mp hm with rfl | hmQ
      · exact hnot hu₀
      · exact Finset.mem_compl.mp hu₀.1 (Finset.mem_insert_of_mem hmQ)
    have hu₀_By : inGiant Γ (insert y Q) u₀ :=
      ⟨hu₀_in, lt_of_lt_of_le hBw_card (Finset.card_le_card hsub_comp)⟩
    intro z hz
    have hmem := hsub_comp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      inGiant_of_reachable Γ (insert y Q) hu₀_By hz1 hz2⟩
  -- Moreover `w ∈ By \ Bw`!
  obtain ⟨u, huBw, huw⟩ := exists_nbr_in_giant_insert Γ hwc hQ hw
  have huBy : inGiant Γ (insert y Q) u :=
    (Finset.mem_filter.mp (hBw_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huBw⟩))).2
  have hw_in : w ∈ (insert y Q)ᶜ := Finset.mem_compl.mpr fun hm => by
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hne h1.symm
    · exact Finset.mem_compl.mp hw.1 h2
  have hwBy : w ∈ By := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
    inGiant_of_reachable Γ (insert y Q) huBy hw_in
      (Relation.ReflTransGen.single ⟨huBy.1, hw_in, huw⟩)⟩
  have hwNotBw : w ∉ Bw := fun hm =>
    Finset.mem_compl.mp (Finset.mem_filter.mp hm).2.1 (Finset.mem_insert_self w Q)
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hBw_sub, fun heq => by
      have h : Bw = By := heq
      rw [h] at hwNotBw
      exact hwNotBw hwBy⟩)

/-- Every `(k + 1)`-well-connected graph `Γ` and separator `Q` of size `≤ k` has a nonempty
giant 2-connected core `Core(Q)`. -/
private lemma exists_inCore {m k : ℕ} (Γ : CubicBipartiteGraph m)
    (hwc : IsWellConnected Γ (k + 1)) {Q : Finset (Fin m ⊕ Fin m)} (hQ : Q.card ≤ k) :
    ∃ x : Fin m ⊕ Fin m, inCore Γ Q x := by
  classical
  let G := Finset.univ.filter fun z : Fin m ⊕ Fin m => inGiant Γ Q z
  have hGne : G.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := inGiant_nonempty Γ hwc (by omega : Q.card ≤ k + 1)
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  let bigCard (w : Fin m ⊕ Fin m) : ℕ :=
    (Finset.univ.filter fun z => inGiant Γ (insert w Q) z).card
  obtain ⟨x₀, hx₀G, hmin⟩ := G.exists_min_image bigCard hGne
  have hx₀ : inGiant Γ Q x₀ := (Finset.mem_filter.mp hx₀G).2
  refine ⟨x₀, (inCore_iff_giant Γ Q hx₀).mpr fun w hw hne => ?_⟩
  by_contra hnot
  have hlt : bigCard w < bigCard x₀ := by
    convert card_giant_insert_lt Γ hwc hQ hw hx₀ hne.symm hnot
  have hle : bigCard x₀ ≤ bigCard w := hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
  omega

/-- Every vertex in `Core(Q)` has at least two distinct neighbors in `Core(Q)`. -/
private lemma exists_two_core_nbrs {m k : ℕ} (hm : 1 ≤ m) (Γ : CubicBipartiteGraph m)
    (hwc : IsWellConnected Γ (k + 1)) {Q : Finset (Fin m ⊕ Fin m)} (hQ : Q.card ≤ k)
    {x : Fin m ⊕ Fin m} (hx : inCore Γ Q x) :
    ∃ w₁ w₂ : Fin m ⊕ Fin m, w₁ ≠ w₂ ∧
      Γ.bipAdj x w₁ = true ∧ Γ.bipAdj x w₂ = true ∧ inCore Γ Q w₁ ∧ inCore Γ Q w₂ := by
  classical
  -- Neighbor closure: any neighbor `w ∈ Giant(insert x Q)` of `x ∈ Core(Q)` is also in `Core(Q)`.
  have hcore_nbr : ∀ w, inGiant Γ (insert x Q) w → Γ.bipAdj x w = true → inCore Γ Q w := by
    intro w hw hxw
    have hwG : inGiant Γ Q w := inGiant_mono Γ (Finset.subset_insert x Q) hw
    refine (inCore_iff_giant Γ Q hwG).mpr fun c hc hcw => ?_
    by_cases hcx : c = x
    · subst hcx; exact hw
    · have hxc : inGiant Γ (insert c Q) x := hx.2 c hcx
      have hw_in : w ∈ (insert c Q)ᶜ := Finset.mem_compl.mpr fun hm => by
        rcases Finset.mem_insert.mp hm with rfl | hmQ
        · exact hcw rfl
        · exact Finset.mem_compl.mp hwG.1 hmQ
      exact inGiant_of_reachable Γ (insert c Q) hxc hw_in
        (Relation.ReflTransGen.single ⟨hxc.1, hw_in, hxw⟩)
  -- First neighbor `w₁ ∈ Giant(insert x Q)`.
  obtain ⟨w₁, hw₁, hw₁x⟩ := exists_nbr_in_giant_insert Γ hwc hQ hx.1
  have hxw₁ : Γ.bipAdj x w₁ = true := by rw [Γ.bipAdj_symm]; exact hw₁x
  have hne1 : w₁ ≠ x := fun heq =>
    Finset.mem_compl.mp hw₁.1 (heq ▸ Finset.mem_insert_self x Q)
  -- By `hx`, `x ∈ Giant(insert w₁ Q)`. By pigeonhole,
  -- `∃ z ∈ (Giant(insert x Q) \ {w₁}) ∩ Giant(insert w₁ Q)`.
  have hx_w1 : inGiant Γ (insert w₁ Q) x := hx.2 w₁ hne1
  let A := ((insert x Q)ᶜ.filter fun z => Γ.ReachableIn (insert x Q)ᶜ w₁ z).erase w₁
  let B := (insert w₁ Q)ᶜ.filter fun z => Γ.ReachableIn (insert w₁ Q)ᶜ x z
  have hAB_inter : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hA_card : m ≤ A.card := by
      have hw1_mem : w₁ ∈ (insert x Q)ᶜ.filter fun z => Γ.ReachableIn (insert x Q)ᶜ w₁ z :=
        Finset.mem_filter.mpr ⟨hw₁.1, Relation.ReflTransGen.refl⟩
      have heq := Finset.card_erase_of_mem hw1_mem
      have hgt :
          m < ((insert x Q)ᶜ.filter fun z => Γ.ReachableIn (insert x Q)ᶜ w₁ z).card := hw₁.2
      dsimp only [A]; omega
    have hB_card : m < B.card := hx_w1.2
    have htot : A.card + B.card ≤ 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin m ⊕ Fin m)).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * m := by simp [two_mul]
    omega
  obtain ⟨z, hz⟩ := hAB_inter
  obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
  have hz_ne_w1 : z ≠ w₁ := (Finset.mem_erase.mp hzA).1
  have hz_in_Ax : z ∈ (insert x Q)ᶜ ∧ Γ.ReachableIn (insert x Q)ᶜ w₁ z :=
    Finset.mem_filter.mp (Finset.mem_erase.mp hzA).2
  have hz_ne_x : z ≠ x := fun heq =>
    Finset.mem_compl.mp hz_in_Ax.1 (heq ▸ Finset.mem_insert_self x Q)
  have hxz_reach : Γ.ReachableIn (insert w₁ Q)ᶜ x z := (Finset.mem_filter.mp hzB).2
  obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ := exists_nodup_path hxz_reach
  have hlen2 : 2 ≤ p.length := by
    have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
    by_contra hlt
    have h1 : p.length = 1 := by omega
    have e0 : p[0]'(by omega) = x := by simpa [List.head_eq_getElem_zero] using hhead
    have e1 : p[0]'(by omega) = z := by simpa [List.getLast_eq_getElem, h1] using hlast
    exact hz_ne_x (e1.symm.trans e0)
  let w₂ := p[1]'(by omega)
  have hstep0 := hadj 0 (by omega)
  have hp0 : p[0]'(by omega) = x := by simpa [List.head_eq_getElem_zero] using hhead
  rw [hp0] at hstep0
  have hxw₂ : Γ.bipAdj x w₂ = true := hstep0.2.2
  have hw₂_ne_w1 : w₂ ≠ w₁ := fun heq =>
    Finset.mem_compl.mp hstep0.2.1 (heq ▸ Finset.mem_insert_self w₁ Q)
  -- `p[1..]` connects `w₂` to `z` inside `(insert x Q)ᶜ`, so `w₂ ∈ Giant(insert x Q)`.
  have hw₂_to_z : Γ.ReachableIn (insert x Q)ᶜ w₂ z := by
    have hwalk : ∀ j : ℕ, (hj : j + 1 < p.length) →
        Γ.ReachableIn (insert x Q)ᶜ w₂ (p[j + 1]'hj) := by
      intro j; induction j with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ j ih =>
        intro hj
        have hs := hadj (j + 1) hj
        have hne_a : p[j + 1]'(by omega) ≠ x := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hp0.symm); omega
        have hne_b : p[j + 2]'hj ≠ x := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hp0.symm); omega
        refine Relation.ReflTransGen.tail (ih (by omega)) ⟨?_, ?_, hs.2.2⟩
        · exact Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hne_a h1
            · exact Finset.mem_compl.mp hs.1 (Finset.mem_insert_of_mem h2)
        · exact Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hne_b h1
            · exact Finset.mem_compl.mp hs.2.1 (Finset.mem_insert_of_mem h2)
    have hlast_eq : p[p.length - 1]'(by omega) = z := by simpa [List.getLast_eq_getElem] using hlast
    have := hwalk (p.length - 2) (by omega)
    simpa [show p.length - 2 + 1 = p.length - 1 by omega, hlast_eq] using this
  have hw₂_in_Ax : w₂ ∈ (insert x Q)ᶜ := Finset.mem_compl.mpr fun hm => by
    rcases Finset.mem_insert.mp hm with h1 | h2
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans hp0.symm); omega
    · exact Finset.mem_compl.mp hstep0.2.1 (Finset.mem_insert_of_mem h2)
  have hw₂_giant : inGiant Γ (insert x Q) w₂ :=
    inGiant_of_reachable Γ (insert x Q) hw₁ hw₂_in_Ax
      (Γ.reachableIn_trans _ hz_in_Ax.2 (Γ.reachableIn_symm _ hw₂_to_z))
  exact ⟨w₁, w₂, hw₂_ne_w1.symm, hxw₁, hxw₂, hcore_nbr w₁ hw₁ hxw₁, hcore_nbr w₂ hw₂_giant hxw₂⟩

/-- In any `(k + 1)`-well-connected graph `Γ` (`1 ≤ m`) and separator `Q` of size `≤ k`, there is a
left vertex `Sum.inl u ∈ Core(Q)` with two distinct right neighbors
`Sum.inr v₁, Sum.inr v₂ ∈ Core(Q)`. -/
theorem exists_left_two_core_nbrs {m k : ℕ} (hm : 1 ≤ m) (Γ : CubicBipartiteGraph m)
    (hwc : IsWellConnected Γ (k + 1)) {Q : Finset (Fin m ⊕ Fin m)} (hQ : Q.card ≤ k) :
    ∃ (u v₁ v₂ : Fin m), v₁ ≠ v₂ ∧ Γ.adj u v₁ = true ∧ Γ.adj u v₂ = true ∧
      inCore Γ Q (Sum.inl u) ∧ inCore Γ Q (Sum.inr v₁) ∧ inCore Γ Q (Sum.inr v₂) := by
  obtain ⟨x, hx⟩ := exists_inCore Γ hwc hQ
  have hfrom_left : ∀ u : Fin m, inCore Γ Q (Sum.inl u) →
      ∃ v₁ v₂ : Fin m, v₁ ≠ v₂ ∧ Γ.adj u v₁ = true ∧ Γ.adj u v₂ = true ∧
        inCore Γ Q (Sum.inr v₁) ∧ inCore Γ Q (Sum.inr v₂) := by
    intro u hu
    obtain ⟨w₁, w₂, hne, ha1, ha2, hc1, hc2⟩ := exists_two_core_nbrs hm Γ hwc hQ hu
    rcases w₁ with u1 | v1
    · simp at ha1
    rcases w₂ with u2 | v2
    · simp at ha2
    exact ⟨v1, v2, fun h => hne (congrArg Sum.inr h), ha1, ha2, hc1, hc2⟩
  rcases x with u | v
  · obtain ⟨v₁, v₂, hne, ha1, ha2, hc1, hc2⟩ := hfrom_left u hx
    exact ⟨u, v₁, v₂, hne, ha1, ha2, hx, hc1, hc2⟩
  · obtain ⟨w₁, _, _, ha1, _, hc1, _⟩ := exists_two_core_nbrs hm Γ hwc hQ hx
    rcases w₁ with u | v'
    · obtain ⟨v₁, v₂, hne, hb1, hb2, hcb1, hcb2⟩ := hfrom_left u hc1
      exact ⟨u, v₁, v₂, hne, hb1, hb2, hc1, hcb1, hcb2⟩
    · simp at ha1

/-! ### Part 3: Block Permutations and Path-Shift Isomorphisms of `X̃(Γ)` -/

/-- Block permutation on `PermL m`: applies `σI w` on each vertex's 4-element inner block `I_w`. -/
private def blockPermL {m : ℕ} (σI : Fin m ⊕ Fin m → Perm (Fin 4)) : Perm (PermL m) where
  toFun p := (p.1, σI p.1 p.2)
  invFun p := (p.1, (σI p.1)⁻¹ p.2)
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)

private def liftBlockL {m : ℕ} (w₀ : Fin m ⊕ Fin m) (σ : Perm (Fin 4)) : Perm (PermL m) :=
  blockPermL (fun w => if w = w₀ then σ else 1)

private lemma sign_liftBlockL {m : ℕ} (w₀ : Fin m ⊕ Fin m) (σ : Perm (Fin 4)) :
    Perm.sign (liftBlockL w₀ σ) = Perm.sign σ := by
  classical
  let f : Fin 4 ↪ PermL m :=
    ⟨fun s => (w₀, s), fun _ _ h => (Prod.mk.inj h).2⟩
  have heq : liftBlockL w₀ σ = Perm.extendDomain σ (Equiv.ofInjective f f.injective) := by
    apply Equiv.ext
    rintro ⟨w, s⟩
    by_cases hw : w = w₀
    · subst hw
      have h1 : (Equiv.ofInjective f f.injective s : PermL m) = (w, s) := rfl
      rw [← h1, Perm.extendDomain_apply_image σ (Equiv.ofInjective f f.injective) s]
      change (w, (if w = w then σ else 1) s) = (w, σ s)
      simp
    · have hnot : (w, s) ∉ Set.range f := by
        rintro ⟨s', hs'⟩; exact hw (Prod.mk.inj hs').1.symm
      rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
      simp [liftBlockL, blockPermL, hw]
  rw [heq, Perm.sign_extendDomain]

private lemma sign_blockPermL {m : ℕ} (σI : Fin m ⊕ Fin m → Perm (Fin 4))
    (hI : ∀ w, Perm.sign (σI w) = 1) : Perm.sign (blockPermL σI) = 1 := by
  classical
  have hprod : ∀ S : Finset (Fin m ⊕ Fin m),
      Perm.sign (blockPermL (fun w => if w ∈ S then σI w else 1)) = 1 := fun S => by
    induction S using Finset.induction with
    | empty =>
      have h1 : blockPermL (fun _ : Fin m ⊕ Fin m => (1 : Perm (Fin 4))) = 1 := by
        ext ⟨w, s⟩ <;> rfl
      simpa using (congrArg Perm.sign h1).trans (map_one Perm.sign)
    | @insert w₀ s hw₀ ih =>
      have hmul : blockPermL (fun w => if w ∈ insert w₀ s then σI w else 1) =
          liftBlockL w₀ (σI w₀) * blockPermL (fun w => if w ∈ s then σI w else 1) := by
        ext ⟨w, a⟩
        · simp only [Perm.mul_apply, liftBlockL, blockPermL, Finset.mem_insert]
          by_cases hw : w = w₀
          · subst hw; simp [hw₀]
          · simp [hw]
        · simp only [Perm.mul_apply, liftBlockL, blockPermL, Finset.mem_insert]
          by_cases hw : w = w₀
          · subst hw; simp [hw₀]
          · simp [hw]
      rw [hmul, map_mul, sign_liftBlockL, hI w₀, ih, mul_one]
  simpa using hprod Finset.univ

/-- Edge-swap permutation on `PermR m`: swaps `Sum.inl (e, false) ↔ Sum.inl (e, true)` for every
edge `e ∈ E`, fixing all other edges and all cap vertices `Sum.inr w`. -/
private def edgeSwapPermR {m : ℕ} (E : Finset (Fin m × Fin 3)) : Perm (PermR m) where
  toFun y := match y with
    | Sum.inl (e, b) => Sum.inl (e, if e ∈ E then !b else b)
    | Sum.inr w => Sum.inr w
  invFun y := match y with
    | Sum.inl (e, b) => Sum.inl (e, if e ∈ E then !b else b)
    | Sum.inr w => Sum.inr w
  left_inv y := by
    rcases y with ⟨e, b⟩ | w
    · by_cases he : e ∈ E <;> simp [he]
    · rfl
  right_inv y := by
    rcases y with ⟨e, b⟩ | w
    · by_cases he : e ∈ E <;> simp [he]
    · rfl

private lemma sign_edgeSwapPermR {m : ℕ} (E : Finset (Fin m × Fin 3)) :
    Perm.sign (edgeSwapPermR E) = (-1 : ℤˣ) ^ E.card := by
  classical
  induction E using Finset.induction with
  | empty =>
    have h1 : edgeSwapPermR (∅ : Finset (Fin m × Fin 3)) = 1 := by
      ext (⟨e, b⟩ | w) <;> simp [edgeSwapPermR]
    rw [h1, map_one, Finset.card_empty, pow_zero]
  | @insert e₀ s he₀ ih =>
    have hmul : edgeSwapPermR (insert e₀ s) =
        Equiv.swap (Sum.inl (e₀, false) : PermR m) (Sum.inl (e₀, true)) * edgeSwapPermR s := by
      ext y
      rcases y with ⟨e, b⟩ | w
      · simp only [Perm.mul_apply, edgeSwapPermR, Equiv.coe_fn_mk, Finset.mem_insert]
        by_cases he : e = e₀
        · subst he
          simp only [he₀, ↓reduceIte, true_or]
          cases b <;> simp
        · have h1 : (Sum.inl (e, if e ∈ s then !b else b) : PermR m) ≠ Sum.inl (e₀, false) :=
            fun h => he (Prod.mk.inj (Sum.inl.inj h)).1
          have h2 : (Sum.inl (e, if e ∈ s then !b else b) : PermR m) ≠ Sum.inl (e₀, true) :=
            fun h => he (Prod.mk.inj (Sum.inl.inj h)).1
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [he]
      · simp only [Perm.mul_apply, edgeSwapPermR, Equiv.coe_fn_mk]
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
    have hne : (Sum.inl (e₀, false) : PermR m) ≠ Sum.inl (e₀, true) := fun h =>
      Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj h)).2
    rw [hmul, map_mul, Perm.sign_swap hne, ih, Finset.card_insert_of_notMem he₀, pow_succ']

/-- Helper: `optFlipInner j₁ j₂` flips the truth value of `gadgetAdj` on slots `j₁, j₂`
when `j₁ ≠ j₂`, and is the identity when `j₁ = j₂`. -/
private def optFlipInner (j₁ j₂ : Fin 3) : Perm (Fin 4) :=
  if j₁ = j₂ then 1 else gadgetFlipInner j₁ j₂

private lemma sign_optFlipInner (j₁ j₂ : Fin 3) : Perm.sign (optFlipInner j₁ j₂) = 1 := by
  unfold optFlipInner
  split_ifs
  · simp
  · exact sign_gadgetFlipInner j₁ j₂

private lemma gadgetAdj_optFlipInner (j₁ j₂ : Fin 3) (s : Fin 4) (j : Fin 3) (b : Bool) :
    gadgetAdj (optFlipInner j₁ j₂ s) (j, xor b (xor (decide (j = j₁)) (decide (j = j₂)))) =
      gadgetAdj s (j, b) := by
  unfold optFlipInner
  split_ifs with h
  · subst h; simp
  · have h1 := gadgetAdj_flip h s (j, b)
    simp only [gadgetFlipOuter_apply] at h1
    have hbool : xor b (xor (decide (j = j₁)) (decide (j = j₂))) =
        if j = j₁ ∨ j = j₂ then !b else b := by
      fin_cases j <;> fin_cases j₁ <;> fin_cases j₂ <;> cases b <;>
        first | decide | exact absurd rfl h
    rw [hbool]; exact h1

/-- Canonical edge index `(u, ju) : Fin m × Fin 3` for a bipartite edge `{a, b}` of `Γ`. -/
private def bipEdge {m : ℕ} (Γ : CubicBipartiteGraph m) (a b : Fin m ⊕ Fin m)
    (hab : Γ.bipAdj a b = true) : Fin m × Fin 3 :=
  match a, b, hab with
  | Sum.inl u, Sum.inr v, h => (u, Γ.leftSlot u v h)
  | Sum.inr v, Sum.inl u, h => (u, Γ.leftSlot u v h)
  | Sum.inl _, Sum.inl _, h => absurd h (by simp)
  | Sum.inr _, Sum.inr _, h => absurd h (by simp)

/-- Every `Nodup` path `p` in `Γ` from `Sum.inl u` to `Sum.inl u'` induces an even isomorphism
`(βL, βR) ∈ Alt(PermL m) × Alt(PermR m)` transforming `permAdjTwist Γ (u, ju)` into
`permAdjTwist Γ (u', ju')`, fixing all cap vertices, all inner blocks outside `p`, all edges
outside `p`, and (when `p.length ≥ 2` and `p[1] = Sum.inr (Γ.leftNbr u ju)`) fixing `I_u`. -/
theorem exists_pathShift {m : ℕ} (Γ : CubicBipartiteGraph m)
    (u u' : Fin m) (ju ju' : Fin 3)
    (p : List (Fin m ⊕ Fin m)) (hnd : p.Nodup) (hne : p ≠ [])
    (hhead : p.head hne = Sum.inl u) (hlast : p.getLast hne = Sum.inl u')
    (hadj : ∀ (i : ℕ) (hi : i + 1 < p.length), Γ.bipAdj (p[i]) (p[i + 1]) = true) :
    ∃ (βL : Perm (PermL m)) (βR : Perm (PermR m)),
      Perm.sign βL = 1 ∧ Perm.sign βR = 1 ∧
      (∀ x y, permAdjTwist Γ (u, ju) (βL x) (βR y) = permAdjTwist Γ (u', ju') x y) ∧
      (∀ w, βR (Sum.inr w) = Sum.inr w) ∧
      (∀ w s, w ∉ p → βL (w, s) = (w, s)) ∧
      (∀ (u0 : Fin m) (j0 : Fin 3) (b : Bool),
        (Sum.inl u0 ∉ p ∨ Sum.inr (Γ.leftNbr u0 j0) ∉ p) →
        βR (Sum.inl ((u0, j0), b)) = Sum.inl ((u0, j0), b)) ∧
      (∀ (h2 : 2 ≤ p.length),
        p[1]'(by omega) = Sum.inr (Γ.leftNbr u ju) → u ≠ u' →
        ∀ s : Fin 4, βL (Sum.inl u, s) = (Sum.inl u, s)) ∧
      (∀ (h2 : 2 ≤ p.length) (j0 : Fin 3) (b : Bool),
        p[1]'(by omega) ≠ Sum.inr (Γ.leftNbr u j0) → u ≠ u' →
        βR (Sum.inl ((u, j0), b)) = Sum.inl ((u, j0), b)) := by
  classical
  -- Step 1: Parity of bipartite path `p` from `Sum.inl u` to `Sum.inl u'`: `p.length - 1` is even.
  have hbip : ∀ (i : ℕ) (hi : i < p.length),
      (i % 2 = 0 → ∃ a, p[i]'hi = Sum.inl a) ∧ (i % 2 = 1 → ∃ b, p[i]'hi = Sum.inr b) := by
    intro i; induction i with
    | zero =>
      intro hi
      refine ⟨fun _ => ⟨u, by simpa [List.head_eq_getElem_zero] using hhead⟩, fun h => by omega⟩
    | succ i ih =>
      intro hi
      have hs := hadj i hi
      have hprev := ih (by omega)
      constructor
      · intro hev
        obtain ⟨b, hb⟩ := hprev.2 (by omega)
        rw [hb] at hs
        rcases hp : p[i + 1]'hi with a | b'
        · exact ⟨a, rfl⟩
        · rw [hp] at hs; simp at hs
      · intro hodd
        obtain ⟨a, ha⟩ := hprev.1 (by omega)
        rw [ha] at hs
        rcases hp : p[i + 1]'hi with a' | b
        · rw [hp] at hs; simp at hs
        · exact ⟨b, rfl⟩
  have hlen_even : Even (p.length - 1) := by
    have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
    have hlast_eq : p[p.length - 1]'(by omega) = Sum.inl u' := by
      simpa [List.getLast_eq_getElem] using hlast
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hmod : (p.length - 1) % 2 = 1 := Nat.odd_iff.mp hodd
    obtain ⟨b, hb⟩ := (hbip (p.length - 1) (by omega)).2 hmod
    exact Sum.inl_ne_inr (hlast_eq.symm.trans hb)
  -- Step 2: Set `E` of edges of `p` (`E.card = p.length - 1`).
  let fEdge (i : Fin (p.length - 1)) : Fin m × Fin 3 :=
    bipEdge Γ (p[i.val]'(by omega)) (p[i.val + 1]'(by omega)) (hadj i.val (by omega))
  have hfEdge_endpoints : ∀ i : Fin (p.length - 1),
      (p[i.val]'(by omega) = Sum.inl (fEdge i).1 ∧
        p[i.val + 1]'(by omega) = Sum.inr (Γ.leftNbr (fEdge i).1 (fEdge i).2)) ∨
      (p[i.val]'(by omega) = Sum.inr (Γ.leftNbr (fEdge i).1 (fEdge i).2) ∧
        p[i.val + 1]'(by omega) = Sum.inl (fEdge i).1) := by
    have hbip_end : ∀ (a b : Fin m ⊕ Fin m) (h : Γ.bipAdj a b = true),
        (a = Sum.inl (bipEdge Γ a b h).1 ∧
          b = Sum.inr (Γ.leftNbr (bipEdge Γ a b h).1 (bipEdge Γ a b h).2)) ∨
        (a = Sum.inr (Γ.leftNbr (bipEdge Γ a b h).1 (bipEdge Γ a b h).2) ∧
          b = Sum.inl (bipEdge Γ a b h).1) := by
      intro a b h
      rcases a with ua | va <;> rcases b with ub | vb
      · exact absurd h (by simp)
      · left; exact ⟨rfl, congrArg Sum.inr (Γ.leftNbr_leftSlot h).symm⟩
      · right; exact ⟨congrArg Sum.inr (Γ.leftNbr_leftSlot h).symm, rfl⟩
      · exact absurd h (by simp)
    intro i
    exact hbip_end (p[i.val]'(by omega)) (p[i.val + 1]'(by omega)) (hadj i.val (by omega))
  have hfEdge_inj : Function.Injective fEdge := by
    intro i j heq
    have hi := hfEdge_endpoints i
    have hj := hfEdge_endpoints j
    rw [heq] at hi
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hi1.trans hj1.symm))
    · have e1 : i.val = j.val + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hi1.trans hj2.symm)
      have e2 : i.val + 1 = j.val := (List.Nodup.getElem_inj_iff hnd).mp (hi2.trans hj1.symm)
      omega
    · have e1 : i.val + 1 = j.val := (List.Nodup.getElem_inj_iff hnd).mp (hi2.trans hj1.symm)
      have e2 : i.val = j.val + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hi1.trans hj2.symm)
      omega
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hi1.trans hj1.symm))
  let E : Finset (Fin m × Fin 3) := Finset.univ.image fEdge
  have hE_card : E.card = p.length - 1 := by
    rw [Finset.card_image_of_injective _ hfEdge_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_E_iff : ∀ (u0 : Fin m) (j0 : Fin 3),
      (u0, j0) ∈ E ↔
        ∃ i : Fin (p.length - 1),
          (p[i.val]'(by omega) = Sum.inl u0 ∧
            p[i.val + 1]'(by omega) = Sum.inr (Γ.leftNbr u0 j0)) ∨
          (p[i.val]'(by omega) = Sum.inr (Γ.leftNbr u0 j0) ∧
            p[i.val + 1]'(by omega) = Sum.inl u0) := by
    intro u0 j0
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have h1 := hfEdge_endpoints i
      rw [hi] at h1
      exact ⟨i, h1⟩
    · rintro ⟨i, h⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have he := hfEdge_endpoints i
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hu : (fEdge i).1 = u0 := Sum.inl.inj (e1.symm.trans h1)
        have hv : Γ.leftNbr (fEdge i).1 (fEdge i).2 = Γ.leftNbr u0 j0 :=
          Sum.inr.inj (e2.symm.trans h2)
        subst hu; exact Prod.ext rfl ((Γ.leftNbr _).injective hv)
      · exact absurd (e1.symm.trans h1) Sum.inr_ne_inl
      · exact absurd (e1.symm.trans h1) Sum.inl_ne_inr
      · have hu : (fEdge i).1 = u0 := Sum.inl.inj (e2.symm.trans h2)
        have hv : Γ.leftNbr (fEdge i).1 (fEdge i).2 = Γ.leftNbr u0 j0 :=
          Sum.inr.inj (e1.symm.trans h1)
        subst hu; exact Prod.ext rfl ((Γ.leftNbr _).injective hv)
  -- Step 3: For each `w`, compute the net flip set of slots on `I_w` (`0` or `2` slots).
  let flipReq (w : Fin m ⊕ Fin m) (j : Fin 3) : Bool :=
    match w with
    | Sum.inl u0 =>
      xor (decide ((u0, j) ∈ E))
        (xor (decide (u0 = u ∧ j = ju)) (decide (u0 = u' ∧ j = ju')))
    | Sum.inr v0 =>
      decide ((Γ.rightNbr v0 j, Γ.leftSlot (Γ.rightNbr v0 j) v0 (Γ.adj_rightNbr v0 j)) ∈ E)
  -- Every vertex `w` has an EVEN number of slots with `flipReq w j = true` (`0` or `2`)!
  have hpair_req : ∀ w : Fin m ⊕ Fin m,
      ∃ j₁ j₂ : Fin 3,
        (j₁ = j₂ → ∀ j, flipReq w j = false) ∧
        (∀ j, flipReq w j = xor (decide (j = j₁)) (decide (j = j₂))) ∧
        (w ∉ p → j₁ = j₂) := by
    intro w
    -- Count how many slots `j : Fin 3` have `flipReq w j = true`: always `0` or `2`!
    let S := Finset.univ.filter fun j : Fin 3 => flipReq w j = true
    have hE_slots_L : ∀ u0 : Fin m, ∀ j : Fin 3,
        ((u0, j) ∈ E) ↔
          ∃ k : Fin p.length, p[k.val] = Sum.inl u0 ∧
            ((∃ hk : k.val + 1 < p.length, p[k.val + 1]'hk = Sum.inr (Γ.leftNbr u0 j)) ∨
             (∃ hk : 0 < k.val, p[k.val - 1]'(by omega) = Sum.inr (Γ.leftNbr u0 j))) := by
      intro u0 j
      rw [hmem_E_iff]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hi := i.isLt
          have h1lt : i.val + 1 < p.length := by omega
          exact ⟨⟨i.val, by omega⟩, h1, Or.inl ⟨h1lt, h2⟩⟩
        · have hi := i.isLt
          have hpos : 0 < i.val + 1 := by omega
          refine ⟨⟨i.val + 1, by omega⟩, h2, Or.inr ⟨hpos, ?_⟩⟩
          simpa using h1
      · rintro ⟨k, hk, ⟨hlt, hnext⟩ | ⟨hpos, hprev⟩⟩
        · have hklt := k.isLt
          exact ⟨⟨k.val, by omega⟩, Or.inl ⟨hk, hnext⟩⟩
        · have hklt := k.isLt
          refine ⟨⟨k.val - 1, by omega⟩, Or.inr ⟨hprev, ?_⟩⟩
          simpa [Nat.sub_add_cancel hpos] using hk
    have hE_slots_R : ∀ v0 : Fin m, ∀ j : Fin 3,
        ((Γ.rightNbr v0 j, Γ.leftSlot (Γ.rightNbr v0 j) v0 (Γ.adj_rightNbr v0 j)) ∈ E) ↔
          ∃ k : Fin p.length, p[k.val] = Sum.inr v0 ∧
            ((∃ hk : k.val + 1 < p.length, p[k.val + 1]'hk = Sum.inl (Γ.rightNbr v0 j)) ∨
             (∃ hk : 0 < k.val, p[k.val - 1]'(by omega) = Sum.inl (Γ.rightNbr v0 j))) := by
      intro v0 j
      rw [hmem_E_iff]
      have hln : Γ.leftNbr (Γ.rightNbr v0 j)
          (Γ.leftSlot (Γ.rightNbr v0 j) v0 (Γ.adj_rightNbr v0 j)) = v0 :=
        Γ.leftNbr_leftSlot (Γ.adj_rightNbr v0 j)
      rw [hln]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hi := i.isLt
          have hpos : 0 < i.val + 1 := by omega
          refine ⟨⟨i.val + 1, by omega⟩, h2, Or.inr ⟨hpos, ?_⟩⟩
          simpa using h1
        · have hi := i.isLt
          have h1lt : i.val + 1 < p.length := by omega
          exact ⟨⟨i.val, by omega⟩, h1, Or.inl ⟨h1lt, h2⟩⟩
      · rintro ⟨k, hk, ⟨hlt, hnext⟩ | ⟨hpos, hprev⟩⟩
        · have hklt := k.isLt
          exact ⟨⟨k.val, by omega⟩, Or.inr ⟨hk, hnext⟩⟩
        · have hklt := k.isLt
          refine ⟨⟨k.val - 1, by omega⟩, Or.inl ⟨hprev, ?_⟩⟩
          simpa [Nat.sub_add_cancel hpos] using hk
    -- Helper: given a `Finset (Fin 3)` of even cardinality (`0` or `2`), produce `j₁, j₂`.
    have hfrom_even : Even S.card → (w ∉ p → S = ∅) →
        ∃ j₁ j₂ : Fin 3,
          (j₁ = j₂ → ∀ j, flipReq w j = false) ∧
          (∀ j, flipReq w j = xor (decide (j = j₁)) (decide (j = j₂))) ∧
          (w ∉ p → j₁ = j₂) := by
      intro hev hnotp
      have hle3 : S.card ≤ 3 := (Finset.card_le_univ S).trans (by simp)
      rcases hev with ⟨q, hq⟩
      rcases (show S.card = 0 ∨ S.card = 2 by omega) with h0 | h2
      · refine ⟨0, 0, fun _ j => ?_, fun j => ?_, fun _ => rfl⟩
        · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
          by_contra hne'
          have ht : flipReq w j = true := by cases hf : flipReq w j <;> simp_all
          have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩
          rw [hemp] at this; exact Finset.notMem_empty j this
        · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
          simp only [Bool.xor_self]
          by_contra hne'
          have ht : flipReq w j = true := by cases hf : flipReq w j <;> simp_all
          have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩
          rw [hemp] at this; exact Finset.notMem_empty j this
      · obtain ⟨j₁, j₂, hjne, hSeq⟩ := Finset.card_eq_two.mp h2
        refine ⟨j₁, j₂, fun h => absurd h hjne, fun j => ?_, fun hw => ?_⟩
        · by_cases hj : j ∈ S
          · have ht : flipReq w j = true := (Finset.mem_filter.mp hj).2
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hj
            rw [ht]; rcases hj with rfl | rfl <;> simp [hjne, hjne.symm]
          · have hf : flipReq w j = false := by
              cases hb : flipReq w j
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb⟩) hj
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hj
            push Not at hj
            rw [hf]; simp [hj.1, hj.2]
        · exfalso; rw [hnotp hw, Finset.card_empty] at h2; omega
    -- Prove `Even S.card` and `w ∉ p → S = ∅` by cases on `w ∈ p`.
    refine hfrom_even ?_ ?_
    · rcases w with u0 | v0
      · -- For `Sum.inl u0`: parity of `|{j | (u0, j) ∈ E}|` + `[u0 = u]` + `[u0 = u']` is even!
        have hE_card_u : ∃ (nE : ℕ),
            (Finset.univ.filter fun j : Fin 3 => (u0, j) ∈ E).card = nE ∧
            Even (nE + (if u0 = u then 1 else 0) + (if u0 = u' then 1 else 0)) := by
          by_cases hmem : Sum.inl u0 ∈ p
          · obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hmem
            have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
            have h0_eq : p[0]'(by omega) = Sum.inl u := by
              simpa [List.head_eq_getElem_zero] using hhead
            have hl_eq : p[p.length - 1]'(by omega) = Sum.inl u' := by
              simpa [List.getLast_eq_getElem] using hlast
            have hu_iff : u0 = u ↔ k = 0 := by
              constructor
              · intro h; subst h; exact (List.Nodup.getElem_inj_iff hnd).mp (hku.trans h0_eq.symm)
              · intro h; subst h; exact Sum.inl.inj (hku.symm.trans h0_eq)
            have hu'_iff : u0 = u' ↔ k = p.length - 1 := by
              constructor
              · intro h; subst h; exact (List.Nodup.getElem_inj_iff hnd).mp (hku.trans hl_eq.symm)
              · intro h; subst h; exact Sum.inl.inj (hku.symm.trans hl_eq)
            -- Compute `{j | (u0, j) ∈ E}` depending on whether `k = 0` and/or `k = p.length - 1`.
            have huniq_k : ∀ k' : Fin p.length, p[k'.val] = Sum.inl u0 → k'.val = k := fun k' hk' =>
              (List.Nodup.getElem_inj_iff hnd).mp (hk'.trans hku.symm)
            by_cases hk0 : k = 0
            · by_cases hkl : k = p.length - 1
              · -- `p.length = 1`, `u0 = u = u'`, `E = ∅`.
                have hEq : (Finset.univ.filter fun j : Fin 3 => (u0, j) ∈ E) = ∅ := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, hE_slots_L]
                  rintro ⟨k', hk', ⟨hlt, _⟩ | ⟨hpos, _⟩⟩ <;>
                    have := huniq_k k' hk' <;> omega
                refine ⟨0, by rw [hEq, Finset.card_empty], ?_⟩
                have h1 : u0 = u := hu_iff.mpr hk0
                have h2 : u0 = u' := hu'_iff.mpr hkl
                have h3 : u = u' := h1.symm.trans h2
                simp only [h1, h3, ↓reduceIte]
                exact ⟨1, rfl⟩
              · -- `k = 0 < p.length - 1`: `u0 = u`, `u0 ≠ u'`, exactly 1 incident edge `p[1]`.
                have hadj0 := hadj 0 (by omega)
                rw [h0_eq] at hadj0
                rcases hp1' : p[1]'(by omega) with a1 | v1
                · rw [hp1'] at hadj0; simp at hadj0
                rw [hp1'] at hadj0
                have huv1 : Γ.adj u v1 = true := hadj0
                have hu0_eq : u0 = u := hu_iff.mpr hk0
                have hne' : u0 ≠ u' := fun h => hkl (hu'_iff.mp h)
                rw [hu0_eq] at huniq_k hne' ⊢
                let j1 := Γ.leftSlot u v1 huv1
                have hEq : (Finset.univ.filter fun j : Fin 3 => (u, j) ∈ E) = {j1} := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                    hE_slots_L]
                  constructor
                  · rintro ⟨k', hk', ⟨hlt, hnext⟩ | ⟨hpos, _⟩⟩
                    · have hk'0 : k'.val = 0 := (huniq_k k' hk').trans hk0
                      have hv_eq : v1 = Γ.leftNbr u j := by simpa [hk'0, hp1'] using hnext
                      exact (Γ.leftNbr u).injective (by rw [← hv_eq, Γ.leftNbr_leftSlot])
                    · have := huniq_k k' hk'; omega
                  · intro h; subst h
                    have h1lt : 1 < p.length := by omega
                    refine ⟨⟨0, hp1⟩, h0_eq, Or.inl ⟨h1lt, ?_⟩⟩
                    rw [hp1', Γ.leftNbr_leftSlot]
                refine ⟨1, by rw [hEq, Finset.card_singleton], ?_⟩
                simp only [↓reduceIte, hne']
                exact ⟨1, rfl⟩
            · by_cases hkl : k = p.length - 1
              · -- `0 < k = p.length - 1`: `u0 = u'`, `u0 ≠ u`, 1 incident edge `p[k - 1]`.
                have hadjl := hadj (k - 1) (by omega)
                have hkl' : p[k - 1 + 1]'(by omega) = Sum.inl u' := by
                  rw [← hl_eq]; congr 1; omega
                rw [hkl'] at hadjl
                rcases hpm : p[k - 1]'(by omega) with a1 | v1
                · rw [hpm] at hadjl; simp at hadjl
                rw [hpm] at hadjl
                have huv1 : Γ.adj u' v1 = true := hadjl
                have hu0_eq : u0 = u' := hu'_iff.mpr hkl
                have hne' : u0 ≠ u := fun h => hk0 (hu_iff.mp h)
                rw [hu0_eq] at hku huniq_k hne' ⊢
                let j1 := Γ.leftSlot u' v1 huv1
                have hEq : (Finset.univ.filter fun j : Fin 3 => (u', j) ∈ E) = {j1} := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                    hE_slots_L]
                  constructor
                  · rintro ⟨k', hk', ⟨hlt, _⟩ | ⟨hpos, hprev⟩⟩
                    · have := huniq_k k' hk'; omega
                    · have hk'e : k'.val = k := huniq_k k' hk'
                      have hv_eq : v1 = Γ.leftNbr u' j := by simpa [hk'e, hpm] using hprev
                      exact (Γ.leftNbr u').injective (by rw [← hv_eq, Γ.leftNbr_leftSlot])
                  · intro h; subst h
                    have hkpos : 0 < k := by omega
                    refine ⟨⟨k, hk⟩, hku, Or.inr ⟨hkpos, ?_⟩⟩
                    rw [hpm, Γ.leftNbr_leftSlot]
                refine ⟨1, by rw [hEq, Finset.card_singleton], ?_⟩
                simp only [↓reduceIte, hne']
                exact ⟨1, rfl⟩
              · -- Internal left vertex `0 < k < p.length - 1`: 2 incident edges `p[k-1], p[k+1]`.
                have hadj1 := hadj (k - 1) (by omega)
                have hadj2 := hadj k (by omega)
                have hku1 : p[k - 1 + 1]'(by omega) = Sum.inl u0 := by
                  simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hku
                rw [hku1] at hadj1; rw [hku] at hadj2
                rcases hpm : p[k - 1]'(by omega) with a1 | v1
                · rw [hpm] at hadj1; simp at hadj1
                rcases hpp : p[k + 1]'(by omega) with a2 | v2
                · rw [hpp] at hadj2; simp at hadj2
                rw [hpm] at hadj1; rw [hpp] at hadj2
                have huv1 : Γ.adj u0 v1 = true := hadj1
                have huv2 : Γ.adj u0 v2 = true := hadj2
                let j1 := Γ.leftSlot u0 v1 huv1
                let j2 := Γ.leftSlot u0 v2 huv2
                have hjne : j1 ≠ j2 := fun h => by
                  have hv : v1 = v2 := by
                    rw [← Γ.leftNbr_leftSlot huv1, ← Γ.leftNbr_leftSlot huv2]
                    exact congrArg (Γ.leftNbr u0) h
                  have := (List.Nodup.getElem_inj_iff hnd).mp (hpm.trans (hv ▸ hpp.symm))
                  omega
                have hEq : (Finset.univ.filter fun j : Fin 3 => (u0, j) ∈ E) = {j1, j2} := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, hE_slots_L]
                  constructor
                  · rintro ⟨k', hk', ⟨hlt, hnext⟩ | ⟨hpos, hprev⟩⟩
                    · have hk'e : k'.val = k := huniq_k k' hk'
                      right
                      have hv : v2 = Γ.leftNbr u0 j := by simpa [hk'e, hpp] using hnext
                      exact (Γ.leftNbr u0).injective (by rw [← hv, Γ.leftNbr_leftSlot])
                    · have hk'e : k'.val = k := huniq_k k' hk'
                      left
                      have hv : v1 = Γ.leftNbr u0 j := by simpa [hk'e, hpm] using hprev
                      exact (Γ.leftNbr u0).injective (by rw [← hv, Γ.leftNbr_leftSlot])
                  · rintro (rfl | rfl)
                    · have hkpos : 0 < k := by omega
                      refine ⟨⟨k, hk⟩, hku, Or.inr ⟨hkpos, ?_⟩⟩
                      rw [hpm, Γ.leftNbr_leftSlot]
                    · have hklt : k + 1 < p.length := by omega
                      refine ⟨⟨k, hk⟩, hku, Or.inl ⟨hklt, ?_⟩⟩
                      rw [hpp, Γ.leftNbr_leftSlot]
                refine ⟨2, by rw [hEq, Finset.card_pair hjne], ?_⟩
                have h1 : u0 ≠ u := fun h => hk0 (hu_iff.mp h)
                have h2 : u0 ≠ u' := fun h => hkl (hu'_iff.mp h)
                simp [h1, h2]
          · -- `Sum.inl u0 ∉ p`: `u0 ≠ u`, `u0 ≠ u'`, and `E` has 0 edges at `u0`.
            have hu1 : u0 ≠ u := fun h => hmem (h ▸ hhead ▸ List.head_mem hne)
            have hu2 : u0 ≠ u' := fun h => hmem (h ▸ hlast ▸ List.getLast_mem hne)
            have hEq : (Finset.univ.filter fun j : Fin 3 => (u0, j) ∈ E) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, hE_slots_L]
              rintro ⟨k', hk', _⟩; exact hmem (hk' ▸ List.getElem_mem k'.isLt)
            exact ⟨0, by rw [hEq, Finset.card_empty], by simp [hu1, hu2]⟩
        -- Parity of `S.card` equals parity of `nE + [u0=u] + [u0=u']`.
        obtain ⟨nE, hnE, hev⟩ := hE_card_u
        have hmod2 : ∀ (A B C : Finset (Fin 3)),
            ((Finset.univ.filter fun j : Fin 3 =>
              xor (decide (j ∈ A)) (xor (decide (j ∈ B)) (decide (j ∈ C))) = true).card) % 2 =
            (A.card + B.card + C.card) % 2 := by
          intro A B C
          have hsum : ∀ X : Finset (Fin 3),
              X.card = ∑ j : Fin 3, if j ∈ X then 1 else 0 := fun X => by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
          have hmod_step : ∀ a b c : Bool,
              (if xor a (xor b c) = true then 1 else 0) % 2 =
              ((if a = true then 1 else 0) + (if b = true then 1 else 0) +
                (if c = true then 1 else 0)) % 2 := by decide
          rw [hsum, hsum A, hsum B, hsum C]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three]
          have h0 := hmod_step (decide ((0 : Fin 3) ∈ A)) (decide ((0 : Fin 3) ∈ B))
            (decide ((0 : Fin 3) ∈ C))
          have h1 := hmod_step (decide ((1 : Fin 3) ∈ A)) (decide ((1 : Fin 3) ∈ B))
            (decide ((1 : Fin 3) ∈ C))
          have h2 := hmod_step (decide ((2 : Fin 3) ∈ A)) (decide ((2 : Fin 3) ∈ B))
            (decide ((2 : Fin 3) ∈ C))
          simp only [decide_eq_true_eq] at h0 h1 h2
          omega
        let A := Finset.univ.filter fun j : Fin 3 => (u0, j) ∈ E
        let B := Finset.univ.filter fun j : Fin 3 => u0 = u ∧ j = ju
        let C := Finset.univ.filter fun j : Fin 3 => u0 = u' ∧ j = ju'
        have hS_eq : S = Finset.univ.filter fun j : Fin 3 =>
            xor (decide (j ∈ A)) (xor (decide (j ∈ B)) (decide (j ∈ C))) = true := by
          ext j; simp [S, flipReq, A, B, C]
        have hB_card : B.card = if u0 = u then 1 else 0 := by
          by_cases h : u0 = u
          · have hEq : B = {ju} := by ext j; simp [B, h]
            simp [h, hEq]
          · have hEq : B = ∅ := by ext j; simp [B, h]
            simp [h, hEq]
        have hC_card : C.card = if u0 = u' then 1 else 0 := by
          by_cases h : u0 = u'
          · have hEq : C = {ju'} := by ext j; simp [C, h]
            simp [h, hEq]
          · have hEq : C = ∅ := by ext j; simp [C, h]
            simp [h, hEq]
        have hpar := hmod2 A B C
        rw [← hS_eq, hnE, hB_card, hC_card] at hpar
        rw [Nat.even_iff, hpar]
        exact Nat.even_iff.mp hev
      · -- For `Sum.inr v0`: never an endpoint, so `0` (if `∉ p`) or `2` (if `∈ p`) edges in `E`.
        by_cases hmem : Sum.inr v0 ∈ p
        · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hmem
          have hp1 : 0 < p.length := List.length_pos_of_ne_nil hne
          have h0_eq : p[0]'(by omega) = Sum.inl u := by
            simpa [List.head_eq_getElem_zero] using hhead
          have hl_eq : p[p.length - 1]'(by omega) = Sum.inl u' := by
            simpa [List.getLast_eq_getElem] using hlast
          have hk0 : k ≠ 0 := fun h => by
            have heq : p[k]'hk = p[0]'(by omega) := by congr 1
            exact Sum.inr_ne_inl (hkv.symm.trans (heq.trans h0_eq))
          have hkl : k ≠ p.length - 1 := fun h => by
            have heq : p[k]'hk = p[p.length - 1]'(by omega) := by congr 1
            exact Sum.inr_ne_inl (hkv.symm.trans (heq.trans hl_eq))
          have hadj1 := hadj (k - 1) (by omega)
          have hadj2 := hadj k (by omega)
          have hkv1 : p[k - 1 + 1]'(by omega) = Sum.inr v0 := by
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hkv
          rw [hkv1] at hadj1; rw [hkv] at hadj2
          rcases hpm : p[k - 1]'(by omega) with u1 | b1
          · rcases hpp : p[k + 1]'(by omega) with u2 | b2
            · rw [hpm] at hadj1; rw [hpp] at hadj2
              have hu1 : Γ.adj u1 v0 = true := hadj1
              have hu2 : Γ.adj u2 v0 = true := hadj2
              let j1 := Γ.rightSlot u1 v0 hu1
              let j2 := Γ.rightSlot u2 v0 hu2
              have hjne : j1 ≠ j2 := fun h => by
                have hu : u1 = u2 := by
                  rw [← Γ.rightNbr_rightSlot hu1, ← Γ.rightNbr_rightSlot hu2]
                  exact congrArg (Γ.rightNbr v0) h
                have := (List.Nodup.getElem_inj_iff hnd).mp (hpm.trans (hu ▸ hpp.symm))
                omega
              have huniq_k : ∀ k' : Fin p.length, p[k'.val] = Sum.inr v0 → k'.val = k :=
                fun k' hk' => (List.Nodup.getElem_inj_iff hnd).mp (hk'.trans hkv.symm)
              have hEq : S = {j1, j2} := by
                ext j
                simp only [S, flipReq, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, hE_slots_R]
                constructor
                · rintro ⟨k', hk', ⟨hlt, hnext⟩ | ⟨hpos, hprev⟩⟩
                  · have hk'e : k'.val = k := huniq_k k' hk'
                    right
                    have hu : u2 = Γ.rightNbr v0 j := by simpa [hk'e, hpp] using hnext
                    exact (Γ.rightNbr v0).injective (by rw [← hu, Γ.rightNbr_rightSlot])
                  · have hk'e : k'.val = k := huniq_k k' hk'
                    left
                    have hu : u1 = Γ.rightNbr v0 j := by simpa [hk'e, hpm] using hprev
                    exact (Γ.rightNbr v0).injective (by rw [← hu, Γ.rightNbr_rightSlot])
                · rintro (rfl | rfl)
                  · have hkpos : 0 < k := by omega
                    refine ⟨⟨k, hk⟩, hkv, Or.inr ⟨hkpos, ?_⟩⟩
                    rw [hpm, Γ.rightNbr_rightSlot]
                  · have hklt : k + 1 < p.length := by omega
                    refine ⟨⟨k, hk⟩, hkv, Or.inl ⟨hklt, ?_⟩⟩
                    rw [hpp, Γ.rightNbr_rightSlot]
              rw [hEq, Finset.card_pair hjne]; exact ⟨1, rfl⟩
            · rw [hpp] at hadj2; simp at hadj2
          · rw [hpm] at hadj1; simp at hadj1
        · have hEq : S = ∅ := by
            ext j
            simp only [S, flipReq, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq, Finset.notMem_empty, iff_false, hE_slots_R]
            rintro ⟨k', hk', _⟩; exact hmem (hk' ▸ List.getElem_mem k'.isLt)
          rw [hEq, Finset.card_empty]; exact ⟨0, rfl⟩
    · -- `w ∉ p → S = ∅`.
      intro hwNot
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases w with u0 | v0
      · have hu1 : u0 ≠ u := fun h => hwNot (h ▸ hhead ▸ List.head_mem hne)
        have hu2 : u0 ≠ u' := fun h => hwNot (h ▸ hlast ▸ List.getLast_mem hne)
        have hnotE : (u0, j) ∉ E := fun h => by
          obtain ⟨k', hk', _⟩ := (hE_slots_L u0 j).mp h
          exact hwNot (hk' ▸ List.getElem_mem k'.isLt)
        simp [flipReq, hu1, hu2, hnotE]
      · have hnotE :
            (Γ.rightNbr v0 j, Γ.leftSlot (Γ.rightNbr v0 j) v0 (Γ.adj_rightNbr v0 j)) ∉ E :=
          fun h => by
            obtain ⟨k', hk', _⟩ := (hE_slots_R v0 j).mp h
            exact hwNot (hk' ▸ List.getElem_mem k'.isLt)
        simp [flipReq, hnotE]
  -- Step 4: Assemble `(βL, βR)` from `hpair_req` and `edgeSwapPermR E`!
  let j1of (w : Fin m ⊕ Fin m) : Fin 3 := (hpair_req w).choose
  let j2of (w : Fin m ⊕ Fin m) : Fin 3 := (hpair_req w).choose_spec.choose
  let βL : Perm (PermL m) := blockPermL fun w => optFlipInner (j1of w) (j2of w)
  let βR : Perm (PermR m) := edgeSwapPermR E
  have hsignL : Perm.sign βL = 1 := sign_blockPermL _ fun w => sign_optFlipInner _ _
  have hsignR : Perm.sign βR = 1 := by
    rw [sign_edgeSwapPermR, hE_card]
    rcases hlen_even with ⟨q, hq⟩
    rw [hq, ← two_mul, pow_mul]; simp
  refine ⟨βL, βR, hsignL, hsignR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Adjacency preservation:
    -- `permAdjTwist Γ (u, ju) (βL x) (βR y) = permAdjTwist Γ (u', ju') x y`.
    rintro ⟨w, s⟩ y
    rcases y with ⟨⟨u0, j0⟩, b⟩ | w'
    · -- Edge vertex `Sum.inl ((u0, j0), b)`.
      have hspec := (hpair_req w).choose_spec.choose_spec.2.1
      rcases w with u1 | v1
      · simp only [βL, βR, blockPermL, edgeSwapPermR, Equiv.coe_fn_mk,
          permAdjTwist_inl_edge, permAdj_inl_edge]
        by_cases hu1 : u1 = u0
        · subst hu1
          simp only [beq_self_eq_true, Bool.true_and]
          have hfl := hspec j0
          simp only [flipReq] at hfl
          have hL :
              (if u1 = u ∧ (u1, j0) = (u, ju) then
                gadgetAdj (optFlipInner (j1of (Sum.inl u1)) (j2of (Sum.inl u1)) s)
                  (ju, !(if (u1, j0) ∈ E then !b else b))
              else
                gadgetAdj (optFlipInner (j1of (Sum.inl u1)) (j2of (Sum.inl u1)) s)
                  (j0, if (u1, j0) ∈ E then !b else b)) =
              gadgetAdj (optFlipInner (j1of (Sum.inl u1)) (j2of (Sum.inl u1)) s)
                (j0, if decide (u1 = u ∧ j0 = ju) = true then
                  !(if decide ((u1, j0) ∈ E) = true then !b else b)
                else if decide ((u1, j0) ∈ E) = true then !b else b) := by
            by_cases h1 : u1 = u ∧ j0 = ju
            · rcases h1 with ⟨rfl, rfl⟩; simp
            · simp [h1]
          have hR :
              (if u1 = u' ∧ (u1, j0) = (u', ju') then gadgetAdj s (ju', !b)
               else gadgetAdj s (j0, b)) =
              gadgetAdj s (j0, if decide (u1 = u' ∧ j0 = ju') = true then !b else b) := by
            by_cases h2 : u1 = u' ∧ j0 = ju'
            · rcases h2 with ⟨rfl, rfl⟩; simp
            · simp [h2]
          rw [hL, hR]
          have hbool :
              (if decide (u1 = u ∧ j0 = ju) = true then
                !(if decide ((u1, j0) ∈ E) = true then !b else b)
               else if decide ((u1, j0) ∈ E) = true then !b else b) =
              xor (if decide (u1 = u' ∧ j0 = ju') = true then !b else b)
                (xor (decide (j0 = j1of (Sum.inl u1))) (decide (j0 = j2of (Sum.inl u1)))) := by
            rw [← hfl]
            cases decide ((u1, j0) ∈ E) <;> cases decide (u1 = u ∧ j0 = ju) <;>
              cases decide (u1 = u' ∧ j0 = ju') <;> cases b <;> rfl
          rw [hbool]
          exact gadgetAdj_optFlipInner (j1of (Sum.inl u1)) (j2of (Sum.inl u1)) s j0 _
        · have hne1 : ¬ (u1 = u ∧ (u0, j0) = (u, ju)) := fun ⟨h1, h2⟩ =>
            hu1 (h1.trans (Prod.mk.inj h2).1.symm)
          have hne2 : ¬ (u1 = u' ∧ (u0, j0) = (u', ju')) := fun ⟨h1, h2⟩ =>
            hu1 (h1.trans (Prod.mk.inj h2).1.symm)
          have hbeq : (u1 == u0) = false := beq_false_of_ne hu1
          simp only [hne1, hne2, ↓reduceIte, hbeq, Bool.false_and]
      · simp only [βL, βR, blockPermL, edgeSwapPermR, Equiv.coe_fn_mk,
          permAdjTwist_inr_edge, permAdj_inr_edge]
        by_cases hv1 : Γ.leftNbr u0 j0 = v1
        · subst hv1
          simp only [↓reduceDIte]
          set jv := Γ.rightSlot u0 (Γ.leftNbr u0 j0) (Γ.adj_leftNbr u0 j0)
          have hfl := hspec jv
          have hrn : Γ.rightNbr (Γ.leftNbr u0 j0) jv = u0 :=
            Γ.rightNbr_rightSlot (Γ.adj_leftNbr u0 j0)
          have hls : Γ.leftSlot (Γ.rightNbr (Γ.leftNbr u0 j0) jv) (Γ.leftNbr u0 j0)
              (Γ.adj_rightNbr (Γ.leftNbr u0 j0) jv) = j0 :=
            (Γ.leftNbr _).injective (by rw [Γ.leftNbr_leftSlot, hrn])
          simp only [flipReq] at hfl
          rw [hls, hrn] at hfl
          have hbool : (if (u0, j0) ∈ E then !b else b) =
              xor b (xor (decide (jv = j1of (Sum.inr (Γ.leftNbr u0 j0))))
                (decide (jv = j2of (Sum.inr (Γ.leftNbr u0 j0))))) := by
            rw [← hfl]
            by_cases hE : (u0, j0) ∈ E <;>
              simp only [hE, ↓reduceIte, decide_true, decide_false] <;> cases b <;> rfl
          rw [hbool]
          exact gadgetAdj_optFlipInner (j1of (Sum.inr (Γ.leftNbr u0 j0)))
            (j2of (Sum.inr (Γ.leftNbr u0 j0))) s jv b
        · simp [hv1]
    · -- Cap vertex `Sum.inr w'`.
      simp [βL, βR, blockPermL, edgeSwapPermR, permAdjTwist_cap, permAdj_cap]
  · intro w; rfl
  · intro w s hw
    have heq : j1of w = j2of w := (hpair_req w).choose_spec.choose_spec.2.2 hw
    dsimp only [βL, blockPermL, Equiv.coe_fn_mk]
    simp only [optFlipInner, heq, ↓reduceIte, Perm.one_apply]
  · intro u0 j0 b hnot
    have hnotE : (u0, j0) ∉ E := fun h => by
      obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hmem_E_iff u0 j0).mp h
      · rcases hnot with hL | hR
        · exact hL (h1 ▸ List.getElem_mem (by omega))
        · exact hR (h2 ▸ List.getElem_mem (by omega))
      · rcases hnot with hL | hR
        · exact hL (h2 ▸ List.getElem_mem (by omega))
        · exact hR (h1 ▸ List.getElem_mem (by omega))
    simp [βR, edgeSwapPermR, hnotE]
  · -- When `p[1] = Sum.inr (Γ.leftNbr u ju)` and `u ≠ u'`, `flipReq (Sum.inl u)` is all `false`!
    intro h2 hp1 hne_uu s
    have hp0 : p[0]'(by omega) = Sum.inl u := by simpa [List.head_eq_getElem_zero] using hhead
    have hE_u : ∀ j : Fin 3, (u, j) ∈ E ↔ j = ju := fun j => by
      rw [hmem_E_iff]
      constructor
      · rintro ⟨i, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
        · have hi0 : i.val = 0 := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans hp0.symm)
          have hv : Γ.leftNbr u ju = Γ.leftNbr u j := by simpa [hi0, hp1] using h2'
          exact ((Γ.leftNbr u).injective hv).symm
        · have hi1 : i.val + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp (h2'.trans hp0.symm)
          omega
      · intro h; subst h; exact ⟨⟨0, by omega⟩, Or.inl ⟨hp0, hp1⟩⟩
    have hall : ∀ j : Fin 3, flipReq (Sum.inl u) j = false := fun j => by
      simp only [flipReq, hne_uu, false_and, decide_false, Bool.xor_false, hE_u j, true_and,
        Bool.xor_self]
    have hj_eq : j1of (Sum.inl u) = j2of (Sum.inl u) := by
      have hspec : flipReq (Sum.inl u) (j1of (Sum.inl u)) =
          xor (decide (j1of (Sum.inl u) = j1of (Sum.inl u)))
            (decide (j1of (Sum.inl u) = j2of (Sum.inl u))) :=
        (hpair_req (Sum.inl u)).choose_spec.choose_spec.2.1 (j1of (Sum.inl u))
      rw [hall] at hspec
      by_contra hne_j
      simp [hne_j] at hspec
    dsimp only [βL, blockPermL, Equiv.coe_fn_mk]
    simp only [optFlipInner, hj_eq, ↓reduceIte, Perm.one_apply]
  · -- When `p[1] ≠ Sum.inr (Γ.leftNbr u j0)` and `u ≠ u'`, `(u, j0) ∉ E`.
    intro h2 j0 b hne1 hne_uu
    have hp0 : p[0]'(by omega) = Sum.inl u := by simpa [List.head_eq_getElem_zero] using hhead
    have hnotE : (u, j0) ∉ E := fun h => by
      obtain ⟨i, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩ := (hmem_E_iff u j0).mp h
      · have hi0 : i.val = 0 := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans hp0.symm)
        exact hne1 (by simpa [hi0] using h2')
      · have hi1 : i.val + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp (h2'.trans hp0.symm)
        omega
    simp [βR, edgeSwapPermR, hnotE]


end

end Papers.lipics_itcs_2022_52
