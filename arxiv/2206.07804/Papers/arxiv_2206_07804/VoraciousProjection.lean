module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.RichardsonSpringer
public import Papers.arxiv_2206_07804.Defs

import PaperLib.GroupTheory.Coxeter.DihedralBruhat
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroupRank
import Mathlib.Data.Multiset.DershowitzManna
import Papers.arxiv_2206_07804.KeyLemma

/-!
# Existence of the Voracious Projection

This module formalizes Theorem 2.1 (, proved in Section 3) and the
voracious projection `p(g)` (`voraciousProjection`) of Damian Osajda and Piotr Przytycki,
*"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `exists_isGreatest_voraciousCandidates`: for every Coxeter system `(W, S)`
  and every `g : W`, the candidate set `voraciousCandidates cs g` ($P(g)$) admits a greatest
  element with respect to the right weak order `cs.RightWeakLE`.
* `voraciousProjection`: the greatest element `p(g)` of `voraciousCandidates cs g`, together with
  its membership, universality, strict length decrease for `g ≠ 1`, and diagram-automorphism
  equivariance.

## Source correspondence

* Section 2 (`sec:intro`), voracious projection `p(g)`: `voraciousProjection`.
* Section 2 (`sec:intro`), Theorem 2.1 (, proved in Section 3 `sec:well defined`):
  `exists_isGreatest_voraciousCandidates`.
-/

public section

namespace Papers.arxiv_2206_07804

/-! ### Auxiliary loop erasure and alternating-word lemmas -/

section LoopErasure

variable {W : Type*}

private def dropUntil [DecidableEq W] (x : W) : List W → List W
  | [] => []
  | y :: ys => if y = x then y :: ys else dropUntil x ys

private lemma dropUntil_suffix [DecidableEq W] (x : W) (l : List W) : dropUntil x l <:+ l := by
  induction l with
  | nil => simp [dropUntil]
  | cons y ys ih =>
      simp only [dropUntil]
      split_ifs
      · exact List.suffix_rfl
      · exact ih.trans (List.suffix_cons _ _)

private lemma dropUntil_head?_of_mem [DecidableEq W] {x : W} {l : List W} (hx : x ∈ l) :
    (dropUntil x l).head? = some x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [dropUntil]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [hyx, ↓reduceIte]
        exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))

private lemma dropUntil_getLast?_of_mem [DecidableEq W] {x : W} {l : List W} (hx : x ∈ l) :
    (dropUntil x l).getLast? = l.getLast? := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [dropUntil]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte]
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hyx)
        have hne : ys ≠ [] := by rintro rfl; simp at hx'
        rw [ih hx', List.getLast?_cons_of_ne_nil hne]

private noncomputable def eraseLoops : List W → List W
  | [] => []
  | x :: xs => by
      classical
      let ys := eraseLoops xs
      exact if x ∈ ys then dropUntil x ys else x :: ys

private lemma eraseLoops_nodup (π : List W) : (eraseLoops π).Nodup := by
  classical
  induction π with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
      simp only [eraseLoops]
      split_ifs with hx
      · exact ih.sublist (dropUntil_suffix x _).sublist
      · exact List.nodup_cons.mpr ⟨hx, ih⟩

private lemma eraseLoops_sublist (π : List W) : List.Sublist (eraseLoops π) π := by
  classical
  induction π with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
      simp only [eraseLoops]
      split_ifs with hx
      · exact ((dropUntil_suffix x _).sublist.trans ih).trans (List.sublist_cons_self _ _)
      · exact ih.cons_cons x

private lemma eraseLoops_head? (π : List W) : (eraseLoops π).head? = π.head? := by
  classical
  induction π with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
      simp only [eraseLoops, List.head?_cons]
      split_ifs with hx
      · exact dropUntil_head?_of_mem hx
      · simp

private lemma eraseLoops_getLast? (π : List W) : (eraseLoops π).getLast? = π.getLast? := by
  classical
  induction π with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
      simp only [eraseLoops]
      split_ifs with hx
      · have hne_xs : xs ≠ [] := by
          rintro rfl; simp [eraseLoops] at hx
        rw [dropUntil_getLast?_of_mem hx, ih, List.getLast?_cons_of_ne_nil hne_xs]
      · cases xs with
        | nil => simp [eraseLoops]
        | cons y ys =>
            have hne_ys : eraseLoops (y :: ys) ≠ [] := by
              intro h
              have h1 := eraseLoops_head? (y :: ys)
              rw [h] at h1; simp at h1
            rw [List.getLast?_cons_of_ne_nil hne_ys, ih]
            exact (List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys)).symm

private lemma eraseLoops_isChain {R : W → W → Prop} {π : List W} (h : π.IsChain R) :
    (eraseLoops π).IsChain R := by
  classical
  induction π with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
      simp only [eraseLoops]
      have hxs : xs.IsChain R := by
        cases xs with
        | nil => exact List.IsChain.nil
        | cons y ys => exact (List.isChain_cons_cons.mp h).2
      split_ifs with hx
      · exact (ih hxs).suffix (dropUntil_suffix x _)
      · refine List.IsChain.cons (ih hxs) ?_
        rw [eraseLoops_head?]
        cases xs with
        | nil => simp
        | cons y ys =>
            intro z hz
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
            rw [← hz]
            exact (List.isChain_cons_cons.mp h).1

end LoopErasure

section AltWords

variable {B : Type*}

private def altWord (a b : B) : ℕ → List B
  | 0 => []
  | n + 1 => a :: altWord b a n

@[simp]
private lemma length_altWord (a b : B) (n : ℕ) : (altWord a b n).length = n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [altWord, ih]

private lemma mem_altWord_subset {a b c : B} {n : ℕ} (hc : c ∈ altWord a b n) :
    c ∈ ({a, b} : Set B) := by
  induction n generalizing a b with
  | zero => simp [altWord] at hc
  | succ n ih =>
      simp only [altWord, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp
      · have hmem := ih hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        exact hmem.symm

private lemma altWord_take (a b : B) {m k : ℕ} (hkm : k ≤ m) :
    (altWord a b m).take k = altWord a b k := by
  induction m generalizing a b k with
  | zero =>
      have : k = 0 := by omega
      subst this; rfl
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [altWord, List.take_succ_cons]
          congr 1
          exact ih b a (by omega)

private lemma altWord_eq_coxeterAlternatingWord (a b : B) (n : ℕ) :
    altWord a b n = CoxeterSystem.alternatingWord (if Even n then a else b)
      (if Even n then b else a) n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
      simp only [altWord, CoxeterSystem.alternatingWord_succ']
      by_cases hev : Even n
      · have hodd : ¬ Even (n + 1) := by simp [Nat.even_add_one, hev]
        simp only [hev, hodd, ↓reduceIte]
        congr 1
        simpa [hev] using ih b a
      · have hev' : Even (n + 1) := by simp [Nat.even_add_one, hev]
        simp only [hev, hev', ↓reduceIte]
        congr 1
        simpa [hev] using ih b a

private lemma coxeterAlternatingWord_eq_altWord (a b : B) (n : ℕ) :
    CoxeterSystem.alternatingWord a b n =
      altWord (if Even n then a else b) (if Even n then b else a) n := by
  by_cases h : Even n
  · simpa [h] using (altWord_eq_coxeterAlternatingWord a b n).symm
  · simpa [h] using (altWord_eq_coxeterAlternatingWord b a n).symm

end AltWords

section VoraciousProjection

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma rightWeakLE_mul_take_of_isReduced {w₀ v : W} (hw0 : cs.RightWeakLE w₀ v)
    {μ : List B} (hμ : cs.IsReduced μ) (hμ_prod : cs.wordProd μ = w₀⁻¹ * v)
    {k : ℕ} (hk : k ≤ μ.length) :
    cs.RightWeakLE w₀ (w₀ * cs.wordProd (μ.take k)) := by
  rw [cs.rightWeakLE_iff, inv_mul_cancel_left, (hμ.take k).eq, List.length_take,
    Nat.min_eq_left hk]
  have hlen_v := cs.rightWeakLE_iff.mp hw0
  have hlen_step : cs.length (w₀ * cs.wordProd (μ.take k)) ≤ cs.length w₀ + k :=
    (cs.length_mul_le _ _).trans (Nat.add_le_add_left
      ((cs.length_wordProd_le _).trans (by simp)) _)
  have hlen_rem : cs.length (cs.wordProd (μ.drop k)) ≤ μ.length - k :=
    (cs.length_wordProd_le _).trans (by simp)
  have hv_eq : v = (w₀ * cs.wordProd (μ.take k)) * cs.wordProd (μ.drop k) := by
    rw [mul_assoc, ← cs.wordProd_append, List.take_append_drop, hμ_prod, mul_inv_cancel_left]
  have htri : cs.length v ≤
      cs.length (w₀ * cs.wordProd (μ.take k)) + cs.length (cs.wordProd (μ.drop k)) := by
    conv_lhs => rw [hv_eq]
    exact cs.length_mul_le _ _
  rw [← hμ_prod, hμ.eq] at hlen_v
  omega

private lemma rightWeakLE_or_rightWeakLE_of_adj {u v : W} (h : cs.cayleyGraph.Adj u v) :
    cs.RightWeakLE u v ∨ cs.RightWeakLE v u := by
  rw [cs.cayleyGraph_adj] at h
  obtain ⟨s, rfl⟩ := h
  rcases Nat.lt_trichotomy (cs.length (u * cs.simple s)) (cs.length u) with hlt | heq | hgt
  · right
    rw [cs.rightWeakLE_iff, mul_inv_rev, cs.inv_simple, inv_mul_cancel_right, cs.length_simple]
    have hstep := cs.length_mul_simple u s
    omega
  · exfalso
    exact cs.length_mul_simple_ne u s heq
  · left
    rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple]
    have hstep := cs.length_mul_simple u s
    omega

private lemma mem_voraciousCandidates_of_geodesic_between {g p₀ p_n x : W}
    (hp₀ : p₀ ∈ voraciousCandidates cs g) (hp_n : p_n ∈ voraciousCandidates cs g)
    (hgeod : cs.cayleyGraph.dist p₀ x + cs.cayleyGraph.dist x p_n = cs.cayleyGraph.dist p₀ p_n) :
    x ∈ voraciousCandidates cs g := by
  refine ⟨?_, fun r hr hsep ↦ ?_⟩
  · rw [cs.rightWeakLE_iff_no_wall_separates_both]
    rintro ⟨r, hsep1, hsepg⟩
    have hr_refl : cs.IsReflection r := hsep1.1
    have hrx : r ∈ cs.leftInversions x := cs.wallSeparatesVertices_one_iff.mp
      (cs.wallSeparatesVertices_comm.mp hsep1)
    have hrg : r ∉ cs.leftInversions g := by
      have := cs.wallSeparatesVertices_iff.mp hsepg
      tauto
    have hrp₀ : r ∉ cs.leftInversions p₀ := fun h ↦
      hrg ((cs.rightWeakLE_iff_leftInversions_subset.mp hp₀.1) h)
    have hrp_n : r ∉ cs.leftInversions p_n := fun h ↦
      hrg ((cs.rightWeakLE_iff_leftInversions_subset.mp hp_n.1) h)
    have hp₀_hs : p₀ ∈ cs.wallHalfSpace r 1 :=
      (cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr_refl).mpr
        (by rw [cs.wallSeparatesVertices_one_iff]; exact hrp₀)
    have hp_n_hs : p_n ∈ cs.wallHalfSpace r 1 :=
      (cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr_refl).mpr
        (by rw [cs.wallSeparatesVertices_one_iff]; exact hrp_n)
    have hx_hs := cs.mem_wallHalfSpace_of_dist_add_dist_eq hgeod hp₀_hs hp_n_hs
    have hx_nsep := (cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr_refl).mp hx_hs
    exact hx_nsep (cs.wallSeparatesVertices_one_iff.mpr hrx)
  · have hr_refl : cs.IsReflection r := hr.1.1
    have hp₀_hs : p₀ ∈ cs.wallHalfSpace r 1 :=
      (cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr_refl).mpr (hp₀.2 r hr)
    have hp_n_hs : p_n ∈ cs.wallHalfSpace r 1 :=
      (cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr_refl).mpr (hp_n.2 r hr)
    have hx_hs := cs.mem_wallHalfSpace_of_dist_add_dist_eq hgeod hp₀_hs hp_n_hs
    exact (cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr_refl).mp hx_hs hsep

private lemma exists_initial_candidate_path {g p₀ p_n : W}
    (hp₀ : p₀ ∈ voraciousCandidates cs g) (hp_n : p_n ∈ voraciousCandidates cs g) :
    ∃ π : List W, π.Nodup ∧ π.head? = some p₀ ∧ π.getLast? = some p_n ∧
      π.IsChain cs.cayleyGraph.Adj ∧ ∀ x ∈ π, x ∈ voraciousCandidates cs g := by
  obtain ⟨ω, hω, hω_prod⟩ := cs.exists_isReduced (p₀⁻¹ * p_n)
  let raw : List W := (List.range (ω.length + 1)).map (fun k ↦ p₀ * cs.wordProd (ω.take k))
  have hraw_len : raw.length = ω.length + 1 := by simp [raw]
  have hraw_get : ∀ k (hk : k < ω.length + 1),
      raw[k]'(by omega) = p₀ * cs.wordProd (ω.take k) := fun k _ ↦ by simp [raw]
  have hraw_head : raw.head? = some p₀ := by
    dsimp [raw]; rw [List.range_succ_eq_map]; simp
  have hraw_last : raw.getLast? = some p_n := by
    rw [List.getLast?_eq_some_getLast (by simp [raw])]
    congr 1
    rw [List.getLast_eq_getElem]
    simp only [raw, List.getElem_map, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem_range, List.take_length, ← hω_prod, mul_inv_cancel_left]
  have hraw_chain : raw.IsChain cs.cayleyGraph.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hraw_len] at hk
    rw [hraw_get k (by omega), hraw_get (k + 1) (by omega), cs.cayleyGraph_adj]
    refine ⟨ω[k]'(by omega), ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
  have hraw_cand : ∀ x ∈ raw, x ∈ voraciousCandidates cs g := by
    intro x hx
    simp only [raw, List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    apply mem_voraciousCandidates_of_geodesic_between cs hp₀ hp_n
    rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length,
      cs.cayleyGraph_dist_eq_length, inv_mul_cancel_left, mul_inv_rev, mul_assoc, hω_prod]
    have hsplit : cs.wordProd (ω.drop k) = (cs.wordProd (ω.take k))⁻¹ * cs.wordProd ω := by
      have htake : cs.wordProd (ω.take k) * cs.wordProd (ω.drop k) = cs.wordProd ω := by
        rw [← cs.wordProd_append, List.take_append_drop]
      rw [← htake, inv_mul_cancel_left]
    rw [← hsplit, hω.eq, (hω.take k).eq, (hω.drop k).eq, List.length_take, List.length_drop]
    omega
  refine ⟨eraseLoops raw, eraseLoops_nodup raw, ?_, ?_, eraseLoops_isChain hraw_chain,
    fun x hx ↦ ?_⟩
  · rw [eraseLoops_head?, hraw_head]
  · rw [eraseLoops_getLast?, hraw_last]
  · exact hraw_cand x ((eraseLoops_sublist raw).mem hx)

private lemma wordProd_reindex_symm {B B' P : Type*} [Group P] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M P) (e : B ≃ B') (ω : List B') :
    (cs.reindex e).wordProd ω = cs.wordProd (ω.map e.symm) := by
  induction ω with
  | nil => simp
  | cons b l ih => simp [CoxeterSystem.wordProd_cons, ih]

private lemma isReduced_reindex_iff {B B' P : Type*} [Group P] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M P) (e : B ≃ B') (ω : List B') :
    (cs.reindex e).IsReduced ω ↔ cs.IsReduced (ω.map e.symm) := by
  simp [CoxeterSystem.IsReduced, wordProd_reindex_symm, cs.length_reindex]

private lemma dihedral_reindex_props {P : Type*} [Group P] {M2 : CoxeterMatrix (Fin 2)}
    (cs2 : CoxeterSystem M2 P) {k : ℕ} (hM : M2 = CoxeterMatrix.I k) :
    Finite P ∧
      cs2.IsReduced (altWord 0 1 (k + 2)) ∧
      cs2.wordProd (altWord 1 0 (k + 2)) = cs2.wordProd (altWord 0 1 (k + 2)) ∧
      ∀ u : P, cs2.length u ≤ k + 2 := by
  subst hM
  refine ⟨cs2.finite_dihedral, ?_, ?_, cs2.length_le_dihedral⟩
  · by_cases hev : Even (k + 2)
    · have h := cs2.isReduced_dihedralAltWord 1 (r := k + 2) le_rfl
      rw [CoxeterSystem.dihedralAltWord_one, coxeterAlternatingWord_eq_altWord] at h
      simpa [hev] using h
    · have h := cs2.isReduced_dihedralAltWord 0 (r := k + 2) le_rfl
      rw [CoxeterSystem.dihedralAltWord_zero, coxeterAlternatingWord_eq_altWord] at h
      simpa [hev] using h
  · have h0 := cs2.dihedralLongest_def
    have h1 := cs2.dihedralLongest_eq_wordProd_one
    rw [CoxeterSystem.dihedralAltWord_zero, coxeterAlternatingWord_eq_altWord] at h0
    rw [CoxeterSystem.dihedralAltWord_one, coxeterAlternatingWord_eq_altWord] at h1
    by_cases hev : Even (k + 2)
    · simp only [hev, ↓reduceIte] at h0 h1; exact h0.symm.trans h1
    · simp only [hev, ↓reduceIte] at h0 h1; exact (h0.symm.trans h1).symm

private lemma dihedral_longest_mem_parabolic_pair {s₁ s₂ : B} (hs₁₂ : s₁ ≠ s₂)
    (hm : M s₁ s₂ ≠ 0) :
    let m := M s₁ s₂
    let w₀ := cs.wordProd (altWord s₁ s₂ m)
    (cs.parabolic ({s₁, s₂} : Set B) : Set W).Finite ∧
      w₀ ∈ cs.parabolic ({s₁, s₂} : Set B) ∧
      cs.length w₀ = m ∧
      cs.IsLeftDescent w₀ s₁ ∧
      cs.IsLeftDescent w₀ s₂ ∧
      cs.wordProd (altWord s₂ s₁ m) = w₀ ∧
      ∀ u ∈ cs.parabolic ({s₁, s₂} : Set B),
        cs.IsLeftDescent u s₁ → cs.IsLeftDescent u s₂ → u = w₀ := by
  intro m w₀
  classical
  let J : Set B := {s₁, s₂}
  let P := cs.parabolic J
  let csP := cs.parabolicSystem J
  let i₀ : J := ⟨s₁, by simp [J]⟩
  let i₁ : J := ⟨s₂, by simp [J]⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ hs₁₂ (congrArg Subtype.val h)
  let e : Fin 2 ≃ J :=
    { toFun := fun b ↦ if b = 0 then i₀ else i₁
      invFun := fun j ↦ if j = i₀ then 0 else 1
      left_inv := fun b ↦ by fin_cases b <;> simp [hi01.symm]
      right_inv := fun j ↦ by
        rcases j with ⟨b, hb⟩
        have hb' := hb
        simp only [J, Set.mem_insert_iff, Set.mem_singleton_iff] at hb'
        rcases hb' with rfl | rfl
        · simp [i₀]
        · have hne : (⟨_, hb⟩ : J) ≠ i₀ := fun h ↦ hs₁₂ (congrArg Subtype.val h).symm
          simp [hne, i₁] }
  let k := m - 2
  have hm_ge2 : 2 ≤ m := by have := M.off_diagonal s₁ s₂ hs₁₂; omega
  have hk_add : k + 2 = m := by omega
  have hM2 : (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).reindex e.symm =
      CoxeterMatrix.I k := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [CoxeterMatrix.reindex, CoxeterMatrix.I, CoxeterMatrix.comap_apply, e, i₀, i₁, m,
        hk_add, M.symmetric s₂ s₁]
  let cs2 := csP.reindex e.symm
  obtain ⟨hfinP_inst, hred2, h12_2, hlen_le2⟩ := dihedral_reindex_props cs2 hM2
  have hfinP : (P : Set W).Finite := @Set.toFinite W P hfinP_inst
  have hmap_alt : ∀ (b₀ b₁ : Fin 2) (a₀ a₁ : B) (ha0 : a₀ ∈ J) (ha1 : a₁ ∈ J),
      e b₀ = ⟨a₀, ha0⟩ → e b₁ = ⟨a₁, ha1⟩ → ∀ n : ℕ,
      ((altWord b₀ b₁ n).map e).map Subtype.val = altWord a₀ a₁ n := by
    intro b₀ b₁ a₀ a₁ ha0 ha1 hb0 hb1 n
    induction n generalizing b₀ b₁ a₀ a₁ with
    | zero => rfl
    | succ r ihr => simp [altWord, hb0, ihr b₁ b₀ a₁ a₀ ha1 ha0 hb1 hb0]
  have hmap0 : ((altWord (0 : Fin 2) 1 (k + 2)).map e).map Subtype.val = altWord s₁ s₂ m := by
    rw [hk_add]
    exact hmap_alt 0 1 s₁ s₂ (by simp [J]) (by simp [J]) (by simp [e, i₀]) (by simp [e, i₁]) m
  have hmap1 : ((altWord (1 : Fin 2) 0 (k + 2)).map e).map Subtype.val = altWord s₂ s₁ m := by
    rw [hk_add]
    exact hmap_alt 1 0 s₂ s₁ (by simp [J]) (by simp [J]) (by simp [e, i₁]) (by simp [e, i₀]) m
  have hlen_w0 : cs.length w₀ = m := by
    have hredP : csP.IsReduced ((altWord (0 : Fin 2) 1 (k + 2)).map e) := by
      rw [isReduced_reindex_iff] at hred2; simpa using hred2
    have hred : cs.IsReduced (altWord s₁ s₂ m) := by
      rw [← hmap0]; exact (cs.parabolicSystem_isReduced_iff J _).mp hredP
    rw [hred.eq, length_altWord]
  have hw0_mem : w₀ ∈ P :=
    cs.wordProd_mem_parabolic fun b hb ↦ by simpa [J] using mem_altWord_subset hb
  have h12 : cs.wordProd (altWord s₂ s₁ m) = w₀ := by
    have heqP : csP.wordProd ((altWord (1 : Fin 2) 0 (k + 2)).map e) =
        csP.wordProd ((altWord (0 : Fin 2) 1 (k + 2)).map e) := by
      simpa [cs2, wordProd_reindex_symm] using h12_2
    have hval := congrArg Subtype.val heqP
    rwa [cs.parabolicSystem_wordProd, cs.parabolicSystem_wordProd, hmap0, hmap1] at hval
  have hdesc1 : cs.IsLeftDescent w₀ s₁ := by
    rw [cs.isLeftDescent_iff]
    obtain ⟨n, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm
    change m = n + 1 at hm_eq
    have hmul : cs.simple s₁ * w₀ = cs.wordProd (altWord s₂ s₁ n) := by
      dsimp [w₀]
      rw [hm_eq, altWord, cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have hlen_tail : cs.length (cs.wordProd (altWord s₂ s₁ n)) ≤ n :=
      (cs.length_wordProd_le _).trans (by simp)
    have htri := cs.length_mul_le (cs.simple s₁) (cs.simple s₁ * w₀)
    rw [← mul_assoc, cs.simple_mul_simple_self, one_mul, cs.length_simple, hlen_w0, hm_eq,
      hmul] at htri
    rw [hmul, hlen_w0, hm_eq]; omega
  have hdesc2 : cs.IsLeftDescent w₀ s₂ := by
    rw [cs.isLeftDescent_iff, ← h12]
    obtain ⟨n, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm
    change m = n + 1 at hm_eq
    have hmul : cs.simple s₂ * cs.wordProd (altWord s₂ s₁ m) =
        cs.wordProd (altWord s₁ s₂ n) := by
      rw [hm_eq, altWord, cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have hlen_tail : cs.length (cs.wordProd (altWord s₁ s₂ n)) ≤ n :=
      (cs.length_wordProd_le _).trans (by simp)
    have hlen_w0' : cs.length (cs.wordProd (altWord s₂ s₁ m)) = n + 1 := by
      rw [h12, hlen_w0, hm_eq]
    have htri := cs.length_mul_le (cs.simple s₂) (cs.simple s₂ * cs.wordProd (altWord s₂ s₁ m))
    rw [← mul_assoc, cs.simple_mul_simple_self, one_mul, cs.length_simple, hlen_w0',
      hmul] at htri
    rw [hmul, hlen_w0']; omega
  refine ⟨hfinP, hw0_mem, hlen_w0, hdesc1, hdesc2, h12, fun u hu hu1 hu2 ↦ ?_⟩
  have hle_w0 : cs.RightWeakLE w₀ u := by
    by_cases hev : Even m
    · have h := cs.wordProd_alternatingWord_rightWeakLE_of_isLeftDescent_pair hs₁₂ hu1 hu2
      rw [coxeterAlternatingWord_eq_altWord] at h
      simpa [w₀, m, hev] using h
    · have h2 := cs.wordProd_alternatingWord_rightWeakLE_of_isLeftDescent_pair hs₁₂.symm hu2 hu1
      rw [M.symmetric s₂ s₁, coxeterAlternatingWord_eq_altWord] at h2
      simpa [w₀, m, hev] using h2
  have hu_le : cs.length u ≤ m := by
    have hu2' : (csP.reindex e.symm).length (⟨u, hu⟩ : P) ≤ k + 2 := hlen_le2 ⟨u, hu⟩
    rw [csP.length_reindex] at hu2'
    have hu_par : csP.length ⟨u, hu⟩ = cs.length u := by simp [csP]
    omega
  have h2 := cs.rightWeakLE_iff.mp hle_w0
  rw [hlen_w0] at h2
  exact (eq_of_inv_mul_eq_one (cs.length_eq_zero_iff.mp (by omega))).symm

private lemma isGeometricFundamentalDomain_sector {s₁ s₂ : B} (hs₁₂ : s₁ ≠ s₂)
    (hm : M s₁ s₂ ≠ 0) (y : W) :
    let r := y * cs.simple s₁ * y⁻¹
    let q := y * cs.simple s₂ * y⁻¹
    let S : Set W :=
      {v : W | cs.simple s₁ ∈ cs.leftInversions v ∧ cs.simple s₂ ∈ cs.leftInversions v}
    let F : Set W := (fun v ↦ y * v) '' S
    IsGeometricFundamentalDomain cs r q F := by
  intro r q S F
  set m := M s₁ s₂
  set w₀ := cs.wordProd (altWord s₁ s₂ m)
  obtain ⟨_, hw0_mem, _, hdesc1, hdesc2, _, hw0_uniq⟩ :=
    dihedral_longest_mem_parabolic_pair cs hs₁₂ hm
  let J : Set B := {s₁, s₂}
  let P := cs.parabolic J
  have hr_refl : cs.IsReflection r := (cs.isReflection_simple s₁).conj y
  have hq_refl : cs.IsReflection q := (cs.isReflection_simple s₂).conj y
  have hs1_P : cs.simple s₁ ∈ P := cs.simple_mem_parabolic (by simp [J])
  have hs2_P : cs.simple s₂ ∈ P := cs.simple_mem_parabolic (by simp [J])
  have hS_iff_proj : ∀ v : W, v ∈ S ↔ cs.parabolicProj J v = w₀ := by
    intro v
    refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun hproj ↦ ?_⟩
    · apply hw0_uniq (cs.parabolicProj J v) (cs.parabolicProj_mem J v)
      · rw [← cs.simple_rightWeakLE_iff_isLeftDescent, cs.rightWeakLE_iff_leftInversions_subset]
        intro t ht
        rw [cs.leftInversions_simple, Set.mem_singleton_iff] at ht
        subst ht; rw [cs.leftInversions_parabolicProj]; exact ⟨hv1, hs1_P⟩
      · rw [← cs.simple_rightWeakLE_iff_isLeftDescent, cs.rightWeakLE_iff_leftInversions_subset]
        intro t ht
        rw [cs.leftInversions_simple, Set.mem_singleton_iff] at ht
        subst ht; rw [cs.leftInversions_parabolicProj]; exact ⟨hv2, hs2_P⟩
    · constructor
      · have h1 : cs.simple s₁ ∈ cs.leftInversions w₀ :=
          (cs.rightWeakLE_iff_leftInversions_subset.mp
            (cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdesc1))
            (by rw [cs.leftInversions_simple]; simp)
        rw [← hproj, cs.leftInversions_parabolicProj] at h1; exact h1.1
      · have h2 : cs.simple s₂ ∈ cs.leftInversions w₀ :=
          (cs.rightWeakLE_iff_leftInversions_subset.mp
            (cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdesc2))
            (by rw [cs.leftInversions_simple]; simp)
        rw [← hproj, cs.leftInversions_parabolicProj] at h2; exact h2.1
  have hw0_S : w₀ ∈ S := (hS_iff_proj w₀).mpr (cs.parabolicProj_eq_self_of_mem hw0_mem)
  have hS_inv : ∀ u v : W,
      (cs.cayleyGraph.deleteEdges
        (cs.wallEdges (cs.simple s₁) ∪ cs.wallEdges (cs.simple s₂))).Adj u v →
      (u ∈ S ↔ v ∈ S) := by
    intro u v hadj
    rw [SimpleGraph.deleteEdges_adj] at hadj
    obtain ⟨hadjG, hnot_mem⟩ := hadj
    simp only [Set.mem_union, not_or] at hnot_mem
    have hns1 : ¬ cs.WallSeparatesVertices (cs.simple s₁) u v :=
      (cs.wallSeparatesVertices_of_adj_iff hadjG).not.mpr hnot_mem.1
    have hns2 : ¬ cs.WallSeparatesVertices (cs.simple s₂) u v :=
      (cs.wallSeparatesVertices_of_adj_iff hadjG).not.mpr hnot_mem.2
    simp only [cs.wallSeparatesVertices_iff, cs.isReflection_simple, true_and] at hns1 hns2
    simp only [S, Set.mem_ofPred_eq]
    tauto
  let G0 := cs.cayleyGraph.deleteEdges (cs.wallEdges (cs.simple s₁) ∪ cs.wallEdges (cs.simple s₂))
  let G1 := cs.cayleyGraph.deleteEdges (cs.wallEdges r ∪ cs.wallEdges q)
  have hS_eq_reach : S = {v : W | G0.Reachable w₀ v} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hreach ↦ ?_⟩
    · have hw0_le : cs.RightWeakLE w₀ v := by
        rw [← (hS_iff_proj v).mp hv]
        exact cs.parabolicProj_rightWeakLE J v
      obtain ⟨μ, hμ, hμ_prod⟩ := cs.exists_isReduced (w₀⁻¹ * v)
      have hreach_k : ∀ k ≤ μ.length, G0.Reachable w₀ (w₀ * cs.wordProd (μ.take k)) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            have hle_k :=
              rightWeakLE_mul_take_of_isReduced cs hw0_le hμ hμ_prod.symm (k := k) (by omega)
            have hle_succ :=
              rightWeakLE_mul_take_of_isReduced cs hw0_le hμ hμ_prod.symm (k := k + 1) hk
            have hxk_S : w₀ * cs.wordProd (μ.take k) ∈ S :=
              ⟨cs.rightWeakLE_iff_leftInversions_subset.mp hle_k hw0_S.1,
               cs.rightWeakLE_iff_leftInversions_subset.mp hle_k hw0_S.2⟩
            have hxsucc_S : w₀ * cs.wordProd (μ.take (k + 1)) ∈ S :=
              ⟨cs.rightWeakLE_iff_leftInversions_subset.mp hle_succ hw0_S.1,
               cs.rightWeakLE_iff_leftInversions_subset.mp hle_succ hw0_S.2⟩
            have hadjG : cs.cayleyGraph.Adj (w₀ * cs.wordProd (μ.take k))
                (w₀ * cs.wordProd (μ.take (k + 1))) := by
              rw [cs.cayleyGraph_adj]
              refine ⟨μ[k]'(by omega), ?_⟩
              rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
                cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
            have hadj0 : G0.Adj (w₀ * cs.wordProd (μ.take k))
                (w₀ * cs.wordProd (μ.take (k + 1))) := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hadjG, ?_⟩
              simp only [Set.mem_union, not_or]
              constructor
              · rw [← cs.wallSeparatesVertices_of_adj_iff hadjG, cs.wallSeparatesVertices_iff]
                intro ⟨_, hiff⟩
                exact absurd (hiff.mp hxk_S.1) (not_not.mpr hxsucc_S.1)
              · rw [← cs.wallSeparatesVertices_of_adj_iff hadjG, cs.wallSeparatesVertices_iff]
                intro ⟨_, hiff⟩
                exact absurd (hiff.mp hxk_S.2) (not_not.mpr hxsucc_S.2)
            exact (ih (by omega)).trans hadj0.reachable
      have hfin := hreach_k μ.length le_rfl
      rwa [List.take_length, ← hμ_prod, mul_inv_cancel_left] at hfin
    · obtain ⟨p⟩ := hreach
      suffices H : ∀ {a b : W}, G0.Walk a b → a ∈ S → b ∈ S from H p hw0_S
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons u v w hadj _ ih => exact ih ((hS_inv u v hadj).mp ha)
  have hwall_mul : ∀ (s : B) (a b : W),
      s(y * a, y * b) ∈ cs.wallEdges (y * cs.simple s * y⁻¹) ↔
        s(a, b) ∈ cs.wallEdges (cs.simple s) := by
    intro s a b
    rw [← cs.image_wallEdges_mul_left y (cs.simple s)]
    refine ⟨fun ⟨e, he, heq⟩ ↦ ?_, fun he ↦ ⟨s(a, b), he, rfl⟩⟩
    have heq' : Sym2.map (y * ·) e = Sym2.map (y * ·) s(a, b) := heq
    rwa [← Sym2.map.injective (mul_right_injective y) heq']
  have hF_eq_reach : F = {z : W | G1.Reachable (y * w₀) z} := by
    ext z
    simp only [F, Set.mem_image, hS_eq_reach, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨p⟩, rfl⟩
      suffices H : ∀ {a b : W}, G0.Walk a b → G1.Walk (y * a) (y * b) from ⟨H p⟩
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Walk.nil
      | @cons a b c hadj _ ih =>
          refine SimpleGraph.Walk.cons ?_ ih
          rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
          refine ⟨(cs.cayleyGraph_adj_mul_left y a b).mpr hadj.1, fun hmem ↦ hadj.2 ?_⟩
          simp only [Set.mem_union] at hmem ⊢
          rcases hmem with hr_e | hq_e
          · left; exact (hwall_mul s₁ a b).mp hr_e
          · right; exact (hwall_mul s₂ a b).mp hq_e
    · rintro ⟨p⟩
      refine ⟨y⁻¹ * z, ?_, mul_inv_cancel_left y z⟩
      suffices H : ∀ {a b : W}, G1.Walk a b → G0.Walk (y⁻¹ * a) (y⁻¹ * b) by
        have hreach' : G0.Reachable (y⁻¹ * (y * w₀)) (y⁻¹ * z) := ⟨H p⟩
        rwa [inv_mul_cancel_left] at hreach'
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Walk.nil
      | @cons a b c hadj _ ih =>
          refine SimpleGraph.Walk.cons ?_ ih
          rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
          refine ⟨(cs.cayleyGraph_adj_mul_left y⁻¹ a b).mpr hadj.1, fun hmem ↦ hadj.2 ?_⟩
          simp only [Set.mem_union] at hmem ⊢
          rcases hmem with hs1_e | hs2_e
          · left; exact by simpa [r] using (hwall_mul s₁ (y⁻¹ * a) (y⁻¹ * b)).mpr hs1_e
          · right; exact by simpa [q] using (hwall_mul s₂ (y⁻¹ * a) (y⁻¹ * b)).mpr hs2_e
  have hcl_eq : Subgroup.closure ({r, q} : Set W) = P.map (MulAut.conj y).toMonoidHom := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨cs.simple s₁, hs1_P, rfl⟩
      · exact ⟨cs.simple s₂, hs2_P, rfl⟩
    · rintro x ⟨u, hu, rfl⟩
      obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
      clear hu
      induction ω with
      | nil => simp
      | cons b l ih =>
          rw [cs.wordProd_cons, map_mul]
          refine Subgroup.mul_mem _ ?_ (ih fun c hc ↦ hω c (by simp [hc]))
          have hb := hω b (by simp)
          simp only [J, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
          rcases hb with hb | hb <;> exact Subgroup.subset_closure (by simp [hb, r, q])
  refine ⟨hr_refl, hq_refl, ⟨y * w₀, hF_eq_reach⟩, fun z ↦ ?_⟩
  let u_z := cs.parabolicProj J (y⁻¹ * z)
  have hu_z_mem : u_z ∈ P := cs.parabolicProj_mem J (y⁻¹ * z)
  let h₀ : Subgroup.closure ({r, q} : Set W) :=
    ⟨y * (w₀ * u_z⁻¹) * y⁻¹, by
      rw [hcl_eq]
      exact ⟨w₀ * u_z⁻¹, P.mul_mem hw0_mem (P.inv_mem hu_z_mem), rfl⟩⟩
  refine ⟨h₀, ?_, fun h' hh' ↦ ?_⟩
  · simp only [F, Set.mem_image]
    refine ⟨w₀ * (u_z⁻¹ * (y⁻¹ * z)), ?_, by dsimp [h₀]; group⟩
    rw [hS_iff_proj, cs.parabolicProj_eq_iff]
    refine ⟨hw0_mem, fun i hi ↦ ?_⟩
    rw [inv_mul_cancel_left]
    exact cs.not_isLeftDescent_parabolicProj_inv_mul J (y⁻¹ * z) hi
  · have hh'_par : y⁻¹ * h'.1 * y ∈ P := by
      have hh'_mem : (h' : W) ∈ P.map (MulAut.conj y).toMonoidHom := by
        rw [← hcl_eq]; exact h'.2
      obtain ⟨u, hu, hu_eq⟩ := hh'_mem
      have : y⁻¹ * h'.1 * y = u := by rw [← hu_eq]; dsimp [MulAut.conj]; group
      rwa [this]
    simp only [F, Set.mem_image] at hh'
    obtain ⟨v, hvS, hv_eq⟩ := hh'
    have hv_eq' : v = (y⁻¹ * h'.1 * y) * (y⁻¹ * z) := by
      calc v = y⁻¹ * (y * v) := by group
        _ = y⁻¹ * (h'.1 * z) := by rw [hv_eq]
        _ = (y⁻¹ * h'.1 * y) * (y⁻¹ * z) := by group
    have hproj1 : cs.parabolicProj J v = w₀ := (hS_iff_proj v).mp hvS
    have hproj2 : cs.parabolicProj J ((y⁻¹ * h'.1 * y) * (y⁻¹ * z)) =
        (y⁻¹ * h'.1 * y) * u_z := by
      rw [cs.parabolicProj_eq_iff]
      refine ⟨P.mul_mem hh'_par hu_z_mem, fun i hi ↦ ?_⟩
      have hmul : ((y⁻¹ * h'.1 * y) * u_z)⁻¹ * ((y⁻¹ * h'.1 * y) * (y⁻¹ * z)) =
          u_z⁻¹ * (y⁻¹ * z) := by group
      rw [hmul]
      exact cs.not_isLeftDescent_parabolicProj_inv_mul J (y⁻¹ * z) hi
    rw [hv_eq', hproj2] at hproj1
    ext
    have hconj_eq : y⁻¹ * h'.1 * y = w₀ * u_z⁻¹ := eq_mul_inv_of_mul_eq hproj1
    dsimp [h₀]
    calc h'.1 = y * (y⁻¹ * h'.1 * y) * y⁻¹ := by group
      _ = y * (w₀ * u_z⁻¹) * y⁻¹ := by rw [hconj_eq]

private lemma exists_path_step_of_valley {g a y b : W}
    (ha : a ∈ voraciousCandidates cs g) (hy : y ∈ voraciousCandidates cs g)
    (hb : b ∈ voraciousCandidates cs g)
    (hadj1 : cs.cayleyGraph.Adj a y) (hadj2 : cs.cayleyGraph.Adj y b)
    (hne_ab : a ≠ b)
    (hle1 : cs.RightWeakLE y a) (hle2 : cs.RightWeakLE y b) :
    ∃ mid : List W,
      (a :: mid ++ [b]).IsChain cs.cayleyGraph.Adj ∧
      (∀ x ∈ mid, x ∈ voraciousCandidates cs g ∧ cs.length y < cs.length x) := by
  obtain ⟨s₁, ha_eq⟩ := cs.cayleyGraph_adj.mp hadj1.symm
  obtain ⟨s₂, hb_eq⟩ := cs.cayleyGraph_adj.mp hadj2
  have hs₁₂ : s₁ ≠ s₂ := fun h ↦ hne_ab (by rw [ha_eq, hb_eq, h])
  have hs_le : ∀ {s : B} {x : W}, x ∈ voraciousCandidates cs g → x = y * cs.simple s →
      cs.RightWeakLE y x → cs.RightWeakLE (cs.simple s) (y⁻¹ * g) := by
    intro s x hx hxeq hxy
    rw [cs.rightWeakLE_iff, cs.inv_simple, cs.length_simple]
    have h1 := cs.rightWeakLE_iff.mp hy.1
    have h2 := cs.rightWeakLE_iff.mp hx.1
    have h3 := cs.rightWeakLE_iff.mp hxy
    rw [hxeq, inv_mul_cancel_left, cs.length_simple] at h3
    rw [hxeq, mul_inv_rev, cs.inv_simple, mul_assoc] at h2
    omega
  have hs1_le := hs_le ha ha_eq hle1
  have hs2_le := hs_le hb hb_eq hle2
  set m := M s₁ s₂
  have hm_ne0 : m ≠ 0 := cs.matrix_ne_zero_of_simple_rightWeakLE_pair hs₁₂ hs1_le hs2_le
  have hm_ge2 : 2 ≤ m := by have := M.off_diagonal s₁ s₂ hs₁₂; omega
  obtain ⟨hfinP, _, hlen_w0, _, _, h12_eq, _⟩ :=
    dihedral_longest_mem_parabolic_pair cs hs₁₂ hm_ne0
  change cs.length (cs.wordProd (altWord s₁ s₂ m)) = m at hlen_w0
  change cs.wordProd (altWord s₂ s₁ m) = cs.wordProd (altWord s₁ s₂ m) at h12_eq
  have hw0_le : cs.RightWeakLE (cs.wordProd (altWord s₁ s₂ m)) (y⁻¹ * g) := by
    by_cases hev : Even m
    · have h := cs.wordProd_alternatingWord_rightWeakLE hs₁₂ hs1_le hs2_le
      rw [coxeterAlternatingWord_eq_altWord] at h
      simpa [m, hev] using h
    · have h := cs.wordProd_alternatingWord_rightWeakLE hs₁₂.symm hs2_le hs1_le
      rw [M.symmetric s₂ s₁, coxeterAlternatingWord_eq_altWord] at h
      simpa [m, hev] using h
  let r := y * cs.simple s₁ * y⁻¹
  let q := y * cs.simple s₂ * y⁻¹
  have hr_a : cs.WallSeparatesVertices r y a := by
    rw [cs.wallSeparatesVertices_of_adj_iff hadj1.symm, cs.pair_mem_wallEdges_iff]
    exact ⟨(cs.isReflection_simple s₁).conj y, s₁, ha_eq, rfl⟩
  have hq_b : cs.WallSeparatesVertices q y b := by
    rw [cs.wallSeparatesVertices_of_adj_iff hadj2, cs.pair_mem_wallEdges_iff]
    exact ⟨(cs.isReflection_simple s₂).conj y, s₂, hb_eq, rfl⟩
  have hr_a_inv : r ∈ cs.leftInversions a := by
    have hiff := (cs.wallSeparatesVertices_iff.mp hr_a).2
    have hsub := cs.rightWeakLE_iff_leftInversions_subset.mp hle1
    tauto
  have hq_b_inv : q ∈ cs.leftInversions b := by
    have hiff := (cs.wallSeparatesVertices_iff.mp hq_b).2
    have hsub := cs.rightWeakLE_iff_leftInversions_subset.mp hle2
    tauto
  have hr_not_min : r ∉ cs.minimalWalls g := fun hr_min ↦
    ha.2 r hr_min (cs.wallSeparatesVertices_one_iff.mpr hr_a_inv)
  have hq_not_min : q ∉ cs.minimalWalls g := fun hq_min ↦
    hb.2 q hq_min (cs.wallSeparatesVertices_one_iff.mpr hq_b_inv)
  have hr_sep_g : cs.WallSeparatesVertices r 1 g :=
    cs.wallSeparatesVertices_one_iff.mpr
      (cs.rightWeakLE_iff_leftInversions_subset.mp ha.1 hr_a_inv)
  have hmem_cand_of_alt : ∀ (a₁ a₂ : B) (k : ℕ),
      (a₁ = s₁ ∧ a₂ = s₂ ∨ a₁ = s₂ ∧ a₂ = s₁) → 1 ≤ k → k ≤ m →
      y * cs.wordProd (altWord a₁ a₂ k) ∈ voraciousCandidates cs g ∧
        cs.length y < cs.length (y * cs.wordProd (altWord a₁ a₂ k)) := by
    intro a₁ a₂ k ha12 hk1 hkm
    set u := cs.wordProd (altWord a₁ a₂ k)
    have hu_le_w0 : cs.RightWeakLE u (cs.wordProd (altWord s₁ s₂ m)) ∧ cs.length u = k := by
      have hlen_u : cs.length u ≤ k := (cs.length_wordProd_le _).trans (by simp)
      rcases ha12 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have hu_eq : u = cs.wordProd (altWord s₁ s₂ k) := by simp [u, ha1, ha2]
        have hrem : u⁻¹ * cs.wordProd (altWord s₁ s₂ m) =
            cs.wordProd ((altWord s₁ s₂ m).drop k) := by
          have hsplit : u * cs.wordProd ((altWord s₁ s₂ m).drop k) =
              cs.wordProd (altWord s₁ s₂ m) := by
            rw [hu_eq, ← cs.wordProd_append, ← altWord_take s₁ s₂ hkm, List.take_append_drop]
          rw [← hsplit, inv_mul_cancel_left]
        have hlen_rem : cs.length (u⁻¹ * cs.wordProd (altWord s₁ s₂ m)) ≤ m - k := by
          rw [hrem]; exact (cs.length_wordProd_le _).trans (by simp)
        have htri := cs.length_mul_le u (u⁻¹ * cs.wordProd (altWord s₁ s₂ m))
        rw [mul_inv_cancel_left, hlen_w0] at htri
        rw [cs.rightWeakLE_iff, hlen_w0]
        exact ⟨by omega, by omega⟩
      · have hu_eq : u = cs.wordProd (altWord s₂ s₁ k) := by simp [u, ha1, ha2]
        have hrem : u⁻¹ * cs.wordProd (altWord s₂ s₁ m) =
            cs.wordProd ((altWord s₂ s₁ m).drop k) := by
          have hsplit : u * cs.wordProd ((altWord s₂ s₁ m).drop k) =
              cs.wordProd (altWord s₂ s₁ m) := by
            rw [hu_eq, ← cs.wordProd_append, ← altWord_take s₂ s₁ hkm, List.take_append_drop]
          rw [← hsplit, inv_mul_cancel_left]
        have hlen_rem : cs.length (u⁻¹ * cs.wordProd (altWord s₂ s₁ m)) ≤ m - k := by
          rw [hrem]; exact (cs.length_wordProd_le _).trans (by simp)
        have hlen_w0' : cs.length (cs.wordProd (altWord s₂ s₁ m)) = m := by rwa [h12_eq]
        have htri := cs.length_mul_le u (u⁻¹ * cs.wordProd (altWord s₂ s₁ m))
        rw [mul_inv_cancel_left, hlen_w0'] at htri
        rw [← h12_eq, cs.rightWeakLE_iff, hlen_w0']
        exact ⟨by omega, by omega⟩
    have hlen_u_eq : cs.length u = k := hu_le_w0.2
    have hu_le_yg : cs.RightWeakLE u (y⁻¹ * g) := hu_le_w0.1.trans hw0_le
    have hyu_le_g : cs.RightWeakLE (y * u) g := by
      rw [cs.rightWeakLE_iff]
      have h1 := cs.rightWeakLE_iff.mp hy.1
      have h2 := cs.rightWeakLE_iff.mp hu_le_yg
      have htri := cs.length_mul_le y u
      have htri2 := cs.length_mul_le (y * u) (u⁻¹ * (y⁻¹ * g))
      rw [show (y * u) * (u⁻¹ * (y⁻¹ * g)) = g by group] at htri2
      rw [mul_inv_rev, mul_assoc]; omega
    have hy_le_yu : cs.RightWeakLE y (y * u) := by
      rw [cs.rightWeakLE_iff, inv_mul_cancel_left]
      have h1 := cs.rightWeakLE_iff.mp hy.1
      have h2 := cs.rightWeakLE_iff.mp hyu_le_g
      have h3 := cs.rightWeakLE_iff.mp hu_le_yg
      rw [mul_inv_rev, mul_assoc] at h2; omega
    have hu_ne1 : u ≠ 1 := by
      intro hu1; rw [hu1, cs.length_one] at hlen_u_eq; omega
    have hlen_lt : cs.length y < cs.length (y * u) :=
      hy_le_yu.length_lt_of_ne (fun h ↦ hu_ne1 (mul_left_cancel (h.symm.trans (mul_one y).symm)))
    refine ⟨⟨hyu_le_g, fun w' hw' hsep_w' ↦ ?_⟩, hlen_lt⟩
    have hw'_refl : cs.IsReflection w' := hw'.1.1
    have hw'_not_y : ¬ cs.WallSeparatesVertices w' 1 y := hy.2 w' hw'
    have hw'_sep_yyu : cs.WallSeparatesVertices w' y (y * u) := by
      rw [cs.wallSeparatesVertices_iff] at hsep_w' hw'_not_y ⊢; tauto
    have hconj_u : y⁻¹ * w' * y ∈ cs.leftInversions u := by
      rw [cs.wallSeparatesVertices_iff_mem_conj_leftInversions, inv_mul_cancel_left] at hw'_sep_yyu
      obtain ⟨t, ht, heq⟩ := hw'_sep_yyu
      have : y⁻¹ * w' * y = t := by rw [← heq]; group
      rwa [this]
    have hu_par : u ∈ cs.parabolic ({s₁, s₂} : Set B) := by
      apply cs.wordProd_mem_parabolic
      intro b hb
      have hmem := mem_altWord_subset hb
      rcases ha12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmem
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hmem
    have hw'_cl : w' ∈ Subgroup.closure ({r, q} : Set W) := by
      obtain ⟨ω, hω, hω_eq⟩ :=
        cs.exists_wordProd_eq_of_mem_parabolic (cs.leftInversions_subset_parabolic hu_par hconj_u)
      have hw'_eq : w' = y * cs.wordProd ω * y⁻¹ := by rw [hω_eq]; group
      rw [hw'_eq]
      clear hω_eq hw'_eq hconj_u hu_par
      induction ω with
      | nil => simp
      | cons b l ih =>
          rw [cs.wordProd_cons]
          have : y * (cs.simple b * cs.wordProd l) * y⁻¹ =
              (y * cs.simple b * y⁻¹) * (y * cs.wordProd l * y⁻¹) := by group
          rw [this]
          refine Subgroup.mul_mem _ ?_ (ih fun c hc ↦ hω c (by simp [hc]))
          have hb := hω b (by simp)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
          rcases hb with rfl | rfl <;> exact Subgroup.subset_closure (by simp [r, q])
    have hw'_ne_r : w' ≠ r := fun h ↦ hr_not_min (h ▸ hw')
    have hw'_ne_q : w' ≠ q := fun h ↦ hq_not_min (h ▸ hw')
    obtain ⟨z, hz_cl, z₀, hz₀, hz₀_eq⟩ :=
      (cs.isReflection_and_mem_closure_iff_exists_conj
        (R := {r, q}) (by rintro x (rfl | rfl); exacts [(cs.isReflection_simple s₁).conj y,
          (cs.isReflection_simple s₂).conj y])).mp ⟨hw'_refl, hw'_cl⟩
    have hz_conj : w' = z * r * z⁻¹ ∨ w' = z * q * z⁻¹ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀
      rcases hz₀ with rfl | rfl <;> simp [hz₀_eq]
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt3
      have hm2 : m = 2 := by omega
      have hcomm : Commute (cs.simple s₁) (cs.simple s₂) := by
        have hord := cs.orderOf_simple_mul_simple s₁ s₂
        rw [show M s₁ s₂ = 2 from hm2] at hord
        have hsq : (cs.simple s₁ * cs.simple s₂) ^ 2 = 1 := by
          rw [← hord]; exact pow_orderOf_eq_one _
        rw [sq] at hsq
        have hinv := inv_eq_of_mul_eq_one_right hsq
        rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at hinv
        exact hinv.symm
      have hrq : Commute r q := by
        dsimp [r, q]; simp only [Commute, SemiconjBy]
        calc (y * cs.simple s₁ * y⁻¹) * (y * cs.simple s₂ * y⁻¹)
            = y * (cs.simple s₁ * cs.simple s₂) * y⁻¹ := by group
          _ = y * (cs.simple s₂ * cs.simple s₁) * y⁻¹ := by rw [hcomm.eq]
          _ = (y * cs.simple s₂ * y⁻¹) * (y * cs.simple s₁ * y⁻¹) := by group
      have hz_comm : Commute z r ∧ Commute z q :=
        Subgroup.closure_induction
          (p := fun v _ ↦ Commute v r ∧ Commute v q)
          (fun v hv ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl
            · exact ⟨Commute.refl r, hrq⟩
            · exact ⟨hrq.symm, Commute.refl q⟩)
          ⟨Commute.one_left r, Commute.one_left q⟩
          (fun _ _ _ _ ha hb ↦ ⟨ha.1.mul_left hb.1, ha.2.mul_left hb.2⟩)
          (fun _ _ ha ↦ ⟨ha.1.inv_left, ha.2.inv_left⟩) hz_cl
      rcases hz_conj with hzr | hzq
      · exact hw'_ne_r (by rw [hzr, hz_comm.1.eq, mul_inv_cancel_right])
      · exact hw'_ne_q (by rw [hzq, hz_comm.2.eq, mul_inv_cancel_right])
    have hsharp : IsSharpAngled cs r q := by
      refine ⟨?_, ?_, y⁻¹, s₁, s₂, by dsimp [r]; group, by dsimp [q]; group⟩
      · rw [cs.wallsIntersect_iff_finite_closure ((cs.isReflection_simple s₁).conj y)
          ((cs.isReflection_simple s₂).conj y) (fun h ↦ hs₁₂ (cs.simple_injective
            (mul_left_cancel (mul_right_cancel h))))]
        have hsub : (Subgroup.closure ({r, q} : Set W) : Set W) ⊆
            (fun v ↦ y * v * y⁻¹) '' (cs.parabolic ({s₁, s₂} : Set B) : Set W) := fun _ hx ↦
          Subgroup.closure_induction
            (p := fun v _ ↦ v ∈ (fun w ↦ y * w * y⁻¹) '' (cs.parabolic ({s₁, s₂} : Set B) : Set W))
            (fun _ hv ↦ by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
              rcases hv with rfl | rfl <;> exact ⟨_, cs.simple_mem_parabolic (by simp), rfl⟩)
            ⟨1, (cs.parabolic _).one_mem, by simp⟩
            (fun _ _ _ _ ⟨a', ha', hae⟩ ⟨b', hb', hbe⟩ ↦
              ⟨a' * b', (cs.parabolic _).mul_mem ha' hb', by rw [← hae, ← hbe]; group⟩)
            (fun _ _ ⟨a', ha', hae⟩ ↦
              ⟨a'⁻¹, (cs.parabolic _).inv_mem ha', by rw [← hae]; group⟩) hx
        exact (hfinP.image _).subset hsub
      · intro hcomm
        have hcomm_s : Commute (cs.simple s₁) (cs.simple s₂) := by
          have h1 : y⁻¹ * (r * q) * y = cs.simple s₁ * cs.simple s₂ := by dsimp [r, q]; group
          have h2 : y⁻¹ * (q * r) * y = cs.simple s₂ * cs.simple s₁ := by dsimp [r, q]; group
          dsimp only [Commute, SemiconjBy]; rw [← h1, ← h2, hcomm.eq]
        have hord := cs.orderOf_simple_mul_simple s₁ s₂
        have hsq : (cs.simple s₁ * cs.simple s₂) ^ 2 = 1 := by
          calc (cs.simple s₁ * cs.simple s₂) ^ 2
              = cs.simple s₁ * (cs.simple s₂ * cs.simple s₁) * cs.simple s₂ := by rw [sq]; group
            _ = (cs.simple s₁ * cs.simple s₁) * (cs.simple s₂ * cs.simple s₂) := by
                rw [← hcomm_s.eq]; group
            _ = 1 := by simp [cs.simple_mul_simple_self]
        have hpos : 0 < orderOf (cs.simple s₁ * cs.simple s₂) := by rw [hord]; omega
        have hle2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
        omega
    let S : Set W :=
      {v : W | cs.simple s₁ ∈ cs.leftInversions v ∧ cs.simple s₂ ∈ cs.leftInversions v}
    let F : Set W := (fun v ↦ y * v) '' S
    have hdom := isGeometricFundamentalDomain_sector cs hs₁₂ hm_ne0 y
    have hg_F : g ∈ F := by
      refine ⟨y⁻¹ * g, ⟨?_, ?_⟩, mul_inv_cancel_left y g⟩
      · exact (cs.rightWeakLE_iff_leftInversions_subset.mp hs1_le)
          (by rw [cs.leftInversions_simple]; simp)
      · exact (cs.rightWeakLE_iff_leftInversions_subset.mp hs2_le)
          (by rw [cs.leftInversions_simple]; simp)
    have hsep_r : ∃ u_sep : W, cs.WallSeparatesFromWall u_sep g r := by
      by_contra hno; exact hr_not_min ⟨hr_sep_g, hno⟩
    obtain ⟨u_sep, hu_sep⟩ := hsep_r
    obtain ⟨u', hu'⟩ := key_lemma cs hsharp hdom hg_F ⟨u_sep, Or.inl hu_sep⟩
      hw'_refl hw'_ne_r hw'_ne_q ⟨z, hz_cl, hz_conj⟩
    exact hw'.2 ⟨u', hu'⟩
  have hstep_alt : ∀ (a₁ a₂ : B) (k : ℕ),
      cs.cayleyGraph.Adj (y * cs.wordProd (altWord a₁ a₂ k))
        (y * cs.wordProd (altWord a₁ a₂ (k + 1))) := by
    intro a₁ a₂ k
    rw [cs.cayleyGraph_adj]
    refine ⟨if Even k then a₁ else a₂, ?_⟩
    have hadd : ∀ (a₁ a₂ : B) (k : ℕ),
        altWord a₁ a₂ (k + 1) = altWord a₁ a₂ k ++ [if Even k then a₁ else a₂] := by
      intro a₁ a₂ k
      induction k generalizing a₁ a₂ with
      | zero => simp [altWord]
      | succ r ihr =>
          conv_lhs => rw [altWord]
          conv_rhs => rw [altWord, List.cons_append]
          rw [ihr a₂ a₁]; congr 2
          by_cases hev : Even r <;> simp [Nat.even_add_one, hev]
    rw [hadd a₁ a₂ k, cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
  let l₁ : List W := (List.range (m - 1)).map (fun r ↦ y * cs.wordProd (altWord s₁ s₂ (r + 2)))
  let l₂ : List W :=
    (List.range (m - 2)).map (fun r ↦ y * cs.wordProd (altWord s₂ s₁ (m - 1 - r)))
  let full1 := (List.range m).map (fun r ↦ y * cs.wordProd (altWord s₁ s₂ (r + 1)))
  have hfull1_eq : full1 = a :: l₁ := by
    apply List.ext_getElem
    · simp [full1, l₁]; omega
    · intro idx h1 h2
      cases idx with
      | zero => simp [full1, altWord, ha_eq]
      | succ r => simp [full1, l₁, Nat.add_assoc]
  let full2 := (List.range (m - 1)).map (fun r ↦ y * cs.wordProd (altWord s₂ s₁ (m - 1 - r)))
  have hfull2_eq : full2 = l₂ ++ [b] := by
    apply List.ext_getElem
    · simp [full2, l₂]; omega
    · intro idx h1 h2
      simp only [full2, List.length_map, List.length_range] at h1
      by_cases hlt : idx < m - 2
      · rw [List.getElem_append_left (by simp [l₂]; omega)]
        simp [full2, l₂]
      · have hidx : idx = m - 2 := by omega
        rw [List.getElem_append_right (by simp [l₂]; omega)]
        simp only [l₂, List.length_map, List.length_range, hidx, Nat.sub_self,
          List.getElem_singleton, full2, List.getElem_map, List.getElem_range]
        rw [show m - 1 - (m - 2) = 1 by omega]
        simp [altWord, hb_eq]
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · have hchain1 : (a :: l₁).IsChain cs.cayleyGraph.Adj := by
      rw [← hfull1_eq, List.isChain_iff_getElem]
      intro idx hidx
      simp only [full1, List.length_map, List.length_range] at hidx
      simp only [full1, List.getElem_map, List.getElem_range]
      rw [show idx + 1 + 1 = (idx + 1) + 1 by omega]
      exact hstep_alt s₁ s₂ (idx + 1)
    have hchain2 : (l₂ ++ [b]).IsChain cs.cayleyGraph.Adj := by
      rw [← hfull2_eq, List.isChain_iff_getElem]
      intro idx hidx
      simp only [full2, List.length_map, List.length_range] at hidx
      simp only [full2, List.getElem_map, List.getElem_range]
      rw [show m - 1 - idx = (m - 1 - (idx + 1)) + 1 by omega]
      exact (hstep_alt s₂ s₁ (m - 1 - (idx + 1))).symm
    have hjoin : ∀ x ∈ (a :: l₁).getLast?, ∀ z ∈ (l₂ ++ [b]).head?, cs.cayleyGraph.Adj x z := by
      have hlast1 : (a :: l₁).getLast? = some (y * cs.wordProd (altWord s₁ s₂ m)) := by
        rw [← hfull1_eq, List.getLast?_eq_some_getLast (by simp [full1]; omega)]
        congr 1; rw [List.getLast_eq_getElem]
        simp only [full1, List.getElem_map, List.length_map, List.length_range, List.getElem_range]
        rw [Nat.sub_add_cancel (by omega)]
      have hhead2 : (l₂ ++ [b]).head? =
          some (y * cs.wordProd (altWord s₂ s₁ (m - 1))) := by
        rw [← hfull2_eq]
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        simp only [full2, hm1, List.range_succ_eq_map, List.map_cons, List.head?_cons,
          Nat.sub_zero]
      rw [hlast1, hhead2]
      intro x hx z hz
      rw [Option.mem_def, Option.some.injEq] at hx hz
      rw [← hx, ← hz, ← h12_eq, show m = (m - 1) + 1 by omega]
      exact (hstep_alt s₂ s₁ (m - 1)).symm
    have happ := List.IsChain.append hchain1 hchain2 hjoin
    simpa [List.cons_append, List.append_assoc] using happ
  · intro x hx
    simp only [List.mem_append, l₁, l₂, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hmem_cand_of_alt s₁ s₂ (r + 2) (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
    · exact hmem_cand_of_alt s₂ s₁ (m - 1 - r) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)

private noncomputable def pathMeasure (g : W) (π : List W) : Multiset ℕ :=
  Multiset.ofList (π.map (fun v ↦ cs.length g - cs.length v))

private lemma exists_valley_free_candidate_path {g p₀ p_n : W}
    (hp₀ : p₀ ∈ voraciousCandidates cs g) (hp_n : p_n ∈ voraciousCandidates cs g) :
    ∃ π : List W, π.Nodup ∧ π.head? = some p₀ ∧ π.getLast? = some p_n ∧
      π.IsChain cs.cayleyGraph.Adj ∧ (∀ x ∈ π, x ∈ voraciousCandidates cs g) ∧
      ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < π.length),
        ¬ (cs.RightWeakLE (π[i]'(by omega)) (π[i - 1]'(by omega)) ∧
           cs.RightWeakLE (π[i]'(by omega)) (π[i + 1]'(by omega))) := by
  obtain ⟨π₀, hnd₀, hh₀, hl₀, hch₀, hc₀⟩ := exists_initial_candidate_path cs hp₀ hp_n
  suffices H : ∀ (μ : Multiset ℕ) (π : List W),
      pathMeasure cs g π = μ →
      π.Nodup → π.head? = some p₀ → π.getLast? = some p_n →
      π.IsChain cs.cayleyGraph.Adj → (∀ x ∈ π, x ∈ voraciousCandidates cs g) →
      ∃ π' : List W, π'.Nodup ∧ π'.head? = some p₀ ∧ π'.getLast? = some p_n ∧
        π'.IsChain cs.cayleyGraph.Adj ∧ (∀ x ∈ π', x ∈ voraciousCandidates cs g) ∧
        ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < π'.length),
          ¬ (cs.RightWeakLE (π'[i]'(by omega)) (π'[i - 1]'(by omega)) ∧
             cs.RightWeakLE (π'[i]'(by omega)) (π'[i + 1]'(by omega))) from
    H (pathMeasure cs g π₀) π₀ rfl hnd₀ hh₀ hl₀ hch₀ hc₀
  intro μ
  induction μ using (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)).induction with
  | h μ ih =>
      intro π hμ hnd hhead hlast hchain hcand
      by_cases hval : ∃ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < π.length),
          cs.RightWeakLE (π[i]'(by omega)) (π[i - 1]'(by omega)) ∧
          cs.RightWeakLE (π[i]'(by omega)) (π[i + 1]'(by omega))
      · obtain ⟨i, hi0, hi1, hle1, hle2⟩ := hval
        let a := π[i - 1]'(by omega)
        let y := π[i]'(by omega)
        let b := π[i + 1]'(by omega)
        have ha_cand : a ∈ voraciousCandidates cs g := hcand a (List.getElem_mem _)
        have hy_cand : y ∈ voraciousCandidates cs g := hcand y (List.getElem_mem _)
        have hb_cand : b ∈ voraciousCandidates cs g := hcand b (List.getElem_mem _)
        have hadj1 : cs.cayleyGraph.Adj a y := by
          have := (List.isChain_iff_getElem.mp hchain) (i - 1) (by omega)
          simpa [a, y, show i - 1 + 1 = i by omega] using this
        have hadj2 : cs.cayleyGraph.Adj y b := by
          have := (List.isChain_iff_getElem.mp hchain) i (by omega)
          simpa [y, b] using this
        have hne_ab : a ≠ b := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        obtain ⟨mid, hmid_chain, hmid_prop⟩ :=
          exists_path_step_of_valley cs ha_cand hy_cand hb_cand hadj1 hadj2 hne_ab hle1 hle2
        let pref := π.take (i - 1)
        let suff := π.drop (i + 2)
        have hπ_split : π = pref ++ (a :: y :: b :: suff) := by
          have h1 := (List.take_append_drop (i - 1) π).symm
          have h2 : π.drop (i - 1) = a :: π.drop i := by
            simpa [show i - 1 + 1 = i by omega] using
              List.drop_eq_getElem_cons (l := π) (i := i - 1) (by omega)
          rw [h1, h2, List.drop_eq_getElem_cons (l := π) (i := i) (by omega),
            List.drop_eq_getElem_cons (l := π) (i := i + 1) (by omega)]
        let raw' : List W := pref ++ (a :: mid ++ [b]) ++ suff
        let π' : List W := eraseLoops raw'
        have hraw'_head : raw'.head? = some p₀ := by
          cases hpref : pref <;> { rw [hπ_split, hpref] at hhead; simpa [raw', hpref] using hhead }
        have hraw'_last : raw'.getLast? = some p_n := by
          cases hsuff : suff with
          | nil =>
              rw [hπ_split, hsuff] at hlast
              have hlast1 : (pref ++ [a, y, b]).getLast? = some b := by
                rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
              rw [hlast1] at hlast
              have hlast2 : (pref ++ (a :: mid ++ [b])).getLast? = some b := by
                rw [List.getLast?_append_of_ne_nil _ (by simp),
                  List.getLast?_append_of_ne_nil _ (by simp)]
                simp
              simpa [raw', hsuff] using hlast2.trans hlast
          | cons z zs =>
              rw [hπ_split, hsuff] at hlast
              rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
              dsimp only [raw']
              rw [hsuff, List.getLast?_append_of_ne_nil _ (by simp)]
              exact hlast
        have hraw'_chain : raw'.IsChain cs.cayleyGraph.Adj := by
          have hπ_ch := hchain
          rw [hπ_split] at hπ_ch
          have hπ_ch' : ((pref ++ [a]) ++ (y :: b :: suff)).IsChain cs.cayleyGraph.Adj := by
            simpa [List.append_assoc] using hπ_ch
          have hpref_ch : (pref ++ [a]).IsChain cs.cayleyGraph.Adj :=
            (List.isChain_append.mp hπ_ch').1
          have hsuff_ch : (b :: suff).IsChain cs.cayleyGraph.Adj :=
            (List.isChain_cons_cons.mp (List.isChain_append.mp hπ_ch').2.1).2
          have h1 : (pref ++ (a :: mid ++ [b])).IsChain cs.cayleyGraph.Adj := by
            have := List.IsChain.append_overlap (l₁ := pref) (l₂ := [a]) (l₃ := mid ++ [b])
              hpref_ch (by simpa [List.append_assoc] using hmid_chain) (by simp)
            simpa [List.append_assoc] using this
          have h2 := List.IsChain.append_overlap (l₁ := pref ++ (a :: mid)) (l₂ := [b])
            (l₃ := suff) (by simpa [List.append_assoc] using h1) hsuff_ch (by simp)
          simpa [raw', List.append_assoc] using h2
        have hraw'_cand : ∀ x ∈ raw', x ∈ voraciousCandidates cs g := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact hcand x (List.mem_of_mem_take hx)
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ha_cand
              · rcases List.mem_append.mp hx with hx | hx
                · exact (hmid_prop x hx).1
                · rw [List.mem_singleton.mp hx]; exact hb_cand
          · exact hcand x (List.mem_of_mem_drop hx)
        have hlt_raw : Multiset.IsDershowitzMannaLT (pathMeasure cs g raw') μ := by
          rw [← hμ]
          let f : W → ℕ := fun v ↦ cs.length g - cs.length v
          let wy := f y
          let X := pathMeasure cs g (pref ++ [a, b] ++ suff)
          let Y := pathMeasure cs g mid
          have hm1 : (pref ++ (a :: mid ++ [b]) ++ suff).map f =
              pref.map f ++ [f a] ++ mid.map f ++ [f b] ++ suff.map f := by simp [List.append_assoc]
          have hm2 : (pref ++ [a, b] ++ suff).map f =
              pref.map f ++ [f a] ++ [f b] ++ suff.map f := by simp [List.append_assoc]
          have hm3 : (pref ++ (a :: y :: b :: suff)).map f =
              pref.map f ++ [f a] ++ [f y] ++ [f b] ++ suff.map f := by simp [List.append_assoc]
          have hf_eq : (fun v ↦ cs.length g - cs.length v) = f := rfl
          refine ⟨X, Y, {wy}, by simp, ?_, ?_, ?_⟩
          · dsimp only [pathMeasure, X, Y]
            rw [hf_eq, hm1, hm2]
            simp only [← Multiset.coe_add]
            ac_rfl
          · rw [hπ_split]
            dsimp only [pathMeasure, X, wy]
            rw [hf_eq, hm3, hm2]
            simp only [← Multiset.coe_add, Multiset.coe_singleton]
            ac_rfl
          · intro w hw
            simp only [Y, pathMeasure, Multiset.mem_coe, List.mem_map] at hw
            obtain ⟨x, hx, rfl⟩ := hw
            refine ⟨wy, Multiset.mem_singleton_self wy, ?_⟩
            have hy_len : cs.length y ≤ cs.length g := hy_cand.1.length_le
            have hx_len : cs.length x ≤ cs.length g := (hmid_prop x hx).1.1.length_le
            have hx_gt : cs.length y < cs.length x := (hmid_prop x hx).2
            change cs.length g - cs.length x < cs.length g - cs.length y
            omega
        have hlt_pi' : Multiset.IsDershowitzMannaLT (pathMeasure cs g π') μ := by
          have hsub := eraseLoops_sublist raw'
          have hle : pathMeasure cs g π' ≤ pathMeasure cs g raw' := (hsub.map _).subperm
          obtain ⟨D, hD_eq⟩ := Multiset.le_iff_exists_add.mp hle
          rcases eq_or_ne D 0 with rfl | hD0
          · rw [add_zero] at hD_eq; rw [hD_eq] at hlt_raw; exact hlt_raw
          · exact Multiset.IsDershowitzMannaLT.trans
              ⟨pathMeasure cs g π', 0, D, hD0, (add_zero _).symm, hD_eq,
                fun _ h ↦ absurd h (Multiset.notMem_zero _)⟩ hlt_raw
        exact ih (pathMeasure cs g π') hlt_pi' π' rfl (eraseLoops_nodup raw')
          (by rw [eraseLoops_head?, hraw'_head])
          (by rw [eraseLoops_getLast?, hraw'_last])
          (eraseLoops_isChain hraw'_chain)
          (fun x hx ↦ hraw'_cand x ((eraseLoops_sublist raw').mem hx))
      · push Not at hval
        exact ⟨π, hnd, hhead, hlast, hchain, hcand, fun i hi0 hi1 h ↦ hval i hi0 hi1 h.1 h.2⟩

private lemma exists_upper_bound_voraciousCandidates {g p₀ p_n : W}
    (hp₀ : p₀ ∈ voraciousCandidates cs g) (hp_n : p_n ∈ voraciousCandidates cs g) :
    ∃ p ∈ voraciousCandidates cs g, cs.RightWeakLE p₀ p ∧ cs.RightWeakLE p_n p := by
  classical
  obtain ⟨π, hnd, hhead, hlast, hchain, hcand, hnovalley⟩ :=
    exists_valley_free_candidate_path cs hp₀ hp_n
  have hne : π ≠ [] := by rintro rfl; simp at hhead
  have hlen_pos : 0 < π.length := List.length_pos_of_ne_nil hne
  have hdown_all : ∀ (j d : ℕ) (hd : j + d + 1 < π.length),
      cs.RightWeakLE (π[j + 1]'(by omega)) (π[j]'(by omega)) →
      cs.RightWeakLE (π[j + d + 1]'hd) (π[j]'(by omega)) ∧
        cs.RightWeakLE (π[j + d + 1]'hd) (π[j + d]'(by omega)) := by
    intro j d
    induction d with
    | zero => intro _ h; exact ⟨by simpa using h, by simpa using h⟩
    | succ d ih =>
        intro hd hj_down
        obtain ⟨htr, hprev⟩ := ih (by omega) hj_down
        have hadj : cs.cayleyGraph.Adj (π[j + d + 1]'(by omega)) (π[j + d + 2]'(by omega)) := by
          simpa [Nat.add_assoc] using (List.isChain_iff_getElem.mp hchain) (j + d + 1) (by omega)
        rcases rightWeakLE_or_rightWeakLE_of_adj cs hadj with hup | hdn
        · exfalso
          exact hnovalley (j + d + 1) (by omega) (by omega)
            ⟨by simpa [Nat.add_sub_cancel] using hprev, by simpa [Nat.add_assoc] using hup⟩
        · have hdn' : cs.RightWeakLE (π[j + (d + 1) + 1]'hd) (π[j + (d + 1)]'(by omega)) := by
            simpa [Nat.add_assoc] using hdn
          exact ⟨hdn'.trans htr, hdn'⟩
  have hup_all : ∀ (d m : ℕ) (hd : m + d + 1 < π.length),
      cs.RightWeakLE (π[m + d]'(by omega)) (π[m + d + 1]'hd) →
      cs.RightWeakLE (π[m]'(by omega)) (π[m + 1]'(by omega)) ∧
        cs.RightWeakLE (π[m]'(by omega)) (π[m + d + 1]'hd) := by
    intro d
    induction d with
    | zero => intro m _ h; exact ⟨by simpa using h, by simpa using h⟩
    | succ d ih =>
        intro m hd hj_up
        obtain ⟨hstep1, htr⟩ := ih (m + 1) (by omega)
          (by simpa [show (m + 1) + d = m + (d + 1) by omega] using hj_up)
        have hadj : cs.cayleyGraph.Adj (π[m]'(by omega)) (π[m + 1]'(by omega)) :=
          (List.isChain_iff_getElem.mp hchain) m (by omega)
        rcases rightWeakLE_or_rightWeakLE_of_adj cs hadj with hup | hdn
        · exact ⟨hup,
            hup.trans (by simpa [show (m + 1) + d + 1 = m + (d + 1) + 1 by omega] using htr)⟩
        · exfalso
          exact hnovalley (m + 1) (by omega) (by omega)
            ⟨by simpa [Nat.add_sub_cancel] using hdn, hstep1⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin π.length ↦ cs.length (π[i.1]'i.2)) ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩
  have hleft_step : ∀ j (hj : j < k.1),
      cs.RightWeakLE (π[j]'(by omega)) (π[j + 1]'(by omega)) := by
    intro j hj
    have hadj : cs.cayleyGraph.Adj (π[j]'(by omega)) (π[j + 1]'(by omega)) :=
      (List.isChain_iff_getElem.mp hchain) j (by omega)
    rcases rightWeakLE_or_rightWeakLE_of_adj cs hadj with hup | hdn
    · exact hup
    · exfalso
      have hle_k : cs.RightWeakLE (π[k.1]'k.2) (π[j]'(by omega)) := by
        have h := (hdown_all j (k.1 - 1 - j) (by omega) hdn).1
        simpa [show j + (k.1 - 1 - j) + 1 = k.1 by omega] using h
      have hne_kj : π[k.1]'k.2 ≠ π[j]'(by omega) := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
      have hlt := hle_k.length_lt_of_ne hne_kj
      have hmax := hk_max ⟨j, by omega⟩ (Finset.mem_univ _)
      dsimp only at hmax
      omega
  have hright_step : ∀ j (hkj : k.1 ≤ j) (hj : j + 1 < π.length),
      cs.RightWeakLE (π[j + 1]'hj) (π[j]'(by omega)) := by
    intro j hkj hj
    have hadj : cs.cayleyGraph.Adj (π[j]'(by omega)) (π[j + 1]'hj) :=
      (List.isChain_iff_getElem.mp hchain) j (by omega)
    rcases rightWeakLE_or_rightWeakLE_of_adj cs hadj with hup | hdn
    · exfalso
      have hle_k : cs.RightWeakLE (π[k.1]'k.2) (π[j + 1]'hj) := by
        have h := (hup_all (j - k.1) k.1 (by omega)
          (by simpa [show k.1 + (j - k.1) = j by omega] using hup)).2
        simpa [show k.1 + (j - k.1) + 1 = j + 1 by omega] using h
      have hne_kj : π[k.1]'k.2 ≠ π[j + 1]'hj := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
      have hlt := hle_k.length_lt_of_ne hne_kj
      have hmax := hk_max ⟨j + 1, hj⟩ (Finset.mem_univ _)
      dsimp only at hmax
      omega
    · exact hdn
  have hleft_all : ∀ d (hd : d ≤ k.1),
      cs.RightWeakLE (π[k.1 - d]'(by omega)) (π[k.1]'k.2) := by
    intro d
    induction d with
    | zero => intro _; simpa using cs.rightWeakLE_refl (π[k.1]'k.2)
    | succ d ih =>
        intro hd
        have hs := hleft_step (k.1 - (d + 1)) (by omega)
        have hi := ih (by omega)
        have hidx : k.1 - (d + 1) + 1 = k.1 - d := by omega
        simp only [hidx] at hs
        exact hs.trans hi
  have hright_all : ∀ d (hd : k.1 + d < π.length),
      cs.RightWeakLE (π[k.1 + d]'hd) (π[k.1]'k.2) := by
    intro d
    induction d with
    | zero => intro _; simpa using cs.rightWeakLE_refl (π[k.1]'k.2)
    | succ d ih =>
        intro hd
        have hs := hright_step (k.1 + d) (by omega) (by omega)
        exact hs.trans (ih (by omega))
  have hp₀_eq : π[0]'hlen_pos = p₀ := by
    rw [List.head?_eq_some_iff] at hhead; obtain ⟨tl, htl⟩ := hhead; simp [htl]
  have hp_n_eq : π[π.length - 1]'(by omega) = p_n := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    rw [← List.getLast_eq_getElem hne]; exact Option.some.inj hlast
  refine ⟨π[k.1]'k.2, hcand _ (List.getElem_mem _), ?_, ?_⟩
  · have h := hleft_all k.1 le_rfl
    simpa [Nat.sub_self, hp₀_eq] using h
  · have h := hright_all (π.length - 1 - k.1) (by omega)
    simpa [show k.1 + (π.length - 1 - k.1) = π.length - 1 by omega, hp_n_eq] using h

/-! ### Theorem 2.1: Existence of the voracious projection -/

/-- **Theorem 2.1** ( of `arXiv:2206.07804`, proved in Section 3): for every
Coxeter system `(W, S)` and every element `g : W`, the candidate set `voraciousCandidates cs g`
($P(g)$) admits a greatest element with respect to the right weak order `cs.RightWeakLE`. -/
theorem exists_isGreatest_voraciousCandidates (g : W) :
    ∃ p : W, @IsGreatest W cs.rightWeakPartialOrder.toLE (voraciousCandidates cs g) p := by
  classical
  have hfin : (voraciousCandidates cs g).Finite :=
    (cs.finite_setOf_rightWeakLE g).subset fun _ h ↦ h.1
  let S : Finset W := hfin.toFinset
  have hS_ne : S.Nonempty := ⟨1, hfin.mem_toFinset.mpr (one_mem_voraciousCandidates cs g)⟩
  have hS_dir : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, cs.RightWeakLE a c ∧ cs.RightWeakLE b c := by
    intro a ha b hb
    obtain ⟨c, hc, hac, hbc⟩ := exists_upper_bound_voraciousCandidates cs
      (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb)
    exact ⟨c, hfin.mem_toFinset.mpr hc, hac, hbc⟩
  suffices H : ∀ (n : ℕ) (T : Finset W), T.card = n → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ T, ∃ c ∈ T, cs.RightWeakLE a c ∧ cs.RightWeakLE b c) →
      ∃ p ∈ T, ∀ x ∈ T, cs.RightWeakLE x p by
    obtain ⟨p, hpS, hp_max⟩ := H S.card S rfl hS_ne hS_dir
    refine ⟨p, hfin.mem_toFinset.mp hpS, fun x hx ↦ ?_⟩
    rw [cs.rightWeakPartialOrder_le]
    exact hp_max x (hfin.mem_toFinset.mpr hx)
  intro n
  induction n with
  | zero =>
      intro T hcard hne _
      exact absurd (Finset.card_eq_zero.mp hcard) hne.ne_empty
  | succ n ih =>
      intro T hcard ⟨a, haT⟩ hdir
      let T' := T.erase a
      by_cases ha_top : ∀ x ∈ T, cs.RightWeakLE x a
      · exact ⟨a, haT, ha_top⟩
      · push Not at ha_top
        obtain ⟨x₀, hx₀T, hx₀_not⟩ := ha_top
        have hx₀a : x₀ ≠ a := fun h ↦ hx₀_not (h ▸ cs.rightWeakLE_refl a)
        have hT'ne : T'.Nonempty := ⟨x₀, Finset.mem_erase.mpr ⟨hx₀a, hx₀T⟩⟩
        have hT'card : T'.card = n := by
          have := Finset.card_erase_add_one haT; change T'.card + 1 = T.card at this; omega
        have hT'dir : ∀ x ∈ T', ∀ y ∈ T', ∃ z ∈ T', cs.RightWeakLE x z ∧ cs.RightWeakLE y z := by
          intro x hx y hy
          have hxT := Finset.mem_of_mem_erase hx
          have hyT := Finset.mem_of_mem_erase hy
          obtain ⟨z, hzT, hxz, hyz⟩ := hdir x hxT y hyT
          by_cases hza : z = a
          · rw [hza] at hxz hyz
            obtain ⟨w, hwT, haw, hx₀w⟩ := hdir a haT x₀ hx₀T
            have hwa : w ≠ a := fun h ↦ hx₀_not (h ▸ hx₀w)
            exact ⟨w, Finset.mem_erase.mpr ⟨hwa, hwT⟩, hxz.trans haw, hyz.trans haw⟩
          · exact ⟨z, Finset.mem_erase.mpr ⟨hza, hzT⟩, hxz, hyz⟩
        obtain ⟨q, hqT', hq_max⟩ := ih T' hT'card hT'ne hT'dir
        obtain ⟨p, hpT, hap, hqp⟩ := hdir a haT q (Finset.mem_of_mem_erase hqT')
        refine ⟨p, hpT, fun x hxT ↦ ?_⟩
        by_cases hxa : x = a
        · subst hxa; exact hap
        · exact (hq_max x (Finset.mem_erase.mpr ⟨hxa, hxT⟩)).trans hqp

/-! ### The voracious projection `p(g)` and its basic properties -/

/-- The *voracious projection* $p(g) \in W$ of an element `g : W`: the greatest element of
`voraciousCandidates cs g` with respect to the right weak order `cs.RightWeakLE`. -/
noncomputable def voraciousProjection (g : W) : W :=
  Classical.choose (exists_isGreatest_voraciousCandidates cs g)

/-- Definitional unfolding of `voraciousProjection`. -/
theorem voraciousProjection_def (g : W) :
    voraciousProjection cs g = Classical.choose (exists_isGreatest_voraciousCandidates cs g) :=
  (rfl)

/-- `voraciousProjection cs g ∈ voraciousCandidates cs g`. -/
theorem voraciousProjection_mem (g : W) :
    voraciousProjection cs g ∈ voraciousCandidates cs g :=
  (Classical.choose_spec (exists_isGreatest_voraciousCandidates cs g)).1

/-- `cs.RightWeakLE (voraciousProjection cs g) g`. -/
theorem voraciousProjection_rightWeakLE (g : W) :
    cs.RightWeakLE (voraciousProjection cs g) g :=
  (voraciousProjection_mem cs g).1

/-- Every `p ∈ voraciousCandidates cs g` precedes `voraciousProjection cs g` in the right weak
order. -/
theorem rightWeakLE_voraciousProjection_of_mem {p g : W} (hp : p ∈ voraciousCandidates cs g) :
    cs.RightWeakLE p (voraciousProjection cs g) := by
  have h : cs.rightWeakPartialOrder.le p (voraciousProjection cs g) :=
    (Classical.choose_spec (exists_isGreatest_voraciousCandidates cs g)).2 hp
  rwa [cs.rightWeakPartialOrder_le] at h

/-- Characterization of `cs.RightWeakLE p (voraciousProjection cs g)`. -/
theorem rightWeakLE_voraciousProjection_iff {p g : W} :
    cs.RightWeakLE p (voraciousProjection cs g) ↔ p ∈ voraciousCandidates cs g := by
  refine ⟨fun hle ↦ ⟨hle.trans (voraciousProjection_rightWeakLE cs g), fun r hr hsep ↦ ?_⟩,
    rightWeakLE_voraciousProjection_of_mem cs⟩
  apply (voraciousProjection_mem cs g).2 r hr
  rw [cs.wallSeparatesVertices_one_iff] at hsep ⊢
  exact cs.rightWeakLE_iff_leftInversions_subset.mp hle hsep

/-- `voraciousProjection cs 1 = 1`. -/
@[simp]
theorem voraciousProjection_one : voraciousProjection cs 1 = 1 := by
  have hmem := voraciousProjection_mem cs 1
  rw [voraciousCandidates_one, Set.mem_singleton_iff] at hmem
  exact hmem

/-- For `g ≠ 1`, `voraciousProjection cs g ≠ g`. -/
theorem voraciousProjection_ne_self {g : W} (hg : g ≠ 1) :
    voraciousProjection cs g ≠ g :=
  ne_self_of_mem_voraciousCandidates cs hg (voraciousProjection_mem cs g)

/-- For `g ≠ 1`, `cs.length (voraciousProjection cs g) < cs.length g`. -/
theorem length_voraciousProjection_lt {g : W} (hg : g ≠ 1) :
    cs.length (voraciousProjection cs g) < cs.length g :=
  (voraciousProjection_rightWeakLE cs g).length_lt_of_ne (voraciousProjection_ne_self cs hg)

/-- Diagram automorphisms commute with `voraciousProjection`. -/
theorem voraciousProjection_diagramAut {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (g : W) :
    voraciousProjection cs (cs.diagramAut hθ g) = cs.diagramAut hθ (voraciousProjection cs g) := by
  let φ := cs.diagramAut hθ
  have hright_iff : ∀ u v : W, cs.RightWeakLE (φ u) (φ v) ↔ cs.RightWeakLE u v := fun u v ↦ by
    rw [cs.rightWeakLE_iff, cs.rightWeakLE_iff, ← map_inv, ← map_mul,
      cs.length_diagramAut, cs.length_diagramAut, cs.length_diagramAut]
  have hleftInv_iff : ∀ u t : W, φ t ∈ cs.leftInversions (φ u) ↔ t ∈ cs.leftInversions u := by
    intro u t
    rw [cs.mem_leftInversions, cs.mem_leftInversions]
    dsimp only [CoxeterSystem.IsLeftInversion]
    rw [cs.isReflection_diagramAut_iff, ← map_mul, cs.length_diagramAut, cs.length_diagramAut]
  have hsep_iff : ∀ r u v : W,
      cs.WallSeparatesVertices (φ r) (φ u) (φ v) ↔ cs.WallSeparatesVertices r u v := by
    intro r u v
    rw [cs.wallSeparatesVertices_iff, cs.wallSeparatesVertices_iff, hleftInv_iff, hleftInv_iff]
    exact and_congr_left fun _ ↦ cs.isReflection_diagramAut_iff hθ
  have hmap_edge : ∀ (ψ : B ≃ B) (hψ : M.IsDiagramAutomorphism ψ) (e : Sym2 W) (w : W),
      e ∈ cs.wallEdges w →
      Sym2.map (cs.diagramAut hψ) e ∈ cs.wallEdges (cs.diagramAut hψ w) := by
    rintro ψ hψ e w he; induction e using Sym2.ind with | _ a b =>
    obtain ⟨hr, i, rfl, rfl⟩ := cs.pair_mem_wallEdges_iff.mp he
    exact cs.pair_mem_wallEdges_iff.mpr ⟨(cs.isReflection_diagramAut_iff hψ).mpr hr, ψ i,
      by simp [cs.diagramAut_apply_simple], by simp [cs.diagramAut_apply_simple]⟩
  have hwall_iff : ∀ q u r : W,
      cs.WallSeparatesFromWall (φ q) (φ u) (φ r) ↔ cs.WallSeparatesFromWall q u r := by
    intro q u r
    rw [cs.wallSeparatesFromWall_iff, cs.wallSeparatesFromWall_iff,
      cs.isReflection_diagramAut_iff hθ, cs.isReflection_diagramAut_iff hθ]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h e he v hv ↦ (hsep_iff q u v).mp
        (h (Sym2.map φ e) (hmap_edge θ hθ e r he) (φ v) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)),
      fun h e he v hv ↦ ?_⟩
    have he' : Sym2.map φ.symm e ∈ cs.wallEdges r := by
      simpa [φ, cs.diagramAut_symm_apply] using hmap_edge θ.symm hθ.symm e (φ r) he
    have hsub := h (Sym2.map φ.symm e) he' (φ.symm v) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    simpa [φ] using (hsep_iff q u (φ.symm v)).mpr hsub
  have hmin_iff : ∀ r : W, φ r ∈ cs.minimalWalls (φ g) ↔ r ∈ cs.minimalWalls g := by
    intro r; simp only [cs.mem_minimalWalls]
    rw [show cs.WallSeparatesVertices (φ r) 1 (φ g) ↔ cs.WallSeparatesVertices r 1 g from by
      simpa using hsep_iff r 1 g]
    exact and_congr_right fun _ ↦ ⟨fun h ⟨q, hq⟩ ↦ h ⟨φ q, (hwall_iff q g r).mpr hq⟩,
      fun h ⟨q', hq'⟩ ↦ h ⟨φ.symm q', (hwall_iff (φ.symm q') g r).mp (by simpa using hq')⟩⟩
  have hcand_iff : ∀ p : W, φ p ∈ voraciousCandidates cs (φ g) ↔ p ∈ voraciousCandidates cs g := by
    intro p; simp only [mem_voraciousCandidates, hright_iff]
    refine and_congr_right fun _ ↦ ⟨fun h r hr hsep ↦ ?_, fun h r' hr' hsep ↦ ?_⟩
    · exact h (φ r) ((hmin_iff r).mpr hr) (by simpa using (hsep_iff r 1 p).mpr hsep)
    · exact h (φ.symm r') ((hmin_iff (φ.symm r')).mp (by simpa using hr'))
        ((hsep_iff (φ.symm r') 1 p).mp (by simpa using hsep))
  refine ((rightWeakLE_voraciousProjection_of_mem cs
    ((hcand_iff (voraciousProjection cs g)).mpr (voraciousProjection_mem cs g))).antisymm ?_).symm
  have hpre : φ.symm (voraciousProjection cs (φ g)) ∈ voraciousCandidates cs g :=
    (hcand_iff _).mp (by simpa using voraciousProjection_mem cs (φ g))
  simpa using (hright_iff _ _).mpr (rightWeakLE_voraciousProjection_of_mem cs hpre)

end VoraciousProjection

end Papers.arxiv_2206_07804
