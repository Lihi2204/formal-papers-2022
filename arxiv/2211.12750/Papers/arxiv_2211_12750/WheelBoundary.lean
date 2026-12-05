module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12750.WheelExchange

import Mathlib.Tactic.Linarith

/-!
# Wheel Feasible Exchanges, Reflection Duality, and Cyclic Boundary Partitions

This module formalizes the characterization of feasible symmetric exchanges on wheel colorings with
at least four intervals (Section 2), isomorphism transport of usage multiplicities and weights,
reflection duality reversing wheel orientations, batch `φ_{P,-}` spoke-flipping, and cyclic
boundary partitions of wheel spoke sets from Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz,
*Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.isFeasibleExchange_wheelColoring_iff_of_four_le`,
  `Papers.arxiv_2211_12750.isFeasibleExchange_wheelMatroid_iff_of_four_le`: on any wheel coloring
  with at least `4` intervals, the feasible symmetric exchanges are precisely the single-spoke
  exchanges with `wheelPhiMinus`.
- `Papers.arxiv_2211_12750.isoPullbackWeight`, `Papers.arxiv_2211_12750.setWeight_iso_image`,
  `Papers.arxiv_2211_12750.setWeight_ground_sdiff_add`: isomorphism transport of weights and
  multiplicities, and ground-set weight splitting.
- `Papers.arxiv_2211_12750.wheelRev`, `Papers.arxiv_2211_12750.wheelReflectIso`,
  `Papers.arxiv_2211_12750.graphicMatroidIso_wheelReflectIso_wheelColoring`: reflection
  automorphism of `SimpleGraph.wheelGraph m` reversing `WheelOrientation` while preserving
  `wheelIntervalCount`.
- `Papers.arxiv_2211_12750.symmDiff_wheelTree_same_orientation`,
  `Papers.arxiv_2211_12750.exists_two_stage_monotone_wheelSeq`: batch `φ_{P,-}` spoke-flipping
  and two-stage monotone sequence concatenation.
- `Papers.arxiv_2211_12750.wheelNextBnd`, `Papers.arxiv_2211_12750.wheelStepBnd`,
  `Papers.arxiv_2211_12750.wheelIntervalAt`,
  `Papers.arxiv_2211_12750.wheelBoundaryIndices_wheelIntervalAt`: cyclic boundary stepping and
  spoke-interval components around `Fin m`.

## Source correspondence

In `weighted.tex`:
- Section 2 (`\paragraph{Wheels}`, lines 203–204):
  `isFeasibleExchange_wheelColoring_iff_of_four_le`,
  `isFeasibleExchange_wheelMatroid_iff_of_four_le`.
- Section 4 (reflection symmetry, batch `φ_{P,-}` flips, and cyclic interval decomposition used in
  Lemmas 5 and 6): `wheelReflectIso`, `exists_two_stage_monotone_wheelSeq`, `wheelStepBnd`,
  `wheelIntervalAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Feasible symmetric exchanges on wheel colorings with at least four intervals -/

section FourIntervalExchanges

private lemma symmExchange_eq_imp_pair_eq {α : Type*} {P : Set α × Set α} {e f e' f' : α}
    (hf : f ∉ P.1) (he' : e' ∈ P.1)
    (hEq : symmExchange P e f = symmExchange P e' f') : e = e' ∧ f = f' := by
  have h1 : insert f (P.1 \ {e}) = insert f' (P.1 \ {e'}) := congrArg Prod.fst hEq
  have hf_mem : f ∈ insert f' (P.1 \ {e'}) := h1 ▸ mem_insert f _
  have hff' : f = f' := by
    rcases mem_insert_iff.mp hf_mem with rfl | ⟨hfP, _⟩
    · rfl
    · exact (hf hfP).elim
  subst hff'
  refine ⟨?_, rfl⟩
  by_contra hee'
  have he'_mem : e' ∈ insert f (P.1 \ {e}) := mem_insert_of_mem _ ⟨he', Ne.symm hee'⟩
  rw [h1] at he'_mem
  rcases mem_insert_iff.mp he'_mem with rfl | ⟨_, hne⟩
  · exact hf he'
  · exact hne rfl

/-- When a wheel coloring `wheelColoring hm o S` (`3 ≤ m`) has at least `4` intervals, its feasible
symmetric exchanges `(e, f)` are precisely those exchanging a red spoke `wheelSpoke m i` (`i ∈ S`
not the sole red spoke) with `wheelPhiMinus hm o i`, or exchanging `wheelPhiMinus hm o i` (`i ∉ S`
not the sole blue spoke) with `wheelSpoke m i`. -/
theorem isFeasibleExchange_wheelColoring_iff_of_four_le {m : ℕ} (hm : 3 ≤ m)
    (o : WheelOrientation) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty)
    (h4 : 4 ≤ wheelIntervalCount hm S)
    {e f : Sym2 (Option (Fin m))} :
    IsFeasibleExchange (wheelMatroid m) (wheelColoring hm o S) e f ↔
      (∃ i ∈ S, (S \ {i}).Nonempty ∧ e = wheelSpoke m i ∧ f = wheelPhiMinus hm o i) ∨
        (∃ i, i ∉ S ∧ ((Set.univ \ S) \ {i}).Nonempty ∧
          e = wheelPhiMinus hm o i ∧ f = wheelSpoke m i) := by
  constructor
  · intro hf
    let P := wheelColoring hm o S
    have hP : IsColoring (wheelMatroid m) P := isColoring_wheelColoring hm o hS hSc
    have hP' : IsColoring (wheelMatroid m) (symmExchange P e f) := hf.isColoring_symmExchange hP
    have ho_eq : wheelOrientationOf hm hP' = wheelOrientationOf hm hP := by
      by_contra hne
      have h2 := wheelIntervalCount_eq_two_of_orientation_ne hm hP hf hne
      rw [show wheelRedSpokes m P = S from wheelRedSpokes_wheelColoring hm o S] at h2
      omega
    have hcard1 : (symmDiff S (wheelRedSpokes m (symmExchange P e f))).ncard = 1 := by
      simpa [P, wheelRedSpokes_wheelColoring hm o S] using
        ncard_symmDiff_wheelRedSpokes_eq_one_of_orientation_eq hm hP hf ho_eq
    let S' := wheelRedSpokes m (symmExchange P e f)
    have hP'_col : symmExchange P e f = wheelColoring hm o S' := by
      have h := (wheelColoring_wheelOrientationOf hm hP').symm
      rwa [ho_eq, wheelOrientationOf_wheelColoring hm o hS hSc hP] at h
    obtain ⟨i, hi_eq⟩ := Set.ncard_eq_one.mp hcard1
    have hi_mem : i ∈ symmDiff S S' := hi_eq ▸ mem_singleton i
    rcases hi_mem with ⟨hiS, hiS'⟩ | ⟨hiS', hiS⟩
    · left
      have hS'_eq : S' = S \ {i} := by
        ext x
        have hx_iff : x ∈ symmDiff S S' ↔ x = i := by rw [hi_eq]; simp
        simp only [symmDiff_def, mem_union, mem_sdiff, mem_singleton_iff] at hx_iff ⊢
        exact ⟨fun hxS' ↦ ⟨by by_contra hxS; exact hiS' ((hx_iff.mp (Or.inr ⟨hxS', hxS⟩)) ▸ hxS'),
            fun hxi ↦ hiS' (hxi ▸ hxS')⟩,
          fun ⟨hxS, hxi⟩ ↦ by by_contra hxS'; exact hxi (hx_iff.mp (Or.inl ⟨hxS, hxS'⟩))⟩
      have hS'_ne : (S \ {i}).Nonempty := hS'_eq ▸ hP'.wheelRedSpokes_nonempty hm
      have hsymm : symmExchange P e f =
          symmExchange P (wheelSpoke m i) (wheelPhiMinus hm o i) := by
        rw [hP'_col, hS'_eq, symmExchange_wheelSpoke_wheelPhiMinus hm o hiS]
      have hpair := symmExchange_eq_imp_pair_eq hf.notMem_fst
        ((wheelSpoke_mem_wheelTree_iff hm o S i).mpr hiS) hsymm
      exact ⟨i, hiS, hS'_ne, hpair.1, hpair.2⟩
    · right
      have hS'_eq : S' = insert i S := by
        ext x
        have hx_iff : x ∈ symmDiff S S' ↔ x = i := by rw [hi_eq]; simp
        simp only [symmDiff_def, mem_union, mem_sdiff, mem_insert_iff] at hx_iff ⊢
        exact ⟨fun hxS' ↦ by
            by_cases hxS : x ∈ S
            · exact Or.inr hxS
            · exact Or.inl (hx_iff.mp (Or.inr ⟨hxS', hxS⟩)),
          fun h ↦ h.elim (fun hxi ↦ hxi ▸ hiS')
            (fun hxS ↦ by
              by_contra hxS'
              exact hiS ((hx_iff.mp (Or.inl ⟨hxS, hxS'⟩)) ▸ hxS))⟩
      have hSc'_ne : ((Set.univ \ S) \ {i}).Nonempty := by
        obtain ⟨j, _, hjS'⟩ := hP'.compl_wheelRedSpokes_nonempty hm
        rw [show wheelRedSpokes m (symmExchange P e f) = S' from rfl, hS'_eq] at hjS'
        exact ⟨j, ⟨trivial, fun hjS ↦ hjS' (Or.inr hjS)⟩, fun hji ↦ hjS' (Or.inl hji)⟩
      have hsymm : symmExchange P e f =
          symmExchange P (wheelPhiMinus hm o i) (wheelSpoke m i) := by
        rw [hP'_col, hS'_eq, symmExchange_wheelPhiMinus_wheelSpoke hm o hiS]
      have hpair := symmExchange_eq_imp_pair_eq hf.notMem_fst
        ((wheelPhiMinus_mem_wheelTree_iff hm o S i).mpr hiS) hsymm
      exact ⟨i, hiS, hSc'_ne, hpair.1, hpair.2⟩
  · rintro (⟨i, hiS, hS', rfl, rfl⟩ | ⟨i, hiS, hSc', rfl, rfl⟩)
    · exact isFeasibleExchange_wheelSpoke_wheelPhiMinus hm o hiS hS' hSc
    · exact isFeasibleExchange_wheelPhiMinus_wheelSpoke hm o hiS hS hSc'

/-- Coordinate-free form of `isFeasibleExchange_wheelColoring_iff_of_four_le` for any coloring `P`
of `wheelMatroid m` (`3 ≤ m`) with at least `4` spoke intervals. -/
theorem isFeasibleExchange_wheelMatroid_iff_of_four_le {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P)
    (h4 : 4 ≤ wheelIntervalCount hm (wheelRedSpokes m P))
    {e f : Sym2 (Option (Fin m))} :
    IsFeasibleExchange (wheelMatroid m) P e f ↔
      (∃ i ∈ wheelRedSpokes m P, (wheelRedSpokes m P \ {i}).Nonempty ∧
        e = wheelSpoke m i ∧ f = wheelPhiMinus hm (wheelOrientationOf hm hP) i) ∨
      (∃ i, i ∉ wheelRedSpokes m P ∧ ((Set.univ \ wheelRedSpokes m P) \ {i}).Nonempty ∧
        e = wheelPhiMinus hm (wheelOrientationOf hm hP) i ∧ f = wheelSpoke m i) := by
  conv_lhs => rw [← wheelColoring_wheelOrientationOf hm hP]
  exact isFeasibleExchange_wheelColoring_iff_of_four_le hm (wheelOrientationOf hm hP)
    (hP.wheelRedSpokes_nonempty hm) (hP.compl_wheelRedSpokes_nonempty hm) h4

end FourIntervalExchanges

/-! ### 2. Isomorphism transport of weights/multiplicities and wheel orientation reflection -/

section IsoTransportAndReflection

/-- Along a bundled matroid isomorphism `iso : M.Iso N`, transporting a valid exchange sequence via
`isoMapSeq iso` preserves the element usage multiplicity of every ground element `y ∈ N.E` (and is
`0` outside `N.E`). -/
theorem IsExchangeSeq.elemUseCount_isoMapSeq {α β : Type*} {M : Matroid α} {N : Matroid β}
    {P₁ P₂ : Set α × Set α} {seq : List (α × α)}
    (iso : M.Iso N) (h : IsExchangeSeq M P₁ seq P₂) {y : β} (hy : y ∈ N.E) :
    elemUseCount (isoMapSeq iso seq) y = elemUseCount seq (iso.symm.toEquiv ⟨y, hy⟩ : α) := by
  induction h with
  | nil => simp
  | @cons P Q a b rest hP hf _ ih =>
    have ha : a ∈ M.E := hP.subset_ground_fst hf.mem_fst
    have hb : b ∈ M.E := hP.subset_ground_snd hf.mem_snd
    rw [isoMapSeq_cons_of_mem iso ha hb]
    let x : α := (iso.symm.toEquiv ⟨y, hy⟩ : α)
    have hay : (iso.toEquiv ⟨a, ha⟩ : β) = y ↔ a = x := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h1 : iso.symm.toEquiv (iso.toEquiv ⟨a, ha⟩) = iso.symm.toEquiv ⟨y, hy⟩ :=
          congrArg iso.symm.toEquiv (Subtype.ext heq)
        simpa [x] using congrArg Subtype.val h1
      · subst heq
        have h1 : iso.toEquiv (iso.symm.toEquiv ⟨y, hy⟩) = ⟨y, hy⟩ :=
          iso.toEquiv.apply_symm_apply ⟨y, hy⟩
        exact congrArg Subtype.val h1
    have hby : (iso.toEquiv ⟨b, hb⟩ : β) = y ↔ b = x := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h1 : iso.symm.toEquiv (iso.toEquiv ⟨b, hb⟩) = iso.symm.toEquiv ⟨y, hy⟩ :=
          congrArg iso.symm.toEquiv (Subtype.ext heq)
        simpa [x] using congrArg Subtype.val h1
      · subst heq
        have h1 : iso.toEquiv (iso.symm.toEquiv ⟨y, hy⟩) = ⟨y, hy⟩ :=
          iso.toEquiv.apply_symm_apply ⟨y, hy⟩
        exact congrArg Subtype.val h1
    by_cases hax : a = x ∨ b = x
    · have hy_or : (iso.toEquiv ⟨a, ha⟩ : β) = y ∨ (iso.toEquiv ⟨b, hb⟩ : β) = y :=
        hax.imp hay.mpr hby.mpr
      rw [elemUseCount_cons_of_eq_or_eq hy_or, elemUseCount_cons_of_eq_or_eq hax, ih]
    · push Not at hax
      rw [elemUseCount_cons_of_ne (mt hay.mp hax.1) (mt hby.mp hax.2),
        elemUseCount_cons_of_ne hax.1 hax.2, ih]

/-- Transporting a valid exchange sequence along `iso : M.Iso N` preserves any upper bound `k` on
`elemUseCount`. -/
theorem IsExchangeSeq.elemUseCount_isoMapSeq_le {α β : Type*} {M : Matroid α} {N : Matroid β}
    {P₁ P₂ : Set α × Set α} {seq : List (α × α)} {k : ℕ}
    (iso : M.Iso N) (h : IsExchangeSeq M P₁ seq P₂) (hle : ∀ x, elemUseCount seq x ≤ k) (y : β) :
    elemUseCount (isoMapSeq iso seq) y ≤ k := by
  by_cases hy : y ∈ N.E
  · rw [h.elemUseCount_isoMapSeq iso hy]; exact hle _
  · have hnot : y ∉ (iso.image P₁.1 ∪ iso.image P₁.2) := by
      intro hmem
      have hN := (h.isBasisPair_left.map_iso iso).union_subset_ground hmem
      exact hy hN
    rw [elemUseCount_eq_zero_of_notMem_union (h.map_iso iso) hnot]
    exact Nat.zero_le k

/-- Pullback of a weight function `w : β → ℝ` along `iso : M.Iso N`, taking `0` outside `M.E`. -/
@[expose] noncomputable def isoPullbackWeight {α β : Type*} {M : Matroid α} {N : Matroid β}
    (iso : M.Iso N) (w : β → ℝ) (x : α) : ℝ := by
  classical
  exact if hx : x ∈ M.E then w (iso.toEquiv ⟨x, hx⟩ : β) else 0

/-- Value of `isoPullbackWeight iso w` on a ground element `x ∈ M.E`. -/
theorem isoPullbackWeight_of_mem {α β : Type*} {M : Matroid α} {N : Matroid β}
    (iso : M.Iso N) (w : β → ℝ) {x : α} (hx : x ∈ M.E) :
    isoPullbackWeight iso w x = w (iso.toEquiv ⟨x, hx⟩ : β) := by
  classical simp [isoPullbackWeight, hx]

/-- Nonnegativity of `w` on `N.E` transfers to `isoPullbackWeight iso w` on `M.E`. -/
theorem isoPullbackWeight_nonneg {α β : Type*} {M : Matroid α} {N : Matroid β}
    (iso : M.Iso N) {w : β → ℝ} (hw : ∀ y ∈ N.E, 0 ≤ w y) :
    ∀ x ∈ M.E, 0 ≤ isoPullbackWeight iso w x := fun x hx ↦ by
  rw [isoPullbackWeight_of_mem iso w hx]
  exact hw _ (iso.toEquiv ⟨x, hx⟩).2

/-- Sequence weight of `isoMapSeq iso seq` under `w` equals sequence weight of `seq` under
`isoPullbackWeight iso w`. -/
theorem IsExchangeSeq.seqWeight_isoMapSeq {α β : Type*} {M : Matroid α} {N : Matroid β}
    {P₁ P₂ : Set α × Set α} {seq : List (α × α)}
    (iso : M.Iso N) (w : β → ℝ) (h : IsExchangeSeq M P₁ seq P₂) :
    seqWeight w (isoMapSeq iso seq) = seqWeight (isoPullbackWeight iso w) seq := by
  induction h with
  | nil => rfl
  | @cons P Q a b rest hP hf _ ih =>
    have ha : a ∈ M.E := hP.subset_ground_fst hf.mem_fst
    have hb : b ∈ M.E := hP.subset_ground_snd hf.mem_snd
    rw [isoMapSeq_cons_of_mem iso ha hb, seqWeight_cons, seqWeight_cons,
      isoPullbackWeight_of_mem iso w ha, isoPullbackWeight_of_mem iso w hb, ih]

/-- For finite `M` and `iso : M.Iso N`, `setWeight w (iso.image X)` equals
`setWeight (isoPullbackWeight iso w) X` for any `X ⊆ M.E`. -/
theorem setWeight_iso_image {α β : Type*} {M : Matroid α} {N : Matroid β} [M.Finite]
    (iso : M.Iso N) (w : β → ℝ) {X : Set α} (hX : X ⊆ M.E) :
    setWeight w (iso.image X) = setWeight (isoPullbackWeight iso w) X := by
  classical
  have hXfin : X.Finite := M.ground_finite.subset hX
  lift X to Finset α using hXfin with Xf
  induction Xf using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hxE : x ∈ M.E := hX (Finset.mem_insert_self x s)
    have hsE : (↑s : Set α) ⊆ M.E := fun z hz ↦ hX (Finset.mem_insert_of_mem hz)
    have hsing : iso.image {x} = {(iso.toEquiv ⟨x, hxE⟩ : β)} := by
      ext y
      simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congrArg Subtype.val hab.symm,
        fun h ↦ h ▸ ⟨_, (iso.toEquiv ⟨x, hxE⟩).2, ⟨x, hxE, rfl, rfl⟩, rfl⟩⟩
    have himg : iso.image (↑(insert x s) : Set α) =
        insert (iso.toEquiv ⟨x, hxE⟩ : β) (iso.image (↑s : Set α)) := by
      rw [Finset.coe_insert, ← singleton_union, iso.image_union, hsing, singleton_union]
    have hnot_img : (iso.toEquiv ⟨x, hxE⟩ : β) ∉ iso.image (↑s : Set α) := by
      intro hmem
      simp only [Iso.image_def, mem_image, mem_preimage, Subtype.exists] at hmem
      obtain ⟨_, _, ⟨z, hzE, hzs, heq⟩, rfl⟩ := hmem
      have hzx : z = x := congrArg Subtype.val (iso.toEquiv.injective heq)
      exact hxs (hzx ▸ hzs)
    have himg_fin : (iso.image (↑s : Set α)).Finite := by
      have heq : iso.image (↑s : Set α) =
          (fun z : {z : α // z ∈ (↑s : Set α)} ↦ (iso.toEquiv ⟨z.1, hsE z.2⟩ : β)) ''
            Set.univ := by
        ext y
        simp only [Iso.image_def, mem_image, mem_preimage, mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨_, _, ⟨z, hzE, hzs, heq⟩, rfl⟩ ↦ ⟨z, hzs, congrArg Subtype.val heq⟩,
          fun ⟨z, hzs, hy⟩ ↦ hy ▸ ⟨_, (iso.toEquiv ⟨z, hsE hzs⟩).2, ⟨z, hsE hzs, hzs, rfl⟩, rfl⟩⟩
      rw [heq]
      have : Finite {z : α // z ∈ (↑s : Set α)} := s.finite_toSet.to_subtype
      exact Set.toFinite _
    rw [himg, Finset.coe_insert, setWeight_insert hnot_img himg_fin,
      setWeight_insert hxs s.finite_toSet, isoPullbackWeight_of_mem iso w hxE, ih hsE]

/-- Splitting the total ground-set weight of a finite matroid `M` across `M.E \ D` and `D` for any
subset `D ⊆ M.E`. -/
theorem setWeight_ground_sdiff_add {α : Type*} {M : Matroid α} [M.Finite]
    (w : α → ℝ) {D : Set α} (hDE : D ⊆ M.E) :
    setWeight w (M.E \ D) + setWeight w D = setWeight w M.E := by
  have hfin1 : (M.E \ D).Finite := M.ground_finite.subset sdiff_subset
  have hfin2 : D.Finite := M.ground_finite.subset hDE
  have hdj : Disjoint (M.E \ D) D := disjoint_sdiff_self_left
  conv_rhs => rw [(sdiff_union_of_subset hDE).symm]
  exact (setWeight_union hdj hfin1 hfin2).symm

/-- Order-reversing involution `i ↦ m - 1 - i` on `Fin m`. -/
@[expose] def wheelRev (m : ℕ) : Fin m ≃ Fin m where
  toFun i := ⟨m - 1 - i.val, by omega⟩
  invFun i := ⟨m - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

/-- Coordinate value of `wheelRev m i`. -/
@[simp] theorem val_wheelRev (m : ℕ) (i : Fin m) :
    (wheelRev m i).val = m - 1 - i.val := rfl

/-- `wheelRev m` is self-inverse as an equivalence. -/
@[simp] theorem wheelRev_symm (m : ℕ) : (wheelRev m).symm = wheelRev m := rfl

/-- Applying `wheelRev m` twice is the identity on `Fin m`. -/
@[simp] theorem wheelRev_wheelRev (m : ℕ) (i : Fin m) :
    wheelRev m (wheelRev m i) = i := (wheelRev m).left_inv i

/-- `wheelNext` after `wheelRev` equals `wheelRev` after `wheelPrev`. -/
theorem wheelNext_wheelRev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelNext hm (wheelRev m i) = wheelRev m (wheelPrev hm i) := by
  ext
  simp only [val_wheelNext, val_wheelRev, val_wheelPrev]
  by_cases hi : i.val = 0
  · simp [hi, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega]
  · have hprev : (i.val + m - 1) % m = i.val - 1 := by
      rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hprev, show m - 1 - i.val + 1 = m - i.val by omega,
      Nat.mod_eq_of_lt (by omega : m - i.val < m)]
    omega

/-- `wheelPrev` after `wheelRev` equals `wheelRev` after `wheelNext`. -/
theorem wheelPrev_wheelRev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelPrev hm (wheelRev m i) = wheelRev m (wheelNext hm i) := by
  apply wheelNext_injective hm
  rw [wheelNext_wheelPrev, wheelNext_wheelRev, wheelPrev_wheelNext]

/-- Reflection automorphism of `SimpleGraph.wheelGraph m` (`3 ≤ m`) fixing the hub `none` and
reversing the outer cycle via `wheelRev m`. -/
@[expose] def wheelReflectIso {m : ℕ} (hm : 3 ≤ m) :
    SimpleGraph.wheelGraph m ≃g SimpleGraph.wheelGraph m where
  toEquiv := Equiv.optionCongr (wheelRev m)
  map_rel_iff' := by
    rintro (_ | i) (_ | j)
    · simp
    · simp
    · simp
    · have hc : ∀ a b : Fin m, (SimpleGraph.wheelGraph m).Adj (some a) (some b) ↔
          b = wheelNext hm a ∨ a = wheelNext hm b := by
        intro a b
        rw [← SimpleGraph.mem_edgeSet]
        constructor
        · intro h
          rw [edgeSet_wheelGraph hm] at h
          rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
          · exfalso
            have hmem : (none : Option (Fin m)) ∈ wheelSpoke m k := by
              rw [wheelSpoke_def]; simp
            rw [hk] at hmem; simp at hmem
          · rw [wheelRimEdge_def] at hk
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk, Option.some.injEq] at hk
            rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact wheelRimEdge_mem_edgeSet hm a
          · rw [Sym2.eq_swap]; exact wheelRimEdge_mem_edgeSet hm b
      change (SimpleGraph.wheelGraph m).Adj (some (wheelRev m i)) (some (wheelRev m j)) ↔
        (SimpleGraph.wheelGraph m).Adj (some i) (some j)
      rw [hc, hc, wheelNext_wheelRev, wheelNext_wheelRev, (wheelRev m).injective.eq_iff,
        (wheelRev m).injective.eq_iff]
      constructor
      · rintro (h | h)
        · right; rw [h, wheelNext_wheelPrev]
        · left; rw [h, wheelNext_wheelPrev]
      · rintro (rfl | rfl)
        · right; rw [wheelPrev_wheelNext]
        · left; rw [wheelPrev_wheelNext]

/-- `wheelReflectIso` maps spoke `i` to spoke `wheelRev m i`. -/
@[simp] theorem sym2_map_wheelReflectIso_spoke {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    Sym2.map (wheelReflectIso hm) (wheelSpoke m i) = wheelSpoke m (wheelRev m i) := rfl

/-- `wheelReflectIso` maps rim edge `i` to rim edge `wheelPrev hm (wheelRev m i)`. -/
@[simp] theorem sym2_map_wheelReflectIso_rimEdge {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    Sym2.map (wheelReflectIso hm) (wheelRimEdge hm i) =
      wheelRimEdge hm (wheelPrev hm (wheelRev m i)) := by
  change s(some (wheelRev m i), some (wheelRev m (wheelNext hm i))) = _
  rw [← wheelPrev_wheelRev, Sym2.eq_swap, wheelRimEdge_def, wheelNext_wheelPrev]

/-- `graphicMatroidIso (wheelReflectIso hm)` maps `wheelTree hm o S` to
`wheelTree hm o.flip (wheelRev m '' S)`. -/
theorem graphicMatroidIso_wheelReflectIso_wheelTree {m : ℕ} (hm : 3 ≤ m)
    (o : WheelOrientation) (S : Set (Fin m)) :
    (graphicMatroidIso (wheelReflectIso hm)).image (wheelTree hm o S) =
      wheelTree hm o.flip (wheelRev m '' S) := by
  rw [graphicMatroidIso_image_eq (wheelReflectIso hm) (wheelTree_subset_edgeSet hm o S)]
  cases o with
  | pos =>
    rw [WheelOrientation.flip_pos, wheelTree_pos, wheelTree_neg, image_union,
      ← image_comp, ← image_comp]
    congr 1
    · rw [image_image]; rfl
    · ext e
      simp only [mem_image, Function.comp_apply, sym2_map_wheelReflectIso_rimEdge, mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨wheelPrev hm (wheelRev m i), ?_, rfl⟩
        rintro ⟨j, hjS, hjeq⟩
        have h1 : wheelRev m (wheelNext hm i) = wheelRev m j := by
          rw [← wheelPrev_wheelRev]; exact hjeq.symm
        exact hi ((wheelRev m).injective h1 ▸ hjS)
      · rintro ⟨k, hk, rfl⟩
        refine ⟨wheelRev m (wheelNext hm k), ?_, ?_⟩
        · intro hmem
          apply hk
          rw [wheelNext_wheelRev, wheelPrev_wheelNext] at hmem
          exact ⟨wheelRev m k, hmem, wheelRev_wheelRev m k⟩
        · rw [wheelRev_wheelRev, wheelPrev_wheelNext]
  | neg =>
    rw [WheelOrientation.flip_neg, wheelTree_neg, wheelTree_pos, image_union,
      ← image_comp, ← image_comp]
    congr 1
    · rw [image_image]; rfl
    · ext e
      simp only [mem_image, Function.comp_apply, sym2_map_wheelReflectIso_rimEdge, mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨wheelPrev hm (wheelRev m i), ?_, rfl⟩
        rw [wheelNext_wheelPrev]
        rintro ⟨j, hjS, hjeq⟩
        exact hi ((wheelRev m).injective hjeq ▸ hjS)
      · rintro ⟨k, hk, rfl⟩
        refine ⟨wheelRev m (wheelNext hm k), ?_, ?_⟩
        · intro hmem
          exact hk ⟨_, hmem, wheelRev_wheelRev m _⟩
        · rw [wheelRev_wheelRev, wheelPrev_wheelNext]

/-- Reflecting a spoke-index set `S` via `wheelRev m` commutes with complementation. -/
theorem wheelRev_image_compl (m : ℕ) (S : Set (Fin m)) :
    wheelRev m '' (Set.univ \ S) = Set.univ \ (wheelRev m '' S) := by
  ext i
  simp only [mem_image, mem_sdiff, mem_univ, true_and]
  exact ⟨fun ⟨j, hjS, hji⟩ ⟨k, hkS, hki⟩ ↦
      hjS ((wheelRev m).injective (hji.trans hki.symm) ▸ hkS),
    fun hi ↦ ⟨wheelRev m i, fun hS ↦ hi ⟨_, hS, wheelRev_wheelRev m i⟩,
      wheelRev_wheelRev m i⟩⟩

/-- Reflection transport of wheel colorings: `graphicMatroidIso (wheelReflectIso hm)` maps
`wheelColoring hm o S` componentwise to `wheelColoring hm o.flip (wheelRev m '' S)`. -/
theorem graphicMatroidIso_wheelReflectIso_wheelColoring {m : ℕ} (hm : 3 ≤ m)
    (o : WheelOrientation) (S : Set (Fin m)) :
    ((graphicMatroidIso (wheelReflectIso hm)).image (wheelColoring hm o S).1,
      (graphicMatroidIso (wheelReflectIso hm)).image (wheelColoring hm o S).2) =
      wheelColoring hm o.flip (wheelRev m '' S) := by
  refine Prod.ext (graphicMatroidIso_wheelReflectIso_wheelTree hm o S) ?_
  rw [wheelColoring_snd, graphicMatroidIso_wheelReflectIso_wheelTree, wheelRev_image_compl,
    wheelColoring_snd]

/-- Reflecting a spoke-index set `S` via `wheelRev m` preserves `wheelIntervalCount`. -/
@[simp] theorem wheelIntervalCount_wheelRev_image {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelIntervalCount hm (wheelRev m '' S) = wheelIntervalCount hm S := by
  let f : Fin m ≃ Fin m := (wheelNextEquiv hm).trans (wheelRev m)
  have hmem : ∀ z : Fin m, z ∈ wheelRev m '' S ↔ wheelRev m z ∈ S := fun z ↦
    ⟨fun ⟨k, hk, hkz⟩ ↦ by rwa [← hkz, wheelRev_wheelRev],
      fun hz ↦ ⟨wheelRev m z, hz, wheelRev_wheelRev m z⟩⟩
  have hbnd : wheelBoundaryIndices hm (wheelRev m '' S) =
      f '' wheelBoundaryIndices hm S := by
    ext i
    rw [mem_wheelBoundaryIndices_iff, hmem i, hmem (wheelNext hm i), ← wheelPrev_wheelRev]
    simp only [mem_image, mem_wheelBoundaryIndices_iff]
    constructor
    · intro h
      refine ⟨wheelPrev hm (wheelRev m i), ?_, ?_⟩
      · rw [wheelNext_wheelPrev]
        exact fun hiff ↦ h hiff.symm
      · simp [f]
    · rintro ⟨k, hk, rfl⟩
      have hfk : wheelRev m (f k) = wheelNext hm k := by simp [f]
      rw [hfk, wheelPrev_wheelNext]
      exact fun hiff ↦ hk hiff.symm
  rw [wheelIntervalCount_def, hbnd, Set.ncard_image_of_injective _ f.injective,
    ← wheelIntervalCount_def]

end IsoTransportAndReflection

/-! ### 3. Batch `φ_{P,-}` spoke-flipping and symmetric-difference support -/

section BatchPhiMinus

/-- Symmetric difference between the red trees of two same-orientation wheel colorings `S` and `S'`
equals `wheelSpoke m '' symmDiff S S' ∪ wheelPhiMinus hm o '' symmDiff S S'`. -/
theorem symmDiff_wheelTree_same_orientation {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    (S S' : Set (Fin m)) :
    symmDiff (wheelTree hm o S) (wheelTree hm o S') =
      wheelSpoke m '' symmDiff S S' ∪ wheelPhiMinus hm o '' symmDiff S S' := by
  ext e
  constructor
  · intro he
    have hE : e ∈ (SimpleGraph.wheelGraph m).edgeSet := by
      rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
      · exact wheelTree_subset_edgeSet hm o S he1
      · exact wheelTree_subset_edgeSet hm o S' he2
    rw [edgeSet_wheelGraph hm] at hE
    rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · left
      refine ⟨i, ?_, rfl⟩
      simp only [symmDiff_def, mem_union, mem_sdiff, wheelSpoke_mem_wheelTree_iff] at he ⊢
      exact he
    · right
      cases o with
      | pos =>
        refine ⟨wheelNext hm i, ?_, by simp [wheelPhiMinus_pos]⟩
        simp only [symmDiff_def, mem_union, mem_sdiff, wheelRimEdge_mem_wheelTree_pos_iff] at he ⊢
        tauto
      | neg =>
        refine ⟨i, ?_, rfl⟩
        simp only [symmDiff_def, mem_union, mem_sdiff, wheelRimEdge_mem_wheelTree_neg_iff] at he ⊢
        tauto
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · simp only [symmDiff_def, mem_union, mem_sdiff, wheelSpoke_mem_wheelTree_iff] at hi ⊢
      exact hi
    · simp only [symmDiff_def, mem_union, mem_sdiff, wheelPhiMinus_mem_wheelTree_iff] at hi ⊢
      tauto

/-- Concatenating a strictly monotone batch spoke-flip sequence `P₁ → P'₁` (flipping `X ⊆ Fin m`
via `wheelPhiMinus`) with a strictly monotone sequence `P'₁ → P₂` yields a valid exchange sequence
using every edge at most twice, of total weight
`2 * setWeight w ((wheelSpoke m '' X ∪ wheelPhiMinus hm o '' X) \ symmDiff P₁.1 P₂.1) +
setWeight w (symmDiff P₁.1 P₂.1)`. -/
theorem exists_two_stage_monotone_wheelSeq {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    {S X : Set (Fin m)} {P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty)
    (hSX : (symmDiff S X).Nonempty) (hSXc : (Set.univ \ symmDiff S X).Nonempty)
    {seq₂ : List (Sym2 (Option (Fin m)) × Sym2 (Option (Fin m)))}
    (hmono₂ : IsStrictlyMonotoneSeq (wheelMatroid m) P₂
      (wheelColoring hm o (symmDiff S X)) seq₂ P₂) :
    ∃ seq, IsExchangeSeq (wheelMatroid m) (wheelColoring hm o S) seq P₂ ∧
      seq.length = X.ncard + seq₂.length ∧
      (∀ e, elemUseCount seq e ≤ 2) ∧
      ∀ w : Sym2 (Option (Fin m)) → ℝ,
        seqWeight w seq =
          2 * setWeight w ((wheelSpoke m '' X ∪ wheelPhiMinus hm o '' X) \
              symmDiff (wheelColoring hm o S).1 P₂.1) +
            setWeight w (symmDiff (wheelColoring hm o S).1 P₂.1) := by
  let P₁ := wheelColoring hm o S
  let P'₁ := wheelColoring hm o (symmDiff S X)
  obtain ⟨seq₁, hmono₁⟩ := exists_isStrictlyMonotoneSeq_of_same_orientation hm o hS hSc hSX hSXc
  have hUX_eq : symmDiff P₁.1 P'₁.1 = wheelSpoke m '' X ∪ wheelPhiMinus hm o '' X := by
    have hss : symmDiff S (symmDiff S X) = X := by
      ext i; simp only [symmDiff_def, mem_union, mem_sdiff]; tauto
    simpa [P₁, P'₁, hss] using symmDiff_wheelTree_same_orientation hm o S (symmDiff S X)
  have hlen₁ : seq₁.length = X.ncard := by
    have hdj : Disjoint (wheelSpoke m '' X) (wheelPhiMinus hm o '' X) := by
      refine (disjoint_range_wheelSpoke_wheelRimEdge hm).mono (image_subset_range _ _) ?_
      rintro _ ⟨i, _, rfl⟩
      cases o <;> exact mem_range_self _
    have hcard_UX : (symmDiff P₁.1 P'₁.1).ncard = 2 * X.ncard := by
      rw [hUX_eq, ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (wheelSpoke_injective m),
        Set.ncard_image_of_injective _ (wheelPhiMinus_injective hm o), two_mul]
    have hP₁_col := isColoring_wheelColoring hm o hS hSc
    have hP'₁_col := isColoring_wheelColoring hm o hSX hSXc
    have hc := hP₁_col.areCompatible hP'₁_col
    have hdj_cross : Disjoint (P₁.1 ∩ P'₁.2) (P'₁.1 ∩ P₁.2) :=
      hP₁_col.isBasisPair.disjoint.mono inter_subset_left inter_subset_right
    rw [hc.symmDiff_fst_eq hP₁_col.isBasisPair hP'₁_col.isBasisPair,
      ncard_union_eq hdj_cross (Set.toFinite _) (Set.toFinite _),
      inter_comm P'₁.1 P₁.2,
      ← hc.ncard_fst_inter_snd_eq hP₁_col.isBasisPair hP'₁_col.isBasisPair,
      ← hc.fst_sdiff_fst hP₁_col.isBasisPair hP'₁_col.isBasisPair,
      hc.ncard_sdiff_fst_eq_rank_sub hP₁_col.isBasisPair hP'₁_col.isBasisPair] at hcard_UX
    have hl := hmono₁.length_eq
    omega
  refine ⟨seq₁ ++ seq₂, hmono₁.isExchangeSeq.append hmono₂.isExchangeSeq,
    by rw [List.length_append, hlen₁],
    fun e ↦ by
      rw [elemUseCount_append]
      exact Nat.add_le_add (hmono₁.elemUseCount_le_one e) (hmono₂.elemUseCount_le_one e),
    fun w ↦ ?_⟩
  rw [seqWeight_append, hmono₁.seqWeight_eq_setWeight_symmDiff w,
    hmono₂.seqWeight_eq_setWeight_symmDiff w]
  let A := symmDiff P₁.1 P'₁.1
  let B := symmDiff P₁.1 P₂.1
  have hC_eq : symmDiff P'₁.1 P₂.1 = symmDiff A B := by
    ext e; simp only [A, B, symmDiff_def, mem_union, mem_sdiff]; tauto
  rw [hC_eq, ← hUX_eq]
  have hA_split : setWeight w A = setWeight w (A \ B) + setWeight w (A ∩ B) := by
    have heq : A = (A \ B) ∪ (A ∩ B) := (sdiff_union_inter A B).symm
    conv_lhs => rw [heq]
    exact setWeight_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2)
      (Set.toFinite _) (Set.toFinite _)
  have hB_split : setWeight w B = setWeight w (B \ A) + setWeight w (A ∩ B) := by
    have heq : B = (B \ A) ∪ (A ∩ B) := by
      rw [inter_comm]; exact (sdiff_union_inter B A).symm
    conv_lhs => rw [heq]
    exact setWeight_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1)
      (Set.toFinite _) (Set.toFinite _)
  have hAB_split : setWeight w (symmDiff A B) = setWeight w (A \ B) + setWeight w (B \ A) := by
    rw [symmDiff_def]
    exact setWeight_union (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
      (Set.toFinite _) (Set.toFinite _)
  change setWeight w A + setWeight w (symmDiff A B) = 2 * setWeight w (A \ B) + setWeight w B
  linarith

end BatchPhiMinus

/-! ### 4. Cyclic boundary stepping and spoke-interval components -/

section BoundaryPartition

private lemma exists_pos_boundary {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.Nonempty := by
  have h2 := two_le_wheelIntervalCount hm hS hSc
  rw [wheelIntervalCount_eq_two_mul hm S] at h2
  exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)

private lemma exists_bnd_step {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    ∃ k : ℕ, (wheelNext hm)^[k] x ∈ wheelBoundaryIndices hm S := by
  obtain ⟨a, ha⟩ := exists_pos_boundary hm hS hSc
  let k := a.val + m - x.val
  have hk : (wheelNext hm)^[k] x = a := by
    have hiter : ∀ n : ℕ, ((wheelNext hm)^[n] x).val = (x.val + n) % m := by
      intro n; induction n with
      | zero => simp [Nat.mod_eq_of_lt x.isLt]
      | succ n ih =>
        rw [Function.iterate_succ_apply', val_wheelNext, ih, Nat.mod_add_mod, Nat.add_assoc]
    exact Fin.ext (by
      rw [hiter k, show x.val + k = a.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt a.isLt])
  exact ⟨k, hk.symm ▸ fun hiff ↦ ha.2 (hiff.mp ha.1)⟩

private noncomputable def bndDist {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) : ℕ := by
  classical exact Nat.find (exists_bnd_step hm hS hSc x)

private lemma bndDist_spec {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    (wheelNext hm)^[bndDist hm hS hSc x] x ∈ wheelBoundaryIndices hm S := by
  classical exact Nat.find_spec (exists_bnd_step hm hS hSc x)

private lemma bndDist_min {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) {t : ℕ}
    (ht : t < bndDist hm hS hSc x) :
    (wheelNext hm)^[t] x ∉ wheelBoundaryIndices hm S := by
  classical exact Nat.find_min (exists_bnd_step hm hS hSc x) ht

private lemma bndDist_eq_zero_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m} :
    bndDist hm hS hSc x = 0 ↔ x ∈ wheelBoundaryIndices hm S := by
  refine ⟨fun h0 ↦ by simpa [h0] using bndDist_spec hm hS hSc x, fun hx ↦ ?_⟩
  by_contra hne
  exact bndDist_min hm hS hSc x (Nat.pos_of_ne_zero hne) (by simpa using hx)

/-- First boundary index of `S` encountered when stepping from `x` in positive direction via
`wheelNext hm`. -/
noncomputable def wheelNextBnd {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) : Fin m :=
  (wheelNext hm)^[bndDist hm hS hSc x] x

/-- `wheelNextBnd hm hS hSc x` always belongs to `wheelBoundaryIndices hm S`. -/
theorem wheelNextBnd_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    wheelNextBnd hm hS hSc x ∈ wheelBoundaryIndices hm S :=
  bndDist_spec hm hS hSc x

/-- On any boundary index `x`, `wheelNextBnd hm hS hSc x = x`. -/
theorem wheelNextBnd_of_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∈ wheelBoundaryIndices hm S) : wheelNextBnd hm hS hSc x = x := by
  simp [wheelNextBnd, (bndDist_eq_zero_iff hm hS hSc).mpr hx]

private lemma bndDist_eq_succ_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∉ wheelBoundaryIndices hm S) :
    bndDist hm hS hSc x = bndDist hm hS hSc (wheelNext hm x) + 1 := by
  have hpos : 0 < bndDist hm hS hSc x :=
    Nat.pos_of_ne_zero (mt (bndDist_eq_zero_iff hm hS hSc).mp hx)
  obtain ⟨k, hk⟩ : ∃ k, bndDist hm hS hSc x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  refine le_antisymm ?_ ?_
  · rw [hk]; refine Nat.add_le_add_right ?_ 1
    by_contra! hlt
    have hsp := bndDist_spec hm hS hSc (wheelNext hm x)
    rw [← Function.iterate_succ_apply] at hsp
    exact bndDist_min hm hS hSc x (by omega) hsp
  · rw [hk]; refine Nat.add_le_add_right ?_ 1
    by_contra! hlt
    have hsp := bndDist_spec hm hS hSc x
    rw [hk, Function.iterate_succ_apply] at hsp
    exact bndDist_min hm hS hSc (wheelNext hm x) hlt hsp

/-- Outside `wheelBoundaryIndices hm S`, `wheelNextBnd` is invariant under `wheelNext hm`. -/
theorem wheelNextBnd_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∉ wheelBoundaryIndices hm S) :
    wheelNextBnd hm hS hSc x = wheelNextBnd hm hS hSc (wheelNext hm x) := by
  rw [wheelNextBnd, bndDist_eq_succ_of_notMem hm hS hSc hx, Function.iterate_succ_apply,
    wheelNextBnd]

/-- Every index `x` has the same `S`-membership as its forward boundary `wheelNextBnd hm hS hSc x`.
-/
theorem mem_iff_wheelNextBnd_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    x ∈ S ↔ wheelNextBnd hm hS hSc x ∈ S := by
  have hiter : ∀ t ≤ bndDist hm hS hSc x, ((wheelNext hm)^[t] x ∈ S ↔ x ∈ S) := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hnot := bndDist_min hm hS hSc x (Nat.lt_of_succ_le ht)
      simp only [mem_wheelBoundaryIndices_iff, not_not] at hnot
      rw [Function.iterate_succ_apply', ← hnot]
      exact ih (Nat.le_of_succ_le ht)
  exact (hiter _ le_rfl).symm

/-- Cyclic successor map on `wheelBoundaryIndices hm S` sending `b` to
`wheelNextBnd hm hS hSc (wheelNext hm b)`. -/
@[expose] noncomputable def wheelStepBnd {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b : Fin m) : Fin m :=
  wheelNextBnd hm hS hSc (wheelNext hm b)

/-- Unfolded formula for `wheelStepBnd`. -/
theorem wheelStepBnd_def {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b : Fin m) :
    wheelStepBnd hm hS hSc b = wheelNextBnd hm hS hSc (wheelNext hm b) := rfl

/-- `wheelStepBnd hm hS hSc b` always lies in `wheelBoundaryIndices hm S`. -/
theorem wheelStepBnd_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b : Fin m) :
    wheelStepBnd hm hS hSc b ∈ wheelBoundaryIndices hm S :=
  wheelNextBnd_mem hm hS hSc (wheelNext hm b)

/-- Stepping from a boundary index `b` flips `S`-membership. -/
theorem wheelStepBnd_mem_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b : Fin m}
    (hb : b ∈ wheelBoundaryIndices hm S) :
    wheelStepBnd hm hS hSc b ∈ S ↔ b ∉ S := by
  rw [wheelStepBnd_def, ← mem_iff_wheelNextBnd_mem hm hS hSc (wheelNext hm b)]
  simp only [mem_wheelBoundaryIndices_iff] at hb; tauto

/-- `wheelStepBnd hm hS hSc` is injective on `wheelBoundaryIndices hm S`. -/
theorem wheelStepBnd_injOn {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    Set.InjOn (wheelStepBnd hm hS hSc) (wheelBoundaryIndices hm S) := by
  intro a ha c hc heq
  set da := bndDist hm hS hSc (wheelNext hm a)
  set dc := bndDist hm hS hSc (wheelNext hm c)
  have hback : ∀ r : ℕ, r ≤ da → r ≤ dc →
      (wheelNext hm)^[da - r] (wheelNext hm a) = (wheelNext hm)^[dc - r] (wheelNext hm c) := by
    intro r hrda hrdc; induction r with
    | zero => simpa [wheelStepBnd, wheelNextBnd, da, dc] using heq
    | succ r ih =>
      have h := ih (by omega) (by omega)
      rw [show da - r = (da - (r + 1)) + 1 by omega,
        show dc - r = (dc - (r + 1)) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact wheelNext_injective hm h
  rcases lt_trichotomy da dc with hlt | heqd | hgt
  · exfalso
    have h := hback da le_rfl hlt.le
    simp only [Nat.sub_self, Function.iterate_zero_apply] at h
    obtain ⟨k, hk⟩ : ∃ k, dc - da = k + 1 := ⟨dc - da - 1, by omega⟩
    rw [hk, ← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
    exact bndDist_min hm hS hSc (wheelNext hm c) (by omega : k < dc)
      ((wheelNext_injective hm h) ▸ ha)
  · have h := hback da le_rfl heqd.le
    rw [heqd, Nat.sub_self, Function.iterate_zero_apply, Function.iterate_zero_apply] at h
    exact wheelNext_injective hm h
  · exfalso
    have h := hback dc hgt.le le_rfl
    simp only [Nat.sub_self, Function.iterate_zero_apply] at h
    obtain ⟨k, hk⟩ : ∃ k, da - dc = k + 1 := ⟨da - dc - 1, by omega⟩
    rw [hk, ← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
    exact bndDist_min hm hS hSc (wheelNext hm a) (by omega : k < da)
      ((wheelNext_injective hm h.symm) ▸ hc)

/-- Any boundary index reached along iterates of `wheelNext hm` from `wheelNext hm b` lies in the
positive `wheelStepBnd` orbit of `b`. -/
theorem wheelStepBnd_orbit_reaches {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    ∀ k : ℕ, ∀ b ∈ wheelBoundaryIndices hm S,
      (wheelNext hm)^[k] (wheelNext hm b) ∈ wheelBoundaryIndices hm S →
      ∃ r : ℕ, (wheelStepBnd hm hS hSc)^[r + 1] b = (wheelNext hm)^[k] (wheelNext hm b) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b hb hk
    let d := bndDist hm hS hSc (wheelNext hm b)
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · exact (bndDist_min hm hS hSc (wheelNext hm b) hlt hk).elim
    · exact ⟨0, by simp [wheelStepBnd, wheelNextBnd, d]⟩
    · let k' := k - d - 1
      have hrew : (wheelNext hm)^[k] (wheelNext hm b) =
          (wheelNext hm)^[k'] (wheelNext hm (wheelStepBnd hm hS hSc b)) := by
        have hk_eq : k = k' + (d + 1) := by omega
        rw [hk_eq, Function.iterate_add_apply, Function.iterate_succ_apply',
          wheelStepBnd, wheelNextBnd]
      rw [hrew] at hk ⊢
      obtain ⟨r', hr'⟩ := ih k' (by omega) (wheelStepBnd hm hS hSc b)
        (wheelStepBnd_mem hm hS hSc b) hk
      exact ⟨r' + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Every boundary index `y` is reached from any boundary index `b` via a positive iterate of
`wheelStepBnd`. -/
theorem exists_wheelStepBnd_iterate_eq {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b y : Fin m}
    (hb : b ∈ wheelBoundaryIndices hm S) (hy : y ∈ wheelBoundaryIndices hm S) :
    ∃ r : ℕ, (wheelStepBnd hm hS hSc)^[r + 1] b = y := by
  let k := y.val + m - (wheelNext hm b).val
  have hk : (wheelNext hm)^[k] (wheelNext hm b) = y := by
    have hiter : ∀ n : ℕ, ((wheelNext hm)^[n] (wheelNext hm b)).val =
        ((wheelNext hm b).val + n) % m := by
      intro n; induction n with
      | zero => rw [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt (wheelNext hm b).isLt]
      | succ n ih =>
        rw [Function.iterate_succ_apply', val_wheelNext, ih, Nat.mod_add_mod, Nat.add_assoc]
    exact Fin.ext (by
      rw [hiter k, show (wheelNext hm b).val + k = y.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.isLt])
  obtain ⟨r, hr⟩ := wheelStepBnd_orbit_reaches hm hS hSc k b hb (hk.symm ▸ hy)
  exact ⟨r, hr.trans hk⟩

/-- Every boundary index `b ∈ wheelBoundaryIndices hm S` has a predecessor in
`wheelBoundaryIndices hm S` under `wheelStepBnd`. -/
theorem exists_wheelStepBnd_eq {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b : Fin m}
    (hb : b ∈ wheelBoundaryIndices hm S) :
    ∃ a ∈ wheelBoundaryIndices hm S, wheelStepBnd hm hS hSc a = b := by
  obtain ⟨r, hr⟩ := exists_wheelStepBnd_iterate_eq hm hS hSc hb hb
  have hmem : ∀ t : ℕ, (wheelStepBnd hm hS hSc)^[t] b ∈ wheelBoundaryIndices hm S := by
    intro t; induction t with
    | zero => exact hb
    | succ t _ => rw [Function.iterate_succ_apply']; exact wheelStepBnd_mem hm hS hSc _
  refine ⟨(wheelStepBnd hm hS hSc)^[r] b, hmem r, ?_⟩
  rw [← Function.iterate_succ_apply' (wheelStepBnd hm hS hSc) r b]
  exact hr

/-- The cyclic spoke-interval component of `S` (or `Set.univ \ S`) ending in positive direction at
boundary index `b`. -/
@[expose] noncomputable def wheelIntervalAt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b : Fin m) : Set (Fin m) :=
  {z : Fin m | wheelNextBnd hm hS hSc z = b}

/-- Membership characterization for `wheelIntervalAt`. -/
theorem mem_wheelIntervalAt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b z : Fin m} :
    z ∈ wheelIntervalAt hm hS hSc b ↔ wheelNextBnd hm hS hSc z = b := Iff.rfl

/-- Any boundary index `b` belongs to `wheelIntervalAt hm hS hSc b`. -/
theorem self_mem_wheelIntervalAt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b : Fin m}
    (hb : b ∈ wheelBoundaryIndices hm S) :
    b ∈ wheelIntervalAt hm hS hSc b :=
  wheelNextBnd_of_mem hm hS hSc hb

/-- Distinct boundary endpoints define disjoint interval components. -/
theorem wheelIntervalAt_disjoint {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₁ b₂ : Fin m} (hne : b₁ ≠ b₂) :
    Disjoint (wheelIntervalAt hm hS hSc b₁) (wheelIntervalAt hm hS hSc b₂) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- An interval component ending at `b ∈ S` is contained in `S`. -/
theorem wheelIntervalAt_subset_of_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b : Fin m} (hbS : b ∈ S) :
    wheelIntervalAt hm hS hSc b ⊆ S :=
  fun z hz ↦ (mem_iff_wheelNextBnd_mem hm hS hSc z).mpr (hz ▸ hbS)

/-- An interval component ending at `b ∉ S` is contained in `Set.univ \ S`. -/
theorem wheelIntervalAt_subset_compl_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b : Fin m} (hbS : b ∉ S) :
    wheelIntervalAt hm hS hSc b ⊆ Set.univ \ S :=
  fun z hz ↦ ⟨trivial, fun hzS ↦ hbS (hz ▸ (mem_iff_wheelNextBnd_mem hm hS hSc z).mp hzS)⟩

/-- For any boundary index `b` with predecessor `a` (`wheelStepBnd hm hS hSc a = b`), the component
`wheelIntervalAt hm hS hSc b` has boundary `{a, b}` and `wheelIntervalCount = 2`. -/
theorem wheelBoundaryIndices_wheelIntervalAt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {a b : Fin m}
    (ha : a ∈ wheelBoundaryIndices hm S) (hb : b ∈ wheelBoundaryIndices hm S)
    (hab : wheelStepBnd hm hS hSc a = b) :
    a ≠ b ∧ wheelBoundaryIndices hm (wheelIntervalAt hm hS hSc b) = {a, b} ∧
      wheelIntervalCount hm (wheelIntervalAt hm hS hSc b) = 2 := by
  have hne : a ≠ b := fun heq ↦ by
    have hiff := wheelStepBnd_mem_iff hm hS hSc ha
    rw [hab, heq] at hiff; tauto
  have hbnd : wheelBoundaryIndices hm (wheelIntervalAt hm hS hSc b) = {a, b} := by
    ext z
    rw [mem_wheelBoundaryIndices_iff, mem_wheelIntervalAt, mem_wheelIntervalAt,
      mem_insert_iff, mem_singleton_iff]
    by_cases hzb : z ∈ wheelBoundaryIndices hm S
    · rw [wheelNextBnd_of_mem hm hS hSc hzb, ← wheelStepBnd_def]
      have hinj : wheelStepBnd hm hS hSc z = b ↔ z = a :=
        ⟨fun hzb' ↦ wheelStepBnd_injOn hm hS hSc hzb ha (hzb'.trans hab.symm), fun hza ↦ hza ▸ hab⟩
      rw [hinj]
      exact ⟨fun h ↦ by
          by_cases hza : z = a
          · exact Or.inl hza
          · exact Or.inr (by by_contra hzb'; exact h (iff_of_false hzb' hza)),
        fun h ↦ h.elim (fun hza ↦ by subst hza; exact fun hiff ↦ hne (hiff.mpr rfl))
          (fun hzb' ↦ by subst hzb'; exact fun hiff ↦ hne (hiff.mp rfl).symm)⟩
    · rw [← wheelNextBnd_of_notMem hm hS hSc hzb]
      exact iff_of_false (not_not.mpr Iff.rfl)
        (fun h ↦ h.elim (fun hza ↦ hzb (hza ▸ ha)) (fun hzb' ↦ hzb (hzb' ▸ hb)))
  exact ⟨hne, hbnd, by rw [wheelIntervalCount_def, hbnd, Set.ncard_pair hne]⟩

/-- A spoke-index set `S` with `wheelIntervalCount hm S = 2` has a unique negative-to-positive
boundary `a ∉ S` and positive-to-negative boundary `c ∈ S`, with
`{i | wheelNext hm i ∉ S} = insert c ({i | i ∉ S} \ {a})`. -/
theorem two_interval_boundaries {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (h2 : wheelIntervalCount hm S = 2) :
    ∃ a c : Fin m, a ∉ S ∧ wheelNext hm a ∈ S ∧ c ∈ S ∧ wheelNext hm c ∉ S ∧ a ≠ c ∧
      wheelBoundaryIndices hm S = {a, c} ∧
      {i : Fin m | wheelNext hm i ∉ S} = insert c ({i : Fin m | i ∉ S} \ {a}) := by
  have hc_card : {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.ncard = 1 := by
    have h := wheelIntervalCount_eq_two_mul hm S; omega
  obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hc_card
  have hc_mem : c ∈ S ∧ wheelNext hm c ∉ S := by
    have : c ∈ {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} := hc_eq ▸ mem_singleton c
    exact this
  have hc_bnd : c ∈ wheelBoundaryIndices hm S := by
    rw [mem_wheelBoundaryIndices_iff]; tauto
  obtain ⟨a, ha_bnd, hac_step⟩ := exists_wheelStepBnd_eq hm hS hSc hc_bnd
  have haS : a ∉ S := (wheelStepBnd_mem_iff hm hS hSc ha_bnd).mp (hac_step ▸ hc_mem.1)
  have hna_S : wheelNext hm a ∈ S := by
    rw [mem_wheelBoundaryIndices_iff] at ha_bnd; tauto
  have hac_ne : a ≠ c := fun h ↦ haS (h ▸ hc_mem.1)
  have hbnd_eq : wheelBoundaryIndices hm S = {a, c} := by
    refine (Set.eq_of_subset_of_ncard_le ?_
      (by rw [Set.ncard_pair hac_ne, ← wheelIntervalCount_def, h2]) (Set.toFinite _)).symm
    rintro x (rfl | rfl)
    · exact ha_bnd
    · exact hc_bnd
  refine ⟨a, c, haS, hna_S, hc_mem.1, hc_mem.2, hac_ne, hbnd_eq, ?_⟩
  ext i
  simp only [mem_ofPred_eq, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  by_cases hic : i = c
  · subst hic; exact iff_of_true hc_mem.2 (Or.inl rfl)
  · by_cases hia : i = a
    · subst hia; exact iff_of_false (not_not.mpr hna_S) (by simp [hac_ne])
    · have hnot_bnd : i ∉ wheelBoundaryIndices hm S := by rw [hbnd_eq]; simp [hia, hic]
      rw [mem_wheelBoundaryIndices_iff, not_not] at hnot_bnd
      exact ⟨fun hni ↦ Or.inr ⟨mt hnot_bnd.mp hni, hia⟩,
        fun h ↦ h.elim (fun h' ↦ (hic h').elim) (fun h' ↦ mt hnot_bnd.mpr h'.1)⟩

end BoundaryPartition

end Papers.arxiv_2211_12750
