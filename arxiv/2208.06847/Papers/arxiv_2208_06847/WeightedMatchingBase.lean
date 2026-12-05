module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.GallaiEdmondsExec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Primal-Dual Blossom Laminarity and Weak LP Duality

Develops the `DualState` representation, blossom contraction (`outermostBlossoms`, `repNode`,
`vTilde`, `fiberNodes`, `contractedTightGraph`), laminar cardinality bound (`length_blossoms_le`),
and weak LP duality / complementary slackness (`dualObj_le_two_mul_weight`,
`dualObj_eq_two_mul_weight`) for Edmonds' minimum-weight perfect matching algorithm.
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Dual State, Blossom Laminarity, and Contraction -/

/-- Primal-dual state for Edmonds' minimum-weight perfect matching algorithm. -/
@[ext]
structure DualState where
  /-- Vertex dual potentials `y_0, ..., y_{N-1}` (scaled by 2). -/
  y : List ℤ
  /-- Active blossoms `(B, z_B)` where `B ⊆ {0, ..., N-1}` is strictly sorted, odd, `|B| ≥ 3`. -/
  blossoms : List (List ℕ × ℤ)
  /-- Status flag: `0` = running, `1` = optimal matching found, `2` = infeasible. -/
  done : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Multi-Tape TM encoding of `DualState` (`y` and `z` in binary `ℤ`, `done` in unary). -/
enc_structure encDualState : DualState where
  y : (encList encIntBin),
  blossoms : (encList (encPair (encList encNat) encIntBin)),
  done : encUnary

/-- Executable subset test on vertex lists. -/
@[expose] def isSubList (A B : List ℕ) : Bool :=
  A.all fun x ↦ B.contains x

/-- Executable proper-subset test on nodup vertex lists. -/
@[expose] def isProperSubList (A B : List ℕ) : Bool :=
  isSubList A B && decide (A.length < B.length)

/-- Outermost (inclusion-maximal) blossoms in a laminar family. -/
@[expose] def outermostBlossoms (blossoms : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  blossoms.filter fun bz ↦ !(blossoms.any fun bz' ↦ isProperSubList bz.1 bz'.1)

/-- The unique outermost blossom containing `v`, if any. -/
@[expose] def outerBlossom (blossoms : List (List ℕ × ℤ)) (v : ℕ) : Option (List ℕ) :=
  ((outermostBlossoms blossoms).find? fun bz ↦ bz.1.contains v).map Prod.fst

/-- Canonical pseudonode representative of vertex `v` (`min B` if in outermost `B`, else `v`). -/
@[expose] def repNode (blossoms : List (List ℕ × ℤ)) (v : ℕ) : ℕ :=
  match outerBlossom blossoms v with
  | some B => B.headD v
  | none => v

/-- Pseudonode vertex list `V_tilde ⊆ {0, ..., N - 1}` (fixed points of `repNode`). -/
@[expose] def vTilde (N : ℕ) (blossoms : List (List ℕ × ℤ)) : List ℕ :=
  (List.range N).filter fun v ↦ decide (repNode blossoms v = v)

/-- Original vertices belonging to pseudonode `r`. -/
@[expose] def fiberNodes (N : ℕ) (blossoms : List (List ℕ × ℤ)) (r : ℕ) : List ℕ :=
  (List.range N).filter fun v ↦ decide (repNode blossoms v = r)

/-- Sum of dual variables `z_B` over all blossoms containing both `u` and `v`. -/
@[expose] def blossomSum (blossoms : List (List ℕ × ℤ)) (u v : ℕ) : ℤ :=
  ((blossoms.filter fun bz ↦ bz.1.contains u && bz.1.contains v).map Prod.snd).sum

/-- Executable tightness test for edge `(u, v)` in `G` under dual `(y, blossoms)`. -/
@[expose] def isTightEdge (G : WeightedGraph) (y : List ℤ) (blossoms : List (List ℕ × ℤ))
    (u v : ℕ) : Bool :=
  match G.wEdge u v with
  | none => false
  | some w => decide (y.getD u 0 + y.getD v 0 - blossomSum blossoms u v = (2 * w : ℤ))

/-- Contracted tight graph `G_tilde` on pseudonodes `vTilde G.numVerts blossoms`. -/
@[expose] def contractedTightGraph (G : WeightedGraph) (y : List ℤ)
    (blossoms : List (List ℕ × ℤ)) : Graph :=
  let vs := vTilde G.numVerts blossoms
  let es := (List.range G.numVerts).flatMap fun u ↦
    ((List.range G.numVerts).filter fun v ↦
      decide (repNode blossoms u ≠ repNode blossoms v) &&
        isTightEdge G y blossoms u v).map fun v ↦
          (repNode blossoms u, repNode blossoms v)
  Graph.mk vs es

/-- Structural validity of a laminar blossom family on `{0, ..., N - 1}`. -/
@[expose] def BlossomFamilyValid (N : ℕ) (blossoms : List (List ℕ × ℤ)) : Prop :=
  (∀ bz ∈ blossoms,
    bz.1.Pairwise (· < ·) ∧
    (∀ v ∈ bz.1, v < N) ∧
    Odd bz.1.length ∧
    3 ≤ bz.1.length ∧
    0 ≤ bz.2 ∧
    Even bz.2) ∧
  (blossoms.map Prod.fst).Nodup ∧
  ∀ bz₁ ∈ blossoms, ∀ bz₂ ∈ blossoms,
    bz₁.1.toFinset ⊆ bz₂.1.toFinset ∨
    bz₂.1.toFinset ⊆ bz₁.1.toFinset ∨
    Disjoint bz₁.1.toFinset bz₂.1.toFinset

/-- Dual feasibility of `(y, blossoms)` for weighted graph `G`. -/
@[expose] def DualFeasible (G : WeightedGraph) (y : List ℤ) (blossoms : List (List ℕ × ℤ)) : Prop :=
  y.length = G.numVerts ∧
  ∀ u v w, G.wEdge u v = some w →
    y.getD u 0 + y.getD v 0 - blossomSum blossoms u v ≤ (2 * w : ℤ)

/-- Scaled primal-dual objective `∑_v y_v - ∑_{(B, z)} ((|B| - 1)/2) * z`. -/
@[expose] def dualObj (y : List ℤ) (blossoms : List (List ℕ × ℤ)) : ℤ :=
  y.sum - (blossoms.map fun bz ↦ ((bz.1.length / 2 : ℕ) : ℤ) * bz.2).sum

/-! ### Laminarity and Contraction Lemmas -/

theorem pairwise_lt_nodup {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp fun hlt ↦ Nat.ne_of_lt hlt

theorem isSubList_iff {A B : List ℕ} :
    isSubList A B = true ↔ A.toFinset ⊆ B.toFinset := by
  simp only [isSubList, List.all_eq_true, List.contains_iff_mem, Finset.subset_iff,
    List.mem_toFinset]

theorem isProperSubList_iff {A B : List ℕ} (hA : A.Nodup) (hB : B.Nodup) :
    isProperSubList A B = true ↔ A.toFinset ⊂ B.toFinset := by
  simp only [isProperSubList, Bool.and_eq_true, isSubList_iff, decide_eq_true_eq,
    ← List.toFinset_card_of_nodup hA, ← List.toFinset_card_of_nodup hB,
    Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨hsub, hlt⟩
    exact ⟨hsub, fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt⟩
  · rintro ⟨hsub, hne⟩
    exact ⟨hsub, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)⟩

theorem headD_mem_of_length_pos {l : List ℕ} (h : 0 < l.length) (d : ℕ) :
    l.headD d ∈ l := by
  cases l with
  | nil => simp at h
  | cons a t => simp

theorem headD_le_of_pairwise_lt {l : List ℕ} (h : l.Pairwise (· < ·)) (d : ℕ)
    {v : ℕ} (hv : v ∈ l) : l.headD d ≤ v := by
  cases l with
  | nil => cases hv
  | cons a t =>
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp h).1 v hmem)

theorem eq_of_pairwise_lt_toFinset_eq {A B : List ℕ} (hA : A.Pairwise (· < ·))
    (hB : B.Pairwise (· < ·)) (heq : A.toFinset = B.toFinset) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List ℕ).toFinset := heq ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases B with
    | nil =>
      have : a ∈ ([] : List ℕ).toFinset := heq ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      have hmem : ∀ x, x ∈ a :: as ↔ x ∈ b :: bs := fun x ↦ by
        rw [← List.mem_toFinset, heq, List.mem_toFinset]
      have haB : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
      have hbA : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        rcases List.mem_cons.mp haB with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hbA with h2 | h2
          · exact h2.symm
          · have hlt1 := (List.pairwise_cons.mp hB).1 a h1
            have hlt2 := (List.pairwise_cons.mp hA).1 b h2
            omega
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp hA).2 (List.pairwise_cons.mp hB).2
      ext x
      simp only [List.mem_toFinset]
      have hna : x ∈ as → x ≠ a := fun hx hxa ↦
        lt_irrefl a (hxa ▸ (List.pairwise_cons.mp hA).1 x hx)
      have hnb : x ∈ bs → x ≠ a := fun hx hxa ↦
        lt_irrefl a (hxa ▸ (List.pairwise_cons.mp hB).1 x hx)
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxb
        · exact absurd rfl (hna hx)
        · exact hxb
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
        · exact absurd rfl (hnb hx)
        · exact hxa

/-- Outermost blossoms of a valid laminar family are pairwise disjoint. -/
theorem outermost_disjoint {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {b₁ b₂ : List ℕ × ℤ}
    (h₁ : b₁ ∈ outermostBlossoms blossoms) (h₂ : b₂ ∈ outermostBlossoms blossoms)
    (hne : b₁.1 ≠ b₂.1) : Disjoint b₁.1.toFinset b₂.1.toFinset := by
  obtain ⟨hb₁, hmax₁⟩ := List.mem_filter.mp h₁
  obtain ⟨hb₂, hmax₂⟩ := List.mem_filter.mp h₂
  have hn₁ := pairwise_lt_nodup (hV.1 b₁ hb₁).1
  have hn₂ := pairwise_lt_nodup (hV.1 b₂ hb₂).1
  rcases hV.2.2 b₁ hb₁ b₂ hb₂ with hsub | hsub | hdisj
  · exfalso
    have hss : b₁.1.toFinset ⊂ b₂.1.toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦
        hne (eq_of_pairwise_lt_toFinset_eq (hV.1 b₁ hb₁).1 (hV.1 b₂ hb₂).1 h)⟩
    have hany : blossoms.any (fun bz' ↦ isProperSubList b₁.1 bz'.1) = true :=
      List.any_eq_true.mpr ⟨b₂, hb₂, (isProperSubList_iff hn₁ hn₂).mpr hss⟩
    simp [hany] at hmax₁
  · exfalso
    have hss : b₂.1.toFinset ⊂ b₁.1.toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦
        hne (eq_of_pairwise_lt_toFinset_eq (hV.1 b₁ hb₁).1 (hV.1 b₂ hb₂).1 h.symm)⟩
    have hany : blossoms.any (fun bz' ↦ isProperSubList b₂.1 bz'.1) = true :=
      List.any_eq_true.mpr ⟨b₁, hb₁, (isProperSubList_iff hn₂ hn₁).mpr hss⟩
    simp [hany] at hmax₂
  · exact hdisj

/-- Every blossom in a valid family is contained in some outermost blossom. -/
theorem exists_outermost_supset {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {b : List ℕ × ℤ} (hb : b ∈ blossoms) :
    ∃ bmax ∈ outermostBlossoms blossoms, b.1.toFinset ⊆ bmax.1.toFinset := by
  have haux : ∀ k, ∀ b ∈ blossoms, N - b.1.length ≤ k →
      ∃ bmax ∈ outermostBlossoms blossoms, b.1.toFinset ⊆ bmax.1.toFinset := by
    intro k
    induction k with
    | zero =>
      intro b hb hlen
      refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, Finset.Subset.rfl⟩
      rw [Bool.not_eq_true', List.any_eq_false]
      intro b' hb'
      by_contra hprop
      have hprop' : isProperSubList b.1 b'.1 = true := by simpa using hprop
      have hlt := ((isProperSubList_iff (pairwise_lt_nodup (hV.1 b hb).1)
        (pairwise_lt_nodup (hV.1 b' hb').1)).mp hprop')
      have hcard' : b'.1.length ≤ N := by
        have hsub : b'.1.toFinset ⊆ Finset.range N := fun x hx ↦
          Finset.mem_range.mpr ((hV.1 b' hb').2.1 x (List.mem_toFinset.mp hx))
        have := Finset.card_le_card hsub
        rw [Finset.card_range, List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b' hb').1)]
          at this
        exact this
      have hlt' : b.1.length < b'.1.length := by
        have := Finset.card_lt_card hlt
        rwa [List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b hb).1),
          List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b' hb').1)] at this
      omega
    | succ k ih =>
      intro b hb hlen
      by_cases hout : b ∈ outermostBlossoms blossoms
      · exact ⟨b, hout, Finset.Subset.rfl⟩
      · simp only [outermostBlossoms, List.mem_filter, hb, true_and, Bool.not_eq_true',
          Bool.not_eq_false, List.any_eq_true] at hout
        obtain ⟨b', hb', hprop⟩ := hout
        have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 b hb).1)
          (pairwise_lt_nodup (hV.1 b' hb').1)).mp hprop
        have hlt : b.1.length < b'.1.length := by
          have := Finset.card_lt_card hss
          rwa [List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b hb).1),
            List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b' hb').1)] at this
        obtain ⟨bmax, hbmax, hsub⟩ := ih b' hb' (by omega)
        exact ⟨bmax, hbmax, hss.subset.trans hsub⟩
  exact haux N b hb (Nat.sub_le N _)

/-- `outerBlossom blossoms v = some B` iff `B` is the unique outermost blossom containing `v`. -/
theorem outerBlossom_eq_some_iff {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {v : ℕ} {B : List ℕ} :
    outerBlossom blossoms v = some B ↔
      ∃ z, (B, z) ∈ outermostBlossoms blossoms ∧ v ∈ B := by
  unfold outerBlossom
  constructor
  · intro h
    cases hfind : (outermostBlossoms blossoms).find? (fun bz ↦ bz.1.contains v) with
    | none => rw [hfind] at h; cases h
    | some bz =>
      rw [hfind] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      exact ⟨bz.2, h ▸ hmem, List.contains_iff_mem.mp (h ▸ hpred)⟩
  · rintro ⟨z, hmem, hvB⟩
    cases hfind : (outermostBlossoms blossoms).find? (fun bz ↦ bz.1.contains v) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind (B, z) hmem
      exact absurd hvB (by simpa using hnone)
    | some bz =>
      have hmem' := List.mem_of_find?_eq_some hfind
      have hpred' := List.find?_some hfind
      have hv' : v ∈ bz.1 := List.contains_iff_mem.mp hpred'
      have heq : bz.1 = B := by
        by_contra hne
        have hdisj := outermost_disjoint hV hmem' hmem hne
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hv') (List.mem_toFinset.mpr hvB)
      simp [heq]

/-- `outerBlossom blossoms v = none` iff `v` belongs to no blossom in `blossoms`. -/
theorem outerBlossom_eq_none_iff {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {v : ℕ} :
    outerBlossom blossoms v = none ↔ ∀ bz ∈ blossoms, v ∉ bz.1 := by
  constructor
  · intro h bz hbz hv
    obtain ⟨bmax, hbmax, hsub⟩ := exists_outermost_supset hV hbz
    have hvmax : v ∈ bmax.1 := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hv))
    have hsome := (outerBlossom_eq_some_iff hV).mpr ⟨bmax.2, hbmax, hvmax⟩
    rw [h] at hsome
    cases hsome
  · intro h
    cases ho : outerBlossom blossoms v with
    | none => rfl
    | some B =>
      obtain ⟨z, hmem, hvB⟩ := (outerBlossom_eq_some_iff hV).mp ho
      exact absurd hvB (h (B, z) (List.mem_filter.mp hmem).1)

private theorem length_pos_of_outermost {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {B : List ℕ} {z : ℤ}
    (hB : (B, z) ∈ outermostBlossoms blossoms) : 0 < B.length := by
  have h3 : 3 ≤ B.length := (hV.1 (B, z) (List.mem_filter.mp hB).1).2.2.2.1
  omega

/-- If `(B, z)` is an outermost blossom and `v ∈ B`, then `repNode blossoms v = B.headD 0`. -/
theorem repNode_of_mem_outermost {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {B : List ℕ} {z₀ : ℤ}
    (hB : (B, z₀) ∈ outermostBlossoms blossoms) {v : ℕ} (hv : v ∈ B) :
    repNode blossoms v = B.headD 0 := by
  have hsome := (outerBlossom_eq_some_iff hV).mpr ⟨z₀, hB, hv⟩
  have hlen := length_pos_of_outermost hV hB
  unfold repNode
  rw [hsome]
  cases B with
  | nil => simp at hlen
  | cons a t => rfl

/-- `repNode blossoms` is idempotent on a valid laminar family. -/
theorem repNode_idem {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) (v : ℕ) :
    repNode blossoms (repNode blossoms v) = repNode blossoms v := by
  cases ho : outerBlossom blossoms v with
  | none =>
    simp only [repNode, ho]
  | some B =>
    obtain ⟨z, hB, _⟩ := (outerBlossom_eq_some_iff hV).mp ho
    have hlen := length_pos_of_outermost hV hB
    have hhead : B.headD v ∈ B := headD_mem_of_length_pos hlen v
    have ho' := (outerBlossom_eq_some_iff hV).mpr ⟨z, hB, hhead⟩
    simp only [repNode, ho, ho']
    cases B with
    | nil => simp at hlen
    | cons a t => rfl

/-- `repNode blossoms v < N` whenever `v < N`. -/
theorem repNode_lt {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {v : ℕ} (hv : v < N) :
    repNode blossoms v < N := by
  cases ho : outerBlossom blossoms v with
  | none => simp only [repNode, ho]; exact hv
  | some B =>
    obtain ⟨z, hB, _⟩ := (outerBlossom_eq_some_iff hV).mp ho
    have hBmem := (List.mem_filter.mp hB).1
    have hlen := length_pos_of_outermost hV hB
    simp only [repNode, ho]
    exact (hV.1 (B, z) hBmem).2.1 _ (headD_mem_of_length_pos hlen v)

/-- `repNode blossoms u = repNode blossoms v` iff `u = v` or they share an outermost blossom. -/
theorem repNode_eq_iff {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {u v : ℕ} :
    repNode blossoms u = repNode blossoms v ↔
      u = v ∨ ∃ bz ∈ outermostBlossoms blossoms, u ∈ bz.1 ∧ v ∈ bz.1 := by
  cases hou : outerBlossom blossoms u with
  | none =>
    cases hov : outerBlossom blossoms v with
    | none =>
      simp only [repNode, hou, hov]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨bz, hbz, hu, _⟩ ↦
        absurd hu ((outerBlossom_eq_none_iff hV).mp hou bz (List.mem_filter.mp hbz).1)⟩
    | some Bv =>
      obtain ⟨zv, hBv, hvB⟩ := (outerBlossom_eq_some_iff hV).mp hov
      have hlen := length_pos_of_outermost hV hBv
      simp only [repNode, hou, hov]
      constructor
      · intro heq
        exfalso
        have huB : u ∈ Bv := heq ▸ headD_mem_of_length_pos hlen v
        exact (outerBlossom_eq_none_iff hV).mp hou (Bv, zv) (List.mem_filter.mp hBv).1 huB
      · rintro (rfl | ⟨bz, hbz, hu, _⟩)
        · exact absurd hvB ((outerBlossom_eq_none_iff hV).mp hou (Bv, zv)
            (List.mem_filter.mp hBv).1)
        · exact absurd hu ((outerBlossom_eq_none_iff hV).mp hou bz (List.mem_filter.mp hbz).1)
  | some Bu =>
    obtain ⟨zu, hBu, huB⟩ := (outerBlossom_eq_some_iff hV).mp hou
    have hlenu := length_pos_of_outermost hV hBu
    cases hov : outerBlossom blossoms v with
    | none =>
      simp only [repNode, hou, hov]
      constructor
      · intro heq
        exfalso
        have hvB : v ∈ Bu := heq ▸ headD_mem_of_length_pos hlenu u
        exact (outerBlossom_eq_none_iff hV).mp hov (Bu, zu) (List.mem_filter.mp hBu).1 hvB
      · rintro (rfl | ⟨bz, hbz, _, hv⟩)
        · exact absurd huB ((outerBlossom_eq_none_iff hV).mp hov (Bu, zu)
            (List.mem_filter.mp hBu).1)
        · exact absurd hv ((outerBlossom_eq_none_iff hV).mp hov bz (List.mem_filter.mp hbz).1)
    | some Bv =>
      obtain ⟨zv, hBv, hvB⟩ := (outerBlossom_eq_some_iff hV).mp hov
      have hlenv := length_pos_of_outermost hV hBv
      simp only [repNode, hou, hov]
      constructor
      · intro heq
        have hmem_both : Bu.headD u ∈ Bv := heq ▸ headD_mem_of_length_pos hlenv v
        have hBuBv : Bu = Bv := by
          by_contra hne
          have hdisj := outermost_disjoint hV hBu hBv hne
          exact Finset.disjoint_left.mp hdisj
            (List.mem_toFinset.mpr (headD_mem_of_length_pos hlenu u))
            (List.mem_toFinset.mpr hmem_both)
        exact Or.inr ⟨(Bu, zu), hBu, huB, hBuBv ▸ hvB⟩
      · rintro (rfl | ⟨⟨B', z'⟩, hbz, hub, hvb⟩)
        · have hBuBv : Bu = Bv := by
            by_contra hne
            exact Finset.disjoint_left.mp (outermost_disjoint hV hBu hBv hne)
              (List.mem_toFinset.mpr huB) (List.mem_toFinset.mpr hvB)
          subst hBuBv; rfl
        · have h1 : Bu = B' := by
            by_contra hne
            exact Finset.disjoint_left.mp (outermost_disjoint hV hBu hbz hne)
              (List.mem_toFinset.mpr huB) (List.mem_toFinset.mpr hub)
          have h2 : Bv = B' := by
            by_contra hne
            exact Finset.disjoint_left.mp (outermost_disjoint hV hBv hbz hne)
              (List.mem_toFinset.mpr hvB) (List.mem_toFinset.mpr hvb)
          rw [h1, h2]
          cases B' with
          | nil => cases hub
          | cons a t => rfl

/-- When `repNode blossoms u ≠ repNode blossoms v`, no blossom contains both `u` and `v`, so
`blossomSum blossoms u v = 0`. -/
theorem blossomSum_eq_zero_of_rep_ne {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {u v : ℕ}
    (hne : repNode blossoms u ≠ repNode blossoms v) :
    blossomSum blossoms u v = 0 := by
  unfold blossomSum
  have hfilt : blossoms.filter (fun bz ↦ bz.1.contains u && bz.1.contains v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro bz hbz hboth
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hboth
    obtain ⟨bmax, hbmax, hsub⟩ := exists_outermost_supset hV hbz
    have hu : u ∈ bmax.1 := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hboth.1))
    have hv : v ∈ bmax.1 := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hboth.2))
    exact hne ((repNode_eq_iff hV).mpr (Or.inr ⟨bmax, hbmax, hu, hv⟩))
  rw [hfilt]
  rfl

/-- Fiber characterization: if `r ∈ vTilde` is the head of outermost blossom `(B, z)`, its fiber
is `B`. -/
theorem fiberNodes_eq_blossom {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {B : List ℕ} {z : ℤ}
    (hB : (B, z) ∈ outermostBlossoms blossoms) :
    fiberNodes N blossoms (B.headD 0) = B := by
  have hBmem := (List.mem_filter.mp hB).1
  have hlen := length_pos_of_outermost hV hB
  have hhead_mem : B.headD 0 ∈ B := headD_mem_of_length_pos hlen 0
  apply eq_of_pairwise_lt_toFinset_eq
  · exact (List.pairwise_lt_range).filter _
  · exact (hV.1 (B, z) hBmem).1
  · ext v
    simp only [fiberNodes, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hrep⟩
      have hrep_h : repNode blossoms (B.headD 0) = B.headD 0 :=
        repNode_of_mem_outermost hV hB hhead_mem
      rw [← hrep_h] at hrep
      rcases (repNode_eq_iff hV).mp hrep with rfl | ⟨bz, hbz, hv, hh⟩
      · exact hhead_mem
      · have heq : bz.1 = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (outermost_disjoint hV hbz hB hne)
            (List.mem_toFinset.mpr hh) (List.mem_toFinset.mpr hhead_mem)
        exact heq ▸ hv
    · intro hv
      exact ⟨(hV.1 (B, z) hBmem).2.1 v hv, repNode_of_mem_outermost hV hB hv⟩

/-- Fiber of a singleton vertex not in any blossom is `[r]`. -/
theorem fiberNodes_eq_singleton {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {r : ℕ} (hr : r < N)
    (hnone : outerBlossom blossoms r = none) :
    fiberNodes N blossoms r = [r] := by
  apply eq_of_pairwise_lt_toFinset_eq
  · exact (List.pairwise_lt_range).filter _
  · simp
  · ext v
    simp only [fiberNodes, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_singleton]
    have hrep_r : repNode blossoms r = r := by simp [repNode, hnone]
    constructor
    · rintro ⟨_, hrep⟩
      rw [← hrep_r] at hrep
      rcases (repNode_eq_iff hV).mp hrep with rfl | ⟨bz, hbz, _, hrb⟩
      · rfl
      · exact absurd hrb ((outerBlossom_eq_none_iff hV).mp hnone bz (List.mem_filter.mp hbz).1)
    · rintro rfl
      exact ⟨hr, hrep_r⟩

/-- Every pseudonode `r ∈ vTilde` has an odd-cardinality fiber. -/
theorem odd_length_fiberNodes {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) {r : ℕ} (hr : r ∈ vTilde N blossoms) :
    Odd (fiberNodes N blossoms r).length := by
  obtain ⟨hrN, hrep⟩ := List.mem_filter.mp hr
  have hrlt : r < N := List.mem_range.mp hrN
  have hrep' : repNode blossoms r = r := decide_eq_true_eq.mp hrep
  cases ho : outerBlossom blossoms r with
  | none =>
    rw [fiberNodes_eq_singleton hV hrlt ho]
    exact ⟨0, rfl⟩
  | some B =>
    obtain ⟨z, hB, hrB⟩ := (outerBlossom_eq_some_iff hV).mp ho
    have hhead : B.headD 0 = r := by
      have := repNode_of_mem_outermost hV hB hrB
      omega
    rw [← hhead, fiberNodes_eq_blossom hV hB]
    exact (hV.1 (B, z) (List.mem_filter.mp hB).1).2.2.1

/-- `vTilde N blossoms` has no duplicates. -/
theorem nodup_vTilde (N : ℕ) (blossoms : List (List ℕ × ℤ)) : (vTilde N blossoms).Nodup :=
  (List.nodup_range).filter _

/-- Any laminar family of sets of cardinality `≥ 2` inside a finite set `S` has size at most
`max S.card 1 - 1` (in particular, `≤ S.card`). -/
private theorem card_laminar_finset_le :
    ∀ n (S : Finset ℕ) (F : Finset (Finset ℕ)),
      S.card = n →
      (∀ B ∈ F, B ⊆ S ∧ 2 ≤ B.card) →
      (∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ⊆ B₂ ∨ B₂ ⊆ B₁ ∨ Disjoint B₁ B₂) →
      F.card + 1 ≤ max S.card 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S F hSc hsub hlam
    by_cases hS1 : S.card ≤ 1
    · have hF0 : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro B hB
        have h1 := Finset.card_le_card (hsub B hB).1
        have h2 := (hsub B hB).2
        omega
      rw [hF0]; simp
    · have hSge2 : 2 ≤ S.card := by omega
      let F' : Finset (Finset ℕ) := F.erase S
      let M : Finset (Finset ℕ) := F'.filter fun B ↦ ¬∃ B' ∈ F', B ⊂ B'
      have hM_sub : ∀ A ∈ M, A ⊂ S := fun A hA ↦ by
        obtain ⟨hAF', _⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAne, hAF⟩ := Finset.mem_erase.mp hAF'
        exact Finset.ssubset_iff_subset_ne.mpr ⟨(hsub A hAF).1, hAne⟩
      have hM_disj : (M : Set (Finset ℕ)).PairwiseDisjoint id := by
        intro A hA B hB hne
        obtain ⟨hAF', hAmax⟩ := Finset.mem_filter.mp hA
        obtain ⟨hBF', hBmax⟩ := Finset.mem_filter.mp hB
        rcases hlam A (Finset.mem_of_mem_erase hAF') B (Finset.mem_of_mem_erase hBF') with
          h1 | h2 | h3
        · exact absurd ⟨B, hBF', Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩⟩ hAmax
        · exact absurd ⟨A, hAF', Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne.symm⟩⟩ hBmax
        · exact h3
      have hcover : ∀ B ∈ F', ∃ A ∈ M, B ⊆ A := by
        have haux : ∀ k, ∀ B ∈ F', S.card - B.card ≤ k → ∃ A ∈ M, B ⊆ A := by
          intro k
          induction k with
          | zero =>
            intro B hB hk
            have hlt := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr
                ⟨(hsub B (Finset.mem_of_mem_erase hB)).1, (Finset.mem_erase.mp hB).1⟩)
            omega
          | succ k ihk =>
            intro B hB hk
            by_cases hBm : B ∈ M
            · exact ⟨B, hBm, Finset.Subset.rfl⟩
            · simp only [M, Finset.mem_filter, hB, true_and, not_not] at hBm
              obtain ⟨B', hB', hss⟩ := hBm
              have hlt := Finset.card_lt_card hss
              obtain ⟨A, hA, hsubA⟩ := ihk B' hB' (by omega)
              exact ⟨A, hA, hss.subset.trans hsubA⟩
        intro B hB
        exact haux S.card B hB (Nat.sub_le _ _)
      let part (A : Finset ℕ) : Finset (Finset ℕ) := F'.filter fun B ↦ B ⊆ A
      have hpart_le : ∀ A ∈ M, (part A).card + 1 ≤ A.card := fun A hA ↦ by
        have hAlt : A.card < n := hSc ▸ Finset.card_lt_card (hM_sub A hA)
        have hAge2 : 2 ≤ A.card :=
          (hsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).2
        have hIH := ih A.card hAlt A (part A) rfl
          (fun B hB ↦ ⟨(Finset.mem_filter.mp hB).2,
            (hsub B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1)).2⟩)
          (fun B₁ hB₁ B₂ hB₂ ↦ hlam B₁
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB₁).1)
            B₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB₂).1))
        omega
      have hF'_sub : F' ⊆ M.biUnion part := fun B hB ↦ by
        obtain ⟨A, hA, hBA⟩ := hcover B hB
        exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨hB, hBA⟩⟩
      have hF'_card : F'.card ≤ ∑ A ∈ M, (part A).card :=
        (Finset.card_le_card hF'_sub).trans Finset.card_biUnion_le
      have hsum_M : ∑ A ∈ M, A.card ≤ S.card := by
        have hbi : (M.biUnion id).card = ∑ A ∈ M, A.card := Finset.card_biUnion hM_disj
        rw [← hbi]
        refine Finset.card_le_card (Finset.biUnion_subset.mpr fun A hA ↦ (hM_sub A hA).subset)
      have hsum_part : (∑ A ∈ M, (part A).card) + M.card ≤ S.card := by
        have h1 : (∑ A ∈ M, ((part A).card + 1)) ≤ ∑ A ∈ M, A.card :=
          Finset.sum_le_sum hpart_le
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
        exact h1.trans hsum_M
      by_cases hSin : S ∈ F
      · have hFcard : F.card = F'.card + 1 := (Finset.card_erase_add_one hSin).symm
        by_cases hM0 : M.card = 0
        · have hF'0 : F' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro B hB
            obtain ⟨A, hA, _⟩ := hcover B hB
            have := Finset.card_pos.mpr ⟨A, hA⟩
            omega
          rw [hFcard, hF'0]; simp; omega
        · by_cases hM1 : M.card = 1
          · obtain ⟨A, hAM⟩ := Finset.card_eq_one.mp hM1
            have hAin : A ∈ M := hAM ▸ Finset.mem_singleton_self A
            have hAlt : A.card < S.card := Finset.card_lt_card (hM_sub A hAin)
            have h1 := hpart_le A hAin
            rw [hAM, Finset.sum_singleton] at hF'_card
            omega
          · have hMge2 : 2 ≤ M.card := by omega
            omega
      · have hF'eq : F' = F := Finset.erase_eq_of_notMem hSin
        rw [hF'eq] at hF'_card
        by_cases hM0 : M.card = 0
        · have hF0 : F = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro B hB
            obtain ⟨A, hA, _⟩ := hcover B (hF'eq.symm ▸ hB)
            have := Finset.card_pos.mpr ⟨A, hA⟩
            omega
          rw [hF0]; simp
        · omega

/-- Every valid laminar blossom family on `{0, ..., N - 1}` has at most `N` blossoms. -/
theorem length_blossoms_le {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) : blossoms.length ≤ N := by
  let F : Finset (Finset ℕ) := (blossoms.map fun bz ↦ bz.1.toFinset).toFinset
  have hnodup : (blossoms.map fun bz ↦ bz.1.toFinset).Nodup := by
    rw [show (blossoms.map fun bz ↦ bz.1.toFinset) =
        (blossoms.map Prod.fst).map List.toFinset by rw [List.map_map]; rfl]
    refine hV.2.1.map_on ?_
    intro B₁ hB₁ B₂ hB₂ hEq
    obtain ⟨bz₁, hbz₁, rfl⟩ := List.mem_map.mp hB₁
    obtain ⟨bz₂, hbz₂, rfl⟩ := List.mem_map.mp hB₂
    exact eq_of_pairwise_lt_toFinset_eq (hV.1 bz₁ hbz₁).1 (hV.1 bz₂ hbz₂).1 hEq
  have hFcard : F.card = blossoms.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  have hle := card_laminar_finset_le N (Finset.range N) F (Finset.card_range N)
    (fun S hS ↦ by
      obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      have hnod := pairwise_lt_nodup (hV.1 bz hbz).1
      refine ⟨fun x hx ↦ Finset.mem_range.mpr ((hV.1 bz hbz).2.1 x (List.mem_toFinset.mp hx)), ?_⟩
      rw [List.toFinset_card_of_nodup hnod]
      have h3 : 3 ≤ bz.1.length := (hV.1 bz hbz).2.2.2.1; omega)
    (fun S₁ hS₁ S₂ hS₂ ↦ by
      obtain ⟨bz₁, hbz₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS₁)
      obtain ⟨bz₂, hbz₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS₂)
      exact hV.2.2 bz₁ hbz₁ bz₂ hbz₂)
  rw [hFcard, Finset.card_range] at hle
  by_cases hN : N = 0
  · subst hN
    cases blossoms with
    | nil => simp
    | cons bz _ =>
      have h3 : 3 ≤ bz.1.length := (hV.1 bz (List.mem_cons_self ..)).2.2.2.1
      have hhead := headD_mem_of_length_pos (by omega : 0 < bz.1.length) 0
      exact absurd ((hV.1 bz (List.mem_cons_self ..)).2.1 _ hhead) (Nat.not_lt_zero _)
  · omega

/-! ### Weak Duality and Complementary Slackness -/

private theorem even_inBlossom_card {G : WeightedGraph} (hG : G.IsValid)
    (M : GraphPM (G.toSimpleGraph hG)) (B : List ℕ) :
    Even (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B ∧ (M.partner u).1 ∈ B).card := by
  let S : Finset (Fin G.numVerts) :=
    Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B ∧ (M.partner u).1 ∈ B
  let H := G.toSimpleGraph hG
  let m : Fin G.numVerts → Option (Fin G.numVerts) :=
    fun u ↦ if u ∈ S then some (M.partner u) else none
  have hm : H.IsMatchOn S m := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [m] at huv
      split_ifs at huv with hu
      cases huv
      have hpS : M.partner u ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, M.involutive u] at hu ⊢
        exact ⟨hu.2, hu.1⟩
      exact ⟨hu, hpS, M.adj_partner u⟩
    · simp only [m] at huv ⊢
      split_ifs at huv with hu
      cases huv
      have hpS : M.partner u ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, M.involutive u] at hu ⊢
        exact ⟨hu.2, hu.1⟩
      simp [hpS, M.involutive u]
  have hcard : matchedOn S m = S.card := by
    rw [matchedOn_def]
    have hfilt : S.filter (fun u ↦ (m u).isSome) = S := by
      ext u; simp [m]
    rw [hfilt]
  exact hcard ▸ even_matchedOn hm

private theorem card_inBlossom_le {G : WeightedGraph} (hG : G.IsValid)
    (M : GraphPM (G.toSimpleGraph hG)) {B : List ℕ}
    (hB_nodup : B.Nodup) (hB_lt : ∀ v ∈ B, v < G.numVerts) (hB_odd : Odd B.length) :
    (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B ∧ (M.partner u).1 ∈ B).card ≤
      2 * (B.length / 2) := by
  have heven := even_inBlossom_card hG M B
  have hBcard : (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B).card = B.length := by
    rw [← List.toFinset_card_of_nodup hB_nodup]
    refine Finset.card_bij (fun (u : Fin G.numVerts) _ ↦ u.1) ?_ ?_ ?_
    · intro u hu; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h; exact Fin.ext h
    · intro x hx
      have hxB := List.mem_toFinset.mp hx
      exact ⟨⟨x, hB_lt x hxB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, rfl⟩
  have hle : (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B ∧ (M.partner u).1 ∈ B).card ≤
      B.length := by
    rw [← hBcard]
    exact Finset.card_le_card fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  obtain ⟨r, hr⟩ := heven
  obtain ⟨q, hq⟩ := hB_odd
  omega

private theorem sum_getD_eq_list_sum (y : List ℤ) :
    ∑ u : Fin y.length, y.getD u.1 0 = y.sum := by
  have h : (∑ u : Fin y.length, y.getD u.1 0) =
      ∑ u : Fin y.length, y[u.1] :=
    Finset.sum_congr rfl fun u _ ↦ List.getD_eq_getElem y 0 u.2
  rw [h, Fin.sum_univ_getElem]

private theorem sum_blossomSum_eq {G : WeightedGraph} (hG : G.IsValid)
    (M : GraphPM (G.toSimpleGraph hG)) (blossoms : List (List ℕ × ℤ)) :
    ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1 =
      (blossoms.map fun bz ↦
        ((Finset.univ.filter fun u : Fin G.numVerts ↦
          u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card : ℤ) * bz.2).sum := by
  induction blossoms with
  | nil => simp [blossomSum]
  | cons bz bs ih =>
    have hstep : ∀ u : Fin G.numVerts,
        blossomSum (bz :: bs) u.1 (M.partner u).1 =
          (if u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1 then bz.2 else 0) +
            blossomSum bs u.1 (M.partner u).1 := fun u ↦ by
      unfold blossomSum
      simp only [List.filter_cons]
      by_cases h : u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1
      · have hb : (bz.1.contains u.1 && bz.1.contains (M.partner u).1) = true := by
          simp [h]
        rw [hb]; simp [h]
      · have hb : (bz.1.contains u.1 && bz.1.contains (M.partner u).1) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h1 : u.1 ∈ bz.1
          · exact Or.inr (Bool.eq_false_iff.mpr fun h2 ↦
              h ⟨h1, List.contains_iff_mem.mp h2⟩)
          · exact Or.inl (Bool.eq_false_iff.mpr fun h2 ↦
              h1 (List.contains_iff_mem.mp h2))
        rw [hb]; simp [h]
    simp_rw [hstep, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Weak LP Duality**: for any valid dual `(y, blossoms)` and any perfect matching `M` of `G`,
`dualObj y blossoms ≤ 2 * M.weight`. -/
theorem dualObj_le_two_mul_weight {G : WeightedGraph} (hG : G.IsValid)
    {y : List ℤ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid G.numVerts blossoms)
    (hF : DualFeasible G y blossoms)
    (M : GraphPM (G.toSimpleGraph hG)) :
    dualObj y blossoms ≤ (2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) := by
  have h4 : (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) =
      ∑ u : Fin G.numVerts, (2 * G.edgeWeight u (M.partner u) : ℤ) := by
    have h2 := M.two_nsmul_weight G.edgeWeight (G.edgeWeight_symm hG)
    rw [two_nsmul, ← two_mul] at h2
    have hcast : (2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) =
        ∑ u : Fin G.numVerts, (G.edgeWeight u (M.partner u) : ℤ) := by
      exact_mod_cast h2
    rw [show (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) =
        2 * (2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) by ring,
      hcast, Finset.mul_sum]
  have hsum_y : ∑ u : Fin G.numVerts, y.getD u.1 0 = y.sum := by
    have hlen := hF.1
    rw [← sum_getD_eq_list_sum y]
    exact Fintype.sum_equiv (finCongr hlen.symm) _ _ fun _ ↦ rfl
  have hsum_yp : ∑ u : Fin G.numVerts, y.getD (M.partner u).1 0 = y.sum := by
    rw [← hsum_y]
    exact Fintype.sum_bijective M.partner M.partner_bijective _ _ fun _ ↦ rfl
  have hfe : ∀ u : Fin G.numVerts,
      y.getD u.1 0 + y.getD (M.partner u).1 0 - blossomSum blossoms u.1 (M.partner u).1 ≤
        (2 * G.edgeWeight u (M.partner u) : ℤ) := fun u ↦ by
    have hadj : (G.wEdge u.1 (M.partner u).1).isSome = true := M.adj_partner u
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hadj
    have hfe' := hF.2 u.1 (M.partner u).1 w hw
    rw [WeightedGraph.edgeWeight_of_wEdge_eq_some hw]
    exact hfe'
  have hsum_le :
      2 * y.sum - ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1 ≤
        (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) := by
    calc 2 * y.sum - ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1
        = ∑ u : Fin G.numVerts, (y.getD u.1 0 + y.getD (M.partner u).1 0 -
            blossomSum blossoms u.1 (M.partner u).1) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_y, hsum_yp]; ring
      _ ≤ ∑ u : Fin G.numVerts, (2 * G.edgeWeight u (M.partner u) : ℤ) :=
          Finset.sum_le_sum fun u _ ↦ hfe u
      _ = (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) := h4.symm
  have hblos_le :
      ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1 ≤
        2 * (blossoms.map fun bz ↦ ((bz.1.length / 2 : ℕ) : ℤ) * bz.2).sum := by
    rw [sum_blossomSum_eq hG M blossoms]
    have h2 : ∀ l : List (List ℕ × ℤ),
        (∀ bz ∈ l, bz.1.Pairwise (· < ·) ∧ (∀ v ∈ bz.1, v < G.numVerts) ∧
          Odd bz.1.length ∧ 0 ≤ bz.2) →
        (l.map fun bz ↦
          ((Finset.univ.filter fun u : Fin G.numVerts ↦
            u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card : ℤ) * bz.2).sum ≤
        2 * (l.map fun bz ↦ ((bz.1.length / 2 : ℕ) : ℤ) * bz.2).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons bz bs ih =>
        have hbz := hl bz (List.mem_cons_self ..)
        have hcard := card_inBlossom_le hG M (pairwise_lt_nodup hbz.1) hbz.2.1 hbz.2.2.1
        have hcardZ : ((Finset.univ.filter fun u : Fin G.numVerts ↦
            u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card : ℤ) ≤ 2 * (bz.1.length / 2 : ℕ) := by
          exact_mod_cast hcard
        have hterm : ((Finset.univ.filter fun u : Fin G.numVerts ↦
            u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card : ℤ) * bz.2 ≤
            2 * (((bz.1.length / 2 : ℕ) : ℤ) * bz.2) := by
          calc _ ≤ (2 * ((bz.1.length / 2 : ℕ) : ℤ)) * bz.2 :=
                mul_le_mul_of_nonneg_right hcardZ hbz.2.2.2
            _ = 2 * (((bz.1.length / 2 : ℕ) : ℤ) * bz.2) := by ring
        have hrest := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
        simp only [List.map_cons, List.sum_cons, mul_add]
        omega
    exact h2 blossoms fun bz hbz ↦
      ⟨(hV.1 bz hbz).1, (hV.1 bz hbz).2.1, (hV.1 bz hbz).2.2.1, (hV.1 bz hbz).2.2.2.2.1⟩
  unfold dualObj
  omega

/-- **Complementary Slackness**: if every edge of `M` is tight and every blossom `B` has a unique
boundary vertex leaving `B`, then `M` achieves `dualObj y blossoms = 2 * M.weight`, proving `M` is
a minimum-weight perfect matching. -/
theorem dualObj_eq_two_mul_weight {G : WeightedGraph} (hG : G.IsValid)
    {y : List ℤ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid G.numVerts blossoms)
    (hF : DualFeasible G y blossoms)
    (M : GraphPM (G.toSimpleGraph hG))
    (htight : ∀ u : Fin G.numVerts,
      isTightEdge G y blossoms u.1 (M.partner u).1 = true)
    (hsat : ∀ bz ∈ blossoms,
      (Finset.univ.filter fun u : Fin G.numVerts ↦
        u.1 ∈ bz.1 ∧ (M.partner u).1 ∉ bz.1).card = 1) :
    dualObj y blossoms = (2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) := by
  have h4 : (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) =
      ∑ u : Fin G.numVerts, (2 * G.edgeWeight u (M.partner u) : ℤ) := by
    have h2 := M.two_nsmul_weight G.edgeWeight (G.edgeWeight_symm hG)
    rw [two_nsmul, ← two_mul] at h2
    have hcast : (2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) =
        ∑ u : Fin G.numVerts, (G.edgeWeight u (M.partner u) : ℤ) := by
      exact_mod_cast h2
    rw [show (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) =
        2 * (2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) by ring,
      hcast, Finset.mul_sum]
  have hsum_y : ∑ u : Fin G.numVerts, y.getD u.1 0 = y.sum := by
    rw [← sum_getD_eq_list_sum y]
    exact Fintype.sum_equiv (finCongr hF.1.symm) _ _ fun _ ↦ rfl
  have hsum_yp : ∑ u : Fin G.numVerts, y.getD (M.partner u).1 0 = y.sum := by
    rw [← hsum_y]
    exact Fintype.sum_bijective M.partner M.partner_bijective _ _ fun _ ↦ rfl
  have hfe : ∀ u : Fin G.numVerts,
      y.getD u.1 0 + y.getD (M.partner u).1 0 - blossomSum blossoms u.1 (M.partner u).1 =
        (2 * G.edgeWeight u (M.partner u) : ℤ) := fun u ↦ by
    have ht := htight u
    unfold isTightEdge at ht
    cases hw : G.wEdge u.1 (M.partner u).1 with
    | none => rw [hw] at ht; cases ht
    | some w =>
      rw [hw] at ht
      rw [WeightedGraph.edgeWeight_of_wEdge_eq_some hw]
      exact decide_eq_true_eq.mp ht
  have hsum_eq :
      2 * y.sum - ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1 =
        (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) := by
    calc 2 * y.sum - ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1
        = ∑ u : Fin G.numVerts, (y.getD u.1 0 + y.getD (M.partner u).1 0 -
            blossomSum blossoms u.1 (M.partner u).1) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_y, hsum_yp]; ring
      _ = ∑ u : Fin G.numVerts, (2 * G.edgeWeight u (M.partner u) : ℤ) :=
          Finset.sum_congr rfl fun u _ ↦ hfe u
      _ = (4 * M.weight G.edgeWeight (G.edgeWeight_symm hG) : ℤ) := h4.symm
  have hblos_eq :
      ∑ u : Fin G.numVerts, blossomSum blossoms u.1 (M.partner u).1 =
        2 * (blossoms.map fun bz ↦ ((bz.1.length / 2 : ℕ) : ℤ) * bz.2).sum := by
    rw [sum_blossomSum_eq hG M blossoms]
    have h2 : ∀ l : List (List ℕ × ℤ),
        (∀ bz ∈ l, bz.1.Pairwise (· < ·) ∧ (∀ v ∈ bz.1, v < G.numVerts) ∧ Odd bz.1.length ∧
          (Finset.univ.filter fun u : Fin G.numVerts ↦
            u.1 ∈ bz.1 ∧ (M.partner u).1 ∉ bz.1).card = 1) →
        (l.map fun bz ↦
          ((Finset.univ.filter fun u : Fin G.numVerts ↦
            u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card : ℤ) * bz.2).sum =
        2 * (l.map fun bz ↦ ((bz.1.length / 2 : ℕ) : ℤ) * bz.2).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons bz bs ih =>
        have hbz := hl bz (List.mem_cons_self ..)
        have hBcard : (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ bz.1).card =
            bz.1.length := by
          rw [← List.toFinset_card_of_nodup (pairwise_lt_nodup hbz.1)]
          refine Finset.card_bij (fun (u : Fin G.numVerts) _ ↦ u.1) ?_ ?_ ?_
          · intro u hu; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro x hx
            have hxB := List.mem_toFinset.mp hx
            exact ⟨⟨x, hbz.2.1 x hxB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, rfl⟩
        have hsplit :
            (Finset.univ.filter fun u : Fin G.numVerts ↦
              u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card +
            (Finset.univ.filter fun u : Fin G.numVerts ↦
              u.1 ∈ bz.1 ∧ (M.partner u).1 ∉ bz.1).card = bz.1.length := by
          rw [← hBcard, ← Finset.card_union_of_disjoint]
          · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]; tauto
          · rw [Finset.disjoint_filter]; intro u _ h1 h2; exact h2.2 h1.2
        obtain ⟨q, hq⟩ := hbz.2.2.1
        have hcard : (Finset.univ.filter fun u : Fin G.numVerts ↦
            u.1 ∈ bz.1 ∧ (M.partner u).1 ∈ bz.1).card = 2 * (bz.1.length / 2) := by
          have := hbz.2.2.2; omega
        have hterm : ((2 * (bz.1.length / 2) : ℕ) : ℤ) * bz.2 =
            2 * (((bz.1.length / 2 : ℕ) : ℤ) * bz.2) := by
          push_cast; ring
        have hrest := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
        simp only [List.map_cons, List.sum_cons, hcard, hterm, hrest, mul_add]
    exact h2 blossoms fun bz hbz ↦
      ⟨(hV.1 bz hbz).1, (hV.1 bz hbz).2.1, (hV.1 bz hbz).2.2.1, hsat bz hbz⟩
  unfold dualObj
  omega

/-! ### Semantic API Lemmas -/

theorem outermostBlossoms_nil : outermostBlossoms [] = [] := rfl

theorem mem_outermostBlossoms_iff {bl : List (List ℕ × ℤ)} {bz : List ℕ × ℤ} :
    bz ∈ outermostBlossoms bl ↔ bz ∈ bl ∧ ∀ bz' ∈ bl, isProperSubList bz.1 bz'.1 = false := by
  simp only [outermostBlossoms, List.mem_filter, Bool.not_eq_true', List.any_eq_false,
    Bool.not_eq_true]

theorem outerBlossom_nil (v : ℕ) : outerBlossom [] v = none := rfl

theorem repNode_nil (v : ℕ) : repNode [] v = v := rfl

theorem repNode_eq_of_outerBlossom_some {bl : List (List ℕ × ℤ)} {v : ℕ} {B : List ℕ}
    (h : outerBlossom bl v = some B) : repNode bl v = B.headD v := by
  unfold repNode; rw [h]

theorem repNode_eq_of_outerBlossom_none {bl : List (List ℕ × ℤ)} {v : ℕ}
    (h : outerBlossom bl v = none) : repNode bl v = v := by
  unfold repNode; rw [h]

theorem repNode_eq_of_outerBlossom_eq {bl₁ bl₂ : List (List ℕ × ℤ)} {v : ℕ}
    (h : outerBlossom bl₁ v = outerBlossom bl₂ v) : repNode bl₁ v = repNode bl₂ v := by
  unfold repNode; rw [h]

theorem mem_vTilde_iff {N : ℕ} {bl : List (List ℕ × ℤ)} {r : ℕ} :
    r ∈ vTilde N bl ↔ r < N ∧ repNode bl r = r := by
  simp only [vTilde, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem mem_fiberNodes_iff {N : ℕ} {bl : List (List ℕ × ℤ)} {r v : ℕ} :
    v ∈ fiberNodes N bl r ↔ v < N ∧ repNode bl v = r := by
  simp only [fiberNodes, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem nodup_fiberNodes (N : ℕ) (bl : List (List ℕ × ℤ)) (r : ℕ) :
    (fiberNodes N bl r).Nodup :=
  (List.nodup_range).filter _

theorem fiberNodes_congr {N : ℕ} {bl₁ bl₂ : List (List ℕ × ℤ)} {r : ℕ}
    (h : ∀ v < N, repNode bl₁ v = repNode bl₂ v) :
    fiberNodes N bl₁ r = fiberNodes N bl₂ r := by
  unfold fiberNodes
  exact List.filter_congr fun v hv ↦ by rw [h v (List.mem_range.mp hv)]

theorem fiberNodes_congr_iff {N : ℕ} {bl₁ bl₂ : List (List ℕ × ℤ)} {r : ℕ}
    (h : ∀ v < N, repNode bl₁ v = r ↔ repNode bl₂ v = r) :
    fiberNodes N bl₁ r = fiberNodes N bl₂ r := by
  unfold fiberNodes
  exact List.filter_congr fun v hv ↦ by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact h v (List.mem_range.mp hv)

theorem blossomSum_nil (u v : ℕ) : blossomSum [] u v = 0 := rfl

theorem blossomSum_cons (bz : List ℕ × ℤ) (bl : List (List ℕ × ℤ)) (u v : ℕ) :
    blossomSum (bz :: bl) u v =
      (if bz.1.contains u && bz.1.contains v then bz.2 else 0) + blossomSum bl u v := by
  unfold blossomSum
  simp only [List.filter_cons]
  split_ifs <;> simp

theorem blossomSum_comm (bl : List (List ℕ × ℤ)) (u v : ℕ) :
    blossomSum bl u v = blossomSum bl v u := by
  unfold blossomSum
  congr 2
  exact List.filter_congr fun _ _ ↦ Bool.and_comm _ _

theorem even_blossomSum_of_all {bl : List (List ℕ × ℤ)}
    (h : ∀ bz ∈ bl, Even bz.2) (u v : ℕ) : Even (blossomSum bl u v) := by
  induction bl with
  | nil => exact ⟨0, rfl⟩
  | cons bz bs ih =>
    rw [blossomSum_cons]
    have h1 : Even (if bz.1.contains u && bz.1.contains v then bz.2 else 0) := by
      split_ifs
      · exact h bz (List.mem_cons_self ..)
      · exact ⟨0, rfl⟩
    exact h1.add (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

theorem blossomSum_filter_eq_of_zero {bl : List (List ℕ × ℤ)} (p : List ℕ × ℤ → Bool)
    (h0 : ∀ bz ∈ bl, p bz = false → bz.2 = 0) (u v : ℕ) :
    blossomSum (bl.filter p) u v = blossomSum bl u v := by
  induction bl with
  | nil => rfl
  | cons bz bs ih =>
    have ih' := ih fun b hb ↦ h0 b (List.mem_cons_of_mem _ hb)
    simp only [List.filter_cons]
    cases hp : p bz with
    | true =>
      simp only [↓reduceIte, blossomSum_cons, ih']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, blossomSum_cons, h0 bz (List.mem_cons_self ..) hp,
        ite_self, zero_add, ih']

theorem isTightEdge_eq_of_wEdge_none {G : WeightedGraph} {y : List ℤ} {bl : List (List ℕ × ℤ)}
    {u v : ℕ} (hw : G.wEdge u v = none) : isTightEdge G y bl u v = false := by
  unfold isTightEdge; rw [hw]

theorem isTightEdge_eq_of_wEdge_some {G : WeightedGraph} {y : List ℤ} {bl : List (List ℕ × ℤ)}
    {u v w : ℕ} (hw : G.wEdge u v = some w) :
    isTightEdge G y bl u v =
      decide (y.getD u 0 + y.getD v 0 - blossomSum bl u v = (2 * w : ℤ)) := by
  unfold isTightEdge; rw [hw]

theorem isTightEdge_eq_true_iff {G : WeightedGraph} {y : List ℤ} {bl : List (List ℕ × ℤ)}
    {u v : ℕ} :
    isTightEdge G y bl u v = true ↔
      ∃ w, G.wEdge u v = some w ∧
        y.getD u 0 + y.getD v 0 - blossomSum bl u v = (2 * w : ℤ) := by
  unfold isTightEdge
  cases hw : G.wEdge u v with
  | none => simp
  | some w => simp [decide_eq_true_eq]

theorem isTightEdge_congr {G : WeightedGraph} {y₁ y₂ : List ℤ} {bl₁ bl₂ : List (List ℕ × ℤ)}
    {u v : ℕ} (hyu : y₁.getD u 0 = y₂.getD u 0) (hyv : y₁.getD v 0 = y₂.getD v 0)
    (hb : blossomSum bl₁ u v = blossomSum bl₂ u v) :
    isTightEdge G y₁ bl₁ u v = isTightEdge G y₂ bl₂ u v := by
  unfold isTightEdge
  cases G.wEdge u v with
  | none => rfl
  | some w => rw [hyu, hyv, hb]

theorem contractedTightGraph_vertices (G : WeightedGraph) (y : List ℤ)
    (bl : List (List ℕ × ℤ)) :
    (contractedTightGraph G y bl).vertices = vTilde G.numVerts bl := rfl

theorem mem_contractedTightGraph_vertices_iff {G : WeightedGraph} {y : List ℤ}
    {bl : List (List ℕ × ℤ)} {r : ℕ} :
    r ∈ (contractedTightGraph G y bl).vertices ↔ r < G.numVerts ∧ repNode bl r = r :=
  mem_vTilde_iff

theorem mem_contractedTightGraph_edges_iff {G : WeightedGraph} {y : List ℤ}
    {bl : List (List ℕ × ℤ)} {e : ℕ × ℕ} :
    e ∈ (contractedTightGraph G y bl).edges ↔
      ∃ u < G.numVerts, ∃ v < G.numVerts,
        repNode bl u ≠ repNode bl v ∧ isTightEdge G y bl u v = true ∧
        (repNode bl u, repNode bl v) = e := by
  simp only [contractedTightGraph, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hne, ht⟩, he⟩
    exact ⟨u, hu, v, hv, hne, ht, he⟩
  · rintro ⟨u, hu, v, hv, hne, ht, he⟩
    exact ⟨u, hu, v, ⟨hv, hne, ht⟩, he⟩

end Papers.arxiv_2208_06847
