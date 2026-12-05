module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.List.Single
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2211_01776.SymmetrySpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# `𝔽₂` Linear Algebra (Zassenhaus & Affine Coset Intersection)

Provides executable `𝔽₂` linear algebra subroutines and their exactness proofs against Mathlib's
`Submodule (ZMod 2) (Fin n → ZMod 2)` for Section 4 of Hans Zantema, *"Complexity of Simon's
problem in classical sense"* (`arXiv:2211.01776`):

* Computing a basis of the intersection `V ∩ W` of two subspaces given by bases (Zassenhaus
  algorithm, `simonarx.tex:299-300`),
* Testing non-emptiness and computing a witness of the affine coset intersection
  `(s₁ + V) ∩ (s₂ + W)` (`simonarx.tex:301-302`),
* Restricting a subspace basis to a coordinate hyperplane `{s | s_i = 0}`.

Polynomial-time (`ComputableInPolyTime`) certificates for these routines live in
`Papers.arxiv_2211_01776.GF2PolyTime`.

## Main definitions

* `Papers.arxiv_2211_01776.listToZMod2`: fixed-width view of a `List Bool` in `Fin n → ZMod 2`.
* `Papers.arxiv_2211_01776.listSpan`: `ZMod 2`-subspace spanned by a list of bit vectors.
* `Papers.arxiv_2211_01776.IsListBasis`: predicate that a list of length-`n` bit vectors is a
  linearly independent basis of a `ZMod 2`-subspace `V`.
* `Papers.arxiv_2211_01776.coordZeroSubspace`: coordinate hyperplane `{s | s i = 0}`.
* `Papers.arxiv_2211_01776.zassenhausReduce`: unified `𝔽₂` echelon reduction on pairs `(u, c)`.
* `Papers.arxiv_2211_01776.gf2InterBasis`: Zassenhaus subspace intersection basis.
* `Papers.arxiv_2211_01776.gf2AffineInter`: affine coset intersection witness.
* `Papers.arxiv_2211_01776.gf2RestrictZero`: basis of `V ∩ {s | s_i = 0}`.

## Main results

* `Papers.arxiv_2211_01776.gf2InterBasis_isListBasis`: `gf2InterBasis n b₁ b₂` is a basis of
  `listSpan n b₁ ⊓ listSpan n b₂`.
* `Papers.arxiv_2211_01776.gf2AffineInter_spec`: `gf2AffineInter` finds a witness in
  `(s₁ + V) ∩ (s₂ + W)` iff the intersection is nonempty.
* `Papers.arxiv_2211_01776.gf2RestrictZero_isListBasis`: `gf2RestrictZero` is a basis of
  `listSpan n b ⊓ coordZeroSubspace i`.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib Cslib.BitString

/-! ### Fixed-width `List Bool` ↔ `Fin n → ZMod 2` bridge -/

/-- Interpret a `List Bool` as an element of `Fin n → ZMod 2`, reading missing bits as `0`. -/
@[expose] def listToZMod2 (n : ℕ) (v : List Bool) : Fin n → ZMod 2 :=
  bitStringToZMod2 (BitString.ofList n v)

/-- The `ZMod 2`-subspace of `Fin n → ZMod 2` spanned by a list of bit vectors. -/
@[expose] def listSpan (n : ℕ) (rows : List (List Bool)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin rows.length => listToZMod2 n rows[i])

/-- Predicate stating that `rows` is a list of length-`n` bit vectors forming a linearly
independent basis of the `ZMod 2`-subspace `V`. -/
@[expose] def IsListBasis (n : ℕ) (rows : List (List Bool))
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  (∀ v ∈ rows, v.length = n) ∧
    LinearIndependent (ZMod 2) (fun i : Fin rows.length => listToZMod2 n rows[i]) ∧
    listSpan n rows = V

/-- The coordinate hyperplane `{s : Fin n → ZMod 2 | s i = 0}` as a `ZMod 2`-subspace. -/
@[expose] def coordZeroSubspace {n : ℕ} (i : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin n => ZMod 2) i)

/-- Membership characterization for `coordZeroSubspace`. -/
theorem mem_coordZeroSubspace_iff {n : ℕ} (i : Fin n) (s : Fin n → ZMod 2) :
    s ∈ coordZeroSubspace i ↔ s i = 0 :=
  Iff.rfl

@[simp]
theorem listToZMod2_apply (n : ℕ) (v : List Bool) (i : Fin n) :
    listToZMod2 n v i = boolToZMod2 (v.getD i.val false) := by
  simp [listToZMod2, BitString.ofList, List.getD_eq_getElem?_getD]

@[simp]
theorem listToZMod2_replicate_false (n : ℕ) :
    listToZMod2 n (List.replicate n false) = 0 := by
  ext i
  simp [listToZMod2_apply, List.getD_eq_getElem?_getD, i.isLt]

theorem listToZMod2_listXor_pair (n : ℕ) (u v : List Bool) :
    listToZMod2 n (BitString.listXor n [u, v]) = listToZMod2 n u + listToZMod2 n v := by
  ext i
  simp only [listToZMod2, BitString.ofList_listXor_pair, map_add]

theorem listToZMod2_listSingle {n : ℕ} (i : Fin n) :
    listToZMod2 n (BitString.listSingle n i.val) = Pi.single i (1 : ZMod 2) := by
  ext j
  simp only [listToZMod2_apply, Pi.single_apply]
  rw [BitString.listSingle_eq_ofFn_single i]
  by_cases hji : j = i
  · subst hji; simp [j.isLt]
  · simp [hji, j.isLt, Bool.zero_eq_false]

theorem listToZMod2_eq_zero_iff (n : ℕ) (u : List Bool) :
    listToZMod2 n u = 0 ↔ ∀ i < n, u.getD i false = false := by
  constructor
  · intro h i hi
    have h1 := congrFun h ⟨i, hi⟩
    simp only [listToZMod2_apply, Pi.zero_apply] at h1
    cases hb : u.getD i false
    · rfl
    · rw [hb] at h1; exact absurd h1 (by decide)
  · intro h
    ext i
    rw [listToZMod2_apply, h i.val i.isLt]
    rfl

theorem mem_listSpan_iff {n : ℕ} {rows : List (List Bool)} {x : Fin n → ZMod 2} :
    x ∈ listSpan n rows ↔
      ∃ coeffs : Fin rows.length → ZMod 2,
        x = ∑ i : Fin rows.length, coeffs i • listToZMod2 n rows[i] := by
  rw [listSpan, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ => eq_comm

theorem listToZMod2_mem_listSpan_of_mem {n : ℕ} {rows : List (List Bool)} {v : List Bool}
    (hv : v ∈ rows) : listToZMod2 n v ∈ listSpan n rows := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

@[simp]
theorem listSpan_nil (n : ℕ) : listSpan n [] = ⊥ := by
  rw [listSpan]
  simp

theorem listSpan_le_iff {n : ℕ} {rows : List (List Bool)}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    listSpan n rows ≤ V ↔ ∀ i : Fin rows.length, listToZMod2 n rows[i] ∈ V := by
  rw [listSpan, Submodule.span_le]
  exact Set.range_subset_iff

theorem listSpan_append (n : ℕ) (r₁ r₂ : List (List Bool)) :
    listSpan n (r₁ ++ r₂) = listSpan n r₁ ⊔ listSpan n r₂ := by
  apply le_antisymm
  · rw [listSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change listToZMod2 n (r₁ ++ r₂)[i.val] ∈ _
    rcases lt_or_ge i.val r₁.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      exact Submodule.mem_sup_left (listToZMod2_mem_listSpan_of_mem (List.getElem_mem hlt))
    · rw [List.getElem_append_right hge]
      exact Submodule.mem_sup_right (listToZMod2_mem_listSpan_of_mem (List.getElem_mem _))
  · refine sup_le ?_ ?_
    · rw [listSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact listToZMod2_mem_listSpan_of_mem (List.mem_append_left _ (List.getElem_mem _))
    · rw [listSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact listToZMod2_mem_listSpan_of_mem (List.mem_append_right _ (List.getElem_mem _))

/-- Standard basis `listSingles n` spans `⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)`. -/
theorem listSpan_listSingles (n : ℕ) : listSpan n (BitString.listSingles n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [← listToZMod2_listSingle i]
  apply listToZMod2_mem_listSpan_of_mem
  unfold BitString.listSingles
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

/-- `listSingles n` is an `IsListBasis` for `⊤`. -/
theorem isListBasis_listSingles (n : ℕ) :
    IsListBasis n (BitString.listSingles n) ⊤ := by
  refine ⟨?_, ?_, listSpan_listSingles n⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp [BitString.listSingle]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i.val < n := by simpa [BitString.listSingles] using i.isLt
    have hcoord := congrFun hg ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    have hsum : ∑ j : Fin (BitString.listSingles n).length,
        g j * listToZMod2 n (BitString.listSingles n)[j] ⟨i.val, hi⟩ = g i := by
      rw [Finset.sum_eq_single i]
      · have hj : (BitString.listSingles n)[i.val] = BitString.listSingle n i.val := by
          simp [BitString.listSingles]
        change g i * listToZMod2 n (BitString.listSingles n)[i.val] ⟨i.val, hi⟩ = g i
        rw [hj, listToZMod2_listSingle ⟨i.val, hi⟩, Pi.single_eq_same, mul_one]
      · intro j _ hji
        have hjlt : j.val < n := by simpa [BitString.listSingles] using j.isLt
        have hj : (BitString.listSingles n)[j.val] = BitString.listSingle n j.val := by
          simp [BitString.listSingles]
        change g j * listToZMod2 n (BitString.listSingles n)[j.val] ⟨i.val, hi⟩ = 0
        rw [hj, listToZMod2_listSingle ⟨j.val, hjlt⟩, Pi.single_eq_of_ne, mul_zero]
        intro heq
        apply hji
        exact Fin.ext (congrArg Fin.val heq).symm
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum] at hcoord
    exact hcoord

/-! ### Executable `𝔽₂` Zassenhaus & affine-coset algorithms -/

/-- Fixed-width XOR of two bit lists. -/
@[expose] def gf2Xor (n : ℕ) (u v : List Bool) : List Bool :=
  BitString.listXor n [u, v]

theorem gf2Xor_eq_listXor (n : ℕ) (u v : List Bool) :
    gf2Xor n u v = BitString.listXor n [u, v] := rfl

/-- Normalize a bit list to fixed width `n` by XORing with `n` zeros. -/
@[expose] def gf2Norm (n : ℕ) (u : List Bool) : List Bool :=
  gf2Xor n u (List.replicate n false)

@[simp]
theorem length_gf2Xor (n : ℕ) (u v : List Bool) : (gf2Xor n u v).length = n :=
  BitString.length_listXor n [u, v]

@[simp]
theorem length_gf2Norm (n : ℕ) (u : List Bool) : (gf2Norm n u).length = n :=
  length_gf2Xor n u _

@[simp]
theorem listToZMod2_gf2Norm (n : ℕ) (u : List Bool) :
    listToZMod2 n (gf2Norm n u) = listToZMod2 n u := by
  simp [gf2Norm, gf2Xor, listToZMod2_listXor_pair]

theorem getD_gf2Norm {n i : ℕ} (u : List Bool) (hi : i < n) :
    (gf2Norm n u).getD i false = u.getD i false := by
  rw [gf2Norm, gf2Xor, BitString.getD_listXor_pair n u _ i hi]
  simp [List.getD_eq_getElem?_getD, hi]

/-- Find the smallest index `i < n` where `u.getD i false = true`, or `none` if all are `false`. -/
@[expose] def gf2FirstOne (n : ℕ) (u : List Bool) : Option ℕ :=
  (List.range n).find? fun i => u.getD i false

theorem gf2FirstOne_eq_find? (n : ℕ) (u : List Bool) :
    gf2FirstOne n u = (List.range n).find? fun i => u.getD i false := rfl

theorem gf2FirstOne_eq_some {n p : ℕ} {u : List Bool} (h : gf2FirstOne n u = some p) :
    p < n ∧ u.getD p false = true := by
  unfold gf2FirstOne at h
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),
    List.find?_some (p := fun i => u.getD i false) h⟩

theorem gf2FirstOne_eq_none {n : ℕ} {u : List Bool} (h : gf2FirstOne n u = none) :
    listToZMod2 n u = 0 := by
  rw [listToZMod2_eq_zero_iff]
  intro i hi
  unfold gf2FirstOne at h
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h i (List.mem_range.mpr hi))

theorem gf2FirstOne_eq_none_iff {n : ℕ} {u : List Bool} :
    gf2FirstOne n u = none ↔ listToZMod2 n u = 0 := by
  refine ⟨gf2FirstOne_eq_none, fun h => ?_⟩
  rw [listToZMod2_eq_zero_iff] at h
  unfold gf2FirstOne
  rw [List.find?_eq_none]
  intro i hi
  rw [h i (List.mem_range.mp hi)]
  decide

/-- Reduce a pair `(u, c)` against an echelon list of pivot pairs `(p, (up, cp))`. -/
@[expose] def gf2ReducePair (n : ℕ) (pivs : List (ℕ × (List Bool × List Bool)))
    (uc : List Bool × List Bool) : List Bool × List Bool :=
  pivs.foldl
    (fun acc entry =>
      if acc.1.getD entry.1 false then
        (gf2Xor n acc.1 entry.2.1, gf2Xor n acc.2 entry.2.2)
      else acc)
    uc

theorem gf2ReducePair_eq_foldl (n : ℕ) (pivs : List (ℕ × (List Bool × List Bool)))
    (uc : List Bool × List Bool) :
    gf2ReducePair n pivs uc =
      pivs.foldl
        (fun acc entry =>
          if acc.1.getD entry.1 false then
            (gf2Xor n acc.1 entry.2.1, gf2Xor n acc.2 entry.2.2)
          else acc)
        uc := rfl

/-- Reduce a single vector `c` against an echelon list of pivot vectors `(q, cq)`. -/
@[expose] def gf2ReduceVec (n : ℕ) (pivs : List (ℕ × List Bool)) (c : List Bool) : List Bool :=
  pivs.foldl
    (fun acc entry =>
      if acc.getD entry.1 false then gf2Xor n acc entry.2 else acc)
    c

theorem gf2ReduceVec_eq_foldl (n : ℕ) (pivs : List (ℕ × List Bool)) (c : List Bool) :
    gf2ReduceVec n pivs c =
      pivs.foldl
        (fun acc entry =>
          if acc.getD entry.1 false then gf2Xor n acc entry.2 else acc)
        c := rfl

theorem length_gf2ReduceVec {n : ℕ} (pivs : List (ℕ × List Bool)) {c : List Bool}
    (hc : c.length = n) : (gf2ReduceVec n pivs c).length = n := by
  induction pivs generalizing c with
  | nil => exact hc
  | cons hd tl ih =>
    simp only [gf2ReduceVec, List.foldl_cons]
    split_ifs
    · exact ih (length_gf2Xor n c hd.2)
    · exact ih hc

theorem length_gf2ReducePair {n : ℕ} (pivs : List (ℕ × (List Bool × List Bool)))
    {uc : List Bool × List Bool} (h1 : uc.1.length = n) (h2 : uc.2.length = n) :
    (gf2ReducePair n pivs uc).1.length = n ∧ (gf2ReducePair n pivs uc).2.length = n := by
  induction pivs generalizing uc with
  | nil => exact ⟨h1, h2⟩
  | cons hd tl ih =>
    simp only [gf2ReducePair, List.foldl_cons]
    split_ifs
    · exact ih (length_gf2Xor n uc.1 hd.2.1) (length_gf2Xor n uc.2 hd.2.2)
    · exact ih h1 h2

/-- One step of Zassenhaus pair reduction on `(pivU, pivC)`. -/
@[expose] def zassenhausStep (n : ℕ)
    (st : List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool))
    (uc : List Bool × List Bool) :
    List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool) :=
  let red := gf2ReducePair n st.1 (gf2Norm n uc.1, gf2Norm n uc.2)
  (gf2FirstOne n red.1).elim
    (let c' := gf2ReduceVec n st.2 red.2;
      (gf2FirstOne n c').elim st fun q => (st.1, st.2 ++ [(q, c')]))
    fun p => (st.1 ++ [(p, red)], st.2)

/-- Run Zassenhaus echelon reduction over a list of vector pairs `(u, c)`. -/
@[expose] def zassenhausReduce (n : ℕ) (pairs : List (List Bool × List Bool)) :
    List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool) :=
  pairs.foldl (zassenhausStep n) ([], [])

/-- Zassenhaus generator list for two subspaces given by generator lists `b₁, b₂`. -/
@[expose] def zassenhausPairs (n : ℕ) (b₁ b₂ : List (List Bool)) :
    List (List Bool × List Bool) :=
  b₁.map (fun v => (v, v)) ++ b₂.map (fun w => (w, List.replicate n false))

/-- **Zassenhaus algorithm**: compute a basis of the intersection `span(b₁) ∩ span(b₂)` in `𝔽₂^n`
(`simonarx.tex:299-300`). -/
@[expose] def gf2InterBasis (n : ℕ) (b₁ b₂ : List (List Bool)) : List (List Bool) :=
  ((zassenhausReduce n (zassenhausPairs n b₁ b₂)).2).map Prod.snd

/-- **Affine coset intersection**: test whether `(s₁ + span(b₁)) ∩ (s₂ + span(b₂))` is nonempty
and return a witness if so (`simonarx.tex:301-302`). -/
@[expose] def gf2AffineInter (n : ℕ) (s₁ : List Bool) (b₁ : List (List Bool))
    (s₂ : List Bool) (b₂ : List (List Bool)) : Option (List Bool) :=
  let pivU := (zassenhausReduce n (zassenhausPairs n b₁ b₂)).1
  let red := gf2ReducePair n pivU (gf2Xor n s₁ s₂, List.replicate n false)
  (gf2FirstOne n red.1).elim (some (gf2Xor n s₁ red.2)) fun _ => none

/-- Compute a basis of `span(b) ∩ {s | s_i = 0}` in `𝔽₂^n`. -/
@[expose] def gf2RestrictZero (n i : ℕ) (b : List (List Bool)) : List (List Bool) :=
  gf2InterBasis n b (((List.range n).filter (fun j => j != i)).map (BitString.listSingle n))

/-! ### Echelon invariant and mathematical correctness -/

/-- Structural invariant for an echelon pivot list `pivs : List (ℕ × List Bool)`:
every entry `(p, v)` has `v.length = n`, `p < n`, `v[p] = true`, and `v[p'] = false` for all
earlier pivots `p'` in `pivs`. -/
@[expose] def IsEchelon (n : ℕ) : List (ℕ × List Bool) → Prop
  | [] => True
  | (p, v) :: rest =>
    v.length = n ∧ p < n ∧ v.getD p false = true ∧
      (∀ e ∈ rest, e.2.getD p false = false) ∧ IsEchelon n rest

private theorem isEchelon_append_singleton {n p : ℕ} {v : List Bool}
    {pivs : List (ℕ × List Bool)} (h : IsEchelon n pivs)
    (hlen : v.length = n) (hp : p < n) (hv : v.getD p false = true)
    (hzero : ∀ e ∈ pivs, v.getD e.1 false = false) :
    IsEchelon n (pivs ++ [(p, v)]) := by
  induction pivs with
  | nil =>
    refine ⟨hlen, hp, hv, ?_, trivial⟩
    intro _ hm; cases hm
  | cons hd tl ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, h2, h3, fun e he => ?_, ih h5 fun e he => hzero e (List.mem_cons_of_mem _ he)⟩
    rcases List.mem_append.mp he with he | he
    · exact h4 e he
    · rw [List.mem_singleton.mp he]
      exact hzero hd (List.mem_cons_self ..)

theorem isEchelon_mem_props {n : ℕ} {pivs : List (ℕ × List Bool)} (h : IsEchelon n pivs) :
    ∀ e ∈ pivs, e.2.length = n ∧ e.1 < n ∧ e.2.getD e.1 false = true := by
  induction pivs with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | htl
    · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · exact ih h.2.2.2.2 e htl

theorem isEchelon_length_le {n : ℕ} {pivs : List (ℕ × List Bool)} (h : IsEchelon n pivs) :
    pivs.length ≤ n := by
  have hnodup : (pivs.map Prod.fst).Nodup := by
    induction pivs with
    | nil => exact List.nodup_nil
    | cons hd tl ih =>
      obtain ⟨_, _, _, h4, h5⟩ := h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih h5⟩
      obtain ⟨e, he, hp⟩ := List.mem_map.mp hmem
      have hz := h4 e he
      have he_true := (isEchelon_mem_props h5 e he).2.2
      rw [hp] at he_true
      rw [hz] at he_true
      exact Bool.noConfusion he_true
  have hsub : ∀ p ∈ pivs.map Prod.fst, p ∈ List.range n := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mpr (isEchelon_mem_props h e he).2.1
  have hcard : (pivs.map Prod.fst).toFinset.card ≤ (List.range n).toFinset.card :=
    Finset.card_le_card fun p hp =>
      List.mem_toFinset.mpr (hsub p (List.mem_toFinset.mp hp))
  rw [List.toFinset_card_of_nodup hnodup, List.length_map,
    List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
  exact hcard

private theorem isEchelon_linearIndependent {n : ℕ} {pivs : List (ℕ × List Bool)}
    (h : IsEchelon n pivs) :
    LinearIndependent (ZMod 2)
      (fun i : Fin pivs.length => listToZMod2 n (pivs.map Prod.snd)[i]) := by
  induction pivs with
  | nil =>
    rw [Fintype.linearIndependent_iff]
    intro g _ i; exact Fin.elim0 i
  | cons hd tl ih =>
    obtain ⟨_, hp, htrue, hzero, htl⟩ := h
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have hcoord := congrFun hg ⟨hd.1, hp⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hsplit : ∑ x : Fin (hd :: tl).length,
            g x * listToZMod2 n (List.map Prod.snd (hd :: tl))[x] ⟨hd.1, hp⟩ =
          g 0 * listToZMod2 n hd.2 ⟨hd.1, hp⟩ +
            ∑ i : Fin tl.length,
              g i.succ * listToZMod2 n (List.map Prod.snd tl)[i] ⟨hd.1, hp⟩ := by
        change ∑ x : Fin (tl.length + 1), _ = _
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsplit] at hcoord
      have hrest : ∑ i : Fin tl.length,
          g i.succ * listToZMod2 n (List.map Prod.snd tl)[i] ⟨hd.1, hp⟩ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hz := hzero tl[i.val] (List.getElem_mem i.isLt)
        change g i.succ * listToZMod2 n (List.map Prod.snd tl)[i.val] ⟨hd.1, hp⟩ = 0
        rw [List.getElem_map, listToZMod2_apply, hz, boolToZMod2_false, mul_zero]
      rw [hrest, add_zero, listToZMod2_apply, htrue, boolToZMod2_true, mul_one] at hcoord
      exact hcoord
    intro i
    refine Fin.cases hg0 (fun j => ?_) i
    have ih' := (Fintype.linearIndependent_iff.mp (ih htl)) (fun j => g j.succ)
    refine ih' ?_ j
    have hsplit : ∑ x : Fin (hd :: tl).length,
          g x • listToZMod2 n (List.map Prod.snd (hd :: tl))[x] =
        g 0 • listToZMod2 n hd.2 +
          ∑ j : Fin tl.length, g j.succ • listToZMod2 n (List.map Prod.snd tl)[j] := by
      change ∑ x : Fin (tl.length + 1), _ = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, hg0, zero_smul, zero_add] at hg
    exact hg

private theorem gf2ReduceVec_zero_at_pivots {n : ℕ} {pivs : List (ℕ × List Bool)}
    (h : IsEchelon n pivs) (c : List Bool) :
    ∀ e ∈ pivs, (gf2ReduceVec n pivs c).getD e.1 false = false := by
  induction pivs generalizing c with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    obtain ⟨_, hp, htrue, hzero, htl⟩ := h
    simp only [gf2ReduceVec, List.foldl_cons]
    set c1 := if c.getD hd.1 false then gf2Xor n c hd.2 else c
    have hc1 : c1.getD hd.1 false = false := by
      dsimp only [c1]
      cases hc : c.getD hd.1 false
      · exact hc
      · simp only [↓reduceIte, gf2Xor, BitString.getD_listXor_pair n c hd.2 hd.1 hp, hc, htrue]
        rfl
    have hpres : ∀ (l : List (ℕ × List Bool)) (x : List Bool),
        (∀ e ∈ l, e.2.getD hd.1 false = false) → x.getD hd.1 false = false →
        (l.foldl (fun acc entry => if acc.getD entry.1 false then gf2Xor n acc entry.2 else acc)
          x).getD hd.1 false = false := by
      intro l
      induction l with
      | nil => intro x _ hx; exact hx
      | cons a as ias =>
        intro x ha hx
        simp only [List.foldl_cons]
        apply ias _ (fun e he => ha e (List.mem_cons_of_mem _ he))
        split_ifs
        · rw [gf2Xor, BitString.getD_listXor_pair n x a.2 hd.1 hp, hx,
            ha a (List.mem_cons_self ..)]
          rfl
        · exact hx
    intro e he
    rcases List.mem_cons.mp he with rfl | htl_mem
    · exact hpres tl c1 hzero hc1
    · exact ih htl c1 e htl_mem

private theorem gf2ReduceVec_sub_mem_span {n : ℕ} (pivs : List (ℕ × List Bool)) (c : List Bool) :
    listToZMod2 n (gf2ReduceVec n pivs c) + listToZMod2 n c ∈
      listSpan n (pivs.map Prod.snd) := by
  induction pivs generalizing c with
  | nil =>
    simp [gf2ReduceVec, zmod2_add_self]
  | cons hd tl ih =>
    simp only [gf2ReduceVec, List.foldl_cons, List.map_cons]
    set c1 := if c.getD hd.1 false then gf2Xor n c hd.2 else c
    have h1 : listToZMod2 n (gf2ReduceVec n tl c1) + listToZMod2 n c1 ∈
        listSpan n (hd.2 :: tl.map Prod.snd) := by
      have hsub : listSpan n (tl.map Prod.snd) ≤ listSpan n (hd.2 :: tl.map Prod.snd) := by
        rw [listSpan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact listToZMod2_mem_listSpan_of_mem (List.mem_cons_of_mem _ (List.getElem_mem _))
      exact hsub (ih c1)
    have h2 : listToZMod2 n c1 + listToZMod2 n c ∈ listSpan n (hd.2 :: tl.map Prod.snd) := by
      dsimp only [c1]
      split_ifs
      · rw [gf2Xor, listToZMod2_listXor_pair, add_comm (listToZMod2 n c) (listToZMod2 n hd.2),
          add_assoc, zmod2_add_self, add_zero]
        exact listToZMod2_mem_listSpan_of_mem (List.mem_cons_self ..)
      · rw [zmod2_add_self]; exact Submodule.zero_mem _
    have hsum := Submodule.add_mem _ h1 h2
    have heq : (listToZMod2 n (gf2ReduceVec n tl c1) + listToZMod2 n c1) +
        (listToZMod2 n c1 + listToZMod2 n c) =
        listToZMod2 n (gf2ReduceVec n tl c1) + listToZMod2 n c := by
      rw [add_assoc, ← add_assoc (listToZMod2 n c1), zmod2_add_self, zero_add]
    rwa [heq] at hsum

private theorem gf2ReduceVec_eq_zero_of_mem_span {n : ℕ} {pivs : List (ℕ × List Bool)}
    (h : IsEchelon n pivs) {c : List Bool}
    (hc : listToZMod2 n c ∈ listSpan n (pivs.map Prod.snd)) :
    listToZMod2 n (gf2ReduceVec n pivs c) = 0 := by
  have hmem : listToZMod2 n (gf2ReduceVec n pivs c) ∈ listSpan n (pivs.map Prod.snd) := by
    have hdiff := gf2ReduceVec_sub_mem_span (n := n) pivs c
    have hsum := Submodule.add_mem _ hdiff hc
    rwa [add_assoc, zmod2_add_self, add_zero] at hsum
  obtain ⟨coeffs, hcoeffs⟩ := mem_listSpan_iff.mp hmem
  have hzero_at := gf2ReduceVec_zero_at_pivots h c
  have hcoeffs' : listToZMod2 n (gf2ReduceVec n pivs c) =
      ∑ i : Fin pivs.length,
        coeffs ⟨i.val, by simp⟩ • listToZMod2 n (pivs.map Prod.snd)[i] := by
    rw [hcoeffs]
    refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
    rfl
  suffices h0 : ∀ (l : List (ℕ × List Bool)), IsEchelon n l →
      ∀ (x : List Bool), (∀ e ∈ l, x.getD e.1 false = false) →
      (∀ (cs : Fin l.length → ZMod 2),
        listToZMod2 n x = ∑ i : Fin l.length, cs i • listToZMod2 n (l.map Prod.snd)[i] →
        listToZMod2 n x = 0) by
    exact h0 pivs h (gf2ReduceVec n pivs c) hzero_at _ hcoeffs'
  intro l
  induction l with
  | nil =>
    intro _ x _ cs hcs
    simpa using hcs
  | cons hd tl ih =>
    intro hl x hx cs hcs
    obtain ⟨_, hp, htrue, hzero, htl⟩ := hl
    have hsplit : ∑ i : Fin (hd :: tl).length,
          cs i • listToZMod2 n ((hd :: tl).map Prod.snd)[i] =
        cs 0 • listToZMod2 n hd.2 +
          ∑ j : Fin tl.length, cs j.succ • listToZMod2 n (tl.map Prod.snd)[j] := by
      change ∑ i : Fin (tl.length + 1), _ = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit] at hcs
    have hc0 : cs 0 = 0 := by
      have hcoord := congrFun hcs ⟨hd.1, hp⟩
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        listToZMod2_apply, hx hd (List.mem_cons_self ..), boolToZMod2_false] at hcoord
      have hrest : ∑ j : Fin tl.length,
          cs j.succ * boolToZMod2 ((tl.map Prod.snd)[j].getD hd.1 false) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hz := hzero tl[j.val] (List.getElem_mem j.isLt)
        change cs j.succ * boolToZMod2 ((tl.map Prod.snd)[j.val].getD hd.1 false) = 0
        rw [List.getElem_map, hz, boolToZMod2_false, mul_zero]
      rw [hrest, add_zero, htrue, boolToZMod2_true, mul_one] at hcoord
      exact hcoord.symm
    rw [hc0, zero_smul, zero_add] at hcs
    exact ih htl x (fun e he => hx e (List.mem_cons_of_mem _ he)) (fun j => cs j.succ) hcs

/-- Pair-reduction invariant: `gf2ReducePair n pivs (u, c)` differs from `(u, c)` by a
`ZMod 2`-linear combination of `pivs`. -/
private theorem gf2ReducePair_sub_mem_span {n : ℕ}
    (pivs : List (ℕ × (List Bool × List Bool))) (uc : List Bool × List Bool) :
    (listToZMod2 n (gf2ReducePair n pivs uc).1 + listToZMod2 n uc.1,
     listToZMod2 n (gf2ReducePair n pivs uc).2 + listToZMod2 n uc.2) ∈
      Submodule.span (ZMod 2) (Set.range fun i : Fin pivs.length =>
        (listToZMod2 n pivs[i].2.1, listToZMod2 n pivs[i].2.2)) := by
  induction pivs generalizing uc with
  | nil =>
    simp [gf2ReducePair, zmod2_add_self]
  | cons hd tl ih =>
    simp only [gf2ReducePair, List.foldl_cons]
    set uc1 := if uc.1.getD hd.1 false then (gf2Xor n uc.1 hd.2.1, gf2Xor n uc.2 hd.2.2) else uc
    have hsub : Submodule.span (ZMod 2)
          (Set.range fun i : Fin tl.length =>
            (listToZMod2 n tl[i].2.1, listToZMod2 n tl[i].2.2)) ≤
        Submodule.span (ZMod 2)
          (Set.range fun i : Fin (hd :: tl).length =>
            (listToZMod2 n (hd :: tl)[i].2.1, listToZMod2 n (hd :: tl)[i].2.2)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.succ, rfl⟩
    have h1 := hsub (ih uc1)
    have h2 : (listToZMod2 n uc1.1 + listToZMod2 n uc.1,
        listToZMod2 n uc1.2 + listToZMod2 n uc.2) ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin (hd :: tl).length =>
          (listToZMod2 n (hd :: tl)[i].2.1, listToZMod2 n (hd :: tl)[i].2.2)) := by
      dsimp only [uc1]
      split_ifs
      · simp only [gf2Xor, listToZMod2_listXor_pair]
        have heq1 : listToZMod2 n uc.1 + listToZMod2 n hd.2.1 + listToZMod2 n uc.1 =
            listToZMod2 n hd.2.1 := by
          rw [add_comm (listToZMod2 n uc.1), add_assoc, zmod2_add_self, add_zero]
        have heq2 : listToZMod2 n uc.2 + listToZMod2 n hd.2.2 + listToZMod2 n uc.2 =
            listToZMod2 n hd.2.2 := by
          rw [add_comm (listToZMod2 n uc.2), add_assoc, zmod2_add_self, add_zero]
        rw [heq1, heq2]
        exact Submodule.subset_span ⟨0, rfl⟩
      · simp only [zmod2_add_self]; exact Submodule.zero_mem _
    have hsum := Submodule.add_mem _ h1 h2
    have heq1 : (listToZMod2 n (gf2ReducePair n tl uc1).1 + listToZMod2 n uc1.1) +
        (listToZMod2 n uc1.1 + listToZMod2 n uc.1) =
        listToZMod2 n (gf2ReducePair n tl uc1).1 + listToZMod2 n uc.1 := by
      rw [add_assoc, ← add_assoc (listToZMod2 n uc1.1), zmod2_add_self, zero_add]
    have heq2 : (listToZMod2 n (gf2ReducePair n tl uc1).2 + listToZMod2 n uc1.2) +
        (listToZMod2 n uc1.2 + listToZMod2 n uc.2) =
        listToZMod2 n (gf2ReducePair n tl uc1).2 + listToZMod2 n uc.2 := by
      rw [add_assoc, ← add_assoc (listToZMod2 n uc1.2), zmod2_add_self, zero_add]
    change (listToZMod2 n (gf2ReducePair n tl uc1).1 + listToZMod2 n uc.1,
      listToZMod2 n (gf2ReducePair n tl uc1).2 + listToZMod2 n uc.2) ∈ _
    simpa only [Prod.mk_add_mk, heq1, heq2] using hsum

private theorem gf2ReducePair_fst_eq (n : ℕ) (pivs : List (ℕ × (List Bool × List Bool)))
    (uc : List Bool × List Bool) :
    (gf2ReducePair n pivs uc).1 =
      gf2ReduceVec n (pivs.map fun e => (e.1, e.2.1)) uc.1 := by
  induction pivs generalizing uc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [gf2ReducePair, gf2ReduceVec, List.map_cons, List.foldl_cons]
    split_ifs <;> exact ih _

/-- Combined invariant of `zassenhausStep` relative to a subspace `Z ⊆ 𝔽₂^n × 𝔽₂^n`. -/
@[expose] def ZassenhausInv (n : ℕ) (Z : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (consumed : List (List Bool × List Bool))
    (st : List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool)) : Prop :=
  IsEchelon n (st.1.map fun e => (e.1, e.2.1)) ∧
  IsEchelon n st.2 ∧
  (∀ e ∈ st.1, e.2.2.length = n) ∧
  (∀ e ∈ st.1, (listToZMod2 n e.2.1, listToZMod2 n e.2.2) ∈ Z) ∧
  (∀ e ∈ st.2, ((0 : Fin n → ZMod 2), listToZMod2 n e.2) ∈ Z) ∧
  (∀ p ∈ consumed, (listToZMod2 n p.1, listToZMod2 n p.2) ∈
    Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.length =>
      (listToZMod2 n st.1[i].2.1, listToZMod2 n st.1[i].2.2)) ⊔
    Submodule.span (ZMod 2) (Set.range fun i : Fin st.2.length =>
      ((0 : Fin n → ZMod 2), listToZMod2 n st.2[i].2)))

theorem zassenhausStep_preserves (n : ℕ)
    (Z : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (consumed : List (List Bool × List Bool))
    (st : List (ℕ × (List Bool × List Bool)) × List (ℕ × List Bool))
    (uc : List Bool × List Bool)
    (hinv : ZassenhausInv n Z consumed st)
    (huc : (listToZMod2 n uc.1, listToZMod2 n uc.2) ∈ Z) :
    ZassenhausInv n Z (consumed ++ [uc]) (zassenhausStep n st uc) := by
  obtain ⟨hechU, hechC, hlenC, hmemU, hmemC, hgen⟩ := hinv
  let S_U := Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.length =>
    (listToZMod2 n st.1[i].2.1, listToZMod2 n st.1[i].2.2))
  let S_C := Submodule.span (ZMod 2) (Set.range fun i : Fin st.2.length =>
    ((0 : Fin n → ZMod 2), listToZMod2 n st.2[i].2))
  have hS_U_le : S_U ≤ Z := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmemU _ (List.getElem_mem _)
  set normUC : List Bool × List Bool := (gf2Norm n uc.1, gf2Norm n uc.2)
  set red := gf2ReducePair n st.1 normUC
  have hred_len := length_gf2ReducePair st.1 (uc := normUC)
    (length_gf2Norm n uc.1) (length_gf2Norm n uc.2)
  have hred_diff : (listToZMod2 n red.1 + listToZMod2 n uc.1,
      listToZMod2 n red.2 + listToZMod2 n uc.2) ∈ S_U := by
    have := gf2ReducePair_sub_mem_span (n := n) st.1 normUC
    simpa [normUC, red, S_U] using this
  have hred_mem_Z : (listToZMod2 n red.1, listToZMod2 n red.2) ∈ Z := by
    have hsum := Submodule.add_mem Z (hS_U_le hred_diff) huc
    simpa only [Prod.mk_add_mk, add_assoc, zmod2_add_self, add_zero] using hsum
  have hred_zero_pivs : ∀ e ∈ st.1.map (fun e => (e.1, e.2.1)), red.1.getD e.1 false = false := by
    intro e he
    have := gf2ReduceVec_zero_at_pivots hechU normUC.1 e he
    simpa [red, gf2ReducePair_fst_eq] using this
  unfold zassenhausStep
  change ZassenhausInv n Z (consumed ++ [uc])
    ((gf2FirstOne n red.1).elim
      (let c' := gf2ReduceVec n st.2 red.2;
        (gf2FirstOne n c').elim st fun q => (st.1, st.2 ++ [(q, c')]))
      fun p => (st.1 ++ [(p, red)], st.2))
  rcases h1 : gf2FirstOne n red.1 with _ | p
  · simp only [Option.elim_none]
    have hred1_zero : listToZMod2 n red.1 = 0 := gf2FirstOne_eq_none h1
    set c' := gf2ReduceVec n st.2 red.2
    have hc'_len : c'.length = n := length_gf2ReduceVec st.2 hred_len.2
    have hc'_diff_snd : listToZMod2 n c' + listToZMod2 n red.2 ∈
        listSpan n (st.2.map Prod.snd) := gf2ReduceVec_sub_mem_span (n := n) st.2 red.2
    have hc'_diff_SC : ((0 : Fin n → ZMod 2), listToZMod2 n c' + listToZMod2 n red.2) ∈ S_C := by
      obtain ⟨coeffs, hcoeffs⟩ := mem_listSpan_iff.mp hc'_diff_snd
      have heq : ((0 : Fin n → ZMod 2), listToZMod2 n c' + listToZMod2 n red.2) =
          ∑ i : Fin st.2.length,
            coeffs ⟨i.val, by simp⟩ •
              ((0 : Fin n → ZMod 2), listToZMod2 n st.2[i].2) := by
        refine Prod.ext (by simp [Prod.fst_sum]) ?_
        rw [hcoeffs]
        simp only [Prod.snd_sum, Prod.smul_snd]
        refine Finset.sum_equiv (finCongr (List.length_map Prod.snd)) (fun _ => by simp)
          fun i _ => ?_
        simp
      rw [heq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hc'_mem_Z : ((0 : Fin n → ZMod 2), listToZMod2 n c') ∈ Z := by
      have hS_C_le : S_C ≤ Z := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmemC _ (List.getElem_mem _)
      have h1' : (0, listToZMod2 n red.2) ∈ Z := by rwa [← hred1_zero]
      have hsum := Submodule.add_mem Z (hS_C_le hc'_diff_SC) h1'
      simpa only [Prod.mk_add_mk, zero_add, add_assoc, zmod2_add_self, add_zero] using hsum
    rcases h2 : gf2FirstOne n c' with _ | q
    · simp only [Option.elim_none]
      have hc'_zero : listToZMod2 n c' = 0 := gf2FirstOne_eq_none h2
      refine ⟨hechU, hechC, hlenC, hmemU, hmemC, fun r hr => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hgen r hr
      · rw [List.mem_singleton.mp hr]
        have hsum := Submodule.add_mem _ (Submodule.mem_sup_left hred_diff)
          (Submodule.mem_sup_right hc'_diff_SC)
        rw [hred1_zero, hc'_zero, zero_add, zero_add] at hsum
        have heq : (listToZMod2 n uc.1 + 0, listToZMod2 n red.2 + listToZMod2 n uc.2 +
            listToZMod2 n red.2) = (listToZMod2 n uc.1, listToZMod2 n uc.2) := by
          refine Prod.ext (add_zero _) ?_
          dsimp only
          rw [add_comm (listToZMod2 n red.2) (listToZMod2 n uc.2), add_assoc, zmod2_add_self,
            add_zero]
        simpa only [Prod.mk_add_mk, heq, S_U, S_C] using hsum
    · simp only [Option.elim_some]
      obtain ⟨hq, hc'q⟩ := gf2FirstOne_eq_some h2
      have hS_U_le' : S_U ≤ Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.length =>
            (listToZMod2 n st.1[i].2.1, listToZMod2 n st.1[i].2.2)) ⊔
          Submodule.span (ZMod 2) (Set.range fun i : Fin (st.2 ++ [(q, c')]).length =>
            ((0 : Fin n → ZMod 2), listToZMod2 n (st.2 ++ [(q, c')])[i].2)) :=
        le_sup_left
      have hS_C_le' : S_C ≤ Submodule.span (ZMod 2)
          (Set.range fun i : Fin (st.2 ++ [(q, c')]).length =>
            ((0 : Fin n → ZMod 2), listToZMod2 n (st.2 ++ [(q, c')])[i].2)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨i.val, by simp⟩, ?_⟩
        simp [List.getElem_append_left i.isLt]
      have hlast_mem : ((0 : Fin n → ZMod 2), listToZMod2 n c') ∈
          Submodule.span (ZMod 2) (Set.range fun i : Fin (st.2 ++ [(q, c')]).length =>
            ((0 : Fin n → ZMod 2), listToZMod2 n (st.2 ++ [(q, c')])[i].2)) := by
        refine Submodule.subset_span ⟨⟨st.2.length, by simp⟩, ?_⟩
        simp
      refine ⟨hechU,
        isEchelon_append_singleton hechC hc'_len hq hc'q (gf2ReduceVec_zero_at_pivots hechC red.2),
        hlenC, hmemU, fun e he => ?_, fun r hr => ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact hmemC e he
        · rw [List.mem_singleton.mp he]; exact hc'_mem_Z
      · rcases List.mem_append.mp hr with hr | hr
        · exact (sup_le hS_U_le' (hS_C_le'.trans le_sup_right)) (hgen r hr)
        · rw [List.mem_singleton.mp hr]
          have h1' := hS_U_le' hred_diff
          have h2' := Submodule.mem_sup_right (S := S_U) (hS_C_le' hc'_diff_SC)
          have h3' := Submodule.mem_sup_right (S := S_U) hlast_mem
          have hsum := Submodule.add_mem _ (Submodule.add_mem _ h1' h2') h3'
          rw [hred1_zero] at hsum
          have heq : (0 + listToZMod2 n uc.1 + 0 + 0,
              listToZMod2 n red.2 + listToZMod2 n uc.2 +
                (listToZMod2 n c' + listToZMod2 n red.2) + listToZMod2 n c') =
              (listToZMod2 n uc.1, listToZMod2 n uc.2) := by
            refine Prod.ext (by simp) ?_
            calc
              listToZMod2 n red.2 + listToZMod2 n uc.2 +
                  (listToZMod2 n c' + listToZMod2 n red.2) + listToZMod2 n c'
                  = listToZMod2 n uc.2 + (listToZMod2 n red.2 + listToZMod2 n red.2) +
                      (listToZMod2 n c' + listToZMod2 n c') := by abel
              _ = listToZMod2 n uc.2 := by simp [zmod2_add_self]
          simpa only [Prod.mk_add_mk, heq] using hsum
  · simp only [Option.elim_some]
    obtain ⟨hp, hredp⟩ := gf2FirstOne_eq_some h1
    have hS_U_le' : S_U ≤ Submodule.span (ZMod 2)
          (Set.range fun i : Fin (st.1 ++ [(p, red)]).length =>
            (listToZMod2 n (st.1 ++ [(p, red)])[i].2.1,
             listToZMod2 n (st.1 ++ [(p, red)])[i].2.2)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨⟨i.val, by simp⟩, ?_⟩
      simp [List.getElem_append_left i.isLt]
    have hlast_mem : (listToZMod2 n red.1, listToZMod2 n red.2) ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin (st.1 ++ [(p, red)]).length =>
          (listToZMod2 n (st.1 ++ [(p, red)])[i].2.1,
           listToZMod2 n (st.1 ++ [(p, red)])[i].2.2)) := by
      refine Submodule.subset_span ⟨⟨st.1.length, by simp⟩, ?_⟩
      simp
    refine ⟨?_, hechC, fun e he => ?_, fun e he => ?_, hmemC, fun r hr => ?_⟩
    · rw [List.map_append, List.map_singleton]
      exact isEchelon_append_singleton hechU hred_len.1 hp hredp hred_zero_pivs
    · rcases List.mem_append.mp he with he | he
      · exact hlenC e he
      · rw [List.mem_singleton.mp he]; exact hred_len.2
    · rcases List.mem_append.mp he with he | he
      · exact hmemU e he
      · rw [List.mem_singleton.mp he]; exact hred_mem_Z
    · rcases List.mem_append.mp hr with hr | hr
      · exact (sup_le (hS_U_le'.trans le_sup_left) le_sup_right) (hgen r hr)
      · rw [List.mem_singleton.mp hr]
        have hsum := Submodule.add_mem _ (hS_U_le' hred_diff) hlast_mem
        have heq : (listToZMod2 n red.1 + listToZMod2 n uc.1 + listToZMod2 n red.1,
            listToZMod2 n red.2 + listToZMod2 n uc.2 + listToZMod2 n red.2) =
            (listToZMod2 n uc.1, listToZMod2 n uc.2) := by
          refine Prod.ext ?_ ?_
          · dsimp only
            rw [add_comm (listToZMod2 n red.1), add_assoc, zmod2_add_self, add_zero]
          · dsimp only
            rw [add_comm (listToZMod2 n red.2), add_assoc, zmod2_add_self, add_zero]
        exact Submodule.mem_sup_left (by simpa only [Prod.mk_add_mk, heq] using hsum)

/-- Exact invariant of `zassenhausReduce` on any generator list of a subspace `Z`. -/
private theorem zassenhausReduce_inv (n : ℕ)
    (Z : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (pairs : List (List Bool × List Bool))
    (hpairs : ∀ p ∈ pairs, (listToZMod2 n p.1, listToZMod2 n p.2) ∈ Z) :
    ZassenhausInv n Z pairs (zassenhausReduce n pairs) := by
  suffices h : ∀ (l : List (List Bool × List Bool)),
      (∀ p ∈ l, (listToZMod2 n p.1, listToZMod2 n p.2) ∈ Z) →
      ∀ (consumed : List (List Bool × List Bool)) (st),
        ZassenhausInv n Z consumed st →
        ZassenhausInv n Z (consumed ++ l) (l.foldl (zassenhausStep n) st) by
    exact h pairs hpairs [] ([], []) ⟨trivial, trivial, nofun, nofun, nofun, nofun⟩
  intro l
  induction l with
  | nil => intro _ consumed st hst; simpa using hst
  | cons p ps ih =>
    intro hl consumed st hst
    have hstep := zassenhausStep_preserves n Z consumed st p hst (hl p (List.mem_cons_self ..))
    have hrest := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (consumed ++ [p]) _ hstep
    simpa [List.append_assoc] using hrest

/-- Characterization of the Zassenhaus subspace for `b₁, b₂`. -/
private def zassenhausSubspace (n : ℕ) (b₁ b₂ : List (List Bool)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  carrier := {p | p.2 ∈ listSpan n b₁ ∧ p.1 + p.2 ∈ listSpan n b₂}
  zero_mem' := ⟨Submodule.zero_mem _, by
    change (0 : Fin n → ZMod 2) + 0 ∈ listSpan n b₂
    rw [zero_add]; exact Submodule.zero_mem _⟩
  add_mem' := fun {a b} ha hb =>
    ⟨Submodule.add_mem _ ha.1 hb.1, by
      have := Submodule.add_mem _ ha.2 hb.2
      have heq : (a.1 + a.2) + (b.1 + b.2) = (a.1 + b.1) + (a.2 + b.2) := by abel
      rwa [heq] at this⟩
  smul_mem' := fun c {a} ha => by
    fin_cases c
    · change (0 : ZMod 2) • a ∈ _
      rw [zero_smul]
      exact ⟨Submodule.zero_mem _, by
        change (0 : Fin n → ZMod 2) + 0 ∈ listSpan n b₂
        rw [zero_add]; exact Submodule.zero_mem _⟩
    · change (1 : ZMod 2) • a ∈ _
      rwa [one_smul]

private theorem zassenhausPairs_mem (n : ℕ) (b₁ b₂ : List (List Bool)) :
    ∀ p ∈ zassenhausPairs n b₁ b₂,
      (listToZMod2 n p.1, listToZMod2 n p.2) ∈ zassenhausSubspace n b₁ b₂ := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨listToZMod2_mem_listSpan_of_mem hv, by
      rw [zmod2_add_self]; exact Submodule.zero_mem _⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp, by simp [listToZMod2_mem_listSpan_of_mem hw]⟩

private theorem mem_zassenhausSubspace_iff (n : ℕ) (b₁ b₂ : List (List Bool))
    (u c : Fin n → ZMod 2) :
    (u, c) ∈ zassenhausSubspace n b₁ b₂ ↔ c ∈ listSpan n b₁ ∧ u + c ∈ listSpan n b₂ :=
  Iff.rfl

private theorem zassenhausSubspace_le_span (n : ℕ) (b₁ b₂ : List (List Bool)) :
    zassenhausSubspace n b₁ b₂ ≤
      Submodule.span (ZMod 2) (Set.range fun i : Fin (zassenhausPairs n b₁ b₂).length =>
        (listToZMod2 n (zassenhausPairs n b₁ b₂)[i].1,
         listToZMod2 n (zassenhausPairs n b₁ b₂)[i].2)) := by
  rintro ⟨u, c⟩ ⟨hc, huc⟩
  dsimp only at hc huc
  have h1 : (c, c) ∈ Submodule.span (ZMod 2)
      (Set.range fun i : Fin (zassenhausPairs n b₁ b₂).length =>
        (listToZMod2 n (zassenhausPairs n b₁ b₂)[i].1,
         listToZMod2 n (zassenhausPairs n b₁ b₂)[i].2)) := by
    obtain ⟨coeffs, hcoeffs⟩ := mem_listSpan_iff.mp hc
    have heq : (c, c) = ∑ i : Fin b₁.length,
        coeffs i • (listToZMod2 n b₁[i], listToZMod2 n b₁[i]) := by
      refine Prod.ext ?_ ?_ <;>
      · rw [hcoeffs]; simp [Prod.fst_sum, Prod.snd_sum]
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨⟨i.val, by simp [zassenhausPairs]; omega⟩, ?_⟩
    simp [zassenhausPairs]
  have h2 : (u + c, (0 : Fin n → ZMod 2)) ∈ Submodule.span (ZMod 2)
      (Set.range fun i : Fin (zassenhausPairs n b₁ b₂).length =>
        (listToZMod2 n (zassenhausPairs n b₁ b₂)[i].1,
         listToZMod2 n (zassenhausPairs n b₁ b₂)[i].2)) := by
    obtain ⟨coeffs, hcoeffs⟩ := mem_listSpan_iff.mp huc
    have heq : (u + c, (0 : Fin n → ZMod 2)) = ∑ i : Fin b₂.length,
        coeffs i • (listToZMod2 n b₂[i], (0 : Fin n → ZMod 2)) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      rw [hcoeffs]; simp [Prod.fst_sum]
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨⟨b₁.length + i.val, by simp [zassenhausPairs]⟩, ?_⟩
    simp [zassenhausPairs]
  have hsum := Submodule.add_mem _ h1 h2
  have heq : (c, c) + (u + c, 0) = (u, c) := by
    refine Prod.ext ?_ (add_zero c)
    calc c + (u + c) = u + (c + c) := by abel
      _ = u := by simp [zmod2_add_self]
  rwa [heq] at hsum

/-- **Correctness of Zassenhaus subspace intersection**: `gf2InterBasis n b₁ b₂` is a linearly
independent basis of `listSpan n b₁ ⊓ listSpan n b₂` consisting of length-`n` bit vectors. -/
theorem gf2InterBasis_isListBasis (n : ℕ) (b₁ b₂ : List (List Bool)) :
    IsListBasis n (gf2InterBasis n b₁ b₂) (listSpan n b₁ ⊓ listSpan n b₂) := by
  set st := zassenhausReduce n (zassenhausPairs n b₁ b₂)
  have hinv := zassenhausReduce_inv n (zassenhausSubspace n b₁ b₂) (zassenhausPairs n b₁ b₂)
    (zassenhausPairs_mem n b₁ b₂)
  obtain ⟨hechU, hechC, _, _, hmemC, hgen⟩ := hinv
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact (isEchelon_mem_props hechC e he).1
  · have hlin := isEchelon_linearIndependent hechC
    rw [Fintype.linearIndependent_iff] at hlin ⊢
    intro g hg i
    have hg' := hlin (fun j => g ⟨j.val, by simp [gf2InterBasis]⟩)
      (by
        rw [← hg]
        refine Finset.sum_equiv (finCongr (List.length_map _).symm) (fun _ => by simp) fun j _ => ?_
        rfl)
      ⟨i.val, by simpa [gf2InterBasis, st] using i.isLt⟩
    exact hg'
  · apply le_antisymm
    · rw [listSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi : i.val < st.2.length := by simpa [gf2InterBasis, st] using i.isLt
      have hmem := hmemC st.2[i.val] (List.getElem_mem hi)
      rw [mem_zassenhausSubspace_iff, zero_add] at hmem
      change listToZMod2 n (st.2.map Prod.snd)[i.val] ∈ _
      rw [List.getElem_map]
      exact hmem
    · intro c hc
      obtain ⟨hc1, hc2⟩ := hc
      have h0c : ((0 : Fin n → ZMod 2), c) ∈ zassenhausSubspace n b₁ b₂ :=
        ⟨hc1, by simpa using hc2⟩
      have hspan : ((0 : Fin n → ZMod 2), c) ∈
          Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.length =>
            (listToZMod2 n st.1[i].2.1, listToZMod2 n st.1[i].2.2)) ⊔
          Submodule.span (ZMod 2) (Set.range fun i : Fin st.2.length =>
            ((0 : Fin n → ZMod 2), listToZMod2 n st.2[i].2)) := by
        refine (Submodule.span_le.mpr ?_) (zassenhausSubspace_le_span n b₁ b₂ h0c)
        rintro _ ⟨i, rfl⟩
        exact hgen _ (List.getElem_mem _)
      rw [Submodule.mem_sup] at hspan
      obtain ⟨p, hp, q, hq, hpq⟩ := hspan
      rw [Submodule.mem_span_range_iff_exists_fun] at hp hq
      obtain ⟨a, ha⟩ := hp
      obtain ⟨d, hd⟩ := hq
      have hp1_zero : ∑ i : Fin st.1.length, a i • listToZMod2 n st.1[i].2.1 = 0 := by
        have h1 := congrArg Prod.fst hpq
        rw [← ha, ← hd] at h1
        simpa [Prod.fst_sum] using h1
      have ha_zero : a = 0 := by
        have hlin := isEchelon_linearIndependent hechU
        rw [Fintype.linearIndependent_iff] at hlin
        funext i
        let a' : Fin (st.1.map fun e => (e.1, e.2.1)).length → ZMod 2 :=
          fun j => a (Fin.cast (List.length_map _) j)
        have hsum : ∑ j : Fin (st.1.map fun e => (e.1, e.2.1)).length,
            a' j • listToZMod2 n ((st.1.map fun e => (e.1, e.2.1)).map Prod.snd)[j] = 0 := by
          rw [← hp1_zero]
          refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun j _ => ?_
          simp [a']
        exact hlin a' hsum (Fin.cast (List.length_map _).symm i)
      have hp_zero : p = 0 := by rw [← ha, ha_zero]; simp
      rw [hp_zero, zero_add] at hpq
      have hc_eq : c = ∑ i : Fin st.2.length, d i • listToZMod2 n st.2[i].2 := by
        have h2 := congrArg Prod.snd hpq
        rw [← hd] at h2
        simpa [Prod.snd_sum] using h2.symm
      rw [hc_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      apply listToZMod2_mem_listSpan_of_mem
      exact List.mem_map.mpr ⟨st.2[i.val], List.getElem_mem i.isLt, rfl⟩

/-- Length of `gf2InterBasis n b₁ b₂` is at most `n`. -/
theorem length_gf2InterBasis_le (n : ℕ) (b₁ b₂ : List (List Bool)) :
    (gf2InterBasis n b₁ b₂).length ≤ n := by
  have hinv := zassenhausReduce_inv n (zassenhausSubspace n b₁ b₂) (zassenhausPairs n b₁ b₂)
    (zassenhausPairs_mem n b₁ b₂)
  simpa [gf2InterBasis] using isEchelon_length_le hinv.2.1

/-- **Correctness of affine coset intersection**: `gf2AffineInter n s₁ b₁ s₂ b₂` returns `some x`
with `x.length = n` and `x ∈ (s₁ + span b₁) ∩ (s₂ + span b₂)` iff the affine intersection is
nonempty. -/
theorem gf2AffineInter_spec (n : ℕ) (s₁ : List Bool) (b₁ : List (List Bool))
    (s₂ : List Bool) (b₂ : List (List Bool)) :
    (∀ x, gf2AffineInter n s₁ b₁ s₂ b₂ = some x →
      x.length = n ∧
      listToZMod2 n x + listToZMod2 n s₁ ∈ listSpan n b₁ ∧
      listToZMod2 n x + listToZMod2 n s₂ ∈ listSpan n b₂) ∧
    (gf2AffineInter n s₁ b₁ s₂ b₂ = none ↔
      ∀ x : Fin n → ZMod 2,
        ¬ (x + listToZMod2 n s₁ ∈ listSpan n b₁ ∧ x + listToZMod2 n s₂ ∈ listSpan n b₂)) := by
  set st := zassenhausReduce n (zassenhausPairs n b₁ b₂)
  have hinv := zassenhausReduce_inv n (zassenhausSubspace n b₁ b₂) (zassenhausPairs n b₁ b₂)
    (zassenhausPairs_mem n b₁ b₂)
  obtain ⟨hechU, _, _, hmemU, _, hgen⟩ := hinv
  set red := gf2ReducePair n st.1 (gf2Xor n s₁ s₂, List.replicate n false)
  have hS_U_le : Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.length =>
        (listToZMod2 n st.1[i].2.1, listToZMod2 n st.1[i].2.2)) ≤
      zassenhausSubspace n b₁ b₂ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmemU _ (List.getElem_mem _)
  have hred_mem : (listToZMod2 n red.1 + (listToZMod2 n s₁ + listToZMod2 n s₂),
      listToZMod2 n red.2) ∈ zassenhausSubspace n b₁ b₂ := by
    have hdiff := gf2ReducePair_sub_mem_span (n := n) st.1 (gf2Xor n s₁ s₂, List.replicate n false)
    have hmem := hS_U_le hdiff
    change (listToZMod2 n red.1 + listToZMod2 n (gf2Xor n s₁ s₂),
      listToZMod2 n red.2 + listToZMod2 n (List.replicate n false)) ∈ _ at hmem
    simpa only [gf2Xor, listToZMod2_listXor_pair, listToZMod2_replicate_false, add_zero] using hmem
  constructor
  · intro x hx
    unfold gf2AffineInter at hx
    change (gf2FirstOne n red.1).elim (some (gf2Xor n s₁ red.2)) (fun _ => none) = some x at hx
    rcases h1 : gf2FirstOne n red.1 with _ | p
    · simp only [h1, Option.elim_none, Option.some.injEq] at hx
      subst hx
      have hred1_zero : listToZMod2 n red.1 = 0 := gf2FirstOne_eq_none h1
      rw [hred1_zero, zero_add, mem_zassenhausSubspace_iff] at hred_mem
      refine ⟨length_gf2Xor n s₁ red.2, ?_, ?_⟩
      · rw [gf2Xor, listToZMod2_listXor_pair, add_comm (listToZMod2 n s₁), add_assoc,
          zmod2_add_self, add_zero]
        exact hred_mem.1
      · rw [gf2Xor, listToZMod2_listXor_pair]
        have heq : listToZMod2 n s₁ + listToZMod2 n red.2 + listToZMod2 n s₂ =
            listToZMod2 n s₁ + listToZMod2 n s₂ + listToZMod2 n red.2 := by abel
        rw [heq]
        exact hred_mem.2
    · simp only [h1, Option.elim_some, reduceCtorEq] at hx
  · unfold gf2AffineInter
    change (gf2FirstOne n red.1).elim (some (gf2Xor n s₁ red.2)) (fun _ => none) = none ↔ _
    constructor
    · intro hnone x ⟨hx1, hx2⟩
      have hsum : listToZMod2 n s₁ + listToZMod2 n s₂ ∈
          listSpan n ((st.1.map fun e => (e.1, e.2.1)).map Prod.snd) := by
        have hmemZ : (listToZMod2 n s₁ + listToZMod2 n s₂, x + listToZMod2 n s₁) ∈
            zassenhausSubspace n b₁ b₂ := by
          refine ⟨hx1, ?_⟩
          have heq : (listToZMod2 n s₁ + listToZMod2 n s₂) + (x + listToZMod2 n s₁) =
              x + listToZMod2 n s₂ := by
            calc _ = x + listToZMod2 n s₂ + (listToZMod2 n s₁ + listToZMod2 n s₁) := by abel
              _ = x + listToZMod2 n s₂ := by simp [zmod2_add_self]
          rwa [heq]
        have hspan : (listToZMod2 n s₁ + listToZMod2 n s₂, x + listToZMod2 n s₁) ∈
            Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.length =>
              (listToZMod2 n st.1[i].2.1, listToZMod2 n st.1[i].2.2)) ⊔
            Submodule.span (ZMod 2) (Set.range fun i : Fin st.2.length =>
              ((0 : Fin n → ZMod 2), listToZMod2 n st.2[i].2)) := by
          refine (Submodule.span_le.mpr ?_) (zassenhausSubspace_le_span n b₁ b₂ hmemZ)
          rintro _ ⟨i, rfl⟩
          exact hgen _ (List.getElem_mem _)
        rw [Submodule.mem_sup] at hspan
        obtain ⟨p, hp, q, hq, hpq⟩ := hspan
        rw [Submodule.mem_span_range_iff_exists_fun] at hp hq
        obtain ⟨a, ha⟩ := hp
        obtain ⟨d, hd⟩ := hq
        have hfst := congrArg Prod.fst hpq
        rw [← ha, ← hd] at hfst
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
          add_zero] at hfst
        rw [← hfst, mem_listSpan_iff]
        refine ⟨fun i => a ⟨i.val, by simpa using i.isLt⟩, ?_⟩
        refine Finset.sum_equiv (finCongr (by simp)) (fun _ => by simp) fun i _ => ?_
        simp
      have hzero : listToZMod2 n red.1 = 0 := by
        rw [show red.1 = gf2ReduceVec n (st.1.map fun e => (e.1, e.2.1)) (gf2Xor n s₁ s₂) from
          gf2ReducePair_fst_eq n st.1 _]
        exact gf2ReduceVec_eq_zero_of_mem_span hechU
          (by simpa [gf2Xor, listToZMod2_listXor_pair] using hsum)
      rw [gf2FirstOne_eq_none_iff.mpr hzero, Option.elim_none] at hnone
      exact absurd hnone (Option.some_ne_none _)
    · intro hno
      rcases h1 : gf2FirstOne n red.1 with _ | p
      · exfalso
        have hred1_zero : listToZMod2 n red.1 = 0 := gf2FirstOne_eq_none h1
        rw [hred1_zero, zero_add, mem_zassenhausSubspace_iff] at hred_mem
        refine hno (listToZMod2 n s₁ + listToZMod2 n red.2) ⟨?_, ?_⟩
        · have heq : listToZMod2 n s₁ + listToZMod2 n red.2 + listToZMod2 n s₁ =
              listToZMod2 n red.2 := by
            rw [add_comm (listToZMod2 n s₁), add_assoc, zmod2_add_self, add_zero]
          rw [heq]; exact hred_mem.1
        · have heq : listToZMod2 n s₁ + listToZMod2 n red.2 + listToZMod2 n s₂ =
              listToZMod2 n s₁ + listToZMod2 n s₂ + listToZMod2 n red.2 := by abel
          rw [heq]; exact hred_mem.2
      · simp

/-- `listSpan` of the standard basis vectors excluding index `i` is `coordZeroSubspace i`. -/
theorem listSpan_stdBasisWithout {n : ℕ} (i : Fin n) :
    listSpan n (((List.range n).filter (fun j => j != i.val)).map (BitString.listSingle n)) =
      coordZeroSubspace i := by
  ext s
  constructor
  · intro hs
    set L := ((List.range n).filter (fun j => j != i.val)).map (BitString.listSingle n)
    obtain ⟨coeffs, rfl⟩ := mem_listSpan_iff.mp hs
    rw [mem_coordZeroSubspace_iff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hkmem : L[k.val] ∈ L := List.getElem_mem k.isLt
    obtain ⟨j, hjf, hjr⟩ := List.mem_map.mp hkmem
    obtain ⟨hjrng, hjne⟩ := List.mem_filter.mp hjf
    change coeffs k * listToZMod2 n L[k.val] i = 0
    rw [← hjr, listToZMod2_listSingle ⟨j, List.mem_range.mp hjrng⟩, Pi.single_eq_of_ne, mul_zero]
    intro heq
    have : j = i.val := (congrArg Fin.val heq).symm
    simp [this] at hjne
  · intro hsi
    rw [mem_coordZeroSubspace_iff] at hsi
    have hs : s = ∑ j : Fin n, s j • Pi.single j (1 : ZMod 2) := by
      ext k; simp [Pi.single_apply]
    rw [hs]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      rw [hsi, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [← listToZMod2_listSingle j]
      apply listToZMod2_mem_listSpan_of_mem
      refine List.mem_map.mpr ⟨j.val, List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, ?_⟩, rfl⟩
      simp [Fin.ext_iff] at hji
      simp [hji]

/-- **Correctness of `gf2RestrictZero`**: `gf2RestrictZero n i.val b` is a basis of
`listSpan n b ⊓ coordZeroSubspace i`. -/
theorem gf2RestrictZero_isListBasis {n : ℕ} (i : Fin n) (b : List (List Bool)) :
    IsListBasis n (gf2RestrictZero n i.val b) (listSpan n b ⊓ coordZeroSubspace i) := by
  unfold gf2RestrictZero
  rw [← listSpan_stdBasisWithout i]
  exact gf2InterBasis_isListBasis n b _

end Papers.arxiv_2211_01776
