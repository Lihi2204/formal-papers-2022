module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v1),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Facial Subcycles and $4$-Regular Pinched-Face Counterexample

Minimal facial subcycles and pinched-face counterexample for `arXiv:2210.15162v1` (Section 2):

1. **Minimal simple subcycles per face**
   (`Papers.arxiv_2210_15162.exists_isCycle_le_rotationFaceDegree`): every face of a graph
   rotation system (`SimpleGraph.IsGraphRotation`) on a finite simple graph of minimum degree at
   least $2$ contains a simple cycle of length at most `SimpleGraph.rotationFaceDegree G ρ f` all
   of whose darts bound that face.
2. **$4$-regular planar pinched-face witness**
   (`Papers.arxiv_2210_15162.fourRegularPinchedGraph`,
   `Papers.arxiv_2210_15162.fourRegularPinchedGraph_counterexample`): a face boundary walk in a
   minimum-genus embedding of a connected $4$-regular simple graph need not itself be a simple
   cycle, as demonstrated by two pierced octahedra joined at a cut-vertex.

## Main declarations

* `Papers.arxiv_2210_15162.exists_isCycle_le_rotationFaceDegree`.
* `Papers.arxiv_2210_15162.fourRegularPinchedGraph`,
  `Papers.arxiv_2210_15162.fourRegularPinchedGraph_def`,
  `Papers.arxiv_2210_15162.fourRegularPinchedGraph_adj`,
  `Papers.arxiv_2210_15162.instDecidableRelFourRegularPinchedGraphAdj`,
  `Papers.arxiv_2210_15162.fourRegularPinchedGraph_counterexample`.

## Source correspondence

* `arXiv:2210.15162v1`, Section 2:
  * Reduction from short faces to short simple cycles ->
    `Papers.arxiv_2210_15162.exists_isCycle_le_rotationFaceDegree`
  * Counterexample to the remark that every face is a cycle ->
    `Papers.arxiv_2210_15162.fourRegularPinchedGraph`,
    `Papers.arxiv_2210_15162.fourRegularPinchedGraph_counterexample`

## Formalization Notes

* Section 2 (proof of `\label{thm:two}`) remarks that every face is a cycle. In a minimum-genus
  embedding of a connected $4$-regular planar graph with a cut-vertex
  (`Papers.arxiv_2210_15162.fourRegularPinchedGraph`), a face boundary walk can revisit the
  cut-vertex (`Papers.arxiv_2210_15162.fourRegularPinchedGraph_counterexample`) and hence fail
  to be a simple cycle, though every face on a graph of minimum degree at least $2$ contains a
  simple subcycle of length at most its facial degree
  (`Papers.arxiv_2210_15162.exists_isCycle_le_rotationFaceDegree`).
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Minimal Simple Subcycles per Face -/

section FacialSubcycle

private def faceSeqWalk {V : Type*} {G : SimpleGraph V} (seq : ℕ → G.Dart)
    (hstep : ∀ n : ℕ, (seq (n + 1)).fst = (seq n).snd) (i : ℕ) :
    ∀ m : ℕ, G.Walk (seq i).fst (seq (i + m)).fst
  | 0 => Walk.nil
  | m + 1 => (faceSeqWalk seq hstep i m).concat ((hstep (i + m)).symm ▸ (seq (i + m)).adj)

private lemma faceSeqWalk_length {V : Type*} {G : SimpleGraph V} (seq : ℕ → G.Dart)
    (hstep : ∀ n : ℕ, (seq (n + 1)).fst = (seq n).snd) (i m : ℕ) :
    (faceSeqWalk seq hstep i m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [faceSeqWalk, ih]

private lemma faceSeqWalk_darts {V : Type*} {G : SimpleGraph V} (seq : ℕ → G.Dart)
    (hstep : ∀ n : ℕ, (seq (n + 1)).fst = (seq n).snd) (i m : ℕ) :
    (faceSeqWalk seq hstep i m).darts = (List.range m).map (fun j ↦ seq (i + j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hd : (⟨((seq (i + m)).fst, (seq (i + (m + 1))).fst),
        (hstep (i + m)).symm ▸ (seq (i + m)).adj⟩ : G.Dart) = seq (i + m) :=
      Dart.ext _ _ (Prod.ext rfl (hstep (i + m)))
    rw [faceSeqWalk, Walk.concat_eq_append, Walk.darts_append, Walk.darts_cons, Walk.darts_nil,
      ih, List.range_succ, List.map_append, List.map_singleton, hd]

private lemma walk_darts_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).darts = p.darts := by
  subst hu hv
  rfl

/-- **Minimal Simple Subcycle per Face**: on any finite simple graph `G` of minimum degree at least
`2` equipped with a graph rotation system `ρ`, every face `f : SimpleGraph.RotationFace G ρ`
contains a simple cycle `p` of length at most `SimpleGraph.rotationFaceDegree G ρ f` all of whose
darts bound `f`. -/
theorem exists_isCycle_le_rotationFaceDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) (f : RotationFace G ρ) :
    ∃ (v : V) (p : G.Walk v v),
      p.IsCycle ∧ p.length ≤ rotationFaceDegree G ρ f ∧
      ∀ d ∈ p.darts, rotationFaceOf G ρ d = f := by
  classical
  obtain ⟨d₀, hd₀⟩ := rotationFaceOf_surjective G ρ f
  let k := rotationFaceDegree G ρ f
  have hk3 : 3 ≤ k := three_le_rotationFaceDegree hρ hmin f
  let seq : ℕ → G.Dart := fun n ↦ (rotationFacePerm G ρ ^ n) d₀
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = rotationFacePerm G ρ (seq n) := fun n ↦ by
    simp [seq, pow_succ', Perm.mul_apply]
  have hseq_fst : ∀ n : ℕ, (seq (n + 1)).fst = (seq n).snd := fun n ↦ by
    rw [hseq_succ]
    exact rotationFacePerm_fst hρ (seq n)
  have hseq_noback : ∀ n : ℕ, (seq (n + 1)).snd ≠ (seq n).fst := fun n ↦ by
    rw [hseq_succ]
    exact rotationFacePerm_snd_ne_fst hρ (hmin (seq n).snd)
  have hseq_face : ∀ n : ℕ, rotationFaceOf G ρ (seq n) = f := by
    intro n
    induction n with
    | zero => exact hd₀
    | succ n ih => rw [hseq_succ, rotationFaceOf_facePerm, ih]
  have hseq_period : seq k = d₀ := by
    change (rotationFacePerm G ρ ^ k) d₀ = d₀
    rw [Perm.coe_pow, show k = Function.minimalPeriod (rotationFacePerm G ρ) d₀ by
      rw [← rotationFaceDegree_eq_minimalPeriod G ρ d₀, hd₀]]
    exact Function.iterate_minimalPeriod
  let P : ℕ → Prop := fun t ↦ 0 < t ∧ ∃ i : ℕ, (seq (i + t)).fst = (seq i).fst
  have hP_k : P k := ⟨by omega, 0, by simp [seq, hseq_period]⟩
  have hex : ∃ t : ℕ, P t := ⟨k, hP_k⟩
  let t := Nat.find hex
  obtain ⟨ht_pos, i, hi⟩ := Nat.find_spec hex
  change 0 < t at ht_pos
  change (seq (i + t)).fst = (seq i).fst at hi
  have ht_le : t ≤ k := Nat.find_min' hex hP_k
  have ht_ne1 : t ≠ 1 := by
    intro h1
    have hi' := hi
    rw [h1, hseq_fst i] at hi'
    exact (seq i).fst_ne_snd hi'.symm
  have ht_ne2 : t ≠ 2 := by
    intro h2
    have hi' := hi
    rw [h2, hseq_fst (i + 1)] at hi'
    exact hseq_noback i hi'
  have ht3 : 3 ≤ t := by omega
  have hnodup : ((List.range t).map (fun j ↦ (seq (i + j)).fst)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Nat.find_min hex (m := b - a) (by omega) ⟨by omega, i + a, ?_⟩
      rw [show i + a + (b - a) = i + b by omega, hab.symm]
    · refine Nat.find_min hex (m := a - b) (by omega) ⟨by omega, i + b, ?_⟩
      rw [show i + b + (a - b) = i + a by omega, hab]
  let p : G.Walk (seq i).fst (seq i).fst := (faceSeqWalk seq hseq_fst i t).copy rfl hi
  have hp_len : p.length = t := by
    rw [Walk.length_copy, faceSeqWalk_length]
  have hp_darts : p.darts = (List.range t).map (fun j ↦ seq (i + j)) := by
    rw [walk_darts_copy, faceSeqWalk_darts]
  have hp_not_nil : ¬ p.Nil := fun hnil ↦ by
    rw [hnil.eq_nil] at hp_len
    simp only [Walk.length_nil] at hp_len
    omega
  have hp_dropLast : p.dropLast.IsPath := by
    rw [Walk.isPath_def, Walk.support_dropLast hp_not_nil, ← Walk.map_fst_darts, hp_darts,
      List.map_map]
    exact hnodup
  have hp_cycle : p.IsCycle :=
    Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hp_dropLast, by omega⟩
  refine ⟨(seq i).fst, p, hp_cycle, by omega, ?_⟩
  intro d hd
  rw [hp_darts, List.mem_map] at hd
  obtain ⟨j, -, rfl⟩ := hd
  exact hseq_face (i + j)

end FacialSubcycle

/-! ### 2. $4$-Regular Planar Pinched-Face Witness -/

section PinchedCounterexample

private lemma two_mul_card_edges_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = d * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg.degree_eq]
  rw [hconst, mul_comm] at hsum
  exact hsum.symm

private def pinchedNbr : Fin 13 → Fin 4 → Fin 13
  | 0 => fun | 0 => 2 | 1 => 7 | 2 => 8 | 3 => 1
  | 1 => fun | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 6
  | 2 => fun | 0 => 6 | 1 => 4 | 2 => 3 | 3 => 0
  | 3 => fun | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 5
  | 4 => fun | 0 => 2 | 1 => 6 | 2 => 5 | 3 => 3
  | 5 => fun | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 6
  | 6 => fun | 0 => 1 | 1 => 5 | 2 => 4 | 3 => 2
  | 7 => fun | 0 => 0 | 1 => 9 | 2 => 11 | 3 => 12
  | 8 => fun | 0 => 12 | 1 => 10 | 2 => 9 | 3 => 0
  | 9 => fun | 0 => 7 | 1 => 8 | 2 => 10 | 3 => 11
  | 10 => fun | 0 => 8 | 1 => 12 | 2 => 11 | 3 => 9
  | 11 => fun | 0 => 7 | 1 => 9 | 2 => 10 | 3 => 12
  | 12 => fun | 0 => 7 | 1 => 11 | 2 => 10 | 3 => 8

private def pinchedAdjBool (u v : Fin 13) : Bool :=
  pinchedNbr u 0 == v || pinchedNbr u 1 == v || pinchedNbr u 2 == v || pinchedNbr u 3 == v

private lemma pinchedAdjBool_irrefl : ∀ u : Fin 13, pinchedAdjBool u u = false := by
  decide

private lemma pinchedNbr_inj :
    ∀ (u : Fin 13) (i j : Fin 4), pinchedNbr u i = pinchedNbr u j → i = j := by
  decide

private lemma pinchedNbr_mem : ∀ (u : Fin 13) (i : Fin 4),
    pinchedAdjBool u (pinchedNbr u i) = true := by
  decide

private lemma pinchedAdjBool_iff_exists (u v : Fin 13) :
    pinchedAdjBool u v = true ↔ ∃ i : Fin 4, pinchedNbr u i = v := by
  revert u v
  decide

/-- Explicit undirected edge set of `Papers.arxiv_2210_15162.fourRegularPinchedGraph` (`26`
edges: `4` incident to the cut-vertex `0`, `11` on the left pierced octahedron `{1..6}`, and `11`
on the right pierced octahedron `{7..12}`). -/
private def pinchedEdgeFinset : Finset (Sym2 (Fin 13)) :=
  {s(0, 1), s(0, 2), s(0, 7), s(0, 8),
   s(1, 3), s(1, 5), s(1, 6), s(2, 3), s(2, 4), s(2, 6),
   s(3, 4), s(3, 5), s(4, 5), s(4, 6), s(5, 6),
   s(7, 9), s(7, 11), s(7, 12), s(8, 9), s(8, 10), s(8, 12),
   s(9, 10), s(9, 11), s(10, 11), s(10, 12), s(11, 12)}

private lemma pinchedAdjBool_iff_mem_edges (u v : Fin 13) :
    pinchedAdjBool u v = true ↔ s(u, v) ∈ pinchedEdgeFinset := by
  revert u v
  decide

/-- The **pinched $4$-regular planar graph** on `Fin 13`: two copies of the octahedron minus one
edge (`{1..6}` missing `{1, 2}` and `{7..12}` missing `{7, 8}`) joined at the cut-vertex `0` via
edges to `{1, 2, 7, 8}`. -/
def fourRegularPinchedGraph : SimpleGraph (Fin 13) :=
  SimpleGraph.fromEdgeSet
    ({s(0, 1), s(0, 2), s(0, 7), s(0, 8),
      s(1, 3), s(1, 5), s(1, 6), s(2, 3), s(2, 4), s(2, 6),
      s(3, 4), s(3, 5), s(4, 5), s(4, 6), s(5, 6),
      s(7, 9), s(7, 11), s(7, 12), s(8, 9), s(8, 10), s(8, 12),
      s(9, 10), s(9, 11), s(10, 11), s(10, 12), s(11, 12)} : Set (Sym2 (Fin 13)))

lemma fourRegularPinchedGraph_def :
    fourRegularPinchedGraph =
      SimpleGraph.fromEdgeSet
        ({s(0, 1), s(0, 2), s(0, 7), s(0, 8),
          s(1, 3), s(1, 5), s(1, 6), s(2, 3), s(2, 4), s(2, 6),
          s(3, 4), s(3, 5), s(4, 5), s(4, 6), s(5, 6),
          s(7, 9), s(7, 11), s(7, 12), s(8, 9), s(8, 10), s(8, 12),
          s(9, 10), s(9, 11), s(10, 11), s(10, 12), s(11, 12)} : Set (Sym2 (Fin 13))) := by rfl

lemma fourRegularPinchedGraph_adj (u v : Fin 13) :
    fourRegularPinchedGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 7), s(0, 8),
        s(1, 3), s(1, 5), s(1, 6), s(2, 3), s(2, 4), s(2, 6),
        s(3, 4), s(3, 5), s(4, 5), s(4, 6), s(5, 6),
        s(7, 9), s(7, 11), s(7, 12), s(8, 9), s(8, 10), s(8, 12),
        s(9, 10), s(9, 11), s(10, 11), s(10, 12), s(11, 12)} : Finset (Sym2 (Fin 13))) ∧
        u ≠ v := by
  simp [fourRegularPinchedGraph_def, SimpleGraph.fromEdgeSet_adj]

private lemma fourRegularPinchedGraph_adj_iff_bool (u v : Fin 13) :
    fourRegularPinchedGraph.Adj u v ↔ pinchedAdjBool u v = true := by
  rw [fourRegularPinchedGraph_def, SimpleGraph.fromEdgeSet_adj, pinchedAdjBool_iff_mem_edges]
  constructor
  · rintro ⟨hmem, -⟩
    simpa [pinchedEdgeFinset] using hmem
  · intro hmem
    refine ⟨by simpa [pinchedEdgeFinset] using hmem, ?_⟩
    rintro rfl
    have h1 := (pinchedAdjBool_iff_mem_edges u u).mpr hmem
    rw [pinchedAdjBool_irrefl] at h1
    exact Bool.false_ne_true h1

/-- Computable `DecidableRel` for `Papers.arxiv_2210_15162.fourRegularPinchedGraph.Adj`. -/
scoped instance instDecidableRelFourRegularPinchedGraphAdj :
    DecidableRel fourRegularPinchedGraph.Adj := fun u v ↦
  decidable_of_iff
    (s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 7), s(0, 8),
      s(1, 3), s(1, 5), s(1, 6), s(2, 3), s(2, 4), s(2, 6),
      s(3, 4), s(3, 5), s(4, 5), s(4, 6), s(5, 6),
      s(7, 9), s(7, 11), s(7, 12), s(8, 9), s(8, 10), s(8, 12),
      s(9, 10), s(9, 11), s(10, 11), s(10, 12), s(11, 12)} : Finset (Sym2 (Fin 13))) ∧ u ≠ v)
    (by simp [fourRegularPinchedGraph_def, SimpleGraph.fromEdgeSet_adj])

private lemma fourRegularPinchedGraph_adj_nbr (u : Fin 13) (i : Fin 4) :
    fourRegularPinchedGraph.Adj u (pinchedNbr u i) :=
  (fourRegularPinchedGraph_adj_iff_bool u (pinchedNbr u i)).mpr (pinchedNbr_mem u i)

private def pinchedToDart (x : Fin 13 × Fin 4) : fourRegularPinchedGraph.Dart :=
  ⟨(x.1, pinchedNbr x.1 x.2), fourRegularPinchedGraph_adj_nbr x.1 x.2⟩

private noncomputable def pinchedDartEquiv : Fin 13 × Fin 4 ≃ fourRegularPinchedGraph.Dart :=
  Equiv.ofBijective pinchedToDart
    ⟨fun x y h ↦ by
      have h1 : x.1 = y.1 := congrArg (fun d : fourRegularPinchedGraph.Dart ↦ d.fst) h
      have h2 : pinchedNbr x.1 x.2 = pinchedNbr y.1 y.2 :=
        congrArg (fun d : fourRegularPinchedGraph.Dart ↦ d.snd) h
      cases x with | mk u i =>
      cases y with | mk v j =>
      dsimp only at h1 h2
      subst h1
      exact Prod.ext rfl (pinchedNbr_inj u i j h2),
     fun d ↦ by
      have hb := (fourRegularPinchedGraph_adj_iff_bool d.fst d.snd).mp d.adj
      obtain ⟨i, hi⟩ := (pinchedAdjBool_iff_exists d.fst d.snd).mp hb
      exact ⟨(d.fst, i), Dart.ext _ _ (Prod.ext rfl hi)⟩⟩

private def pinchedRot0 : Perm (Fin 13 × Fin 4) :=
  (Equiv.refl (Fin 13)).prodCongr (finRotate 4)

private noncomputable def pinchedRot : Perm fourRegularPinchedGraph.Dart :=
  pinchedDartEquiv.permCongr pinchedRot0

private lemma pinchedRot0_zpow (k : ℤ) (x : Fin 13 × Fin 4) :
    (pinchedRot0 ^ k) x = (x.1, (finRotate 4 ^ k) x.2) := by
  refine Int.induction_on k (by simp) ?_ ?_
  · intro n ih
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih,
      zpow_add, zpow_one, Perm.mul_apply]
    rfl
  · intro n ih
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih,
      zpow_add, zpow_neg_one, Perm.mul_apply]
    rfl

private lemma permCongr_zpow_apply {X Y : Type*} (e : X ≃ Y) (g : Perm X) (k : ℤ) (y : Y) :
    ((e.permCongr g) ^ k) y = e ((g ^ k) (e.symm y)) := by
  refine Int.induction_on k (by simp) ?_ ?_
  · intro n ih
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, zpow_add, zpow_one, Perm.mul_apply]
  · intro n ih
    have hinv : (e.permCongr g)⁻¹ = e.permCongr g⁻¹ :=
      inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun z ↦ by simp [Equiv.permCongr_apply])
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih,
      hinv, Equiv.permCongr_apply, Equiv.symm_apply_apply, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma isGraphRotation_pinchedRot : IsGraphRotation fourRegularPinchedGraph pinchedRot := by
  intro d₁ d₂
  let x₁ := pinchedDartEquiv.symm d₁
  let x₂ := pinchedDartEquiv.symm d₂
  have hd₁ : d₁ = pinchedDartEquiv x₁ := (pinchedDartEquiv.apply_symm_apply d₁).symm
  have hd₂ : d₂ = pinchedDartEquiv x₂ := (pinchedDartEquiv.apply_symm_apply d₂).symm
  have hfst₁ : d₁.fst = x₁.1 := by rw [hd₁]; rfl
  have hfst₂ : d₂.fst = x₂.1 := by rw [hd₂]; rfl
  rw [hfst₁, hfst₂]
  constructor
  · rintro ⟨k, hk⟩
    rw [show pinchedRot = pinchedDartEquiv.permCongr pinchedRot0 from rfl,
      permCongr_zpow_apply] at hk
    have hx := pinchedDartEquiv.injective (hk.trans hd₂)
    rw [pinchedRot0_zpow] at hx
    have hx1 := congrArg Prod.fst hx
    exact hx1
  · intro h1
    have hsc : (finRotate 4).SameCycle x₁.2 x₂.2 := by
      have h0 : TauCeti.orbitCount (finRotate 4) ≤ 1 := by simp [TauCeti.orbitCount_finRotate]
      exact (TauCeti.orbitCount_le_one_iff.mp h0) x₁.2 x₂.2
    obtain ⟨k, hk⟩ := hsc
    refine ⟨k, ?_⟩
    rw [show pinchedRot = pinchedDartEquiv.permCongr pinchedRot0 from rfl,
      permCongr_zpow_apply, show pinchedDartEquiv.symm d₁ = x₁ from rfl,
      pinchedRot0_zpow, h1, hk, ← hd₂]

private def pinchedFaceStep0 : Fin 13 × Fin 4 → Fin 13 × Fin 4
  | (0, 0) => (2, 2) | (0, 1) => (7, 3) | (0, 2) => (8, 2) | (0, 3) => (1, 3)
  | (1, 0) => (0, 2) | (1, 1) => (3, 3) | (1, 2) => (5, 3) | (1, 3) => (6, 3)
  | (2, 0) => (6, 2) | (2, 1) => (4, 3) | (2, 2) => (3, 0) | (2, 3) => (0, 3)
  | (3, 0) => (1, 0) | (3, 1) => (2, 1) | (3, 2) => (4, 2) | (3, 3) => (5, 0)
  | (4, 0) => (2, 0) | (4, 1) => (6, 1) | (4, 2) => (5, 1) | (4, 3) => (3, 1)
  | (5, 0) => (1, 1) | (5, 1) => (3, 2) | (5, 2) => (4, 1) | (5, 3) => (6, 0)
  | (6, 0) => (1, 2) | (6, 1) => (5, 2) | (6, 2) => (4, 0) | (6, 3) => (2, 3)
  | (7, 0) => (0, 0) | (7, 1) => (9, 3) | (7, 2) => (11, 3) | (7, 3) => (12, 3)
  | (8, 0) => (12, 2) | (8, 1) => (10, 3) | (8, 2) => (9, 0) | (8, 3) => (0, 1)
  | (9, 0) => (7, 0) | (9, 1) => (8, 1) | (9, 2) => (10, 2) | (9, 3) => (11, 0)
  | (10, 0) => (8, 0) | (10, 1) => (12, 1) | (10, 2) => (11, 1) | (10, 3) => (9, 1)
  | (11, 0) => (7, 1) | (11, 1) => (9, 2) | (11, 2) => (10, 1) | (11, 3) => (12, 0)
  | (12, 0) => (7, 2) | (12, 1) => (11, 2) | (12, 2) => (10, 0) | (12, 3) => (8, 3)

private lemma pinchedFaceStep0_spec : ∀ x : Fin 13 × Fin 4,
    (pinchedRot0 (pinchedFaceStep0 x)).1 = pinchedNbr x.1 x.2 ∧
    pinchedNbr (pinchedRot0 (pinchedFaceStep0 x)).1 (pinchedRot0 (pinchedFaceStep0 x)).2 = x.1 := by
  decide

private lemma rotationFacePerm_pinchedRot_apply (x : Fin 13 × Fin 4) :
    rotationFacePerm fourRegularPinchedGraph pinchedRot (pinchedDartEquiv x) =
      pinchedDartEquiv (pinchedFaceStep0 x) := by
  apply pinchedRot.injective
  rw [rotationFacePerm_apply]
  have h1 : pinchedRot (pinchedRot⁻¹ (pinchedDartEquiv x).symm) = (pinchedDartEquiv x).symm := by
    simp
  rw [h1]
  change (pinchedDartEquiv x).symm =
    (pinchedDartEquiv.permCongr pinchedRot0) (pinchedDartEquiv (pinchedFaceStep0 x))
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  obtain ⟨ha, hb⟩ := pinchedFaceStep0_spec x
  exact Dart.ext _ _ (Prod.ext ha.symm hb.symm)

private def pinchedFaceIdx : Fin 13 × Fin 4 → Fin 15
  | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 0 | (0, 3) => 2
  | (1, 0) => 0 | (1, 1) => 3 | (1, 2) => 4 | (1, 3) => 2
  | (2, 0) => 5 | (2, 1) => 6 | (2, 2) => 0 | (2, 3) => 2
  | (3, 0) => 0 | (3, 1) => 6 | (3, 2) => 7 | (3, 3) => 3
  | (4, 0) => 5 | (4, 1) => 8 | (4, 2) => 7 | (4, 3) => 6
  | (5, 0) => 3 | (5, 1) => 7 | (5, 2) => 8 | (5, 3) => 4
  | (6, 0) => 4 | (6, 1) => 8 | (6, 2) => 5 | (6, 3) => 2
  | (7, 0) => 0 | (7, 1) => 9 | (7, 2) => 10 | (7, 3) => 1
  | (8, 0) => 11 | (8, 1) => 12 | (8, 2) => 0 | (8, 3) => 1
  | (9, 0) => 0 | (9, 1) => 12 | (9, 2) => 13 | (9, 3) => 9
  | (10, 0) => 11 | (10, 1) => 14 | (10, 2) => 13 | (10, 3) => 12
  | (11, 0) => 9 | (11, 1) => 13 | (11, 2) => 14 | (11, 3) => 10
  | (12, 0) => 10 | (12, 1) => 14 | (12, 2) => 11 | (12, 3) => 1

private def pinchedFaceRep : Fin 15 → Fin 13 × Fin 4
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 3) | 3 => (1, 1) | 4 => (1, 2)
  | 5 => (2, 0) | 6 => (2, 1) | 7 => (3, 2) | 8 => (4, 1) | 9 => (7, 1)
  | 10 => (7, 2) | 11 => (8, 0) | 12 => (8, 1) | 13 => (9, 2) | 14 => (10, 1)

private lemma pinchedFaceIdx_step :
    ∀ x : Fin 13 × Fin 4, pinchedFaceIdx (pinchedFaceStep0 x) = pinchedFaceIdx x := by
  decide

private lemma pinchedFaceIdx_rep :
    ∀ k : Fin 15, pinchedFaceIdx (pinchedFaceRep k) = k := by
  decide

private lemma fourRegularPinchedGraph_connected : fourRegularPinchedGraph.Connected := by
  have hadj (u : Fin 13) (i : Fin 4) : fourRegularPinchedGraph.Reachable u (pinchedNbr u i) :=
    Adj.reachable (fourRegularPinchedGraph_adj_nbr u i)
  have hreach : ∀ v : Fin 13, fourRegularPinchedGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact hadj 0 3
    · exact hadj 0 0
    · exact (hadj 0 3).trans (hadj 1 1)
    · exact (hadj 0 0).trans (hadj 2 1)
    · exact (hadj 0 3).trans (hadj 1 2)
    · exact (hadj 0 3).trans (hadj 1 3)
    · exact hadj 0 1
    · exact hadj 0 2
    · exact (hadj 0 1).trans (hadj 7 1)
    · exact (hadj 0 2).trans (hadj 8 1)
    · exact (hadj 0 1).trans (hadj 7 2)
    · exact (hadj 0 1).trans (hadj 7 3)
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma fourRegularPinchedGraph_isRegularOfDegree_four :
    fourRegularPinchedGraph.IsRegularOfDegree 4 := by
  intro v
  rw [← card_neighborSet_eq_degree]
  let f : Fin 4 → fourRegularPinchedGraph.neighborSet v :=
    fun i ↦ ⟨pinchedNbr v i, fourRegularPinchedGraph_adj_nbr v i⟩
  have hbij : Function.Bijective f :=
    ⟨fun i j h ↦ pinchedNbr_inj v i j (congrArg Subtype.val h),
     fun ⟨w, hw⟩ ↦ by
       have hb := (fourRegularPinchedGraph_adj_iff_bool v w).mp hw
       obtain ⟨i, hi⟩ := (pinchedAdjBool_iff_exists v w).mp hb
       exact ⟨i, Subtype.ext hi⟩⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f hbij)).symm

/-- **Pinched $4$-Regular Planar Counterexample**:
`Papers.arxiv_2210_15162.fourRegularPinchedGraph` is a connected $4$-regular planar simple graph
(`graphGenus = 0`) admitting a minimum-genus graph rotation system `ρ` with two distinct darts
`d₁ ≠ d₂` on the same face (`SimpleGraph.rotationFaceOf _ ρ d₁ = SimpleGraph.rotationFaceOf _ ρ d₂`)
sharing the same source vertex `d₁.fst = d₂.fst`, showing that a face boundary walk in a
minimum-genus embedding of a connected $4$-regular simple graph need not visit distinct
vertices. -/
theorem fourRegularPinchedGraph_counterexample :
    fourRegularPinchedGraph.Connected ∧
    fourRegularPinchedGraph.IsRegularOfDegree 4 ∧
    fourRegularPinchedGraph.graphGenus = 0 ∧
    ∃ (ρ : Perm fourRegularPinchedGraph.Dart) (d₁ d₂ : fourRegularPinchedGraph.Dart),
      IsGraphRotation fourRegularPinchedGraph ρ ∧
      rotationGenus fourRegularPinchedGraph ρ = fourRegularPinchedGraph.graphGenus ∧
      rotationFaceOf fourRegularPinchedGraph ρ d₁ = rotationFaceOf fourRegularPinchedGraph ρ d₂ ∧
      d₁ ≠ d₂ ∧ d₁.fst = d₂.fst := by
  have hconn := fourRegularPinchedGraph_connected
  have hreg := fourRegularPinchedGraph_isRegularOfDegree_four
  have hρ := isGraphRotation_pinchedRot
  let φ := rotationFacePerm fourRegularPinchedGraph pinchedRot
  let dartLbl : fourRegularPinchedGraph.Dart → Fin 15 :=
    fun d ↦ pinchedFaceIdx (pinchedDartEquiv.symm d)
  have hlbl_step : ∀ d : fourRegularPinchedGraph.Dart, dartLbl (φ d) = dartLbl d := fun d ↦ by
    let x := pinchedDartEquiv.symm d
    have hd : d = pinchedDartEquiv x := (pinchedDartEquiv.apply_symm_apply d).symm
    rw [hd, show φ (pinchedDartEquiv x) =
        rotationFacePerm fourRegularPinchedGraph pinchedRot (pinchedDartEquiv x) from rfl,
      rotationFacePerm_pinchedRot_apply]
    simp only [dartLbl, Equiv.symm_apply_apply]
    exact pinchedFaceIdx_step x
  have hlbl_zpow : ∀ (k : ℤ) (d : fourRegularPinchedGraph.Dart),
      dartLbl ((φ ^ k) d) = dartLbl d := by
    intro k
    refine Int.induction_on k (fun _ ↦ rfl)
      (fun n ih d ↦ by
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hlbl_step, ih])
      (fun n ih d ↦ by
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
        have h := hlbl_step (φ⁻¹ ((φ ^ (-(n : ℤ))) d))
        have h1 : φ (φ⁻¹ ((φ ^ (-(n : ℤ))) d)) = (φ ^ (-(n : ℤ))) d := by simp
        rw [h1] at h
        rw [← h, ih])
  let faceLbl : RotationFace fourRegularPinchedGraph pinchedRot → Fin 15 :=
    fun f ↦ dartLbl (Classical.choose (rotationFaceOf_surjective _ pinchedRot f))
  have hfaceLbl_of : ∀ d : fourRegularPinchedGraph.Dart,
      faceLbl (rotationFaceOf fourRegularPinchedGraph pinchedRot d) = dartLbl d := fun d ↦ by
    have hchoose := Classical.choose_spec
      (rotationFaceOf_surjective fourRegularPinchedGraph pinchedRot
        (rotationFaceOf fourRegularPinchedGraph pinchedRot d))
    obtain ⟨k, hk⟩ := (rotationFaceOf_eq_iff fourRegularPinchedGraph pinchedRot).mp hchoose
    change dartLbl _ = dartLbl d
    conv_rhs => rw [← hk]
    exact (hlbl_zpow k _).symm
  have hsurj_lbl : Function.Surjective faceLbl := fun k ↦
    ⟨rotationFaceOf fourRegularPinchedGraph pinchedRot (pinchedDartEquiv (pinchedFaceRep k)), by
      rw [hfaceLbl_of]
      simp only [dartLbl, Equiv.symm_apply_apply]
      exact pinchedFaceIdx_rep k⟩
  have hF_ge : 15 ≤ Fintype.card (RotationFace fourRegularPinchedGraph pinchedRot) := by
    have h := Fintype.card_le_of_surjective faceLbl hsurj_lbl
    simpa using h
  have h2E : 2 * fourRegularPinchedGraph.edgeFinset.card = 4 * Fintype.card (Fin 13) :=
    two_mul_card_edges_of_isRegularOfDegree hreg
  have hV_card : Fintype.card (Fin 13) = 13 := Fintype.card_fin 13
  have hE_card : fourRegularPinchedGraph.edgeFinset.card = 26 := by omega
  let d₁ := pinchedDartEquiv (0, 0)
  let d₂ := pinchedDartEquiv (0, 2)
  have heuler := euler_formula_of_isGraphRotation hconn ⟨d₁⟩ hρ
  rw [hV_card, hE_card] at heuler
  have hrgen0 : rotationGenus fourRegularPinchedGraph pinchedRot = 0 := by omega
  have hggen0 : fourRegularPinchedGraph.graphGenus = 0 :=
    Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hρ).trans (by omega))
  have hstep4 : pinchedFaceStep0 (pinchedFaceStep0 (pinchedFaceStep0 (pinchedFaceStep0 (0, 0)))) =
      (0, 2) := by decide
  have hsame_face : rotationFaceOf fourRegularPinchedGraph pinchedRot d₁ =
      rotationFaceOf fourRegularPinchedGraph pinchedRot d₂ := by
    have h4 : rotationFaceOf fourRegularPinchedGraph pinchedRot
        (pinchedDartEquiv (pinchedFaceStep0 (pinchedFaceStep0
          (pinchedFaceStep0 (pinchedFaceStep0 (0, 0)))))) =
        rotationFaceOf fourRegularPinchedGraph pinchedRot d₁ := by
      simp only [← rotationFacePerm_pinchedRot_apply, rotationFaceOf_facePerm]
      rfl
    rw [hstep4] at h4
    exact h4.symm
  have hd_ne : d₁ ≠ d₂ := fun h ↦ by
    have h' := pinchedDartEquiv.injective h
    exact absurd (congrArg Prod.snd h') (by decide)
  have hd_fst : d₁.fst = d₂.fst := rfl
  exact ⟨hconn, hreg, hggen0, pinchedRot, d₁, d₂, hρ, hrgen0.trans hggen0.symm,
    hsame_face, hd_ne, hd_fst⟩

end PinchedCounterexample

end Papers.arxiv_2210_15162
