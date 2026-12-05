module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.Defs

/-!
# Equivalences Between Odd-Edge $W$-Magic Total Colorings and Twin Colorings

Formalization of Algorithms 1–4 and the equivalence structure of `thmc:5-equivalent-therems`,
`thmc:more-total-colorings`, and the repaired twin-coloring shift theorem
`them:twin-w-type-total-colorings` from `arXiv:2205.02477`.

## Main declarations

* **Bipartite extremum helpers**: `IsBipartitePartition.nonempty_parts_of_pos`,
  `edgeSet_ncard_pos_of_connected_of_ne`.
* **Algorithms 1–4 and inverses**: `alg1EdgeDifference`, `alg2GracefulDifference`,
  `alg3FelicitousDifference`, `alg3EdgeMagic`, `alg4FelicitousDifferenceY`,
  `oddGracefulOfEdgeMagic`, `oddGracefulOfEdgeDifference`, and `thm_five_equivalent_subset`
  (plus coloring analogues).
* **From set-ordered graceful colorings to odd-edge $W$-magic total colorings**:
  `oddGracefulOfGraceful`, `thm_more_total_colorings`, `thm_more_total_colorings_fixed`.
* **Twin odd-edge $W$-magic total colorings**: `shiftOneColoring`,
  `twin_gracefulDifference_of_setOrdered`, `twin_edgeDifference_of_setOrdered`,
  `twin_edgeMagic_of_setOrdered`, `twin_felicitousDifference_of_setOrdered`.

## Source correspondence

* `thmc:5-equivalent-therems` (L1864–1962): Algorithms 1–4 and explicit inverse constructions.
* `thmc:more-total-colorings` (L1967–1969): `thm_more_total_colorings`.
* `them:twin-w-type-total-colorings` (L2097–2101): `twin_gracefulDifference_of_setOrdered` and
  generalizations across `WMagicKind`.

## Formalization Notes

* In `thmc:5-equivalent-therems`, `(0) ↔ (1)` and `(0) ↔ (2)` (on swapped bipartition `(Y, X)`)
  hold as equivalences, while `(0) → (3)` and `(0) → (4)` are one-way implications: the absolute
  differences in `.felicitousDifference` and `.gracefulDifference` permit sign-mixing and shifted
  constants that cannot be inverted back to odd-graceful, edge-magic, or edge-difference total
  labelings.
* In `them:twin-w-type-total-colorings`, the source omits `IsSetOrdered X Y f.vertex` on `f`; we
  include it explicitly to ensure set-orderedness of `shiftOneColoring G f`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Finite Bipartite Extremum and Edge-Range Helpers -/

section Helpers

variable {V : Type*}

private lemma int_natAbs_sub_comm (a b : ℕ) :
    Int.natAbs ((b : ℤ) - a) = Int.natAbs ((a : ℤ) - b) := by
  rw [← Int.natAbs_neg, neg_sub]

private lemma natAbs_sub_eq_sub_of_lt {a b : ℕ} (h : a < b) :
    Int.natAbs ((a : ℤ) - b) = b - a := by
  have heq : (a : ℤ) - b = -((b - a : ℕ) : ℤ) := by omega
  rw [heq, Int.natAbs_neg, Int.natAbs_natCast]

private lemma natAbs_sub_eq_sub_of_le {a b : ℕ} (h : a ≤ b) :
    Int.natAbs ((b : ℤ) - a) = b - a := by
  have heq : (b : ℤ) - a = ((b - a : ℕ) : ℤ) := by omega
  rw [heq, Int.natAbs_natCast]

/-- On a graph with `1 ≤ G.edgeSet.ncard`, any full bipartition `(X, Y)` has both
parts nonempty. -/
lemma IsBipartitePartition.nonempty_parts_of_pos {G : SimpleGraph V}
    {X Y : Set V} (hPart : IsBipartitePartition G X Y) (hq : 1 ≤ G.edgeSet.ncard) :
    X.Nonempty ∧ Y.Nonempty := by
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hadj : G.Adj u v := by simpa using he
    exact hPart.nonempty_of_adj hadj

/-- A connected finite graph with two distinct vertices has at least one edge. -/
lemma edgeSet_ncard_pos_of_connected_of_ne [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) {u v : V} (hne : u ≠ v) : 1 ≤ G.edgeSet.ncard := by
  obtain ⟨p⟩ := hConn u v
  have hlen : 0 < p.length := by
    by_contra h0
    have hl : p.length = 0 := by omega
    exact hne (Walk.eq_of_length_eq_zero hl)
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj _ =>
    exact Nat.one_le_iff_ne_zero.mpr
      (mt (Set.ncard_eq_zero (Set.toFinite G.edgeSet)).mp
        (Set.Nonempty.ne_empty ⟨s(u, w), hadj⟩))

/-- Any vertex map `f : V → ℕ` with `0 ∈ range f` and `∀ v, f v < 2 * q` forces `1 ≤ q`. -/
lemma edgeSet_ncard_pos_of_lt_two_mul {G : SimpleGraph V} {f : V → ℕ}
    (hlt : ∀ v, f v < 2 * G.edgeSet.ncard) (hzero : ∃ v, f v = 0) :
    1 ≤ G.edgeSet.ncard := by
  obtain ⟨v, _⟩ := hzero; have := hlt v; omega

/-- On a nonempty graph, any `IsOddEdgeWMagicTotalSpec` forces `1 ≤ G.edgeSet.ncard`. -/
lemma edgeSet_ncard_pos_of_oddEdgeWMagic [Nonempty V] {kind : WMagicKind}
    {G : SimpleGraph V} {f : TotalColoring G} {k : ℕ}
    (hf : IsOddEdgeWMagicTotalSpec kind G f k) : 1 ≤ G.edgeSet.ncard := by
  obtain ⟨v⟩ := ‹Nonempty V›; have := hf.1 v; omega

/-- Maximum value of `f` on a nonempty subset `S` of a finite vertex type `V`. -/
noncomputable def partSetMax [Finite V] (S : Set V) (f : V → ℕ) (hS : S.Nonempty) : ℕ := by
  classical
  let _inst : Fintype V := Fintype.ofFinite V
  let fs : Finset V := Finset.univ.filter (· ∈ S)
  have hfs : fs.Nonempty := let ⟨v, hv⟩ := hS; ⟨v, by simp [fs, hv]⟩
  exact fs.sup' hfs f

/-- Minimum value of `f` on a nonempty subset `S` of a finite vertex type `V`. -/
noncomputable def partSetMin [Finite V] (S : Set V) (f : V → ℕ) (hS : S.Nonempty) : ℕ := by
  classical
  let _inst : Fintype V := Fintype.ofFinite V
  let fs : Finset V := Finset.univ.filter (· ∈ S)
  have hfs : fs.Nonempty := let ⟨v, hv⟩ := hS; ⟨v, by simp [fs, hv]⟩
  exact fs.inf' hfs f

lemma le_partSetMax [Finite V] {S : Set V} (f : V → ℕ) (hS : S.Nonempty) {x : V} (hx : x ∈ S) :
    f x ≤ partSetMax S f hS := by
  classical unfold partSetMax; exact Finset.le_sup' f (by simp [hx])

lemma exists_eq_partSetMax [Finite V] {S : Set V} (f : V → ℕ) (hS : S.Nonempty) :
    ∃ x ∈ S, f x = partSetMax S f hS := by
  classical
  unfold partSetMax
  let _inst : Fintype V := Fintype.ofFinite V
  let fs : Finset V := Finset.univ.filter (· ∈ S)
  have hfs : fs.Nonempty := let ⟨v, hv⟩ := hS; ⟨v, by simp [fs, hv]⟩
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hfs f
  exact ⟨x, by simpa [fs] using hx, hfx.symm⟩

lemma partSetMax_lt_of_forall_lt [Finite V] {S : Set V} (f : V → ℕ) (hS : S.Nonempty) {M : ℕ}
    (hM : ∀ x ∈ S, f x < M) : partSetMax S f hS < M := by
  obtain ⟨x, hx, hfx⟩ := exists_eq_partSetMax f hS; rw [← hfx]; exact hM x hx

lemma partSetMin_le [Finite V] {S : Set V} (f : V → ℕ) (hS : S.Nonempty) {y : V} (hy : y ∈ S) :
    partSetMin S f hS ≤ f y := by
  classical unfold partSetMin; exact Finset.inf'_le f (by simp [hy])

lemma exists_eq_partSetMin [Finite V] {S : Set V} (f : V → ℕ) (hS : S.Nonempty) :
    ∃ y ∈ S, f y = partSetMin S f hS := by
  classical
  unfold partSetMin
  let _inst : Fintype V := Fintype.ofFinite V
  let fs : Finset V := Finset.univ.filter (· ∈ S)
  have hfs : fs.Nonempty := let ⟨v, hv⟩ := hS; ⟨v, by simp [fs, hv]⟩
  obtain ⟨y, hy, hfy⟩ := Finset.exists_mem_eq_inf' hfs f
  exact ⟨y, by simpa [fs] using hy, hfy.symm⟩

lemma partSetMin_le_partSetMax [Finite V] {S : Set V} (f : V → ℕ) (hS : S.Nonempty) :
    partSetMin S f hS ≤ partSetMax S f hS := by
  have ⟨x, hx⟩ := hS
  exact (partSetMin_le f hS hx).trans (le_partSetMax f hS hx)

lemma partSetMax_lt_partSetMin_of_isSetOrdered [Finite V] {X Y : Set V} {f : V → ℕ}
    (hOrd : IsSetOrdered X Y f) (hX : X.Nonempty) (hY : Y.Nonempty) :
    partSetMax X f hX < partSetMin Y f hY := by
  obtain ⟨x, hx, hfx⟩ := exists_eq_partSetMax f hX
  obtain ⟨y, hy, hfy⟩ := exists_eq_partSetMin f hY
  rw [← hfx, ← hfy]; exact hOrd x hx y hy

private lemma one_mem_oddInterval {q : ℕ} (hq : 1 ≤ q) : 1 ∈ oddInterval q := by
  rw [mem_oddInterval_iff]; exact ⟨⟨0, by omega⟩, by omega⟩

private lemma two_mul_sub_one_mem_oddInterval {q : ℕ} (hq : 1 ≤ q) :
    2 * q - 1 ∈ oddInterval q := by
  rw [mem_oddInterval_iff]; exact ⟨⟨q - 1, by omega⟩, by omega⟩

private lemma two_mul_sub_mem_oddInterval {q n : ℕ} (hn : n ∈ oddInterval q) :
    2 * q - n ∈ oddInterval q := by
  rw [mem_oddInterval_iff] at hn ⊢; rcases hn with ⟨⟨k, rfl⟩, hlt⟩
  exact ⟨⟨q - 1 - k, by omega⟩, by omega⟩

private lemma two_mul_sub_sub_cancel_of_mem_oddInterval {q n : ℕ} (hn : n ∈ oddInterval q) :
    2 * q - (2 * q - n) = n := by
  rw [mem_oddInterval_iff] at hn; omega

private lemma exists_adj_mem_of_edge_range {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) (e : G.EdgeLabeling ℕ) {S : Set ℕ}
    (hRange : Set.range e = S) {n : ℕ} (hn : n ∈ S) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ hadj : G.Adj x y, e.get x y hadj = n := by
  have hn' : n ∈ Set.range e := hRange ▸ hn
  obtain ⟨⟨ed, he⟩, hfe⟩ := hn'
  induction ed using Sym2.inductionOn with
  | hf u v =>
    have hadj : G.Adj u v := he
    have hval : e.get u v hadj = n := hfe
    rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, hu, v, hv, hadj, hval⟩
    · exact ⟨v, hv, u, hu, hadj.symm, (e.get_comm u v hadj.symm).trans hval⟩

private lemma range_edgeLabeling_two_mul_sub {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) {q : ℕ}
    (e : G.EdgeLabeling ℕ) (hRange : Set.range e = oddInterval q)
    (e' : G.EdgeLabeling ℕ)
    (he' : ∀ u v (h : G.Adj u v), e'.get u v h = 2 * q - e.get u v h) :
    Set.range e' = oddInterval q := by
  ext n; constructor
  · rintro ⟨⟨ed, he⟩, rfl⟩
    induction ed using Sym2.inductionOn with
    | hf u v =>
      have hadj : G.Adj u v := he
      have hed : e.get u v hadj ∈ oddInterval q := by
        rw [← hRange]; exact ⟨⟨s(u, v), hadj⟩, rfl⟩
      change e'.get u v hadj ∈ oddInterval q; rw [he' u v hadj]
      exact two_mul_sub_mem_oddInterval hed
  · intro hn
    obtain ⟨x, _, y, _, hadj, hxy⟩ :=
      exists_adj_mem_of_edge_range hPart e hRange (two_mul_sub_mem_oddInterval hn)
    refine ⟨⟨s(x, y), hadj⟩, ?_⟩
    change e'.get x y hadj = n; rw [he' x y hadj, hxy]
    exact two_mul_sub_sub_cancel_of_mem_oddInterval hn

private lemma injective_iff_of_isSetOrdered_same {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) {f g : V → ℕ}
    (hfOrd : IsSetOrdered X Y f) (hgOrd : IsSetOrdered X Y g)
    (hX : ∀ u ∈ X, ∀ v ∈ X, f u = f v ↔ g u = g v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, f u = f v ↔ g u = g v) :
    Function.Injective f ↔ Function.Injective g := by
  constructor
  · intro hinj u v hguv
    apply hinj
    rcases hPart.mem_or_mem u with hu | hu <;> rcases hPart.mem_or_mem v with hv | hv
    · exact (hX u hu v hv).mpr hguv
    · exact absurd hguv (ne_of_lt (hgOrd u hu v hv))
    · exact absurd hguv.symm (ne_of_lt (hgOrd v hv u hu))
    · exact (hY u hu v hv).mpr hguv
  · intro hinj u v hfuv
    apply hinj
    rcases hPart.mem_or_mem u with hu | hu <;> rcases hPart.mem_or_mem v with hv | hv
    · exact (hX u hu v hv).mp hfuv
    · exact absurd hfuv (ne_of_lt (hfOrd u hu v hv))
    · exact absurd hfuv.symm (ne_of_lt (hfOrd v hv u hu))
    · exact (hY u hu v hv).mp hfuv

private lemma injective_iff_of_isSetOrdered_swap {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) {f g : V → ℕ}
    (hfOrd : IsSetOrdered X Y f) (hgOrd : IsSetOrdered Y X g)
    (hX : ∀ u ∈ X, ∀ v ∈ X, f u = f v ↔ g u = g v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, f u = f v ↔ g u = g v) :
    Function.Injective f ↔ Function.Injective g := by
  constructor
  · intro hinj u v hguv
    apply hinj
    rcases hPart.mem_or_mem u with hu | hu <;> rcases hPart.mem_or_mem v with hv | hv
    · exact (hX u hu v hv).mpr hguv
    · exact absurd hguv.symm (ne_of_lt (hgOrd v hv u hu))
    · exact absurd hguv (ne_of_lt (hgOrd u hu v hv))
    · exact (hY u hu v hv).mpr hguv
  · intro hinj u v hfuv
    apply hinj
    rcases hPart.mem_or_mem u with hu | hu <;> rcases hPart.mem_or_mem v with hv | hv
    · exact (hX u hu v hv).mp hfuv
    · exact absurd hfuv (ne_of_lt (hfOrd u hu v hv))
    · exact absurd hfuv.symm (ne_of_lt (hfOrd v hv u hu))
    · exact (hY u hu v hv).mp hfuv

end Helpers

/-! ### 2. Algorithms 1–4 and Equivalence Structure (`thmc:5-equivalent-therems`) -/

section Algorithms

variable {V : Type*}

/-- Algorithm 1 (`f^*_{oed}`): linear dual transforming a set-ordered odd-graceful labeling or
coloring `f` on `(X, Y)` into a set-ordered odd-edge edge-difference total labeling or coloring
on `(Y, X)` with constant `2 * q`. -/
noncomputable def alg1EdgeDifference (G : SimpleGraph V) (f : V → ℕ) : TotalColoring G :=
  TotalColoring.mk'
    (fun w ↦ 2 * G.edgeSet.ncard - 1 - f w)
    (fun x y _ ↦ 2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y))
    (by intro x y _; rw [int_natAbs_sub_comm])

@[simp, grind =]
lemma alg1EdgeDifference_vertex (G : SimpleGraph V) (f : V → ℕ) (w : V) :
    (alg1EdgeDifference G f).vertex w = 2 * G.edgeSet.ncard - 1 - f w := rfl

@[simp, grind =]
lemma alg1EdgeDifference_edgeVal (G : SimpleGraph V) (f : V → ℕ) (x y : V) (h : G.Adj x y) :
    (alg1EdgeDifference G f).edgeVal x y h =
      2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y) := rfl

/-- Algorithm 2 (`g^*_{ogd}`): linear transformation sending a set-ordered odd-graceful labeling
or coloring `f` on `(X, Y)` to a set-ordered odd-edge graceful-difference total labeling or
coloring on `(X, Y)` with constant `min f(Y) - max f(X) - 1`. -/
noncomputable def alg2GracefulDifference [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) : TotalColoring G := by
  classical
  exact TotalColoring.mk'
    (fun w ↦ if w ∈ X then partSetMax X f hX - f w
      else 2 * G.edgeSet.ncard - 1 + partSetMin Y f hY - f w)
    (fun x y _ ↦ 2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y))
    (by intro x y _; rw [int_natAbs_sub_comm])

lemma alg2GracefulDifference_vertex_left [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hX : X.Nonempty) (hY : Y.Nonempty) {x : V} (hx : x ∈ X) :
    (alg2GracefulDifference G X Y f hX hY).vertex x = partSetMax X f hX - f x := by
  classical simp [alg2GracefulDifference, hx]

lemma alg2GracefulDifference_vertex_right [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    {y : V} (hy : y ∈ Y) :
    (alg2GracefulDifference G X Y f hX hY).vertex y =
      2 * G.edgeSet.ncard - 1 + partSetMin Y f hY - f y := by
  classical
  have hnx : y ∉ X := hPart.notMem_left_of_mem hy
  simp [alg2GracefulDifference, hnx]

@[simp, grind =]
lemma alg2GracefulDifference_edgeVal [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) (x y : V) (h : G.Adj x y) :
    (alg2GracefulDifference G X Y f hX hY).edgeVal x y h =
      2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y) := by
  classical simp [alg2GracefulDifference]

/-- Algorithm 3a (`h_{ofd}`): `X`-reflection preserving `Y` and edge values, sending a
set-ordered odd-graceful labeling or coloring `f` on `(X, Y)` to a set-ordered odd-edge
felicitous-difference total labeling or coloring with constant `max f(X)`. -/
noncomputable def alg3FelicitousDifference [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (hX : X.Nonempty) : TotalColoring G := by
  classical
  exact TotalColoring.mk'
    (fun w ↦ if w ∈ X then partSetMax X f hX - f w else f w)
    (fun x y _ ↦ Int.natAbs ((f x : ℤ) - f y))
    (by intro x y _; rw [int_natAbs_sub_comm])

lemma alg3FelicitousDifference_vertex_left [Finite V] {G : SimpleGraph V} {X : Set V}
    {f : V → ℕ} (hX : X.Nonempty) {x : V} (hx : x ∈ X) :
    (alg3FelicitousDifference G X f hX).vertex x = partSetMax X f hX - f x := by
  classical simp [alg3FelicitousDifference, hx]

lemma alg3FelicitousDifference_vertex_right [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y) (hX : X.Nonempty) {y : V} (hy : y ∈ Y) :
    (alg3FelicitousDifference G X f hX).vertex y = f y := by
  classical
  have hnx : y ∉ X := hPart.notMem_left_of_mem hy
  simp [alg3FelicitousDifference, hnx]

@[simp, grind =]
lemma alg3FelicitousDifference_edgeVal [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (hX : X.Nonempty) (x y : V) (h : G.Adj x y) :
    (alg3FelicitousDifference G X f hX).edgeVal x y h = Int.natAbs ((f x : ℤ) - f y) := by
  classical simp [alg3FelicitousDifference]

/-- Algorithm 3b (`h^*_{ofd}`): `X`-reflection with dual edge colors `2q - f(xy)`, sending a
set-ordered odd-graceful labeling or coloring `f` on `(X, Y)` to a set-ordered odd-edge
edge-magic total labeling or coloring with constant `2 * q + max f(X)`. -/
noncomputable def alg3EdgeMagic [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (hX : X.Nonempty) : TotalColoring G := by
  classical
  exact TotalColoring.mk'
    (fun w ↦ if w ∈ X then partSetMax X f hX - f w else f w)
    (fun x y _ ↦ 2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y))
    (by intro x y _; rw [int_natAbs_sub_comm])

lemma alg3EdgeMagic_vertex_left [Finite V] {G : SimpleGraph V} {X : Set V}
    {f : V → ℕ} (hX : X.Nonempty) {x : V} (hx : x ∈ X) :
    (alg3EdgeMagic G X f hX).vertex x = partSetMax X f hX - f x := by
  classical simp [alg3EdgeMagic, hx]

lemma alg3EdgeMagic_vertex_right [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y) (hX : X.Nonempty) {y : V} (hy : y ∈ Y) :
    (alg3EdgeMagic G X f hX).vertex y = f y := by
  classical
  have hnx : y ∉ X := hPart.notMem_left_of_mem hy
  simp [alg3EdgeMagic, hnx]

@[simp, grind =]
lemma alg3EdgeMagic_edgeVal [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (hX : X.Nonempty) (x y : V) (h : G.Adj x y) :
    (alg3EdgeMagic G X f hX).edgeVal x y h =
      2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y) := by
  classical simp [alg3EdgeMagic]

/-- Algorithm 4 (`h^*_{setY}`): `Y`-reflection with dual edge colors `2q - f(xy)`, sending a
set-ordered odd-graceful labeling or coloring `f` on `(X, Y)` to a set-ordered odd-edge
felicitous-difference total labeling or coloring with constant `min f(Y) - 1`. -/
noncomputable def alg4FelicitousDifferenceY [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (hY : Y.Nonempty) : TotalColoring G := by
  classical
  exact TotalColoring.mk'
    (fun w ↦ if w ∈ X then f w else 2 * G.edgeSet.ncard - 1 + partSetMin Y f hY - f w)
    (fun x y _ ↦ 2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y))
    (by intro x y _; rw [int_natAbs_sub_comm])

lemma alg4FelicitousDifferenceY_vertex_left [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hY : Y.Nonempty) {x : V} (hx : x ∈ X) :
    (alg4FelicitousDifferenceY G X Y f hY).vertex x = f x := by
  classical simp [alg4FelicitousDifferenceY, hx]

lemma alg4FelicitousDifferenceY_vertex_right [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y) (hY : Y.Nonempty) {y : V} (hy : y ∈ Y) :
    (alg4FelicitousDifferenceY G X Y f hY).vertex y =
      2 * G.edgeSet.ncard - 1 + partSetMin Y f hY - f y := by
  classical
  have hnx : y ∉ X := hPart.notMem_left_of_mem hy
  simp [alg4FelicitousDifferenceY, hnx]

@[simp, grind =]
lemma alg4FelicitousDifferenceY_edgeVal [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (hY : Y.Nonempty) (x y : V) (h : G.Adj x y) :
    (alg4FelicitousDifferenceY G X Y f hY).edgeVal x y h =
      2 * G.edgeSet.ncard - Int.natAbs ((f x : ℤ) - f y) := by
  classical simp [alg4FelicitousDifferenceY]

private lemma edgeDiff_lt_two_mul_of_range {G : SimpleGraph V} {f : V → ℕ}
    (hRange : Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard)
    {u v : V} (hadj : G.Adj u v) :
    Int.natAbs ((f u : ℤ) - f v) < 2 * G.edgeSet.ncard := by
  have hm : Int.natAbs ((f u : ℤ) - f v) ∈ oddInterval G.edgeSet.ncard := by
    rw [← hRange]; exact ⟨⟨s(u, v), hadj⟩, rfl⟩
  exact (mem_oddInterval_iff.mp hm).2

private lemma alg1EdgeDifference_spec {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y)
    (hlt : ∀ v, f v < 2 * G.edgeSet.ncard) (hzero : ∃ v, f v = 0)
    (hRange : Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsSetOrderedOddEdgeWMagicTotalSpec .edgeDifference G Y X
      (alg1EdgeDifference G f) (2 * G.edgeSet.ncard) ∧
      (Function.Injective (alg1EdgeDifference G f).vertex ↔ Function.Injective f) := by
  set q := G.edgeSet.ncard
  have hq : 1 ≤ q := edgeSet_ncard_pos_of_lt_two_mul hlt hzero
  have hSpec : IsSetOrderedOddEdgeWMagicTotalSpec .edgeDifference G Y X
      (alg1EdgeDifference G f) (2 * q) := by
    refine ⟨hPart.symm, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v; have := hlt v; change 2 * q - 1 - f v < 2 * q; omega
    · exact range_edgeLabeling_two_mul_sub hPart (edgeDiffLabeling G f) hRange _
        (fun _ _ _ ↦ rfl)
    · intro u v hadj
      rw [wMagicEq_edgeDifference]
      refine ⟨by omega, ?_⟩
      have hu := hlt u; have hv := hlt v
      have hed := edgeDiff_lt_two_mul_of_range hRange hadj
      change (2 * q - Int.natAbs ((f u : ℤ) - f v)) +
        Int.natAbs (((2 * q - 1 - f u : ℕ) : ℤ) - (2 * q - 1 - f v : ℕ)) = 2 * q
      have hsub : Int.natAbs (((2 * q - 1 - f u : ℕ) : ℤ) - (2 * q - 1 - f v : ℕ)) =
          Int.natAbs ((f u : ℤ) - f v) := by
        rw [← Int.natAbs_neg]; congr 1; omega
      rw [hsub]; omega
    · intro y hy x hx
      have hxy := hOrd x hx y hy; have := hlt y
      change 2 * q - 1 - f y < 2 * q - 1 - f x; omega
  refine ⟨hSpec, (injective_iff_of_isSetOrdered_swap hPart hOrd hSpec.2.2 ?_ ?_).symm⟩
  · intro u _ v _; have := hlt u; have := hlt v
    change f u = f v ↔ 2 * q - 1 - f u = 2 * q - 1 - f v; omega
  · intro u _ v _; have := hlt u; have := hlt v
    change f u = f v ↔ 2 * q - 1 - f u = 2 * q - 1 - f v; omega

/-- Algorithm 1 on labelings: `(0) → (2)` on swapped bipartition `(Y, X)`. -/
theorem alg1EdgeDifference_labeling {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedOddGracefulLabeling G X Y f) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference G Y X
      (alg1EdgeDifference G f) (2 * G.edgeSet.ncard) := by
  have h := alg1EdgeDifference_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  exact ⟨h.1, h.2.mpr hf.2.1.1⟩

/-- Algorithm 1 on colorings: `(0) → (2)` on swapped bipartition `(Y, X)`. -/
theorem alg1EdgeDifference_coloring {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedOddGracefulColoring G X Y f) :
    IsSetOrderedOddEdgeWMagicTotalColoring .edgeDifference G Y X
      (alg1EdgeDifference G f) (2 * G.edgeSet.ncard) := by
  have h := alg1EdgeDifference_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  exact ⟨h.1, fun hinj ↦ hf.2.1.1 (h.2.mp hinj)⟩

private lemma alg2GracefulDifference_spec [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y)
    (hlt : ∀ v, f v < 2 * G.edgeSet.ncard)
    (hRange : Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalSpec .gracefulDifference G X Y
      (alg2GracefulDifference G X Y f hX hY) (partSetMin Y f hY - partSetMax X f hX - 1) ∧
      (Function.Injective (alg2GracefulDifference G X Y f hX hY).vertex ↔
        Function.Injective f) := by
  set q := G.edgeSet.ncard
  set maxX := partSetMax X f hX
  set minY := partSetMin Y f hY
  have hMaxLtMin : maxX < minY := partSetMax_lt_partSetMin_of_isSetOrdered hOrd hX hY
  have hSpec : IsSetOrderedOddEdgeWMagicTotalSpec .gracefulDifference G X Y
      (alg2GracefulDifference G X Y f hX hY) (minY - maxX - 1) := by
    refine ⟨hPart, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rcases hPart.mem_or_mem v with hv | hv
      · rw [alg2GracefulDifference_vertex_left hX hY hv]
        obtain ⟨x₀, _, hfx₀⟩ := exists_eq_partSetMax f hX
        have := hlt x₀; omega
      · rw [alg2GracefulDifference_vertex_right hPart hX hY hv]
        have := partSetMin_le f hY hv; have := hlt v; omega
    · exact range_edgeLabeling_two_mul_sub hPart (edgeDiffLabeling G f) hRange _
        (fun u v hadj ↦ alg2GracefulDifference_edgeVal G X Y f hX hY u v hadj)
    · intro u v hadj
      rw [wMagicEq_gracefulDifference, alg2GracefulDifference_edgeVal]
      have hedge_lt := edgeDiff_lt_two_mul_of_range hRange hadj
      rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [alg2GracefulDifference_vertex_left hX hY hu,
          alg2GracefulDifference_vertex_right hPart hX hY hv]
        have hfx_le := le_partSetMax f hX hu; have hmin_le := partSetMin_le f hY hv
        have hfy_lt := hlt v; have hlt_uv := hOrd u hu v hv
        rw [natAbs_sub_eq_sub_of_lt hlt_uv]
        have hglt : maxX - f u < 2 * q - 1 + minY - f v := by omega
        rw [natAbs_sub_eq_sub_of_lt hglt]
        have hdiff : ((2 * q - 1 + minY - f v - (maxX - f u) : ℕ) : ℤ) -
            ((2 * q - (f v - f u) : ℕ) : ℤ) = ((minY - maxX - 1 : ℕ) : ℤ) := by omega
        change Int.natAbs _ = _; rw [hdiff, Int.natAbs_natCast]
      · rw [alg2GracefulDifference_vertex_right hPart hX hY hu,
          alg2GracefulDifference_vertex_left hX hY hv]
        have hfy_le := le_partSetMax f hX hv; have hmin_le := partSetMin_le f hY hu
        have hfu_lt := hlt u; have hlt_vu := hOrd v hv u hu
        rw [int_natAbs_sub_comm (f v) (f u), natAbs_sub_eq_sub_of_lt hlt_vu]
        have hglt : maxX - f v < 2 * q - 1 + minY - f u := by omega
        rw [natAbs_sub_eq_sub_of_le hglt.le]
        have hdiff : ((2 * q - 1 + minY - f u - (maxX - f v) : ℕ) : ℤ) -
            ((2 * q - (f u - f v) : ℕ) : ℤ) = ((minY - maxX - 1 : ℕ) : ℤ) := by omega
        change Int.natAbs _ = _; rw [hdiff, Int.natAbs_natCast]
    · intro x hx y hy
      rw [alg2GracefulDifference_vertex_left hX hY hx,
        alg2GracefulDifference_vertex_right hPart hX hY hy]
      have := le_partSetMax f hX hx; have := hlt y; omega
  refine ⟨hSpec, (injective_iff_of_isSetOrdered_same hPart hOrd hSpec.2.2 ?_ ?_).symm⟩
  · intro u hu v hv
    rw [alg2GracefulDifference_vertex_left hX hY hu,
      alg2GracefulDifference_vertex_left hX hY hv]
    have := le_partSetMax f hX hu; have := le_partSetMax f hX hv; omega
  · intro u hu v hv
    rw [alg2GracefulDifference_vertex_right hPart hX hY hu,
      alg2GracefulDifference_vertex_right hPart hX hY hv]
    have := hlt u; have := hlt v; omega

/-- Algorithm 2 on labelings: `(0) → (4)`. -/
theorem alg2GracefulDifference_labeling [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedOddGracefulLabeling G X Y f) (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference G X Y
      (alg2GracefulDifference G X Y f hX hY) (partSetMin Y f hY - partSetMax X f hX - 1) := by
  have h := alg2GracefulDifference_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.2 hf.2.2 hX hY
  exact ⟨h.1, h.2.mpr hf.2.1.1⟩

/-- Algorithm 2 on colorings: `(0) → (4)`. -/
theorem alg2GracefulDifference_coloring [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedOddGracefulColoring G X Y f) (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference G X Y
      (alg2GracefulDifference G X Y f hX hY) (partSetMin Y f hY - partSetMax X f hX - 1) := by
  have h := alg2GracefulDifference_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.2 hf.2.2 hX hY
  exact ⟨h.1, fun hinj ↦ hf.2.1.1 (h.2.mp hinj)⟩

private lemma alg3FelicitousDifference_spec [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y)
    (hlt : ∀ v, f v < 2 * G.edgeSet.ncard)
    (hRange : Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) (hX : X.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalSpec .felicitousDifference G X Y
      (alg3FelicitousDifference G X f hX) (partSetMax X f hX) ∧
      (Function.Injective (alg3FelicitousDifference G X f hX).vertex ↔
        Function.Injective f) := by
  set maxX := partSetMax X f hX
  have hSpec : IsSetOrderedOddEdgeWMagicTotalSpec .felicitousDifference G X Y
      (alg3FelicitousDifference G X f hX) maxX := by
    refine ⟨hPart, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rcases hPart.mem_or_mem v with hv | hv
      · rw [alg3FelicitousDifference_vertex_left hX hv]
        obtain ⟨x₀, _, _⟩ := exists_eq_partSetMax f hX; have := hlt x₀; omega
      · rw [alg3FelicitousDifference_vertex_right hPart hX hv]; exact hlt v
    · ext n; constructor
      · rintro ⟨⟨e, he⟩, rfl⟩
        induction e using Sym2.inductionOn with
        | hf u v =>
          have hadj : G.Adj u v := he
          change (alg3FelicitousDifference G X f hX).edgeVal u v hadj ∈
            oddInterval G.edgeSet.ncard
          rw [alg3FelicitousDifference_edgeVal, ← hRange]; exact ⟨⟨s(u, v), hadj⟩, rfl⟩
      · intro hn
        obtain ⟨x, _, y, _, hadj, hxy⟩ :=
          exists_adj_mem_of_edge_range hPart (edgeDiffLabeling G f) hRange hn
        refine ⟨⟨s(x, y), hadj⟩, ?_⟩
        change (alg3FelicitousDifference G X f hX).edgeVal x y hadj = n
        simpa [alg3FelicitousDifference_edgeVal] using hxy
    · intro u v hadj
      rw [wMagicEq_felicitousDifference, alg3FelicitousDifference_edgeVal]
      rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [alg3FelicitousDifference_vertex_left hX hu,
          alg3FelicitousDifference_vertex_right hPart hX hv]
        have hfx := le_partSetMax f hX hu; have hlt_uv := hOrd u hu v hv
        rw [natAbs_sub_eq_sub_of_lt hlt_uv]
        have hdiff : ((partSetMax X f hX - f u : ℕ) : ℤ) + (f v : ℤ) -
            ((f v - f u : ℕ) : ℤ) = (partSetMax X f hX : ℤ) := by omega
        change Int.natAbs _ = _; rw [hdiff, Int.natAbs_natCast]
      · rw [alg3FelicitousDifference_vertex_right hPart hX hu,
          alg3FelicitousDifference_vertex_left hX hv]
        have hfy := le_partSetMax f hX hv; have hlt_vu := hOrd v hv u hu
        rw [int_natAbs_sub_comm (f v) (f u), natAbs_sub_eq_sub_of_lt hlt_vu]
        have hdiff : (f u : ℤ) + ((partSetMax X f hX - f v : ℕ) : ℤ) -
            ((f u - f v : ℕ) : ℤ) = (partSetMax X f hX : ℤ) := by omega
        change Int.natAbs _ = _; rw [hdiff, Int.natAbs_natCast]
    · intro x hx y hy
      rw [alg3FelicitousDifference_vertex_left hX hx,
        alg3FelicitousDifference_vertex_right hPart hX hy]
      obtain ⟨x₀, hx₀, _⟩ := exists_eq_partSetMax f hX; have := hOrd x₀ hx₀ y hy; omega
  refine ⟨hSpec, (injective_iff_of_isSetOrdered_same hPart hOrd hSpec.2.2 ?_ ?_).symm⟩
  · intro u hu v hv
    rw [alg3FelicitousDifference_vertex_left hX hu,
      alg3FelicitousDifference_vertex_left hX hv]
    have := le_partSetMax f hX hu; have := le_partSetMax f hX hv; omega
  · intro u hu v hv
    rw [alg3FelicitousDifference_vertex_right hPart hX hu,
      alg3FelicitousDifference_vertex_right hPart hX hv]

/-- Algorithm 3a on labelings: `(0) → (3)`. -/
theorem alg3FelicitousDifference_labeling [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hf : IsSetOrderedOddGracefulLabeling G X Y f) (hX : X.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference G X Y
      (alg3FelicitousDifference G X f hX) (partSetMax X f hX) := by
  have h := alg3FelicitousDifference_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.2 hf.2.2 hX
  exact ⟨h.1, h.2.mpr hf.2.1.1⟩

/-- Algorithm 3a on colorings: `(0) → (3)`. -/
theorem alg3FelicitousDifference_coloring [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hf : IsSetOrderedOddGracefulColoring G X Y f) (hX : X.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference G X Y
      (alg3FelicitousDifference G X f hX) (partSetMax X f hX) := by
  have h := alg3FelicitousDifference_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.2 hf.2.2 hX
  exact ⟨h.1, fun hinj ↦ hf.2.1.1 (h.2.mp hinj)⟩

private lemma alg3EdgeMagic_spec [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y)
    (hlt : ∀ v, f v < 2 * G.edgeSet.ncard) (hzero : ∃ v, f v = 0)
    (hRange : Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) (hX : X.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalSpec .edgeMagic G X Y
      (alg3EdgeMagic G X f hX) (2 * G.edgeSet.ncard + partSetMax X f hX) ∧
      (Function.Injective (alg3EdgeMagic G X f hX).vertex ↔ Function.Injective f) := by
  set q := G.edgeSet.ncard
  have hq : 1 ≤ q := edgeSet_ncard_pos_of_lt_two_mul hlt hzero
  set maxX := partSetMax X f hX
  have hSpec : IsSetOrderedOddEdgeWMagicTotalSpec .edgeMagic G X Y
      (alg3EdgeMagic G X f hX) (2 * q + maxX) := by
    refine ⟨hPart, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rcases hPart.mem_or_mem v with hv | hv
      · rw [alg3EdgeMagic_vertex_left hX hv]
        obtain ⟨x₀, _, _⟩ := exists_eq_partSetMax f hX; have := hlt x₀; omega
      · rw [alg3EdgeMagic_vertex_right hPart hX hv]; exact hlt v
    · exact range_edgeLabeling_two_mul_sub hPart (edgeDiffLabeling G f) hRange _
        (fun u v hadj ↦ alg3EdgeMagic_edgeVal G X f hX u v hadj)
    · intro u v hadj
      rw [wMagicEq_edgeMagic, alg3EdgeMagic_edgeVal]
      refine ⟨by omega, ?_⟩
      have hedge_lt := edgeDiff_lt_two_mul_of_range hRange hadj
      rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [alg3EdgeMagic_vertex_left hX hu, alg3EdgeMagic_vertex_right hPart hX hv]
        have hfx := le_partSetMax f hX hu; have hlt_uv := hOrd u hu v hv
        rw [natAbs_sub_eq_sub_of_lt hlt_uv]; omega
      · rw [alg3EdgeMagic_vertex_right hPart hX hu, alg3EdgeMagic_vertex_left hX hv]
        have hfy := le_partSetMax f hX hv; have hlt_vu := hOrd v hv u hu
        rw [int_natAbs_sub_comm (f v) (f u), natAbs_sub_eq_sub_of_lt hlt_vu]; omega
    · intro x hx y hy
      rw [alg3EdgeMagic_vertex_left hX hx, alg3EdgeMagic_vertex_right hPart hX hy]
      obtain ⟨x₀, hx₀, _⟩ := exists_eq_partSetMax f hX; have := hOrd x₀ hx₀ y hy; omega
  refine ⟨hSpec, (injective_iff_of_isSetOrdered_same hPart hOrd hSpec.2.2 ?_ ?_).symm⟩
  · intro u hu v hv
    rw [alg3EdgeMagic_vertex_left hX hu, alg3EdgeMagic_vertex_left hX hv]
    have := le_partSetMax f hX hu; have := le_partSetMax f hX hv; omega
  · intro u hu v hv
    rw [alg3EdgeMagic_vertex_right hPart hX hu, alg3EdgeMagic_vertex_right hPart hX hv]

/-- Algorithm 3b on labelings: `(0) → (1)`. -/
theorem alg3EdgeMagic_labeling [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedOddGracefulLabeling G X Y f) (hX : X.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic G X Y
      (alg3EdgeMagic G X f hX) (2 * G.edgeSet.ncard + partSetMax X f hX) := by
  have h := alg3EdgeMagic_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2 hX
  exact ⟨h.1, h.2.mpr hf.2.1.1⟩

/-- Algorithm 3b on colorings: `(0) → (1)`. -/
theorem alg3EdgeMagic_coloring [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedOddGracefulColoring G X Y f) (hX : X.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalColoring .edgeMagic G X Y
      (alg3EdgeMagic G X f hX) (2 * G.edgeSet.ncard + partSetMax X f hX) := by
  have h := alg3EdgeMagic_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2 hX
  exact ⟨h.1, fun hinj ↦ hf.2.1.1 (h.2.mp hinj)⟩

private lemma alg4FelicitousDifferenceY_spec [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hPart : IsBipartitePartition G X Y)
    (hlt : ∀ v, f v < 2 * G.edgeSet.ncard)
    (hRange : Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalSpec .felicitousDifference G X Y
      (alg4FelicitousDifferenceY G X Y f hY) (partSetMin Y f hY - 1) ∧
      (Function.Injective (alg4FelicitousDifferenceY G X Y f hY).vertex ↔
        Function.Injective f) := by
  set q := G.edgeSet.ncard
  set minY := partSetMin Y f hY
  have hmin_pos : 1 ≤ minY := by
    obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy, _⟩ := exists_eq_partSetMin f hY
    have := hOrd x hx y hy; omega
  have hSpec : IsSetOrderedOddEdgeWMagicTotalSpec .felicitousDifference G X Y
      (alg4FelicitousDifferenceY G X Y f hY) (minY - 1) := by
    refine ⟨hPart, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rcases hPart.mem_or_mem v with hv | hv
      · rw [alg4FelicitousDifferenceY_vertex_left hY hv]; exact hlt v
      · rw [alg4FelicitousDifferenceY_vertex_right hPart hY hv]
        have := partSetMin_le f hY hv; have := hlt v; omega
    · exact range_edgeLabeling_two_mul_sub hPart (edgeDiffLabeling G f) hRange _
        (fun u v hadj ↦ alg4FelicitousDifferenceY_edgeVal G X Y f hY u v hadj)
    · intro u v hadj
      rw [wMagicEq_felicitousDifference, alg4FelicitousDifferenceY_edgeVal]
      have hedge_lt := edgeDiff_lt_two_mul_of_range hRange hadj
      rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [alg4FelicitousDifferenceY_vertex_left hY hu,
          alg4FelicitousDifferenceY_vertex_right hPart hY hv]
        have hmin_le := partSetMin_le f hY hv; have hlt_uv := hOrd u hu v hv; have hfv_lt := hlt v
        rw [natAbs_sub_eq_sub_of_lt hlt_uv]
        have hdiff : (f u : ℤ) + ((2 * q - 1 + minY - f v : ℕ) : ℤ) -
            ((2 * q - (f v - f u) : ℕ) : ℤ) = ((minY - 1 : ℕ) : ℤ) := by omega
        change Int.natAbs _ = _; rw [hdiff, Int.natAbs_natCast]
      · rw [alg4FelicitousDifferenceY_vertex_right hPart hY hu,
          alg4FelicitousDifferenceY_vertex_left hY hv]
        have hmin_le := partSetMin_le f hY hu; have hlt_vu := hOrd v hv u hu; have hfu_lt := hlt u
        rw [int_natAbs_sub_comm (f v) (f u), natAbs_sub_eq_sub_of_lt hlt_vu]
        have hdiff : ((2 * q - 1 + minY - f u : ℕ) : ℤ) + (f v : ℤ) -
            ((2 * q - (f u - f v) : ℕ) : ℤ) = ((minY - 1 : ℕ) : ℤ) := by omega
        change Int.natAbs _ = _; rw [hdiff, Int.natAbs_natCast]
    · intro x hx y hy
      rw [alg4FelicitousDifferenceY_vertex_left hY hx,
        alg4FelicitousDifferenceY_vertex_right hPart hY hy]
      obtain ⟨y₀, hy₀, _⟩ := exists_eq_partSetMin f hY
      have := hOrd x hx y₀ hy₀; have := hlt y; omega
  refine ⟨hSpec, (injective_iff_of_isSetOrdered_same hPart hOrd hSpec.2.2 ?_ ?_).symm⟩
  · intro u hu v hv
    rw [alg4FelicitousDifferenceY_vertex_left hY hu,
      alg4FelicitousDifferenceY_vertex_left hY hv]
  · intro u hu v hv
    rw [alg4FelicitousDifferenceY_vertex_right hPart hY hu,
      alg4FelicitousDifferenceY_vertex_right hPart hY hv]
    have := hlt u; have := hlt v; omega

/-- Algorithm 4 on labelings: `(0) → (3)` via `Y`-reflection. -/
theorem alg4FelicitousDifferenceY_labeling [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hf : IsSetOrderedOddGracefulLabeling G X Y f)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference G X Y
      (alg4FelicitousDifferenceY G X Y f hY) (partSetMin Y f hY - 1) := by
  have h := alg4FelicitousDifferenceY_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.2 hf.2.2 hX hY
  exact ⟨h.1, h.2.mpr hf.2.1.1⟩

/-- Algorithm 4 on colorings: `(0) → (3)` via `Y`-reflection. -/
theorem alg4FelicitousDifferenceY_coloring [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {f : V → ℕ} (hf : IsSetOrderedOddGracefulColoring G X Y f)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference G X Y
      (alg4FelicitousDifferenceY G X Y f hY) (partSetMin Y f hY - 1) := by
  have h := alg4FelicitousDifferenceY_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.2 hf.2.2 hX hY
  exact ⟨h.1, fun hinj ↦ hf.2.1.1 (h.2.mp hinj)⟩

/-- Explicit inverse `(1) → (0)` from a set-ordered odd-edge edge-magic total labeling or
coloring `h` with magic constant `k`: `f(x) = max h(X) - h(x)` on `X` and
`f(y) = h(y) - (k - 2q - max h(X))` on `Y`. -/
noncomputable def oddGracefulOfEdgeMagic [Finite V] (G : SimpleGraph V) (X : Set V)
    (h : TotalColoring G) (k : ℕ) (hX : X.Nonempty) (v : V) : ℕ := by
  classical
  exact if v ∈ X then partSetMax X h.vertex hX - h.vertex v
    else h.vertex v - (k - 2 * G.edgeSet.ncard - partSetMax X h.vertex hX)

lemma oddGracefulOfEdgeMagic_left [Finite V] {G : SimpleGraph V} {X : Set V}
    {h : TotalColoring G} {k : ℕ} (hX : X.Nonempty) {x : V} (hx : x ∈ X) :
    oddGracefulOfEdgeMagic G X h k hX x = partSetMax X h.vertex hX - h.vertex x := by
  classical simp [oddGracefulOfEdgeMagic, hx]

lemma oddGracefulOfEdgeMagic_right [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ} (hPart : IsBipartitePartition G X Y) (hX : X.Nonempty)
    {y : V} (hy : y ∈ Y) :
    oddGracefulOfEdgeMagic G X h k hX y =
      h.vertex y - (k - 2 * G.edgeSet.ncard - partSetMax X h.vertex hX) := by
  classical
  have hnx : y ∉ X := hPart.notMem_left_of_mem hy
  simp [oddGracefulOfEdgeMagic, hnx]

/-- In any set-ordered odd-edge edge-magic total labeling or coloring on a graph with `1 ≤ q`,
the magic constant equals `2 * q + max h(X)`. -/
lemma edgeMagic_const_eq [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalSpec .edgeMagic G X Y h k)
    (hq : 1 ≤ G.edgeSet.ncard) (hX : X.Nonempty) :
    k = 2 * G.edgeSet.ncard + partSetMax X h.vertex hX := by
  set q := G.edgeSet.ncard
  set maxX := partSetMax X h.vertex hX
  have hlower : 2 * q + maxX ≤ k := by
    obtain ⟨x₀, _, y₀, hy₀, hadj₀, he₀⟩ :=
      exists_adj_mem_of_edge_range hh.1 h.edge hh.2.1.2.1 (two_mul_sub_one_mem_oddInterval hq)
    have hm := (wMagicEq_edgeMagic.mp (hh.2.1.2.2 x₀ y₀ hadj₀)).2
    obtain ⟨xmax, hxmax, _⟩ := exists_eq_partSetMax h.vertex hX
    have hlt := hh.2.2 xmax hxmax y₀ hy₀
    change h.edgeVal x₀ y₀ hadj₀ = 2 * q - 1 at he₀; omega
  have hupper : k ≤ 2 * q + maxX := by
    obtain ⟨x₁, hx₁, y₁, _, hadj₁, he₁⟩ :=
      exists_adj_mem_of_edge_range hh.1 h.edge hh.2.1.2.1 (one_mem_oddInterval hq)
    have hm := (wMagicEq_edgeMagic.mp (hh.2.1.2.2 x₁ y₁ hadj₁)).2
    have hle := le_partSetMax h.vertex hX hx₁; have hlt := hh.2.1.1 y₁
    change h.edgeVal x₁ y₁ hadj₁ = 1 at he₁; omega
  omega

/-- Upper bound `k < 2 * q + max h(X) + min h(Y)` for any set-ordered odd-edge edge-magic
total labeling or coloring when `1 ≤ q`. -/
lemma edgeMagic_const_lt [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalSpec .edgeMagic G X Y h k)
    (hq : 1 ≤ G.edgeSet.ncard) (hX : X.Nonempty) (hY : Y.Nonempty) :
    k < 2 * G.edgeSet.ncard + partSetMax X h.vertex hX + partSetMin Y h.vertex hY := by
  rw [edgeMagic_const_eq hh hq hX]
  obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy, _⟩ := exists_eq_partSetMin h.vertex hY
  have := hh.2.2 x hx y hy; omega

private lemma oddGracefulOfEdgeMagic_spec [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalSpec .edgeMagic G X Y h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    ∃ hX : X.Nonempty,
      let f := oddGracefulOfEdgeMagic G X h k hX
      IsBipartitePartition G X Y ∧ (∀ v, f v < 2 * G.edgeSet.ncard) ∧ (∃ v, f v = 0) ∧
        Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard ∧
        IsSetOrdered X Y f ∧ (Function.Injective f ↔ Function.Injective h.vertex) := by
  obtain ⟨hX, hY⟩ := hh.1.nonempty_parts_of_pos hq
  refine ⟨hX, ?_⟩
  set q := G.edgeSet.ncard
  set maxX := partSetMax X h.vertex hX
  have hk : k = 2 * q + maxX := edgeMagic_const_eq hh hq hX
  set f := oddGracefulOfEdgeMagic G X h k hX
  have hf_right : ∀ y ∈ Y, f y = h.vertex y := fun y hy ↦ by
    change oddGracefulOfEdgeMagic G X h k hX y = h.vertex y
    rw [oddGracefulOfEdgeMagic_right hh.1 hX hy, hk]; omega
  have hOrd : IsSetOrdered X Y f := fun x hx y hy ↦ by
    change oddGracefulOfEdgeMagic G X h k hX x < f y
    rw [oddGracefulOfEdgeMagic_left hX hx, hf_right y hy]
    obtain ⟨xmax, hxmax, _⟩ := exists_eq_partSetMax h.vertex hX
    have := hh.2.2 xmax hxmax y hy; omega
  have hlt : ∀ v, f v < 2 * q := fun v ↦ by
    rcases hh.1.mem_or_mem v with hv | hv
    · change oddGracefulOfEdgeMagic G X h k hX v < 2 * q
      rw [oddGracefulOfEdgeMagic_left hX hv]
      obtain ⟨xmax, _, _⟩ := exists_eq_partSetMax h.vertex hX; have := hh.2.1.1 xmax; omega
    · rw [hf_right v hv]; exact hh.2.1.1 v
  have hzero : ∃ v, f v = 0 := by
    obtain ⟨xmax, hxmax, hfxmax⟩ := exists_eq_partSetMax h.vertex hX
    refine ⟨xmax, ?_⟩
    change oddGracefulOfEdgeMagic G X h k hX xmax = 0
    rw [oddGracefulOfEdgeMagic_left hX hxmax, hfxmax, Nat.sub_self]
  have hRange : Set.range (edgeDiffLabeling G f) = oddInterval q := by
    apply range_edgeLabeling_two_mul_sub hh.1 h.edge hh.2.1.2.1
    intro u v hadj
    change Int.natAbs ((f u : ℤ) - f v) = 2 * q - h.edgeVal u v hadj
    have hm := (wMagicEq_edgeMagic.mp (hh.2.1.2.2 u v hadj)).2
    rcases hh.1.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [natAbs_sub_eq_sub_of_lt (hOrd u hu v hv), hf_right v hv]
      have hfu : f u = maxX - h.vertex u := oddGracefulOfEdgeMagic_left hX hu
      have hle := le_partSetMax h.vertex hX hu
      change h.vertex v - f u = _; rw [hfu]; omega
    · rw [int_natAbs_sub_comm (f v) (f u),
        natAbs_sub_eq_sub_of_lt (hOrd v hv u hu), hf_right u hu]
      have hfv : f v = maxX - h.vertex v := oddGracefulOfEdgeMagic_left hX hv
      have hle := le_partSetMax h.vertex hX hv
      change h.vertex u - f v = _; rw [hfv]; omega
  refine ⟨hh.1, hlt, hzero, hRange, hOrd, ?_⟩
  symm
  apply injective_iff_of_isSetOrdered_same hh.1 hh.2.2 hOrd
  · intro u hu v hv
    change h.vertex u = h.vertex v ↔
      oddGracefulOfEdgeMagic G X h k hX u = oddGracefulOfEdgeMagic G X h k hX v
    rw [oddGracefulOfEdgeMagic_left hX hu, oddGracefulOfEdgeMagic_left hX hv]
    have := le_partSetMax h.vertex hX hu; have := le_partSetMax h.vertex hX hv; omega
  · intro u hu v hv; rw [hf_right u hu, hf_right v hv]

/-- Inverse `(1) → (0)` on labelings. -/
theorem oddGracefulOfEdgeMagic_labeling [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic G X Y h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    ∃ hX : X.Nonempty, IsSetOrderedOddGracefulLabeling G X Y
      (oddGracefulOfEdgeMagic G X h k hX) := by
  obtain ⟨hX, h1, h2, h3, h4, h5, h6⟩ := oddGracefulOfEdgeMagic_spec hh.1 hq
  exact ⟨hX, h1, ⟨h6.mpr hh.2, h2, h3, h4⟩, h5⟩

/-- Inverse `(1) → (0)` on colorings. -/
theorem oddGracefulOfEdgeMagic_coloring [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalColoring .edgeMagic G X Y h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    ∃ hX : X.Nonempty, IsSetOrderedOddGracefulColoring G X Y
      (oddGracefulOfEdgeMagic G X h k hX) := by
  obtain ⟨hX, h1, h2, h3, h4, h5, h6⟩ := oddGracefulOfEdgeMagic_spec hh.1 hq
  exact ⟨hX, h1, ⟨fun hinj ↦ hh.2 (h6.mp hinj), h2, h3, h4⟩, h5⟩

/-- Explicit inverse `(2) → (0)` from a set-ordered odd-edge edge-difference total labeling or
coloring `h`: `f(w) = 2 * q - 1 - h(w)`. -/
noncomputable def oddGracefulOfEdgeDifference (G : SimpleGraph V) (h : TotalColoring G)
    (v : V) : ℕ :=
  2 * G.edgeSet.ncard - 1 - h.vertex v

@[simp, grind =]
lemma oddGracefulOfEdgeDifference_apply (G : SimpleGraph V) (h : TotalColoring G) (v : V) :
    oddGracefulOfEdgeDifference G h v = 2 * G.edgeSet.ncard - 1 - h.vertex v := rfl

/-- In any set-ordered odd-edge edge-difference total labeling or coloring on `(Y, X)` with
`1 ≤ q`, the magic constant is forced to equal `2 * q`. -/
lemma edgeDifference_const_eq {G : SimpleGraph V} {Y X : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalSpec .edgeDifference G Y X h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    k = 2 * G.edgeSet.ncard := by
  set q := G.edgeSet.ncard
  have hlower : 2 * q ≤ k := by
    obtain ⟨y₀, hy₀, x₀, hx₀, hadj₀, he₀⟩ :=
      exists_adj_mem_of_edge_range hh.1 h.edge hh.2.1.2.1 (two_mul_sub_one_mem_oddInterval hq)
    have hm := (wMagicEq_edgeDifference.mp (hh.2.1.2.2 y₀ x₀ hadj₀)).2
    have hlt := hh.2.2 y₀ hy₀ x₀ hx₀
    change h.edgeVal y₀ x₀ hadj₀ = 2 * q - 1 at he₀
    rw [he₀, natAbs_sub_eq_sub_of_lt hlt] at hm; omega
  have hupper : k ≤ 2 * q := by
    obtain ⟨y₁, hy₁, x₁, hx₁, hadj₁, he₁⟩ :=
      exists_adj_mem_of_edge_range hh.1 h.edge hh.2.1.2.1 (one_mem_oddInterval hq)
    have hm := (wMagicEq_edgeDifference.mp (hh.2.1.2.2 y₁ x₁ hadj₁)).2
    have hlt := hh.2.2 y₁ hy₁ x₁ hx₁; have hxlt := hh.2.1.1 x₁
    change h.edgeVal y₁ x₁ hadj₁ = 1 at he₁
    rw [he₁, natAbs_sub_eq_sub_of_lt hlt] at hm; omega
  omega

private lemma oddGracefulOfEdgeDifference_spec {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalSpec .edgeDifference G Y X h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    let f := oddGracefulOfEdgeDifference G h
    IsBipartitePartition G X Y ∧ (∀ v, f v < 2 * G.edgeSet.ncard) ∧ (∃ v, f v = 0) ∧
      Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard ∧
      IsSetOrdered X Y f ∧ (Function.Injective f ↔ Function.Injective h.vertex) := by
  set q := G.edgeSet.ncard
  have hk : k = 2 * q := edgeDifference_const_eq hh hq
  set f := oddGracefulOfEdgeDifference G h
  have hlt : ∀ v, f v < 2 * q := fun v ↦ by
    have := hh.2.1.1 v; change 2 * q - 1 - h.vertex v < 2 * q; omega
  have hzero : ∃ v, f v = 0 := by
    obtain ⟨y₁, hy₁, x₁, hx₁, hadj₁, he₁⟩ :=
      exists_adj_mem_of_edge_range hh.1 h.edge hh.2.1.2.1 (one_mem_oddInterval hq)
    have hm := (wMagicEq_edgeDifference.mp (hh.2.1.2.2 y₁ x₁ hadj₁)).2
    have hlt_yx := hh.2.2 y₁ hy₁ x₁ hx₁; have hxlt := hh.2.1.1 x₁
    change h.edgeVal y₁ x₁ hadj₁ = 1 at he₁
    rw [he₁, hk, natAbs_sub_eq_sub_of_lt hlt_yx] at hm
    exact ⟨x₁, by change 2 * q - 1 - h.vertex x₁ = 0; omega⟩
  have hOrd : IsSetOrdered X Y f := fun x hx y hy ↦ by
    have := hh.2.2 y hy x hx; have := hh.2.1.1 x
    change 2 * q - 1 - h.vertex x < 2 * q - 1 - h.vertex y; omega
  have hRange : Set.range (edgeDiffLabeling G f) = oddInterval q := by
    apply range_edgeLabeling_two_mul_sub hh.1 h.edge hh.2.1.2.1
    intro u v hadj
    change Int.natAbs ((f u : ℤ) - f v) = 2 * q - h.edgeVal u v hadj
    have hm := (wMagicEq_edgeDifference.mp (hh.2.1.2.2 u v hadj)).2
    have hu := hh.2.1.1 u; have hv := hh.2.1.1 v
    have hsub : Int.natAbs ((f u : ℤ) - f v) = Int.natAbs ((h.vertex u : ℤ) - h.vertex v) := by
      change Int.natAbs (((2 * q - 1 - h.vertex u : ℕ) : ℤ) -
        ((2 * q - 1 - h.vertex v : ℕ) : ℤ)) = _
      rw [← Int.natAbs_neg]; congr 1; omega
    rw [hsub]; omega
  refine ⟨hh.1.symm, hlt, hzero, hRange, hOrd, ?_⟩
  symm
  apply injective_iff_of_isSetOrdered_swap hh.1 hh.2.2 hOrd
  · intro u _ v _; have := hh.2.1.1 u; have := hh.2.1.1 v
    change h.vertex u = h.vertex v ↔ 2 * q - 1 - h.vertex u = 2 * q - 1 - h.vertex v; omega
  · intro u _ v _; have := hh.2.1.1 u; have := hh.2.1.1 v
    change h.vertex u = h.vertex v ↔ 2 * q - 1 - h.vertex u = 2 * q - 1 - h.vertex v; omega

/-- Inverse `(2) → (0)` on labelings. -/
theorem oddGracefulOfEdgeDifference_labeling {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference G Y X h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    IsSetOrderedOddGracefulLabeling G X Y (oddGracefulOfEdgeDifference G h) := by
  have hs := oddGracefulOfEdgeDifference_spec hh.1 hq
  exact ⟨hs.1, ⟨hs.2.2.2.2.2.mpr hh.2, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩, hs.2.2.2.2.1⟩

/-- Inverse `(2) → (0)` on colorings. -/
theorem oddGracefulOfEdgeDifference_coloring {G : SimpleGraph V} {X Y : Set V}
    {h : TotalColoring G} {k : ℕ}
    (hh : IsSetOrderedOddEdgeWMagicTotalColoring .edgeDifference G Y X h k)
    (hq : 1 ≤ G.edgeSet.ncard) :
    IsSetOrderedOddGracefulColoring G X Y (oddGracefulOfEdgeDifference G h) := by
  have hs := oddGracefulOfEdgeDifference_spec hh.1 hq
  exact ⟨hs.1, ⟨fun hinj ↦ hh.2 (hs.2.2.2.2.2.mp hinj), hs.2.1, hs.2.2.1, hs.2.2.2.1⟩,
    hs.2.2.2.2.1⟩

/-- Fixed-bipartition equivalence `(0) ↔ (1)` for labelings on a nonempty finite graph. -/
theorem iff_setOrderedOddEdge_edgeMagic [Finite V] [Nonempty V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulLabeling G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic G X Y h k) := by
  constructor
  · rintro ⟨f, hf⟩
    have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
    obtain ⟨hX, _⟩ := hf.1.nonempty_parts_of_pos hq
    exact ⟨_, _, alg3EdgeMagic_labeling hf hX⟩
  · rintro ⟨h, k, hh⟩
    have hq := edgeSet_ncard_pos_of_oddEdgeWMagic hh.1.2.1
    obtain ⟨hX, hf⟩ := oddGracefulOfEdgeMagic_labeling hh hq
    exact ⟨_, hf⟩

/-- Fixed-bipartition equivalence `(0) ↔ (1)` for total colorings. -/
theorem iff_setOrderedOddEdge_edgeMagic_coloring [Finite V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulColoring G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalColoring .edgeMagic G X Y h k) := by
  constructor
  · rintro ⟨f, hf⟩
    have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
    obtain ⟨hX, _⟩ := hf.1.nonempty_parts_of_pos hq
    exact ⟨_, _, alg3EdgeMagic_coloring hf hX⟩
  · rintro ⟨h, k, hh⟩
    have hne : Nonempty V := by
      by_contra hEmp
      have : IsEmpty V := not_nonempty_iff.mp hEmp
      exact hh.2 (fun u _ _ ↦ isEmptyElim u)
    have hq := edgeSet_ncard_pos_of_oddEdgeWMagic hh.1.2.1
    obtain ⟨hX, hf⟩ := oddGracefulOfEdgeMagic_coloring hh hq
    exact ⟨_, hf⟩

/-- Fixed-bipartition swapped equivalence `(0) ↔ (2)` for labelings on a nonempty graph. -/
theorem iff_setOrderedOddEdge_edgeDifference [Nonempty V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulLabeling G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference G Y X h k) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, _, alg1EdgeDifference_labeling hf⟩
  · rintro ⟨h, k, hh⟩
    have hq := edgeSet_ncard_pos_of_oddEdgeWMagic hh.1.2.1
    exact ⟨_, oddGracefulOfEdgeDifference_labeling hh hq⟩

/-- Fixed-bipartition swapped equivalence `(0) ↔ (2)` for colorings. -/
theorem iff_setOrderedOddEdge_edgeDifference_coloring
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulColoring G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalColoring .edgeDifference G Y X h k) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, _, alg1EdgeDifference_coloring hf⟩
  · rintro ⟨h, k, hh⟩
    have hne : Nonempty V := by
      by_contra hEmp
      have : IsEmpty V := not_nonempty_iff.mp hEmp
      exact hh.2 (fun u _ _ ↦ isEmptyElim u)
    have hq := edgeSet_ncard_pos_of_oddEdgeWMagic hh.1.2.1
    exact ⟨_, oddGracefulOfEdgeDifference_coloring hh hq⟩

/-- Graph-level equivalence `(0) ↔ (2)` quantifying over bipartitions `(X, Y)`. -/
theorem iff_setOrderedOddEdge_edgeDifference_exists_partition [Nonempty V]
    (G : SimpleGraph V) :
    (∃ X Y f, IsSetOrderedOddGracefulLabeling G X Y f) ↔
      (∃ X Y h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference G X Y h k) := by
  constructor
  · rintro ⟨X, Y, f, hf⟩
    exact ⟨Y, X, _, _, alg1EdgeDifference_labeling hf⟩
  · rintro ⟨Y, X, h, k, hh⟩
    have hq := edgeSet_ncard_pos_of_oddEdgeWMagic hh.1.2.1
    exact ⟨X, Y, _, oddGracefulOfEdgeDifference_labeling hh hq⟩

/-- Direct equivalence `(1) ↔ (2)` between set-ordered odd-edge edge-magic on `(X, Y)` and
edge-difference on `(Y, X)` for labelings. -/
theorem edgeMagic_iff_edgeDifference [Finite V] [Nonempty V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic G X Y h k) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference G Y X h k) :=
  (iff_setOrderedOddEdge_edgeMagic G X Y).symm.trans
    (iff_setOrderedOddEdge_edgeDifference G X Y)

/-- One-way implication `(0) → (3)` via Algorithm 3a (`max f(X)`). -/
theorem imp_setOrderedOddEdge_felicitousDifference [Finite V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulLabeling G X Y f) →
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference G X Y h k) := by
  rintro ⟨f, hf⟩
  have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
  obtain ⟨hX, _⟩ := hf.1.nonempty_parts_of_pos hq
  exact ⟨_, _, alg3FelicitousDifference_labeling hf hX⟩

/-- Alternative one-way implication `(0) → (3)` via Algorithm 4 (`min f(Y) - 1`). -/
theorem imp_setOrderedOddEdge_felicitousDifference_alt [Finite V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulLabeling G X Y f) →
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference G X Y h k) := by
  rintro ⟨f, hf⟩
  have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
  obtain ⟨hX, hY⟩ := hf.1.nonempty_parts_of_pos hq
  exact ⟨_, _, alg4FelicitousDifferenceY_labeling hf hX hY⟩

/-- One-way implication `(0) → (4)` via Algorithm 2 (`min f(Y) - max f(X) - 1`). -/
theorem imp_setOrderedOddEdge_gracefulDifference [Finite V]
    (G : SimpleGraph V) (X Y : Set V) :
    (∃ f, IsSetOrderedOddGracefulLabeling G X Y f) →
      (∃ g k, IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference G X Y g k) := by
  rintro ⟨f, hf⟩
  have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
  obtain ⟨hX, hY⟩ := hf.1.nonempty_parts_of_pos hq
  exact ⟨_, _, alg2GracefulDifference_labeling hf hX hY⟩

/-- Combined equivalence and implication package for a connected finite graph and bipartition
`(X, Y)`: `(0) ↔ (1)`, `(0) ↔ (2)` (on `(Y, X)`), `(0) → (3)`, and `(0) → (4)`. The reverse
directions `(3) ⇏ (0..2)` and `(4) ⇏ (0..3)` fail in general. -/
theorem thm_five_equivalent_subset [Finite V] {G : SimpleGraph V} (hConn : G.Connected)
    (X Y : Set V) :
    ((∃ f, IsSetOrderedOddGracefulLabeling G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic G X Y h k)) ∧
    ((∃ f, IsSetOrderedOddGracefulLabeling G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference G Y X h k)) ∧
    ((∃ f, IsSetOrderedOddGracefulLabeling G X Y f) →
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference G X Y h k)) ∧
    ((∃ f, IsSetOrderedOddGracefulLabeling G X Y f) →
      (∃ g k, IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference G X Y g k)) := by
  let _hne : Nonempty V := hConn.nonempty
  exact ⟨iff_setOrderedOddEdge_edgeMagic G X Y,
    iff_setOrderedOddEdge_edgeDifference G X Y,
    imp_setOrderedOddEdge_felicitousDifference G X Y,
    imp_setOrderedOddEdge_gracefulDifference G X Y⟩

/-- Coloring analogue of `thm_five_equivalent_subset` for total colorings (`¬ Injective`). -/
theorem thm_five_equivalent_subset_coloring [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    ((∃ f, IsSetOrderedOddGracefulColoring G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalColoring .edgeMagic G X Y h k)) ∧
    ((∃ f, IsSetOrderedOddGracefulColoring G X Y f) ↔
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalColoring .edgeDifference G Y X h k)) ∧
    ((∃ f, IsSetOrderedOddGracefulColoring G X Y f) →
      (∃ h k, IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference G X Y h k)) ∧
    ((∃ f, IsSetOrderedOddGracefulColoring G X Y f) →
      (∃ g k, IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference G X Y g k)) := by
  refine ⟨iff_setOrderedOddEdge_edgeMagic_coloring G X Y,
    iff_setOrderedOddEdge_edgeDifference_coloring G X Y, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
    obtain ⟨hX, _⟩ := hf.1.nonempty_parts_of_pos hq
    exact ⟨_, _, alg3FelicitousDifference_coloring hf hX⟩
  · rintro ⟨f, hf⟩
    have hq := edgeSet_ncard_pos_of_lt_two_mul hf.2.1.2.1 hf.2.1.2.2.1
    obtain ⟨hX, hY⟩ := hf.1.nonempty_parts_of_pos hq
    exact ⟨_, _, alg2GracefulDifference_coloring hf hX hY⟩

end Algorithms

/-! ### 3. From Set-Ordered Graceful Colorings (`thmc:more-total-colorings`) -/

section MoreTotalColorings

variable {V : Type*}

/-- Doubling/odd-shift map sending a set-ordered graceful coloring or labeling `g` on `(X, Y)`
to an odd-graceful coloring or labeling: `x ↦ 2 * g x` on `X` and `y ↦ 2 * g y - 1` on `Y`. -/
noncomputable def oddGracefulOfGraceful (X Y : Set V) (g : V → ℕ) (v : V) : ℕ := by
  classical exact if v ∈ X then 2 * g v else if v ∈ Y then 2 * g v - 1 else 0

lemma oddGracefulOfGraceful_left {X Y : Set V} (g : V → ℕ) {x : V} (hx : x ∈ X) :
    oddGracefulOfGraceful X Y g x = 2 * g x := by
  classical simp [oddGracefulOfGraceful, hx]

lemma oddGracefulOfGraceful_right {G : SimpleGraph V} {X Y : Set V} (g : V → ℕ)
    (hPart : IsBipartitePartition G X Y) {y : V} (hy : y ∈ Y) :
    oddGracefulOfGraceful X Y g y = 2 * g y - 1 := by
  classical
  have hnx : y ∉ X := hPart.notMem_left_of_mem hy
  simp [oddGracefulOfGraceful, hnx, hy]

private lemma oddGracefulOfGraceful_spec {G : SimpleGraph V} {X Y : Set V}
    {g : V → ℕ} (hPart : IsBipartitePartition G X Y)
    (hle : ∀ v, g v ≤ G.edgeSet.ncard) (hzero : ∃ v, g v = 0)
    (hRange : Set.range (edgeDiffLabeling G g) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y g) (hq : 1 ≤ G.edgeSet.ncard) :
    let f := oddGracefulOfGraceful X Y g
    (∀ v, f v < 2 * G.edgeSet.ncard) ∧ (∃ v, f v = 0) ∧
      Set.range (edgeDiffLabeling G f) = oddInterval G.edgeSet.ncard ∧
      IsSetOrdered X Y f ∧ (Function.Injective f ↔ Function.Injective g) := by
  obtain ⟨hX, hY⟩ := hPart.nonempty_parts_of_pos hq
  set q := G.edgeSet.ncard
  set f := oddGracefulOfGraceful X Y g
  have hYpos : ∀ y ∈ Y, 1 ≤ g y := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hX; have := hOrd x hx y hy; omega
  have hlt : ∀ v, f v < 2 * q := fun v ↦ by
    rcases hPart.mem_or_mem v with hv | hv
    · rw [show f v = 2 * g v from oddGracefulOfGraceful_left g hv]
      obtain ⟨y, hy⟩ := hY; have := hOrd v hv y hy; have := hle y; omega
    · rw [show f v = 2 * g v - 1 from oddGracefulOfGraceful_right g hPart hv]
      have := hle v; omega
  have hf_zero : ∃ v, f v = 0 := by
    obtain ⟨v, hv⟩ := hzero
    rcases hPart.mem_or_mem v with hvX | hvY
    · exact ⟨v, by rw [show f v = 2 * g v from oddGracefulOfGraceful_left g hvX, hv]⟩
    · exfalso; have := hYpos v hvY; omega
  have hf_Ord : IsSetOrdered X Y f := fun x hx y hy ↦ by
    rw [show f x = 2 * g x from oddGracefulOfGraceful_left g hx,
      show f y = 2 * g y - 1 from oddGracefulOfGraceful_right g hPart hy]
    have := hOrd x hx y hy; omega
  have hf_Range : Set.range (edgeDiffLabeling G f) = oddInterval q := by
    ext n; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with
      | hf u v =>
        have hadj : G.Adj u v := he
        have hed : Int.natAbs ((g u : ℤ) - g v) ∈ Set.Icc 1 q := by
          rw [← hRange]; exact ⟨⟨s(u, v), hadj⟩, rfl⟩
        rw [Set.mem_Icc] at hed
        change Int.natAbs ((f u : ℤ) - f v) ∈ oddInterval q
        rw [mem_oddInterval_iff]
        rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [natAbs_sub_eq_sub_of_lt (hf_Ord u hu v hv),
            natAbs_sub_eq_sub_of_lt (hOrd u hu v hv)] at *
          rw [show f v = 2 * g v - 1 from oddGracefulOfGraceful_right g hPart hv,
            show f u = 2 * g u from oddGracefulOfGraceful_left g hu]
          have := hYpos v hv; exact ⟨⟨g v - g u - 1, by omega⟩, by omega⟩
        · rw [int_natAbs_sub_comm (f v) (f u), natAbs_sub_eq_sub_of_lt (hf_Ord v hv u hu)]
          rw [int_natAbs_sub_comm (g v) (g u), natAbs_sub_eq_sub_of_lt (hOrd v hv u hu)] at hed
          rw [show f u = 2 * g u - 1 from oddGracefulOfGraceful_right g hPart hu,
            show f v = 2 * g v from oddGracefulOfGraceful_left g hv]
          have := hYpos u hu; exact ⟨⟨g u - g v - 1, by omega⟩, by omega⟩
    · intro hn
      rw [mem_oddInterval_iff] at hn; rcases hn with ⟨⟨k, rfl⟩, hk⟩
      obtain ⟨x, hx, y, hy, hadj, hxy⟩ :=
        exists_adj_mem_of_edge_range hPart (edgeDiffLabeling G g) hRange
          (show k + 1 ∈ Set.Icc 1 q from ⟨by omega, by omega⟩)
      refine ⟨⟨s(x, y), hadj⟩, ?_⟩
      change Int.natAbs ((f x : ℤ) - f y) = 2 * k + 1
      rw [natAbs_sub_eq_sub_of_lt (hf_Ord x hx y hy),
        show f y = 2 * g y - 1 from oddGracefulOfGraceful_right g hPart hy,
        show f x = 2 * g x from oddGracefulOfGraceful_left g hx]
      have hxy' : g y - g x = k + 1 := by
        have : Int.natAbs ((g x : ℤ) - g y) = k + 1 := hxy
        rwa [natAbs_sub_eq_sub_of_lt (hOrd x hx y hy)] at this
      have := hYpos y hy; omega
  refine ⟨hlt, hf_zero, hf_Range, hf_Ord, ?_⟩
  symm
  apply injective_iff_of_isSetOrdered_same hPart hOrd hf_Ord
  · intro u hu v hv
    rw [show f u = 2 * g u from oddGracefulOfGraceful_left g hu,
      show f v = 2 * g v from oddGracefulOfGraceful_left g hv]; omega
  · intro u hu v hv
    rw [show f u = 2 * g u - 1 from oddGracefulOfGraceful_right g hPart hu,
      show f v = 2 * g v - 1 from oddGracefulOfGraceful_right g hPart hv]
    have := hYpos u hu; have := hYpos v hv; omega

/-- Transforms a set-ordered graceful coloring into a set-ordered odd-graceful coloring when
`1 ≤ G.edgeSet.ncard`. -/
theorem isSetOrderedOddGracefulColoring_of_graceful {G : SimpleGraph V}
    {X Y : Set V} {g : V → ℕ} (hg : IsSetOrderedGracefulColoring G X Y g)
    (hq : 1 ≤ G.edgeSet.ncard) :
    IsSetOrderedOddGracefulColoring G X Y (oddGracefulOfGraceful X Y g) := by
  have hs := oddGracefulOfGraceful_spec hg.1 hg.2.1.2.1 hg.2.1.2.2.1 hg.2.1.2.2.2 hg.2.2 hq
  exact ⟨hg.1, ⟨fun hinj ↦ hg.2.1.1 (hs.2.2.2.2.mp hinj), hs.1, hs.2.1, hs.2.2.1⟩, hs.2.2.2.1⟩

/-- Transforms a set-ordered graceful labeling into a set-ordered odd-graceful labeling when
`1 ≤ G.edgeSet.ncard`. -/
theorem isSetOrderedOddGracefulLabeling_of_graceful {G : SimpleGraph V}
    {X Y : Set V} {g : V → ℕ} (hg : IsSetOrderedGracefulLabeling G X Y g)
    (hq : 1 ≤ G.edgeSet.ncard) :
    IsSetOrderedOddGracefulLabeling G X Y (oddGracefulOfGraceful X Y g) := by
  have hs := oddGracefulOfGraceful_spec hg.1 hg.2.1.2.1 hg.2.1.2.2.1 hg.2.1.2.2.2 hg.2.2 hq
  exact ⟨hg.1, ⟨hs.2.2.2.2.mpr hg.2.1.1, hs.1, hs.2.1, hs.2.2.1⟩, hs.2.2.2.1⟩

/-- From a set-ordered graceful coloring on `(X, Y)` with `1 ≤ q`, every `kind : WMagicKind`
admits a set-ordered odd-edge $W$-magic total coloring. -/
theorem setOrderedOddEdgeWMagicTotalColoring_of_graceful [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {g : V → ℕ} (hg : IsSetOrderedGracefulColoring G X Y g)
    (hq : 1 ≤ G.edgeSet.ncard) (kind : WMagicKind) :
    ∃ X' Y' F k, IsSetOrderedOddEdgeWMagicTotalColoring kind G X' Y' F k := by
  have hf := isSetOrderedOddGracefulColoring_of_graceful hg hq
  obtain ⟨hX, hY⟩ := hg.1.nonempty_parts_of_pos hq
  cases kind with
  | edgeMagic => exact ⟨X, Y, _, _, alg3EdgeMagic_coloring hf hX⟩
  | edgeDifference => exact ⟨Y, X, _, _, alg1EdgeDifference_coloring hf⟩
  | felicitousDifference => exact ⟨X, Y, _, _, alg3FelicitousDifference_coloring hf hX⟩
  | gracefulDifference => exact ⟨X, Y, _, _, alg2GracefulDifference_coloring hf hX hY⟩

private lemma exists_ne_of_not_injective {V : Type*} {g : V → ℕ}
    (h : ¬ Function.Injective g) : ∃ u v : V, u ≠ v := by
  by_contra hAll; apply h; intro u v _; by_contra huv; exact hAll ⟨u, v, huv⟩

/-- Fixed-bipartition implication from a set-ordered graceful coloring on `(X, Y)` to all four
set-ordered odd-edge $W$-magic total colorings on a connected finite graph. -/
theorem thm_more_total_colorings_fixed [Finite V] {G : SimpleGraph V} (hConn : G.Connected)
    {X Y : Set V} {g : V → ℕ} (hg : IsSetOrderedGracefulColoring G X Y g) :
    (∃ F k, IsSetOrderedOddEdgeWMagicTotalColoring .edgeMagic G X Y F k) ∧
    (∃ F k, IsSetOrderedOddEdgeWMagicTotalColoring .edgeDifference G Y X F k) ∧
    (∃ F k, IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference G X Y F k) ∧
    (∃ F k, IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference G X Y F k) := by
  obtain ⟨u, v, huv⟩ := exists_ne_of_not_injective hg.2.1.1
  have hq := edgeSet_ncard_pos_of_connected_of_ne hConn huv
  have hf := isSetOrderedOddGracefulColoring_of_graceful hg hq
  obtain ⟨hX, hY⟩ := hg.1.nonempty_parts_of_pos hq
  exact ⟨⟨_, _, alg3EdgeMagic_coloring hf hX⟩, ⟨_, _, alg1EdgeDifference_coloring hf⟩,
    ⟨_, _, alg3FelicitousDifference_coloring hf hX⟩,
    ⟨_, _, alg2GracefulDifference_coloring hf hX hY⟩⟩

/-- If a connected finite graph admits a set-ordered graceful coloring, then for every
`kind : WMagicKind` it admits a set-ordered odd-edge $W$-magic total coloring. -/
theorem thm_more_total_colorings [Finite V] {G : SimpleGraph V} (hConn : G.Connected)
    (hg : ∃ X Y g, IsSetOrderedGracefulColoring G X Y g) (kind : WMagicKind) :
    ∃ X' Y' F k, IsSetOrderedOddEdgeWMagicTotalColoring kind G X' Y' F k := by
  obtain ⟨X, Y, g, hgg⟩ := hg
  obtain ⟨u, v, huv⟩ := exists_ne_of_not_injective hgg.2.1.1
  exact setOrderedOddEdgeWMagicTotalColoring_of_graceful hgg
    (edgeSet_ncard_pos_of_connected_of_ne hConn huv) kind

end MoreTotalColorings

/-! ### 4. Twin Odd-Edge $W$-Magic Total Colorings (`them:twin-w-type-total-colorings`) -/

section TwinColorings

variable {V : Type*}

/-- Uniform `+ 1` vertex-shift of a total coloring `f`, keeping all edge colors unchanged. -/
def shiftOneColoring (G : SimpleGraph V) (f : TotalColoring G) : TotalColoring G where
  vertex v := f.vertex v + 1
  edge := f.edge

lemma shiftOneColoring_def (G : SimpleGraph V) (f : TotalColoring G) :
    shiftOneColoring G f = ⟨fun v ↦ f.vertex v + 1, f.edge⟩ := rfl

@[simp, grind =]
lemma shiftOneColoring_vertex (G : SimpleGraph V) (f : TotalColoring G) (v : V) :
    (shiftOneColoring G f).vertex v = f.vertex v + 1 := rfl

@[simp, grind =]
lemma shiftOneColoring_edge (G : SimpleGraph V) (f : TotalColoring G) :
    (shiftOneColoring G f).edge = f.edge := rfl

@[simp, grind =]
lemma shiftOneColoring_edgeVal (G : SimpleGraph V) (f : TotalColoring G) (u v : V)
    (h : G.Adj u v) : (shiftOneColoring G f).edgeVal u v h = f.edgeVal u v h := rfl

private lemma shiftOneColoring_common {kind : WMagicKind} {G : SimpleGraph V}
    {X Y : Set V} {f : TotalColoring G} {k c : ℕ}
    (hf : IsSetOrderedOddEdgeWMagicTotalSpec kind G X Y f k)
    (hw : ∀ u v (h : G.Adj u v),
      WMagicEq kind c (f.vertex u + 1) (f.vertex v + 1) (f.edgeVal u v h)) :
    IsTwinOddEdgeWMagicTotalSpec true false kind G X Y f k G X Y (shiftOneColoring G f) c := by
  refine ⟨rfl, hf.1, ?_, hf.1, ?_, hf.2.1.2.1, ?_, ?_, ?_, trivial⟩
  · simpa using hf
  · simpa using fun x hx y hy ↦ Nat.succ_lt_succ (hf.2.2 x hx y hy)
  · intro u v hadj; exact hw u v hadj
  · intro v; exact Nat.le_of_lt (hf.2.1.1 v)
  · intro w; exact hf.2.1.1 w

/-- Given a set-ordered odd-edge graceful-difference total coloring `f` on `(X, Y)`,
`⟨f, shiftOneColoring G f⟩` is a twin set-ordered odd-edge graceful-difference total coloring with
the same constant `k`. -/
theorem twin_gracefulDifference_of_setOrdered {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {k : ℕ}
    (hf : IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference G X Y f k) :
    IsTwinOddEdgeWMagicTotalColoring true false .gracefulDifference G X Y f k G X Y
      (shiftOneColoring G f) k := by
  refine ⟨shiftOneColoring_common hf.1 ?_, Or.inl hf.2⟩
  intro u v hadj
  have hwu := hf.1.2.1.2.2 u v hadj
  rw [wMagicEq_gracefulDifference] at hwu ⊢
  have hsub : ((f.vertex u + 1 : ℕ) : ℤ) - ((f.vertex v + 1 : ℕ) : ℤ) =
      (f.vertex u : ℤ) - (f.vertex v : ℤ) := by omega
  rwa [hsub]

/-- Non-set-ordered variant of `twin_gracefulDifference_of_setOrdered` (`setOrd = false`),
taking an explicit bipartition `hPart : IsBipartitePartition G X Y`. -/
theorem twin_gracefulDifference_of_coloring {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) {f : TotalColoring G} {k : ℕ}
    (hf : IsOddEdgeWMagicTotalColoring .gracefulDifference G f k) :
    IsTwinOddEdgeWMagicTotalColoring false false .gracefulDifference G X Y f k G X Y
      (shiftOneColoring G f) k := by
  refine ⟨⟨rfl, hPart, ?_, hPart, trivial, hf.1.2.1, ?_, ?_, ?_, trivial⟩, Or.inl hf.2⟩
  · simpa using hf.1
  · intro u v hadj
    have hwu := hf.1.2.2 u v hadj
    rw [wMagicEq_gracefulDifference] at hwu ⊢
    have hsub : ((f.vertex u + 1 : ℕ) : ℤ) - ((f.vertex v + 1 : ℕ) : ℤ) =
        (f.vertex u : ℤ) - (f.vertex v : ℤ) := by omega
    simpa [hsub] using hwu
  · intro v; exact Nat.le_of_lt (hf.1.1 v)
  · intro w; exact hf.1.1 w

/-- Labeling analogue of `twin_gracefulDifference_of_setOrdered`. -/
theorem twin_gracefulDifference_labeling_of_setOrdered {G : SimpleGraph V}
    {X Y : Set V} {f : TotalColoring G} {k : ℕ}
    (hf : IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference G X Y f k) :
    IsTwinOddEdgeWMagicTotalLabeling true false .gracefulDifference G X Y f k G X Y
      (shiftOneColoring G f) k := by
  refine ⟨shiftOneColoring_common hf.1 ?_, hf.2, fun u v huv ↦ hf.2 (by simpa using huv)⟩
  intro u v hadj
  have hwu := hf.1.2.1.2.2 u v hadj
  rw [wMagicEq_gracefulDifference] at hwu ⊢
  have hsub : ((f.vertex u + 1 : ℕ) : ℤ) - ((f.vertex v + 1 : ℕ) : ℤ) =
      (f.vertex u : ℤ) - (f.vertex v : ℤ) := by omega
  rwa [hsub]

/-- Generalization of `shiftOneColoring` to `.edgeDifference`, preserving constant `k`. -/
theorem twin_edgeDifference_of_setOrdered {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {k : ℕ}
    (hf : IsSetOrderedOddEdgeWMagicTotalColoring .edgeDifference G X Y f k) :
    IsTwinOddEdgeWMagicTotalColoring true false .edgeDifference G X Y f k G X Y
      (shiftOneColoring G f) k := by
  refine ⟨shiftOneColoring_common hf.1 ?_, Or.inl hf.2⟩
  intro u v hadj
  have hwu := hf.1.2.1.2.2 u v hadj
  rw [wMagicEq_edgeDifference] at hwu ⊢
  have hsub : ((f.vertex u + 1 : ℕ) : ℤ) - ((f.vertex v + 1 : ℕ) : ℤ) =
      (f.vertex u : ℤ) - (f.vertex v : ℤ) := by omega
  rwa [hsub]

/-- Generalization of `shiftOneColoring` to `.edgeMagic`, shifting the magic constant from `k`
to `k + 2`. -/
theorem twin_edgeMagic_of_setOrdered {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {k : ℕ}
    (hf : IsSetOrderedOddEdgeWMagicTotalColoring .edgeMagic G X Y f k) :
    IsTwinOddEdgeWMagicTotalColoring true false .edgeMagic G X Y f k G X Y
      (shiftOneColoring G f) (k + 2) := by
  refine ⟨shiftOneColoring_common hf.1 ?_, Or.inl hf.2⟩
  intro u v hadj; have hwu := hf.1.2.1.2.2 u v hadj
  rw [wMagicEq_edgeMagic] at hwu ⊢; omega

/-- Generalization of `shiftOneColoring` to `.felicitousDifference`: when every edge satisfies
`f(uv) ≤ f(u) + f(v)` (as in Algorithms 3a and 4), the shifted constant is `k + 2`. -/
theorem twin_felicitousDifference_of_setOrdered {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {k : ℕ}
    (hf : IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference G X Y f k)
    (hge : ∀ u v (h : G.Adj u v), f.edgeVal u v h ≤ f.vertex u + f.vertex v) :
    IsTwinOddEdgeWMagicTotalColoring true false .felicitousDifference G X Y f k G X Y
      (shiftOneColoring G f) (k + 2) := by
  refine ⟨shiftOneColoring_common hf.1 ?_, Or.inl hf.2⟩
  intro u v hadj
  have hwu := hf.1.2.1.2.2 u v hadj; have hle := hge u v hadj
  rw [wMagicEq_felicitousDifference] at hwu ⊢
  have hnonneg1 : 0 ≤ (f.vertex u + f.vertex v : ℤ) - f.edgeVal u v hadj := by omega
  have heq1 : ((f.vertex u + f.vertex v : ℕ) : ℤ) - f.edgeVal u v hadj = (k : ℤ) := by
    have := Int.natAbs_of_nonneg hnonneg1; omega
  have heq2 : ((f.vertex u + 1 : ℕ) : ℤ) + ((f.vertex v + 1 : ℕ) : ℤ) - f.edgeVal u v hadj =
      ((k + 2 : ℕ) : ℤ) := by omega
  rw [heq2, Int.natAbs_natCast]

end TwinColorings

end Papers.arxiv_2205_02477
