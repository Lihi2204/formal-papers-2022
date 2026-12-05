module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.BlobReduction
public import Papers.arxiv_2209_12869.ThreePartitionHardness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of PROBLEM GGD in `ℝ²` (`prop:hard-2D`)

This module completes the formalization of **Proposition 6 (`prop:hard-2D`)** (`main.tex:941-1165`)
of Sushovan Majhi and Carola Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`).

We define finite rational-coordinate 2D graph inputs (`GraphInput2D`), the binary Turing-machine
encoding `encGGDInstance2D` built from `Turing.MultiTapeTM.encRat` and `encNat`, and the decision
language `ProblemGGD2D C_V C_E`. Reducing from strongly `NP`-hard unary `3-PARTITION`
(`threePartition_unary_npHard`), we prove unconditionally under standard Lean axioms that
`ProblemGGD2D (C_V : ℝ) (C_E : ℝ)` is `NP`-hard for arbitrary positive rational cost coefficients
`C_V, C_E : ℚ`.

## Main definitions

- `GraphInput2D`: finite rational-coordinate 2D graph specification `(vertices, edges)`.
- `GGDInstance2D`: finite rational-coordinate instance `(graphG, graphH, tau)` of `PROBLEM GGD`.
- `encGraphInput2D`, `encGGDInstance2D`: binary Turing-machine encodings using `encRat` and
  `encNat`.
- `GraphInput2D.Realizes`: exact correspondence between a `GraphInput2D` and a genuine
  `GeometricGraph 2`.
- `ProblemGGD2D`: the decision language for **Definition 10 (`PROBLEM GGD`)** in `ℝ²`.
- `threePartitionToGGD2D`: polynomial-time many-one reduction from unary `ThreePartition` to
  binary `ProblemGGD2D`.

## Main results

- `computableInPolyTime_threePartitionToGGD2D`: the reduction is polynomial-time computable.
- `threePartitionToGGD2D_mem_iff`: soundness and completeness of the reduction.
- `problemGGD2D_npHard`: **Proposition 6 (`prop:hard-2D`)** — `NPHard encGGDInstance2D
  (ProblemGGD2D (C_V : ℝ) (C_E : ℝ))` for all `0 < C_V, C_E : ℚ`.
- `threePartition_nonempty_witness`, `problemGGD2D_yes_witness`, `problemGGD2D_no_witness`:
  concrete non-degenerate YES and NO witnesses confirming non-vacuity.
-/

public section

namespace Papers.arxiv_2209_12869

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Finite rational 2D graph inputs and binary Turing-machine encoding -/

/-- Finite rational-coordinate specification of a 2D graph: an indexed list of distinct vertex
coordinates in `ℚ²` and a list of index pairs `(i, j)` denoting undirected edges. -/
@[ext]
structure GraphInput2D where
  /-- Distinct rational vertex coordinates `(x, y) ∈ ℚ²`. -/
  vertices : List (ℚ × ℚ)
  /-- Undirected edges specified by pairs of indices into `vertices`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

/-- Finite rational-coordinate instance `(G, H, τ)` of `PROBLEM GGD` in `ℝ²` (`def:graph`,
Definition 10, `main.tex:920-923`). -/
@[ext]
structure GGDInstance2D where
  /-- Specification of the source 2D geometric graph `G`. -/
  graphG : GraphInput2D
  /-- Specification of the target 2D geometric graph `H`. -/
  graphH : GraphInput2D
  /-- Nonnegative rational distance threshold `τ`. -/
  tau : ℚ
  deriving DecidableEq

/-- Standard binary Turing-machine encoding of `GraphInput2D` via `encRat` and `encNat`. -/
@[expose] def encGraphInput2D : GraphInput2D ↪ List Bool :=
  ⟨fun g ↦
      encPair (encList (encPair encRat encRat)) (encList (encPair encNat encNat))
        (g.vertices, g.edges),
   fun g₁ g₂ h ↦ by
     have h' := (encPair (encList (encPair encRat encRat))
       (encList (encPair encNat encNat))).injective h
     exact GraphInput2D.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- Standard binary Turing-machine encoding of `GGDInstance2D` via `encGraphInput2D` and
`encRat`. -/
@[expose] def encGGDInstance2D : GGDInstance2D ↪ List Bool :=
  ⟨fun inst ↦
      encPair encGraphInput2D (encPair encGraphInput2D encRat)
        (inst.graphG, (inst.graphH, inst.tau)),
   fun i₁ i₂ h ↦ by
     have h' := (encPair encGraphInput2D (encPair encGraphInput2D encRat)).injective h
     exact GGDInstance2D.ext (congrArg Prod.fst h')
       (congrArg (fun p ↦ p.2.1) h') (congrArg (fun p ↦ p.2.2) h')⟩

/-- A finite 2D rational specification `g : GraphInput2D` realizes a genuine planar geometric graph
`G : GeometricGraph 2` iff `g.vertices` has no duplicates, every edge index pair in `g.edges` is
in bounds and non-loop, and `G.vertices` / `G.edges` are the exact embedded images in `ℝ²`. -/
@[expose] def GraphInput2D.Realizes (g : GraphInput2D) (G : GeometricGraph 2) : Prop :=
  g.vertices.Nodup ∧
  (∀ e ∈ g.edges, e.1 < g.vertices.length ∧ e.2 < g.vertices.length ∧ e.1 ≠ e.2) ∧
  G.vertices = (g.vertices.map fun p ↦ pt2 (p.1 : ℝ) (p.2 : ℝ)).toFinset ∧
  G.edges = (g.edges.map fun e ↦
    s(pt2 ((g.vertices.getD e.1 (0, 0)).1 : ℝ) ((g.vertices.getD e.1 (0, 0)).2 : ℝ),
      pt2 ((g.vertices.getD e.2 (0, 0)).1 : ℝ) ((g.vertices.getD e.2 (0, 0)).2 : ℝ))).toFinset

/-- Realization of a `GraphInput2D` as a `GeometricGraph 2` is unique when it exists. -/
theorem GraphInput2D.Realizes.unique {g : GraphInput2D} {G₁ G₂ : GeometricGraph 2}
    (h₁ : g.Realizes G₁) (h₂ : g.Realizes G₂) : G₁ = G₂ :=
  GeometricGraph.ext (h₁.2.2.1.trans h₂.2.2.1.symm) (h₁.2.2.2.trans h₂.2.2.2.symm)

/-- **Decision language for Definition 10 (`PROBLEM GGD`) in `ℝ²`** (`main.tex:920-923`,
`prop:hard-2D`): the set of rational-coordinate instances `(G, H, τ)` realized by planar geometric
graphs `G, H ∈ 𝒢(ℝ²)` satisfying `ProblemGGD C_V C_E G H τ`. -/
@[expose] def ProblemGGD2D (C_V C_E : ℝ) : Set GGDInstance2D :=
  { inst | ∃ G H : GeometricGraph 2,
      inst.graphG.Realizes G ∧ inst.graphH.Realizes H ∧ ProblemGGD C_V C_E G H (inst.tau : ℝ) }

/-! ### Computable pre-check and planar blob-graph input constructors -/

/-- Computable pre-check certifying that a `ThreePartitionInstance` satisfies `I.IsValid`. -/
def threePartitionPreCheck (I : ThreePartitionInstance) : Bool :=
  !(I.N == 0) && !(I.N == 1) &&
  (I.items.length == 3 * I.N) &&
  (I.items.all fun a ↦ !(4 * a - I.B == 0) && !(I.B - 2 * a == 0)) &&
  (I.items.sum == I.N * I.B)

/-- `threePartitionPreCheck I = true` iff `I.IsValid`. -/
theorem threePartitionPreCheck_iff (I : ThreePartitionInstance) :
    threePartitionPreCheck I = true ↔ I.IsValid := by
  unfold threePartitionPreCheck
  rw [threePartition_isValid_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hN0, hN1⟩, hlen⟩, hall⟩, hsum⟩
    refine ⟨by omega, hlen, fun a ha ↦ ?_, hsum⟩
    have := hall a ha
    omega
  · rintro ⟨hN, hlen, hall, hsum⟩
    refine ⟨⟨⟨⟨by omega, by omega⟩, hlen⟩, fun a ha ↦ ?_⟩, hsum⟩
    have := hall a ha
    omega

/-- Vertex list in `ℚ²` for the planar blob collection with sizes `sizes`, horizontal shift `xOff`,
unit spacing `δ = 1`, and height `L`. -/
def blobVerticesInput (sizes : List ℕ) (xOff L : ℕ) : List (ℚ × ℚ) :=
  (List.range sizes.length).flatMap fun r ↦
    let off := xOff + blobOffset sizes r
    (List.range (sizes.getD r 0)).flatMap fun t ↦
      [(((off + t : ℕ) : ℚ), (L : ℚ)), (((off + t + 1 : ℕ) : ℚ), (0 : ℚ))]

/-- Edge index list for `blobVerticesInput sizes xOff L`. -/
def blobEdgesInput (sizes : List ℕ) : List (ℕ × ℕ) :=
  (List.range sizes.length).flatMap fun r ↦
    let base := (sizes.take r).sum
    let sz := sizes.getD r 0
    (List.range sz).flatMap fun t ↦
      if decide (t + 1 < sz) then
        [(2 * (base + t), 2 * (base + t) + 1), (2 * (base + t + 1), 2 * (base + t) + 1)]
      else
        [(2 * (base + t), 2 * (base + t) + 1)]

/-- Combined `GraphInput2D` specification for a planar blob collection with unit horizontal spacing
`δ = 1`. -/
def blobGraphInput (sizes : List ℕ) (xOff L : ℕ) : GraphInput2D :=
  ⟨blobVerticesInput sizes xOff L, blobEdgesInput sizes⟩

/-- Fixed NO-instance of `ProblemGGD2D` (negative threshold `τ = -1`). -/
def noGGDInstance2D : GGDInstance2D :=
  ⟨⟨[], []⟩, ⟨[], []⟩, -1⟩

/-- `noGGDInstance2D` never belongs to `ProblemGGD2D C_V C_E`. -/
theorem noGGDInstance2D_not_mem (C_V C_E : ℝ) : noGGDInstance2D ∉ ProblemGGD2D C_V C_E := by
  rintro ⟨_, _, _, _, hτ, _⟩
  norm_num [noGGDInstance2D] at hτ

/-- **Polynomial-time reduction from unary `3-PARTITION` to binary `PROBLEM GGD` in `ℝ²`**
(`prop:hard-2D`, `main.tex:949-1165`), parameterized by arbitrary positive rational cost
coefficients `C_V, C_E : ℚ`. -/
def threePartitionToGGD2D (C_V C_E : ℚ) (I : ThreePartitionInstance) : GGDInstance2D :=
  if threePartitionPreCheck I then
    let pV := C_V.num.natAbs
    let pE := C_E.num.natAbs
    let qE := C_E.den
    let M := 2 * I.N * I.B + 4 * I.N
    let L := pV * qE * I.N * I.B * M
    let tauNat := 2 * pE * pV * (I.N + 1) * I.N * I.B * M
    ⟨blobGraphInput I.items 0 L,
     blobGraphInput (List.replicate I.N I.B) (I.N * I.B + 3 * I.N) L,
     (tauNat : ℚ)⟩
  else
    noGGDInstance2D

/-! ### Exact realization of `blobGraphInput` as `blobCollectionGraph` -/

private theorem flatMap_range_length {α : Type*} (n : ℕ) (f : ℕ → List α) :
    ((List.range n).flatMap f).length = ((List.range n).map fun k ↦ (f k).length).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      List.map_append, List.sum_append]
    simp

private theorem flatMap_range_getElem {α : Type*} (n : ℕ) (f : ℕ → List α)
    {i j : ℕ} (hi : i < n) (hj : j < (f i).length) :
    ∃ hlt : ((List.range i).map fun k ↦ (f k).length).sum + j < ((List.range n).flatMap f).length,
      ((List.range n).flatMap f)[((List.range i).map fun k ↦ (f k).length).sum + j]'hlt =
        (f i)[j]'hj := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hin : i < n
    · obtain ⟨hlt, hget⟩ := ih hin
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left hlt]
      exact hget
    · have heq : i = n := by omega
      subst heq
      have hlen := flatMap_range_length i f
      refine ⟨by rw [List.length_append, hlen]; omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

private theorem sum_range_getD_eq_take_sum (sizes : List ℕ) (r : ℕ) :
    ((List.range r).map fun k ↦ 2 * sizes.getD k 0).sum = 2 * (sizes.take r).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.take_add_one]
    cases hget : sizes[r]? with
    | none =>
      simp [List.getD_eq_getElem?_getD, hget]
    | some v =>
      have hgd : sizes.getD r 0 = v := by
        rw [List.getD_eq_getElem?_getD, hget]; rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Option.toList_some, List.sum_append, hgd]
      omega

private theorem sum_range_const_two (m : ℕ) :
    ((List.range m).map fun _ ↦ 2).sum = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp; omega

private theorem blobVerticesInput_length (sizes : List ℕ) (xOff L : ℕ) :
    (blobVerticesInput sizes xOff L).length = 2 * sizes.sum := by
  unfold blobVerticesInput
  rw [flatMap_range_length]
  have hrow : ∀ r : ℕ,
      (((List.range (sizes.getD r 0)).flatMap fun t ↦
          [(((xOff + blobOffset sizes r + t : ℕ) : ℚ), (L : ℚ)),
           (((xOff + blobOffset sizes r + t + 1 : ℕ) : ℚ), (0 : ℚ))]).length) =
      2 * sizes.getD r 0 := fun r ↦ by
    rw [flatMap_range_length]
    exact sum_range_const_two _
  have hmap : ((List.range sizes.length).map fun r ↦
      ((List.range (sizes.getD r 0)).flatMap fun t ↦
        [(((xOff + blobOffset sizes r + t : ℕ) : ℚ), (L : ℚ)),
         (((xOff + blobOffset sizes r + t + 1 : ℕ) : ℚ), (0 : ℚ))]).length) =
      (List.range sizes.length).map fun r ↦ 2 * sizes.getD r 0 :=
    List.map_congr_left fun r _ ↦ hrow r
  rw [hmap, sum_range_getD_eq_take_sum, List.take_length]

private theorem blobVerticesInput_getD_even (sizes : List ℕ) (xOff L : ℕ)
    {r t : ℕ} (hr : r < sizes.length) (ht : t < sizes[r]) :
    (blobVerticesInput sizes xOff L).getD (2 * ((sizes.take r).sum + t)) (0, 0) =
      (((xOff + blobOffset sizes r + t : ℕ) : ℚ), (L : ℚ)) := by
  let row : ℕ → List (ℚ × ℚ) := fun k ↦
    (List.range (sizes.getD k 0)).flatMap fun s ↦
      [(((xOff + blobOffset sizes k + s : ℕ) : ℚ), (L : ℚ)),
       (((xOff + blobOffset sizes k + s + 1 : ℕ) : ℚ), (0 : ℚ))]
  have hrow_len : ∀ k, (row k).length = 2 * sizes.getD k 0 := fun k ↦ by
    dsimp only [row]; rw [flatMap_range_length]; exact sum_range_const_two _
  have hgd_r : sizes.getD r 0 = sizes[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hpref : ((List.range r).map fun k ↦ (row k).length).sum = 2 * (sizes.take r).sum := by
    have hm : (List.range r).map (fun k ↦ (row k).length) =
        (List.range r).map fun k ↦ 2 * sizes.getD k 0 :=
      List.map_congr_left fun k _ ↦ hrow_len k
    rw [hm, sum_range_getD_eq_take_sum]
  have hidx_row : 2 * t < (row r).length := by rw [hrow_len, hgd_r]; omega
  obtain ⟨hlt1, hget1⟩ := flatMap_range_getElem sizes.length row hr hidx_row
  have hget_in : (row r)[2 * t]'hidx_row =
      (((xOff + blobOffset sizes r + t : ℕ) : ℚ), (L : ℚ)) := by
    let pairFn : ℕ → List (ℚ × ℚ) := fun s ↦
      [(((xOff + blobOffset sizes r + s : ℕ) : ℚ), (L : ℚ)),
       (((xOff + blobOffset sizes r + s + 1 : ℕ) : ℚ), (0 : ℚ))]
    have ht' : t < sizes.getD r 0 := by rw [hgd_r]; exact ht
    obtain ⟨hlt2, hget2⟩ :=
      flatMap_range_getElem (sizes.getD r 0) pairFn ht' (j := 0) (by simp [pairFn])
    have hsum2 : ((List.range t).map fun s ↦ (pairFn s).length).sum + 0 = 2 * t := by
      simp only [pairFn, List.length_cons, List.length_nil, add_zero]
      exact sum_range_const_two t
    have hget2' : (row r)[2 * t]'hidx_row = (pairFn t)[0]'(by simp [pairFn]) := by
      convert hget2 using 1
      congr 1
      exact hsum2.symm
    exact hget2'
  have hidx_eq : ((List.range r).map fun k ↦ (row k).length).sum + 2 * t =
      2 * ((sizes.take r).sum + t) := by rw [hpref]; omega
  have hlt1' : 2 * ((sizes.take r).sum + t) < (blobVerticesInput sizes xOff L).length := by
    change _ < ((List.range sizes.length).flatMap row).length
    rw [← hidx_eq]; exact hlt1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1']
  dsimp only [Option.getD_some]
  change ((List.range sizes.length).flatMap row)[2 * ((sizes.take r).sum + t)]'hlt1' = _
  rw [← hget_in, ← hget1]
  congr 1
  exact hidx_eq.symm

private theorem blobVerticesInput_getD_odd (sizes : List ℕ) (xOff L : ℕ)
    {r t : ℕ} (hr : r < sizes.length) (ht : t < sizes[r]) :
    (blobVerticesInput sizes xOff L).getD (2 * ((sizes.take r).sum + t) + 1) (0, 0) =
      (((xOff + blobOffset sizes r + t + 1 : ℕ) : ℚ), (0 : ℚ)) := by
  let row : ℕ → List (ℚ × ℚ) := fun k ↦
    (List.range (sizes.getD k 0)).flatMap fun s ↦
      [(((xOff + blobOffset sizes k + s : ℕ) : ℚ), (L : ℚ)),
       (((xOff + blobOffset sizes k + s + 1 : ℕ) : ℚ), (0 : ℚ))]
  have hrow_len : ∀ k, (row k).length = 2 * sizes.getD k 0 := fun k ↦ by
    dsimp only [row]; rw [flatMap_range_length]; exact sum_range_const_two _
  have hgd_r : sizes.getD r 0 = sizes[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hpref : ((List.range r).map fun k ↦ (row k).length).sum = 2 * (sizes.take r).sum := by
    have hm : (List.range r).map (fun k ↦ (row k).length) =
        (List.range r).map fun k ↦ 2 * sizes.getD k 0 :=
      List.map_congr_left fun k _ ↦ hrow_len k
    rw [hm, sum_range_getD_eq_take_sum]
  have hidx_row : 2 * t + 1 < (row r).length := by rw [hrow_len, hgd_r]; omega
  obtain ⟨hlt1, hget1⟩ := flatMap_range_getElem sizes.length row hr hidx_row
  have hget_in : (row r)[2 * t + 1]'hidx_row =
      (((xOff + blobOffset sizes r + t + 1 : ℕ) : ℚ), (0 : ℚ)) := by
    let pairFn : ℕ → List (ℚ × ℚ) := fun s ↦
      [(((xOff + blobOffset sizes r + s : ℕ) : ℚ), (L : ℚ)),
       (((xOff + blobOffset sizes r + s + 1 : ℕ) : ℚ), (0 : ℚ))]
    have ht' : t < sizes.getD r 0 := by rw [hgd_r]; exact ht
    obtain ⟨hlt2, hget2⟩ :=
      flatMap_range_getElem (sizes.getD r 0) pairFn ht' (j := 1) (by simp [pairFn])
    have hsum2 : ((List.range t).map fun s ↦ (pairFn s).length).sum + 1 = 2 * t + 1 := by
      simp only [pairFn, List.length_cons, List.length_nil]
      rw [sum_range_const_two t]
    have hget2' : (row r)[2 * t + 1]'hidx_row = (pairFn t)[1]'(by simp [pairFn]) := by
      convert hget2 using 1
      congr 1
      exact hsum2.symm
    exact hget2'
  have hidx_eq : ((List.range r).map fun k ↦ (row k).length).sum + (2 * t + 1) =
      2 * ((sizes.take r).sum + t) + 1 := by rw [hpref]; omega
  have hlt1' : 2 * ((sizes.take r).sum + t) + 1 < (blobVerticesInput sizes xOff L).length := by
    change _ < ((List.range sizes.length).flatMap row).length
    rw [← hidx_eq]; exact hlt1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1']
  dsimp only [Option.getD_some]
  change ((List.range sizes.length).flatMap row)[2 * ((sizes.take r).sum + t) + 1]'hlt1' = _
  rw [← hget_in, ← hget1]
  congr 1
  exact hidx_eq.symm

private theorem blobVerticesInput_nodup (sizes : List ℕ) (xOff L : ℕ) (hL : 0 < L) :
    (blobVerticesInput sizes xOff L).Nodup := by
  unfold blobVerticesInput
  have hLne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [List.nodup_flatMap]
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, Prod.mk.injEq]
      intro h; exact hLne h.2
    · exact List.nodup_range.imp_of_mem fun {t₁ t₂} _ _ hne p hp₁ hp₂ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
          simp only [Prod.mk.injEq, Nat.cast_inj] at h
        · exact hne (by omega)
        · exact hLne h.2
        · exact hLne h.2.symm
        · exact hne (by omega)
  · exact List.nodup_range.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne p hp₁ hp₂ ↦ by
      have hr₁' : r₁ < sizes.length := List.mem_range.mp hr₁
      have hr₂' : r₂ < sizes.length := List.mem_range.mp hr₂
      have hgd₁ : sizes.getD r₁ 0 = sizes[r₁] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₁']; rfl
      have hgd₂ : sizes.getD r₂ 0 = sizes[r₂] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₂']; rfl
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        hgd₁, hgd₂] at hp₁ hp₂
      rcases hp₁ with ⟨t₁, ht₁, rfl | rfl⟩ <;> rcases hp₂ with ⟨t₂, ht₂, h | h⟩ <;>
        simp only [Prod.mk.injEq, Nat.cast_inj] at h
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := blobOffset_add_succ_le hr₁' hlt; omega
        · have := blobOffset_add_succ_le hr₂' hgt; omega
      · exact hLne h.2
      · exact hLne h.2.symm
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := blobOffset_add_succ_le hr₁' hlt; omega
        · have := blobOffset_add_succ_le hr₂' hgt; omega

/-- `blobGraphInput sizes xOff L` realizes `blobCollectionGraph sizes xOff 1 L` for `L > 0`. -/
theorem blobGraphInput_realizes (sizes : List ℕ) (xOff L : ℕ) (hL : 0 < L) :
    (blobGraphInput sizes xOff L).Realizes
      (blobCollectionGraph sizes (xOff : ℝ) 1 (L : ℝ) zero_lt_one (Nat.cast_pos.mpr hL)) := by
  classical
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨blobVerticesInput_nodup sizes xOff L hL, ?_, ?_, ?_⟩
  · -- Edge index validity & non-loop.
    intro e he
    simp only [blobGraphInput, blobEdgesInput, List.mem_flatMap, List.mem_range] at he
    rcases he with ⟨r, hr, t, ht, he⟩
    have hgd : sizes.getD r 0 = sizes[r] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
    rw [hgd] at ht he
    have htake_le : (sizes.take r).sum + sizes[r] ≤ sizes.sum := by
      have h1 : (sizes.take (r + 1)).sum = (sizes.take r).sum + sizes[r] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      have h2 := congrArg List.sum (List.take_append_drop (r + 1) sizes)
      rw [List.sum_append] at h2
      omega
    dsimp only [blobGraphInput]
    rw [blobVerticesInput_length]
    split_ifs at he with hlt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hlt' : t + 1 < sizes[r] := of_decide_eq_true hlt
      rcases he with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ⟨by omega, by omega, by omega⟩
  · -- Exact vertex set match.
    ext v
    rw [mem_vertices_blobCollectionGraph]
    simp only [blobGraphInput, blobVerticesInput, List.mem_toFinset, List.mem_map,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩)
      · have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
        refine ⟨(((xOff + blobOffset sizes r + t : ℕ) : ℚ), (L : ℚ)),
          ⟨r, hr, t, by rwa [hgd], Or.inl rfl⟩, ?_⟩
        rw [Rat.cast_natCast, Rat.cast_natCast, blobU_eq_pt2_unit]
      · have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
        refine ⟨(((xOff + blobOffset sizes r + t + 1 : ℕ) : ℚ), (0 : ℚ)),
          ⟨r, hr, t, by rwa [hgd], Or.inr rfl⟩, ?_⟩
        rw [Rat.cast_natCast, Rat.cast_zero, blobL_eq_pt2_unit]
    · rintro ⟨p, ⟨r, hr, t, ht, rfl | rfl⟩, rfl⟩
      · have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
        left
        refine ⟨r, hr, t, by rwa [← hgd], ?_⟩
        rw [Rat.cast_natCast, Rat.cast_natCast, blobU_eq_pt2_unit]
      · have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
        right
        refine ⟨r, hr, t, by rwa [← hgd], ?_⟩
        rw [Rat.cast_natCast, Rat.cast_zero, blobL_eq_pt2_unit]
  · -- Exact edge set match.
    ext e
    rw [mem_edges_blobCollectionGraph]
    simp only [blobGraphInput, blobEdgesInput, List.mem_toFinset, List.mem_map,
      List.mem_flatMap, List.mem_range]
    have hptU : ∀ (r t : ℕ) (hr : r < sizes.length) (ht : t < sizes[r]),
        pt2 (((blobVerticesInput sizes xOff L).getD (2 * ((sizes.take r).sum + t)) (0, 0)).1 : ℝ)
            (((blobVerticesInput sizes xOff L).getD (2 * ((sizes.take r).sum + t)) (0, 0)).2 : ℝ) =
        blobU (xOff : ℝ) 1 (L : ℝ) sizes r t := fun r t hr ht ↦ by
      rw [blobVerticesInput_getD_even sizes xOff L hr ht, Rat.cast_natCast, Rat.cast_natCast,
        blobU_eq_pt2_unit]
    have hptL : ∀ (r t : ℕ) (hr : r < sizes.length) (ht : t < sizes[r]),
        pt2 (((blobVerticesInput sizes xOff L).getD
              (2 * ((sizes.take r).sum + t) + 1) (0, 0)).1 : ℝ)
            (((blobVerticesInput sizes xOff L).getD
              (2 * ((sizes.take r).sum + t) + 1) (0, 0)).2 : ℝ) =
        blobL (xOff : ℝ) 1 sizes r t := fun r t hr ht ↦ by
      rw [blobVerticesInput_getD_odd sizes xOff L hr ht, Rat.cast_natCast, Rat.cast_zero,
        blobL_eq_pt2_unit]
    constructor
    · rintro (⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩)
      · have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
        refine ⟨(2 * ((sizes.take r).sum + t), 2 * ((sizes.take r).sum + t) + 1),
          ⟨r, hr, t, by rwa [hgd], ?_⟩, ?_⟩
        · rw [hgd]; split_ifs <;> simp
        · rw [hptU r t hr ht, hptL r t hr ht]; rfl
      · have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
        refine ⟨(2 * ((sizes.take r).sum + t + 1), 2 * ((sizes.take r).sum + t) + 1),
          ⟨r, hr, t, by rw [hgd]; omega, ?_⟩, ?_⟩
        · rw [hgd]; simp [ht]
        · rw [Nat.add_assoc, hptU r (t + 1) hr ht, hptL r t hr (by omega)]; rfl
    · rintro ⟨ep, ⟨r, hr, t, ht, hep⟩, rfl⟩
      have hgd : sizes.getD r 0 = sizes[r] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
      rw [hgd] at ht hep
      split_ifs at hep with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
        have hlt' : t + 1 < sizes[r] := of_decide_eq_true hlt
        rcases hep with rfl | rfl
        · left
          refine ⟨r, hr, t, ht, ?_⟩
          rw [hptU r t hr ht, hptL r t hr ht]; rfl
        · right
          refine ⟨r, hr, t, hlt', ?_⟩
          rw [Nat.add_assoc, hptU r (t + 1) hr hlt', hptL r t hr ht]; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
        subst hep
        left
        refine ⟨r, hr, t, ht, ?_⟩
        rw [hptU r t hr ht, hptL r t hr ht]; rfl

/-! ### Polynomial-time computability of `threePartitionToGGD2D` -/

private theorem computableInPolyTime_natCast_rat :
    ComputableInPolyTime (fun n : ℕ ↦ (n : ℚ)) encUnary encRat :=
  (intBin_natCast_unary.prod (const (1 : ℕ))).of_enc_eq fun n ↦ by
    rw [encRat_apply]
    rfl

private theorem list_sum_eq_length_flatMap_range (l : List ℕ) :
    l.sum = (l.flatMap List.range).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.sum_cons, List.flatMap_cons, List.length_append, List.length_range, ih]

private theorem computableInPolyTime_listSum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hid : ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hinner : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ List.range p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    range.comp (snd (encList encUnary) encUnary)
  have hflat : ComputableInPolyTime (fun l : List ℕ ↦ l.flatMap List.range)
      (encList encUnary) (encList encUnary) :=
    flatMapWithInput hid hinner
  exact ((length_list encUnary).comp hflat).of_enc_eq fun l ↦ by
    rw [list_sum_eq_length_flatMap_range l]; rfl

private theorem computableInPolyTime_blobOffset :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ blobOffset p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  have htake : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.take p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := takeUnary encUnary
  have hsum : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ (p.1.take p.2).sum)
      (encPair (encList encUnary) encUnary) encUnary := computableInPolyTime_listSum.comp htake
  have hlen : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ (p.1.take p.2).length)
      (encPair (encList encUnary) encUnary) encUnary := (length_list encUnary).comp htake
  exact (unary_add' hsum hlen).of_enc_eq fun p ↦ by rw [blobOffset_eq_sum_add_length p.1 p.2]

private theorem computableInPolyTime_graphInput_mk {α : Type} {encIn : α ↪ List Bool}
    {vs : α → List (ℚ × ℚ)} {es : α → List (ℕ × ℕ)}
    (hvs : ComputableInPolyTime vs encIn (encList (encPair encRat encRat)))
    (hes : ComputableInPolyTime es encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a ↦ GraphInput2D.mk (vs a) (es a)) encIn encGraphInput2D :=
  (hvs.prod hes).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_ggdInst_mk {α : Type} {encIn : α ↪ List Bool}
    {gG gH : α → GraphInput2D} {tau : α → ℚ}
    (hG : ComputableInPolyTime gG encIn encGraphInput2D)
    (hH : ComputableInPolyTime gH encIn encGraphInput2D)
    (hT : ComputableInPolyTime tau encIn encRat) :
    ComputableInPolyTime (fun a ↦ GGDInstance2D.mk (gG a) (gH a) (tau a))
      encIn encGGDInstance2D :=
  (hG.prod (hH.prod hT)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_blobVerticesInput :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ blobVerticesInput p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary)
      (encList (encPair encRat encRat)) := by
  unfold blobVerticesInput
  let encP := encPair (encPair (encList encUnary) encUnary) encUnary
  have hsizes : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1) encP (encList encUnary) :=
    (fst (encList encUnary) encUnary).comp (fst _ _)
  have hrng1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ List.range p.1.1.length)
      encP (encList encUnary) := range.comp ((length_list encUnary).comp hsizes)
  refine flatMapWithInput hrng1 ?_
  let encPR := encPair encP encUnary
  have hsizes1 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      encPR (encList encUnary) := hsizes.comp (fst encP encUnary)
  have hr1 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.2) encPR encUnary :=
    snd encP encUnary
  have hsz1 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1.getD q.2 0)
      encPR encUnary := listGetDWithInput hsizes1 hr1 0
  refine flatMapWithInput (range.comp hsz1) ?_
  let encPRT := encPair encPR encUnary
  have hsizes2 : ComputableInPolyTime (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.1.1)
      encPRT (encList encUnary) := hsizes1.comp (fst encPR encUnary)
  have hxOff2 : ComputableInPolyTime (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.1.2)
      encPRT encUnary :=
    ((snd (encList encUnary) encUnary).comp (fst _ _)).comp
      ((fst encP encUnary).comp (fst encPR encUnary))
  have hL2 : ComputableInPolyTime (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.2)
      encPRT encUnary := (snd _ _).comp ((fst encP encUnary).comp (fst encPR encUnary))
  have hr2 : ComputableInPolyTime (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.2)
      encPRT encUnary := hr1.comp (fst encPR encUnary)
  have ht2 : ComputableInPolyTime (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.2)
      encPRT encUnary := snd encPR encUnary
  have hoff2 : ComputableInPolyTime
      (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ blobOffset w.1.1.1.1 w.1.2) encPRT encUnary :=
    computableInPolyTime_blobOffset.comp (hsizes2.prod hr2)
  have hx1 : ComputableInPolyTime
      (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        ((w.1.1.1.2 + blobOffset w.1.1.1.1 w.1.2 + w.2 : ℕ) : ℚ)) encPRT encRat :=
    computableInPolyTime_natCast_rat.comp (unary_add' (unary_add' hxOff2 hoff2) ht2)
  have hx2 : ComputableInPolyTime
      (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        ((w.1.1.1.2 + blobOffset w.1.1.1.1 w.1.2 + w.2 + 1 : ℕ) : ℚ)) encPRT encRat :=
    computableInPolyTime_natCast_rat.comp
      (unary_add' (unary_add' (unary_add' hxOff2 hoff2) ht2) (const 1))
  have hy1 : ComputableInPolyTime
      (fun w : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ (w.1.1.2 : ℚ)) encPRT encRat :=
    computableInPolyTime_natCast_rat.comp hL2
  have hy2 : ComputableInPolyTime
      (fun _ : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ ((0 : ℕ) : ℚ)) encPRT encRat := const 0
  exact cons' (hx1.prod hy1) (cons' (hx2.prod hy2) (const []))

private theorem computableInPolyTime_blobEdgesInput :
    ComputableInPolyTime blobEdgesInput (encList encUnary) (encList (encPair encNat encNat)) := by
  unfold blobEdgesInput
  have hrng1 : ComputableInPolyTime (fun s : List ℕ ↦ List.range s.length)
      (encList encUnary) (encList encUnary) := range.comp (length_list encUnary)
  refine flatMapWithInput hrng1 ?_
  let encSR := encPair (encList encUnary) encUnary
  have hs1 : ComputableInPolyTime (fun q : List ℕ × ℕ ↦ q.1) encSR (encList encUnary) :=
    fst (encList encUnary) encUnary
  have hr1 : ComputableInPolyTime (fun q : List ℕ × ℕ ↦ q.2) encSR encUnary :=
    snd (encList encUnary) encUnary
  have hsz1 : ComputableInPolyTime (fun q : List ℕ × ℕ ↦ q.1.getD q.2 0) encSR encUnary :=
    listGetDWithInput hs1 hr1 0
  refine flatMapWithInput (range.comp hsz1) ?_
  let encSRT := encPair encSR encUnary
  have hs2 : ComputableInPolyTime (fun w : (List ℕ × ℕ) × ℕ ↦ w.1.1) encSRT (encList encUnary) :=
    hs1.comp (fst encSR encUnary)
  have hr2 : ComputableInPolyTime (fun w : (List ℕ × ℕ) × ℕ ↦ w.1.2) encSRT encUnary :=
    hr1.comp (fst encSR encUnary)
  have ht2 : ComputableInPolyTime (fun w : (List ℕ × ℕ) × ℕ ↦ w.2) encSRT encUnary :=
    snd encSR encUnary
  have hsz2 : ComputableInPolyTime (fun w : (List ℕ × ℕ) × ℕ ↦ w.1.1.getD w.1.2 0)
      encSRT encUnary := hsz1.comp (fst encSR encUnary)
  have hbase2 : ComputableInPolyTime (fun w : (List ℕ × ℕ) × ℕ ↦ (w.1.1.take w.1.2).sum)
      encSRT encUnary :=
    computableInPolyTime_listSum.comp ((takeUnary encUnary).comp (hs2.prod hr2))
  have hcond : ComputableInPolyTime
      (fun w : (List ℕ × ℕ) × ℕ ↦ decide (w.2 + 1 < w.1.1.getD w.1.2 0)) encSRT encBool :=
    unary_lt' (unary_add' ht2 (const 1)) hsz2
  have hu0 : ComputableInPolyTime
      (fun w : (List ℕ × ℕ) × ℕ ↦ 2 * ((w.1.1.take w.1.2).sum + w.2)) encSRT encNat :=
    unary_to_binary.comp (unary_mul' (const 2) (unary_add' hbase2 ht2))
  have hl0 : ComputableInPolyTime
      (fun w : (List ℕ × ℕ) × ℕ ↦ 2 * ((w.1.1.take w.1.2).sum + w.2) + 1) encSRT encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 2) (unary_add' hbase2 ht2)) (const 1))
  have hu1 : ComputableInPolyTime
      (fun w : (List ℕ × ℕ) × ℕ ↦ 2 * ((w.1.1.take w.1.2).sum + w.2 + 1)) encSRT encNat :=
    unary_to_binary.comp (unary_mul' (const 2) (unary_add' (unary_add' hbase2 ht2) (const 1)))
  have he1 := cons' (hu0.prod hl0) (const [])
  have he2 := cons' (hu0.prod hl0) (cons' (hu1.prod hl0) (const []))
  exact ComputableInPolyTime.ite hcond he2 he1

private theorem computableInPolyTime_threePartitionPreCheck :
    ComputableInPolyTime threePartitionPreCheck encThreePartitionUnary encBool := by
  unfold threePartitionPreCheck
  have hN := computableInPolyTime_threePart_N
  have hB := computableInPolyTime_threePart_B
  have hi := computableInPolyTime_threePart_items
  have hc1 : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ !(I.N == 0))
      encThreePartitionUnary encBool := bool_not.comp (unary_beq hN (const 0))
  have hc2 : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ !(I.N == 1))
      encThreePartitionUnary encBool := bool_not.comp (unary_beq hN (const 1))
  have hc3 : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ I.items.length == 3 * I.N)
      encThreePartitionUnary encBool :=
    unary_beq ((length_list encUnary).comp hi) (unary_mul' (const 3) hN)
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ !(4 * p.2 - p.1 == 0) && !(p.1 - 2 * p.2 == 0))
      (encPair encUnary encUnary) encBool :=
    bool_and'
      (bool_not.comp (unary_beq
        (unary_sub' (unary_mul' (const 4) (snd encUnary encUnary)) (fst encUnary encUnary))
        (const 0)))
      (bool_not.comp (unary_beq
        (unary_sub' (fst encUnary encUnary) (unary_mul' (const 2) (snd encUnary encUnary)))
        (const 0)))
  have hc4 : ComputableInPolyTime
      (fun I : ThreePartitionInstance ↦
        I.items.all fun a ↦ !(4 * a - I.B == 0) && !(I.B - 2 * a == 0))
      encThreePartitionUnary encBool := allWith htest hB hi
  have hc5 : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ I.items.sum == I.N * I.B)
      encThreePartitionUnary encBool :=
    unary_beq (computableInPolyTime_listSum.comp hi) (unary_mul' hN hB)
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5

private theorem computableInPolyTime_blobGraphInput :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ blobGraphInput p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encGraphInput2D := by
  unfold blobGraphInput
  have hs : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) :=
    (fst (encList encUnary) encUnary).comp (fst _ _)
  exact computableInPolyTime_graphInput_mk computableInPolyTime_blobVerticesInput
    (computableInPolyTime_blobEdgesInput.comp hs)

private def redM (I : ThreePartitionInstance) : ℕ :=
  2 * I.N * I.B + 4 * I.N

private def redL (pV qE : ℕ) (I : ThreePartitionInstance) : ℕ :=
  pV * qE * I.N * I.B * redM I

private def redTau (pE pV : ℕ) (I : ThreePartitionInstance) : ℚ :=
  ((2 * pE * pV * (I.N + 1) * I.N * I.B * redM I : ℕ) : ℚ)

private theorem computableInPolyTime_redM :
    ComputableInPolyTime redM encThreePartitionUnary encUnary :=
  unary_add'
    (unary_mul' (unary_mul' (const 2) computableInPolyTime_threePart_N)
      computableInPolyTime_threePart_B)
    (unary_mul' (const 4) computableInPolyTime_threePart_N)

private theorem computableInPolyTime_redL (pV qE : ℕ) :
    ComputableInPolyTime (redL pV qE) encThreePartitionUnary encUnary :=
  unary_mul'
    (unary_mul'
      (unary_mul' (const (pV * qE)) computableInPolyTime_threePart_N)
      computableInPolyTime_threePart_B)
    computableInPolyTime_redM

private theorem computableInPolyTime_redTau (pE pV : ℕ) :
    ComputableInPolyTime (redTau pE pV) encThreePartitionUnary encRat := by
  have h1 : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ 2 * pE * pV * (I.N + 1))
      encThreePartitionUnary encUnary :=
    unary_mul' (const (2 * pE * pV)) (unary_add' computableInPolyTime_threePart_N (const 1))
  have h2 : ComputableInPolyTime
      (fun I : ThreePartitionInstance ↦ 2 * pE * pV * (I.N + 1) * I.N * I.B * redM I)
      encThreePartitionUnary encUnary :=
    unary_mul'
      (unary_mul' (unary_mul' h1 computableInPolyTime_threePart_N)
        computableInPolyTime_threePart_B)
      computableInPolyTime_redM
  exact computableInPolyTime_natCast_rat.comp h2

private theorem computableInPolyTime_redG (pV qE : ℕ) :
    ComputableInPolyTime (fun I : ThreePartitionInstance ↦ blobGraphInput I.items 0 (redL pV qE I))
      encThreePartitionUnary encGraphInput2D :=
  (computableInPolyTime_blobGraphInput.comp
    ((computableInPolyTime_threePart_items.prod (const 0)).prod
      (computableInPolyTime_redL pV qE))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_redH (pV qE : ℕ) :
    ComputableInPolyTime
      (fun I : ThreePartitionInstance ↦
        blobGraphInput (List.replicate I.N I.B) (I.N * I.B + 3 * I.N) (redL pV qE I))
      encThreePartitionUnary encGraphInput2D := by
  have hrep : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ List.replicate I.N I.B)
      encThreePartitionUnary (encList encUnary) :=
    replicate computableInPolyTime_threePart_N computableInPolyTime_threePart_B
  have hxH : ComputableInPolyTime (fun I : ThreePartitionInstance ↦ I.N * I.B + 3 * I.N)
      encThreePartitionUnary encUnary :=
    unary_add'
      (unary_mul' computableInPolyTime_threePart_N computableInPolyTime_threePart_B)
      (unary_mul' (const 3) computableInPolyTime_threePart_N)
  exact (computableInPolyTime_blobGraphInput.comp
    ((hrep.prod hxH).prod (computableInPolyTime_redL pV qE))).of_enc_eq fun _ ↦ rfl

/-- The reduction `threePartitionToGGD2D C_V C_E` from unary `3-PARTITION` to binary
`GGDInstance2D` is computable in polynomial time. -/
theorem computableInPolyTime_threePartitionToGGD2D (C_V C_E : ℚ) :
    ComputableInPolyTime (threePartitionToGGD2D C_V C_E)
      encThreePartitionUnary encGGDInstance2D := by
  have hmain := computableInPolyTime_ggdInst_mk
    (computableInPolyTime_redG C_V.num.natAbs C_E.den)
    (computableInPolyTime_redH C_V.num.natAbs C_E.den)
    (computableInPolyTime_redTau C_E.num.natAbs C_V.num.natAbs)
  exact (ComputableInPolyTime.ite computableInPolyTime_threePartitionPreCheck
    hmain (const noGGDInstance2D)).of_enc_eq fun I ↦ by
      unfold threePartitionToGGD2D redL redTau redM
      rfl

/-! ### Correctness and Proposition 6 (`prop:hard-2D`) -/

/-- Soundness and completeness of `threePartitionToGGD2D C_V C_E` for all `C_V, C_E > 0`. -/
theorem threePartitionToGGD2D_mem_iff {C_V C_E : ℚ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    (I : ThreePartitionInstance) :
    threePartitionToGGD2D C_V C_E I ∈ ProblemGGD2D (C_V : ℝ) (C_E : ℝ) ↔ I ∈ ThreePartition := by
  by_cases hpre : threePartitionPreCheck I = true
  · have hI : I.IsValid := (threePartitionPreCheck_iff I).mp hpre
    rw [mem_ThreePartition_iff, and_iff_right hI]
    simp only [threePartitionToGGD2D, hpre, ↓reduceIte]
    set pV : ℕ := C_V.num.natAbs
    set qV : ℕ := C_V.den
    set pE : ℕ := C_E.num.natAbs
    set qE : ℕ := C_E.den
    have hpV_pos : 0 < pV := Int.natAbs_pos.mpr (Rat.num_pos.mpr hCV).ne'
    have hqV_pos : 0 < qV := C_V.den_pos
    have hpE_pos : 0 < pE := Int.natAbs_pos.mpr (Rat.num_pos.mpr hCE).ne'
    have hqE_pos : 0 < qE := C_E.den_pos
    have hCV_eq : (C_V : ℝ) = (pV : ℝ) / (qV : ℝ) := by
      have hnum : (C_V.num : ℝ) = (pV : ℝ) := by
        have hnn : 0 ≤ C_V.num := (Rat.num_pos.mpr hCV).le
        have heq : (pV : ℤ) = C_V.num := Int.natAbs_of_nonneg hnn
        rw [← heq]; push_cast; rfl
      rw [Rat.cast_def, hnum]
    have hCE_eq : (C_E : ℝ) = (pE : ℝ) / (qE : ℝ) := by
      have hnum : (C_E.num : ℝ) = (pE : ℝ) := by
        have hnn : 0 ≤ C_E.num := (Rat.num_pos.mpr hCE).le
        have heq : (pE : ℤ) = C_E.num := Int.natAbs_of_nonneg hnn
        rw [← heq]; push_cast; rfl
      rw [Rat.cast_def, hnum]
    have hN_pos : 0 < I.N := by have := hI.1; omega
    have hB_pos : 0 < I.B := hI.B_pos
    set M : ℕ := 2 * I.N * I.B + 4 * I.N
    set L : ℕ := pV * qE * I.N * I.B * M
    set tauNat : ℕ := 2 * pE * pV * (I.N + 1) * I.N * I.B * M
    have hM_pos : 0 < M := by dsimp only [M]; nlinarith
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have htau_pos : 0 < tauNat := by dsimp only [tauNat]; positivity
    have hCV_R : (0 : ℝ) < (C_V : ℝ) := Rat.cast_pos.mpr hCV
    have hCE_R : (0 : ℝ) < (C_E : ℝ) := Rat.cast_pos.mpr hCE
    have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have htau_R : (0 : ℝ) < (tauNat : ℝ) := Nat.cast_pos.mpr htau_pos
    let G := blobCollectionGraph I.items 0 1 (L : ℝ) zero_lt_one hL_R
    let H := blobCollectionGraph (List.replicate I.N I.B)
      (((I.N * I.B + 3 * I.N : ℕ) : ℝ) * 1) 1 (L : ℝ) zero_lt_one hL_R
    have hrealG : (blobGraphInput I.items 0 L).Realizes G := by
      simpa [G] using blobGraphInput_realizes I.items 0 L hL_pos
    have hrealH : (blobGraphInput (List.replicate I.N I.B) (I.N * I.B + 3 * I.N) L).Realizes H := by
      simpa [H, mul_one] using
        blobGraphInput_realizes (List.replicate I.N I.B) (I.N * I.B + 3 * I.N) L hL_pos
    have hwidth : ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) * 1 ≤ (M : ℝ) := by
      simp [M]
    have hno_eq : (tauNat : ℝ) = 2 * (C_E : ℝ) * ((I.N : ℝ) + 1) * (L : ℝ) := by
      rw [hCE_eq]
      have hqE_ne : (qE : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqE_pos.ne'
      dsimp only [tauNat, L]
      push_cast
      field_simp [hqE_ne]
    have hyes : 2 * (C_E : ℝ) * (I.N : ℝ) * (L : ℝ) +
        2 * (C_V : ℝ) * ((I.N * I.B : ℕ) : ℝ) * (M : ℝ) ≤ (tauNat : ℝ) := by
      rw [hno_eq, hCV_eq, hCE_eq]
      have hqV_R : (1 : ℝ) ≤ (qV : ℝ) := by exact_mod_cast hqV_pos
      have hpE_R : (1 : ℝ) ≤ (pE : ℝ) := by exact_mod_cast hpE_pos
      have hqE_ne : (qE : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqE_pos.ne'
      have hqV_posR : (0 : ℝ) < (qV : ℝ) := Nat.cast_pos.mpr hqV_pos
      have hCE_L : (pE : ℝ) / (qE : ℝ) * (L : ℝ) =
          (pE : ℝ) * (pV : ℝ) * (I.N : ℝ) * (I.B : ℝ) * (M : ℝ) := by
        dsimp only [L]; push_cast; field_simp [hqE_ne]
      have hstep : (pV : ℝ) / (qV : ℝ) ≤ (pE : ℝ) * (pV : ℝ) := by
        rw [div_le_iff₀ hqV_posR]
        have hpV_nn : (0 : ℝ) ≤ (pV : ℝ) := Nat.cast_nonneg _
        have h1 : (1 : ℝ) ≤ (pE : ℝ) * (qV : ℝ) := by nlinarith
        nlinarith
      have hfac_nn : (0 : ℝ) ≤ 2 * ((I.N : ℝ) * (I.B : ℝ) * (M : ℝ)) := by positivity
      have hmul : 2 * ((pV : ℝ) / (qV : ℝ)) * ((I.N : ℝ) * (I.B : ℝ)) * (M : ℝ) ≤
          2 * ((pE : ℝ) * (pV : ℝ)) * ((I.N : ℝ) * (I.B : ℝ)) * (M : ℝ) := by
        nlinarith
      push_cast
      linarith [hCE_L, hmul]
    have hred := blobReduction_iff hI hCV_R hCE_R zero_lt_one hL_R htau_R hwidth hyes hno_eq.le
    constructor
    · rintro ⟨G', H', hG', hH', hprob⟩
      have hGG : G' = G := hG'.unique hrealG
      have hHH : H' = H := hH'.unique hrealH
      subst hGG; subst hHH
      rw [Rat.cast_natCast] at hprob
      exact hred.mpr hprob
    · intro hpart
      refine ⟨G, H, hrealG, hrealH, ?_⟩
      rw [Rat.cast_natCast]
      exact hred.mp hpart
  · simp only [threePartitionToGGD2D, hpre, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false (noGGDInstance2D_not_mem _ _) ?_
    intro hmem
    exact hpre ((threePartitionPreCheck_iff I).mpr (mem_ThreePartition_iff.mp hmem).1)

/-- Polynomial-time many-one reduction from unary `ThreePartition` to binary `ProblemGGD2D`. -/
theorem polyTimeReducible_threePartition_problemGGD2D {C_V C_E : ℚ}
    (hCV : 0 < C_V) (hCE : 0 < C_E) :
    PolyTimeReducible encThreePartitionUnary encGGDInstance2D
      ThreePartition (ProblemGGD2D (C_V : ℝ) (C_E : ℝ)) :=
  ⟨threePartitionToGGD2D C_V C_E, computableInPolyTime_threePartitionToGGD2D C_V C_E,
    fun I ↦ (threePartitionToGGD2D_mem_iff hCV hCE I).symm⟩

/-- **Proposition 6 (Hardness of PROBLEM `GGD` in `ℝ²`)** (`prop:hard-2D`, `main.tex:941-1165`):
for any arbitrary positive rational cost coefficients `C_V, C_E > 0`, the planar 2D decision
problem `ProblemGGD2D C_V C_E` (under standard binary Turing-machine encoding `encGGDInstance2D`)
is `NP`-hard. -/
theorem problemGGD2D_npHard (C_V C_E : ℚ) (hCV : 0 < C_V) (hCE : 0 < C_E) :
    NPHard encGGDInstance2D (ProblemGGD2D (C_V : ℝ) (C_E : ℝ)) :=
  threePartition_unary_npHard.trans (polyTimeReducible_threePartition_problemGGD2D hCV hCE)

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Concrete valid YES-instance of `3-PARTITION`: `N = 2`, `B = 15`, `S = {5, 5, 5, 5, 5, 5}`
(satisfying `1 < 2`, `|S| = 6 = 3·2`, `15/4 < 5 < 15/2`, `∑ S = 30 = 2·15`, and partitioned into
two triples `{5, 5, 5}` of sum `15`). -/
theorem threePartition_nonempty_witness :
    (ThreePartitionInstance.mk 2 15 [5, 5, 5, 5, 5, 5]) ∈ ThreePartition := by
  rw [mem_ThreePartition_iff]
  refine ⟨⟨by decide, rfl, fun a ha ↦ ?_, rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨fun _ ↦ ({5, 5, 5} : Multiset ℕ), ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    rw [Fin.sum_univ_two]
    rfl

/-- Concrete non-degenerate YES-witness for `ProblemGGD2D 1 1`: the reduction image of
`(2, 15, [5, 5, 5, 5, 5, 5])` is realized by two 60-vertex planar geometric graphs without isolated
vertices and satisfies `ProblemGGD2D 1 1`. -/
theorem problemGGD2D_yes_witness :
    let inst := threePartitionToGGD2D 1 1 ⟨2, 15, [5, 5, 5, 5, 5, 5]⟩
    inst ∈ ProblemGGD2D 1 1 ∧
      ∃ G H : GeometricGraph 2,
        inst.graphG.Realizes G ∧ inst.graphH.Realizes H ∧
        G.HasNoIsolatedVertex ∧ H.HasNoIsolatedVertex ∧
        G.vertices.card = 60 ∧ H.vertices.card = 60 := by
  intro inst
  have hmem : inst ∈ ProblemGGD2D (1 : ℚ) (1 : ℚ) :=
    (threePartitionToGGD2D_mem_iff zero_lt_one zero_lt_one _).mpr threePartition_nonempty_witness
  have hpre : threePartitionPreCheck ⟨2, 15, [5, 5, 5, 5, 5, 5]⟩ = true := by decide
  refine ⟨by simpa using hmem, ?_⟩
  have hL : (0 : ℕ) < 1 * 1 * 2 * 15 * (2 * 2 * 15 + 4 * 2) := by omega
  let L : ℕ := 1 * 1 * 2 * 15 * (2 * 2 * 15 + 4 * 2)
  let G := blobCollectionGraph [5, 5, 5, 5, 5, 5] 0 1 (L : ℝ) zero_lt_one (Nat.cast_pos.mpr hL)
  let H := blobCollectionGraph (List.replicate 2 15) ((2 * 15 + 3 * 2 : ℕ) : ℝ) 1 (L : ℝ)
    zero_lt_one (Nat.cast_pos.mpr hL)
  refine ⟨G, H, ?_, ?_,
    blobCollectionGraph_noIsolated _ _ _ _ _ _, blobCollectionGraph_noIsolated _ _ _ _ _ _, ?_, ?_⟩
  · simpa [inst, threePartitionToGGD2D, hpre, L, G] using
      blobGraphInput_realizes [5, 5, 5, 5, 5, 5] 0 L hL
  · simpa [inst, threePartitionToGGD2D, hpre, L, H] using
      blobGraphInput_realizes (List.replicate 2 15) (2 * 15 + 3 * 2) L hL
  · rw [card_vertices_blobCollectionGraph]; rfl
  · rw [card_vertices_blobCollectionGraph]; rfl

/-- Concrete non-degenerate NO-witness for `ProblemGGD2D 1 1`: the valid `3-PARTITION` instance
`N = 2`, `B = 21`, `S = {6, 6, 6, 8, 8, 8}` (all items even, target `21` odd) has no partition, so
its reduction image is realized by two 84-vertex planar geometric graphs without isolated vertices
yet does not belong to `ProblemGGD2D 1 1`. -/
theorem problemGGD2D_no_witness :
    let I : ThreePartitionInstance := ⟨2, 21, [6, 6, 6, 8, 8, 8]⟩
    let inst := threePartitionToGGD2D 1 1 I
    I.IsValid ∧ inst ∉ ProblemGGD2D 1 1 ∧
      ∃ G H : GeometricGraph 2,
        inst.graphG.Realizes G ∧ inst.graphH.Realizes H ∧
        G.HasNoIsolatedVertex ∧ H.HasNoIsolatedVertex ∧
        G.vertices.card = 84 ∧ H.vertices.card = 84 := by
  intro I inst
  have hvalid : I.IsValid := by
    refine ⟨by decide, rfl, fun a ha ↦ ?_, rfl⟩
    simp only [I, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno_part : ¬I.HasPartition := by
    rintro ⟨S, hS_sum, hS_spec⟩
    have h0 : 0 < I.N := by decide
    have heven : ∀ a ∈ S ⟨0, h0⟩, 2 ∣ a := fun a ha ↦ by
      have hm : a ∈ (I.items : Multiset ℕ) := by
        rw [← hS_sum]
        exact Multiset.mem_of_le (Finset.single_le_sum (f := S) (fun _ _ ↦ Multiset.zero_le _)
          (Finset.mem_univ _)) ha
      simp only [I, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hdiv : 2 ∣ (S ⟨0, h0⟩).sum := Multiset.dvd_sum heven
    rw [(hS_spec ⟨0, h0⟩).2] at hdiv
    revert hdiv; decide
  have hnot_mem : inst ∉ ProblemGGD2D 1 1 := by
    intro hmem
    have hmem' : inst ∈ ProblemGGD2D ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by simpa using hmem
    exact hno_part (mem_ThreePartition_iff.mp
      ((threePartitionToGGD2D_mem_iff zero_lt_one zero_lt_one I).mp hmem')).2
  have hpre : threePartitionPreCheck I = true := (threePartitionPreCheck_iff I).mpr hvalid
  have hL : (0 : ℕ) < 1 * 1 * 2 * 21 * (2 * 2 * 21 + 4 * 2) := by omega
  let L : ℕ := 1 * 1 * 2 * 21 * (2 * 2 * 21 + 4 * 2)
  let G := blobCollectionGraph [6, 6, 6, 8, 8, 8] 0 1 (L : ℝ) zero_lt_one (Nat.cast_pos.mpr hL)
  let H := blobCollectionGraph (List.replicate 2 21) ((2 * 21 + 3 * 2 : ℕ) : ℝ) 1 (L : ℝ)
    zero_lt_one (Nat.cast_pos.mpr hL)
  refine ⟨hvalid, hnot_mem, G, H, ?_, ?_,
    blobCollectionGraph_noIsolated _ _ _ _ _ _, blobCollectionGraph_noIsolated _ _ _ _ _ _, ?_, ?_⟩
  · simpa [inst, I, threePartitionToGGD2D, hpre, L, G] using
      blobGraphInput_realizes [6, 6, 6, 8, 8, 8] 0 L hL
  · simpa [inst, I, threePartitionToGGD2D, hpre, L, H] using
      blobGraphInput_realizes (List.replicate 2 21) (2 * 21 + 3 * 2) L hL
  · rw [card_vertices_blobCollectionGraph]; rfl
  · rw [card_vertices_blobCollectionGraph]; rfl

end Papers.arxiv_2209_12869
