module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Bader, Fuhuan Li, Anya Ganeshan,
   Ahmet Gundogdu, Jason Lew, Oliver Alvarado Rodriguez, Zhihui Du, "Triangle Counting Through
   Cover-Edges", arXiv:2210.00389, https://arxiv.org/abs/2210.00389. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2210_00389.CETC

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (Comm-CETC), Cost Analysis, and Concrete Witnesses

Formalization of Section 3 of *"Triangle Counting Through Cover-Edges"*
(`arXiv:2210.00389`, `main.tex:268-338`):

- **Bitwise XOR pairwise exchange schedule (`main.tex:278, 294-296`)**: `finXor`,
  `finXor_involutive`, `finXor_bijective`, and `xor_out_of_range_three` showing why power-of-2
  processor counts `p = 2 ^ q` are closed under bitwise XOR.
- **Algorithm 2 (`algparallel`, Comm-CETC, `main.tex:280-308`)**: `localVerts`,
  `localHorizEdges`, `commCetcBatchCount`, `commCetcProcCount`, `commCetcWithLevels`, `commCetc`,
  and exact correctness (`commCetcWithLevels_eq_card_cliqueFinset`, `commCetc_eq_card_cliqueFinset`,
  plus the general `p`-processor partition identity `commCetcGeneral_eq_card_cliqueFinset`).
- **Space cost analysis (`main.tex:312-314`)**: `bfsLayer_le_diam`, `diam_lt_card_of_connected`,
  `extraSpaceBits`, `extraSpaceBits_le`.
- **Compute cost analysis (`main.tex:316-319`)**: AM-GM degree-product bound
  `prod_degree_le_avg_pow`, equality on regular graphs `prod_degree_eq_avg_pow_of_isRegular`,
  `sum_log_degree_le_mul_log_avg`, and `commCetc_search_cost_bound`.
- **Total communication volume (`main.tex:320-336`)**: `bfsCommBits`, `horizCommBits`,
  `reduceCommBits`, `totalCommBits`, algebraic factorization `totalCommBits_real_eq`,
  `clog_diam_le_clog_card`, and the `O(pm)`-word upper bound `totalCommBits_le_six_mul_words`.
- **Non-degenerate intended-domain witnesses**: `witnessGraph` (a connected 5-vertex graph
  containing all three BFS edge types plus both 1-horizontal-edge and 3-horizontal-edge triangles,
  evaluated under `cetc` and 4-processor `commCetc`) and `witnessDisconnected` (two disjoint
  triangles on `Fin 6`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_00389

/-! ### Bitwise XOR Pairwise Exchange Schedule (`main.tex:278, 294-296`) -/

section BitwiseXorSchedule

/-- Bitwise XOR partner operator `i ⊕ j` on `Fin (2 ^ q)` (`main.tex:278, 295`). -/
def finXor {q : ℕ} (i j : Fin (2 ^ q)) : Fin (2 ^ q) :=
  ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow i.2 j.2⟩

/-- XOR with `0` is the identity processor index. -/
theorem finXor_zero_right {q : ℕ} (i : Fin (2 ^ q)) :
    finXor i ⟨0, Nat.two_pow_pos q⟩ = i := by
  apply Fin.ext
  exact Nat.xor_zero i.1

/-- XOR of a processor index with itself is `0`. -/
theorem finXor_self {q : ℕ} (i : Fin (2 ^ q)) :
    finXor i i = ⟨0, Nat.two_pow_pos q⟩ := by
  apply Fin.ext
  exact Nat.xor_self i.1

/-- In each round `j`, the XOR partner map `i ↦ i ⊕ j` is an involution, so processors `i` and
`i ⊕ j` pair up symmetrically to swap cover-edge sets (`algparallel` line 9, `main.tex:295`). -/
theorem finXor_involutive {q : ℕ} (j : Fin (2 ^ q)) :
    Function.Involutive (fun i : Fin (2 ^ q) ↦ finXor i j) := by
  intro i
  apply Fin.ext
  change (i.1 ^^^ j.1) ^^^ j.1 = i.1
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- For every nonzero round `j`, processor `i` swaps with a distinct partner `i ⊕ j ≠ i`. -/
theorem finXor_ne_self {q : ℕ} (i j : Fin (2 ^ q)) (hj : j ≠ ⟨0, Nat.two_pow_pos q⟩) :
    finXor i j ≠ i := by
  intro h
  have h1 : i.1 ^^^ j.1 = i.1 := congrArg Fin.val h
  have h2 : j.1 = 0 := by
    have := congrArg (i.1 ^^^ ·) h1
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
  exact hj (Fin.ext h2)

/-- For fixed `i : Fin (2 ^ q)`, `j ↦ i ⊕ j` is a bijection on `Fin (2 ^ q)` (so rounds
`j = 1, ..., 2^q - 1` visit every remote processor `r ≠ i` exactly once). -/
theorem finXor_bijective {q : ℕ} (i : Fin (2 ^ q)) :
    Function.Bijective (fun j : Fin (2 ^ q) ↦ finXor i j) := by
  refine Function.Involutive.bijective fun j ↦ ?_
  apply Fin.ext
  change i.1 ^^^ (i.1 ^^^ j.1) = j.1
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- When `p` is not a power of `2` (for instance `p = 3`), bitwise XOR `i ⊕ j` can leave
`{0, ..., p - 1}`: for `i = 1 < 3` and `j = 2 < 3`, `1 ^^^ 2 = 3`. -/
theorem xor_out_of_range_three : (1 : ℕ) ^^^ 2 = 3 := by decide

end BitwiseXorSchedule

/-! ### Algorithm 2 (Comm-CETC) and Parallel Correctness (`algparallel`, `main.tex:280-308`) -/

section CommCETCAlgorithm

variable {V : Type*}

/-- Vertices `V_i` owned locally by processor `i` under a vertex partition `vertexOwner`. -/
def localVerts [Fintype V] {p : ℕ} (vertexOwner : V → Fin p) (i : Fin p) : Finset V :=
  Finset.univ.filter fun w ↦ vertexOwner w = i

/-- Partial cover-edge set `S_r` owned by processor `r` under an edge partition `edgeOwner`
(`algparallel` line 1, `main.tex:287`). -/
def localHorizEdges (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) {p : ℕ} (edgeOwner : V × V → Fin p) (r : Fin p) : Finset (V × V) :=
  (orientedHorizontalEdges G L).filter fun e ↦ edgeOwner e = r

/-- Number of triangles counted on processor `i` (using local vertices `V_i`) against the
cover-edge batch `S_r` (`algparallel` lines 4–7 for `r = i` and lines 10–13 for remote `r`,
`main.tex:290-299`). -/
def commCetcBatchCount (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) {p : ℕ} (vertexOwner : V → Fin p) (edgeOwner : V × V → Fin p)
    (i r : Fin p) : ℕ :=
  ∑ e ∈ localHorizEdges G L edgeOwner r,
    ((localVerts vertexOwner i).filter
      fun w ↦ G.Adj e.1 w ∧ G.Adj e.2 w ∧ cetcAccepts L e.1 e.2 w).card

/-- Per-processor counter `t_i` in Algorithm 2 (`algparallel`, `main.tex:289-299`) on `p = 2 ^ q`
processors: local edges `S_i` followed by XOR-exchanged remote sets `S_{i ⊕ j}` for
`j = 1, ..., 2^q - 1`. -/
def commCetcProcCount (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) {q : ℕ} (vertexOwner : V → Fin (2 ^ q)) (edgeOwner : V × V → Fin (2 ^ q))
    (i : Fin (2 ^ q)) : ℕ :=
  commCetcBatchCount G L vertexOwner edgeOwner i i +
    ∑ j ∈ Finset.univ.erase ⟨0, Nat.two_pow_pos q⟩,
      commCetcBatchCount G L vertexOwner edgeOwner i (finXor i j)

/-- **Algorithm 2 (`algparallel`, `main.tex:280-302`, Comm-CETC)** with a given level assignment
`L`: global reduction `T = ∑ i, t_i` (line 14). -/
def commCetcWithLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) {q : ℕ} (vertexOwner : V → Fin (2 ^ q)) (edgeOwner : V × V → Fin (2 ^ q)) : ℕ :=
  ∑ i : Fin (2 ^ q), commCetcProcCount G L vertexOwner edgeOwner i

/-- End-to-end **Algorithm 2 (`algparallel`, Comm-CETC)** using BFS levels `bfsAllLevels G`. -/
def commCetc (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    {q : ℕ} (vertexOwner : V → Fin (2 ^ q)) (edgeOwner : V × V → Fin (2 ^ q)) : ℕ :=
  commCetcWithLevels G (bfsAllLevels G) vertexOwner edgeOwner

/-- General all-to-all parallel reduction over any processor count `p` (valid for arbitrary `p`,
without requiring a power-of-2 XOR schedule). -/
def commCetcGeneral (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) {p : ℕ} (vertexOwner : V → Fin p) (edgeOwner : V × V → Fin p) : ℕ :=
  ∑ i : Fin p, ∑ r : Fin p, commCetcBatchCount G L vertexOwner edgeOwner i r

/-- For each processor `i`, the local-plus-XOR-exchange loop in Algorithm 2 sums over every batch
`r : Fin (2 ^ q)` exactly once. -/
theorem commCetcProcCount_eq_sum_batches (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) {q : ℕ} (vertexOwner : V → Fin (2 ^ q))
    (edgeOwner : V × V → Fin (2 ^ q)) (i : Fin (2 ^ q)) :
    commCetcProcCount G L vertexOwner edgeOwner i =
      ∑ r : Fin (2 ^ q), commCetcBatchCount G L vertexOwner edgeOwner i r := by
  unfold commCetcProcCount
  let z : Fin (2 ^ q) := ⟨0, Nat.two_pow_pos q⟩
  have hsplit :
      commCetcBatchCount G L vertexOwner edgeOwner i i +
        ∑ j ∈ Finset.univ.erase z,
          commCetcBatchCount G L vertexOwner edgeOwner i (finXor i j) =
      ∑ j : Fin (2 ^ q),
        commCetcBatchCount G L vertexOwner edgeOwner i (finXor i j) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ commCetcBatchCount G L vertexOwner edgeOwner i (finXor i j)) (Finset.mem_univ z),
      finXor_zero_right]
  rw [hsplit]
  exact Fintype.sum_bijective (fun j ↦ finXor i j) (finXor_bijective i) _ _ fun _ ↦ rfl

/-- The general `p`-processor parallel cover-edge triangle count equals `cetcWithLevels G L`. -/
theorem commCetcGeneral_eq_cetcWithLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) {p : ℕ} (vertexOwner : V → Fin p)
    (edgeOwner : V × V → Fin p) :
    commCetcGeneral G L vertexOwner edgeOwner = cetcWithLevels G L := by
  rw [cetcWithLevels_eq_sum]
  unfold commCetcGeneral commCetcBatchCount
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin p,
      ∑ i : Fin p, ∑ e ∈ localHorizEdges G L edgeOwner r,
        ((localVerts vertexOwner i).filter
          fun w ↦ G.Adj e.1 w ∧ G.Adj e.2 w ∧ cetcAccepts L e.1 e.2 w).card =
      ∑ e ∈ localHorizEdges G L edgeOwner r,
        ((G.neighborFinset e.1 ∩ G.neighborFinset e.2).filter
          fun w ↦ cetcAccepts L e.1 e.2 w).card := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hfib :
        ∑ i : Fin p,
          ((localVerts vertexOwner i).filter
            fun w ↦ G.Adj e.1 w ∧ G.Adj e.2 w ∧ cetcAccepts L e.1 e.2 w).card =
        ((Finset.univ : Finset V).filter
          fun w ↦ G.Adj e.1 w ∧ G.Adj e.2 w ∧ cetcAccepts L e.1 e.2 w).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := vertexOwner)
        (s := (Finset.univ : Finset V).filter
          fun w ↦ G.Adj e.1 w ∧ G.Adj e.2 w ∧ cetcAccepts L e.1 e.2 w)
        (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [hpart]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ext w
      simp [localVerts, and_comm]
    rw [hfib]
    congr 1
    ext w
    simp [mem_neighborFinset, and_assoc]
  simp_rw [hinner]
  unfold localHorizEdges
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- General `p`-processor parallel cover-edge triangle counting is exact for any valid leveling
`L`. -/
theorem commCetcGeneral_eq_card_cliqueFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] {L : V → ℕ} (hL : ValidLeveling G L) {p : ℕ}
    (vertexOwner : V → Fin p) (edgeOwner : V × V → Fin p) :
    commCetcGeneral G L vertexOwner edgeOwner = (G.cliqueFinset 3).card := by
  rw [commCetcGeneral_eq_cetcWithLevels, cetcWithLevels_eq_card_cliqueFinset G hL]

/-- Algorithm 2 (`Comm-CETC`) with `2 ^ q` processors produces the exact same count as Algorithm 1
(`CETC`) for any level assignment `L`. -/
theorem commCetcWithLevels_eq_cetcWithLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) {q : ℕ} (vertexOwner : V → Fin (2 ^ q))
    (edgeOwner : V × V → Fin (2 ^ q)) :
    commCetcWithLevels G L vertexOwner edgeOwner = cetcWithLevels G L := by
  unfold commCetcWithLevels
  simp_rw [commCetcProcCount_eq_sum_batches]
  exact commCetcGeneral_eq_cetcWithLevels G L vertexOwner edgeOwner

/-- **Correctness of Algorithm 2 (`algparallel`, `main.tex:280-308`, valid-leveling version)**:
Comm-CETC on `2 ^ q` processors accurately counts all triangles in `G`. -/
theorem commCetcWithLevels_eq_card_cliqueFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] {L : V → ℕ} (hL : ValidLeveling G L) {q : ℕ}
    (vertexOwner : V → Fin (2 ^ q)) (edgeOwner : V × V → Fin (2 ^ q)) :
    commCetcWithLevels G L vertexOwner edgeOwner = (G.cliqueFinset 3).card := by
  rw [commCetcWithLevels_eq_cetcWithLevels, cetcWithLevels_eq_card_cliqueFinset G hL]

/-- **Correctness of end-to-end Algorithm 2 (`algparallel`, `main.tex:280-308`)**: Comm-CETC with
BFS levels `bfsAllLevels G` accurately counts all triangles in any finite simple graph `G`. -/
theorem commCetc_eq_card_cliqueFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] {q : ℕ} (vertexOwner : V → Fin (2 ^ q))
    (edgeOwner : V × V → Fin (2 ^ q)) :
    commCetc G vertexOwner edgeOwner = (G.cliqueFinset 3).card :=
  commCetcWithLevels_eq_card_cliqueFinset G (validLeveling_bfsAllLevels G) vertexOwner edgeOwner

end CommCETCAlgorithm

/-! ### Section 3.2 Cost Analysis: Space, Compute (AM-GM), and Communication (`main.tex:310-336`) -/

section CostAnalysis

variable {V : Type*}

/-- Every BFS level from `r` in a finite connected graph is bounded above by the graph diameter
`G.diam` (`main.tex:314`). -/
theorem bfsLayer_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (r v : V) :
    G.bfsLayer r v ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  rw [SimpleGraph.bfsLayer_def]
  exact G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn)

/-- In a finite connected graph, the diameter is strictly smaller than the vertex count
(`D < n`, in particular `D ≤ n`, `main.tex:335`). -/
theorem diam_lt_card_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam < Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  exact dist_lt_card_of_reachable (hconn u v)

/-- Extra bit-space overhead `m + n · ⌈log₂ D⌉` for marking horizontal edges and storing BFS
levels (`main.tex:314`). -/
def extraSpaceBits (m n D : ℕ) : ℕ :=
  m + n * Nat.clog 2 D

/-- For any finite connected graph, `⌈log₂ D⌉ ≤ ⌈log₂ n⌉` (`main.tex:335`). -/
theorem clog_diam_le_clog_card [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    Nat.clog 2 G.diam ≤ Nat.clog 2 (Fintype.card V) :=
  Nat.clog_mono_right 2 (le_of_lt (diam_lt_card_of_connected hconn))

/-- The extra bit-space `m + n · ⌈log₂ D⌉` is bounded by `m + n · ⌈log₂ n⌉`. -/
theorem extraSpaceBits_le_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    extraSpaceBits G.edgeFinset.card (Fintype.card V) G.diam ≤
      G.edgeFinset.card + Fintype.card V * Nat.clog 2 (Fintype.card V) := by
  unfold extraSpaceBits
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (clog_diam_le_clog_card hconn)) _

/-- **Compute analysis AM-GM degree-product bound (`main.tex:319`)**: For any finite nonempty
simple graph with `n = |V|` and `m = |E|`, `∏ v, d(v) ≤ (2m / n) ^ n`. -/
theorem prod_degree_le_avg_pow [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∏ v : V, (G.degree v : ℝ) ≤
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ Fintype.card V := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : V ↦ (n : ℝ)⁻¹)
    (fun v : V ↦ (G.degree v : ℝ))
    (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hn_pos))
    (by simp [n, hn_ne])
    (fun v _ ↦ Nat.cast_nonneg _)
  have hrhs :
      ∑ v : V, (n : ℝ)⁻¹ * (G.degree v : ℝ) =
        2 * (G.edgeFinset.card : ℝ) / (n : ℝ) := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
      Nat.cast_mul, Nat.cast_ofNat, inv_mul_eq_div]
  rw [hrhs] at hamgm
  have hlhs_nonneg : 0 ≤ ∏ v : V, (G.degree v : ℝ) ^ (n : ℝ)⁻¹ :=
    Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow := pow_le_pow_left₀ hlhs_nonneg hamgm n
  have hprod_eq : (∏ v : V, (G.degree v : ℝ) ^ (n : ℝ)⁻¹) ^ n = ∏ v : V, (G.degree v : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hn_ne,
      Real.rpow_one]
  simpa [hprod_eq] using hpow

/-- Sharpness of the AM-GM bound (`main.tex:319`): every `d`-regular finite nonempty graph attains
equality `∏ v, d(v) = (2m / n) ^ n`. -/
theorem prod_degree_eq_avg_pow_of_isRegular [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ∏ v : V, (G.degree v : ℝ) =
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ Fintype.card V := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  have h2m : (2 * G.edgeFinset.card : ℕ) = Fintype.card V * d := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hreg.degree_eq]
  have havg : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = (d : ℝ) := by
    have h2mR : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
      exact_mod_cast h2m
    rw [h2mR, mul_div_cancel_left₀ _ hn_ne]
  rw [havg]
  simp [hreg.degree_eq]

/-- On a graph without isolated vertices, `∑ v, log(d(v)) = log(∏ v, d(v))` (`main.tex:319`). -/
theorem sum_log_degree_eq_log_prod [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) :
    ∑ v : V, Real.log (G.degree v : ℝ) = Real.log (∏ v : V, (G.degree v : ℝ)) := by
  symm
  exact Real.log_prod fun v _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hnoiso v))

/-- Log-sum AM-GM bound (`main.tex:319`): for any finite nonempty simple graph without isolated
vertices, `∑ v, log(d(v)) ≤ n · log(2m / n)`. -/
theorem sum_log_degree_le_mul_log_avg [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnoiso : ∀ v : V, 0 < G.degree v) :
    ∑ v : V, Real.log (G.degree v : ℝ) ≤
      (Fintype.card V : ℝ) * Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
  rw [sum_log_degree_eq_log_prod G hnoiso]
  have hprod_pos : 0 < ∏ v : V, (G.degree v : ℝ) :=
    Finset.prod_pos fun v _ ↦ Nat.cast_pos.mpr (hnoiso v)
  calc
    Real.log (∏ v : V, (G.degree v : ℝ))
        ≤ Real.log ((2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ Fintype.card V) :=
          Real.log_le_log hprod_pos (prod_degree_le_avg_pow G)
    _ = (Fintype.card V : ℝ) * Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) :=
          Real.log_pow _ _

/-- Handshaking upper bound `2m ≤ n²` for any finite simple graph (`main.tex:319`). -/
theorem twice_card_edgeFinset_le_sq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
      Finset.sum_le_sum fun v _ ↦ le_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * Fintype.card V := by simp

/-- **Compute analysis chain (`main.tex:319`)**: For any finite nonempty simple graph without
isolated vertices and any cover-edge subset `S ⊆ G.edgeFinset` (with `k = |S| / m`),
`|S| · ∑ v, log(d(v)) ≤ |S| · n · log(2m / n) ≤ |S| · n · log(2n) ≤ m · n · log(2n)`. -/
theorem commCetc_search_cost_bound [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnoiso : ∀ v : V, 0 < G.degree v)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    (S.card : ℝ) * ∑ v : V, Real.log (G.degree v : ℝ) ≤
      (S.card : ℝ) * (Fintype.card V : ℝ) *
        Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ∧
    (S.card : ℝ) * (Fintype.card V : ℝ) *
        Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
      (S.card : ℝ) * (Fintype.card V : ℝ) * Real.log (2 * (Fintype.card V : ℝ)) ∧
    (S.card : ℝ) * ∑ v : V, Real.log (G.degree v : ℝ) ≤
      (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) * Real.log (2 * (Fintype.card V : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : 0 < G.edgeFinset.card := by
    have hsum : 0 < 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (hnoiso v₀)
        (Finset.single_le_sum (f := fun v ↦ G.degree v) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ v₀))
    omega
  have havg_pos : 0 < 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) :=
    div_pos (by positivity) hn_pos
  have havg_le : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hsq : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast twice_card_edgeFinset_le_sq G
    nlinarith
  have hstep1 :
      (S.card : ℝ) * ∑ v : V, Real.log (G.degree v : ℝ) ≤
        (S.card : ℝ) * (Fintype.card V : ℝ) *
          Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_log_degree_le_mul_log_avg G hnoiso) (Nat.cast_nonneg _)
  have hlog_le :
      Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
        Real.log (2 * (Fintype.card V : ℝ)) :=
    Real.log_le_log havg_pos havg_le
  have hstep2 :
      (S.card : ℝ) * (Fintype.card V : ℝ) *
          Real.log (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
        (S.card : ℝ) * (Fintype.card V : ℝ) * Real.log (2 * (Fintype.card V : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (Fintype.card V : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := V)
    linarith
  have hS_le : (S.card : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hS)
  have hstep3 :
      (S.card : ℝ) * (Fintype.card V : ℝ) * Real.log (2 * (Fintype.card V : ℝ)) ≤
        (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) * Real.log (2 * (Fintype.card V : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hS_le
      (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) hlog2n_nonneg)
    linarith
  exact ⟨hstep1, hstep2, (hstep1.trans hstep2).trans hstep3⟩

/-- BFS communication volume in bits: `m · (bD + 3 · bn)` (`main.tex:323`). -/
def bfsCommBits (m bD bn : ℕ) : ℕ :=
  m * (bD + 3 * bn)

/-- Horizontal-edge exchange communication volume in bits: `s · p · bn` where `s = km`
(`main.tex:325`). -/
def horizCommBits (s p bn : ℕ) : ℕ :=
  s * p * bn

/-- Final triangle-count reduction communication volume in bits: `(p - 1) · bn` (`main.tex:327`). -/
def reduceCommBits (p bn : ℕ) : ℕ :=
  (p - 1) * bn

/-- Total communication volume in bits of Algorithm 2 (`main.tex:329-334`). -/
def totalCommBits (m s p bD bn : ℕ) : ℕ :=
  bfsCommBits m bD bn + horizCommBits s p bn + reduceCommBits p bn

/-- Exact algebraic factorization of the total communication bit volume (`main.tex:329-334`):
`m · (bD + 3 · bn) + k · m · p · bn + (p - 1) · bn = m · (bD + (k · p + 3) · bn) + (p - 1) · bn`.
-/
theorem totalCommBits_real_eq (m k p bD bn : ℝ) :
    m * (bD + 3 * bn) + k * m * p * bn + (p - 1) * bn =
      m * (bD + (k * p + 3) * bn) + (p - 1) * bn := by
  ring

/-- Exact real-valued total communication formula for a graph `G` with cover-edge subset `S` and
ratio `k = coverEdgeRatio G S` (`main.tex:329-334`). -/
theorem totalCommBits_eq_coverEdgeRatio [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (hm : 0 < G.edgeFinset.card) {p : ℕ} (hp : 1 ≤ p) (bD bn : ℕ) :
    (totalCommBits G.edgeFinset.card S.card p bD bn : ℝ) =
      (G.edgeFinset.card : ℝ) *
        ((bD : ℝ) + (coverEdgeRatio G S * (p : ℝ) + 3) * (bn : ℝ)) +
        ((p : ℝ) - 1) * (bn : ℝ) := by
  unfold totalCommBits bfsCommBits horizCommBits reduceCommBits
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  have hkm : coverEdgeRatio G S * (G.edgeFinset.card : ℝ) = (S.card : ℝ) :=
    coverEdgeRatio_mul_card_edgeFinset G S hm
  push_cast
  rw [hsub, ← hkm]
  ring

/-- **Communication volume word bound (`main.tex:335-336`)**: On any finite connected graph with
`m ≥ 1` edges, `p ≥ 1` processors, and `s ≤ m` horizontal edges, the total communication volume is
at most `6 · p · m` words of size `⌈log₂ n⌉` bits (i.e. `O(pm)` words). -/
theorem totalCommBits_le_six_mul_words [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card) {p s : ℕ}
    (hp : 1 ≤ p) (hs : s ≤ G.edgeFinset.card) :
    totalCommBits G.edgeFinset.card s p (Nat.clog 2 G.diam) (Nat.clog 2 (Fintype.card V)) ≤
      6 * p * G.edgeFinset.card * Nat.clog 2 (Fintype.card V) := by
  set m := G.edgeFinset.card
  set bn := Nat.clog 2 (Fintype.card V)
  have hbD : Nat.clog 2 G.diam ≤ bn := clog_diam_le_clog_card hconn
  unfold totalCommBits bfsCommBits horizCommBits reduceCommBits
  have hbfs : m * (Nat.clog 2 G.diam + 3 * bn) ≤ 4 * m * bn := by
    calc
      m * (Nat.clog 2 G.diam + 3 * bn) ≤ m * (bn + 3 * bn) :=
        Nat.mul_le_mul_left m (Nat.add_le_add_right hbD (3 * bn))
      _ = 4 * m * bn := by ring
  have h4m : 4 * m ≤ 4 * p * m := by
    have : 4 * m * 1 ≤ 4 * m * p := Nat.mul_le_mul_left (4 * m) hp
    linarith
  have hhoriz : s * p * bn ≤ p * m * bn := by
    have : s * p ≤ p * m := by nlinarith
    exact Nat.mul_le_mul_right bn this
  have hred : (p - 1) * bn ≤ p * m * bn := by
    have : p - 1 ≤ p * m := le_trans (Nat.sub_le p 1) (Nat.le_mul_of_pos_right p hm)
    exact Nat.mul_le_mul_right bn this
  have hbfs2 : m * (Nat.clog 2 G.diam + 3 * bn) ≤ 4 * p * m * bn :=
    hbfs.trans (Nat.mul_le_mul_right bn h4m)
  calc
    m * (Nat.clog 2 G.diam + 3 * bn) + s * p * bn + (p - 1) * bn
        ≤ 4 * p * m * bn + p * m * bn + p * m * bn := by omega
    _ = 6 * p * m * bn := by ring

end CostAnalysis

/-! ### Non-Degenerate Concrete Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete 5-vertex connected witness graph with root `0`, level-1 triangle `{1, 2, 3}`, and
level-2 vertex `4` adjacent to `1` and `2`:
- edges: `0-1, 0-2, 0-3` (tree), `1-4` (tree), `2-4` (strut), `1-2, 2-3, 1-3` (horizontal);
- 5 triangles: four 1-horizontal-edge triangles (`{0,1,2}`, `{0,2,3}`, `{0,1,3}`, `{1,2,4}`) and
  one 3-horizontal-edge triangle (`{1,2,3}`). -/
@[expose] def witnessGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 1 ∧ (u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
    (v = 2 ∧ (u = 3 ∨ u = 4))
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency on `witnessGraph`. -/
instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 1 ∧ (u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
    (v = 2 ∧ (u = 3 ∨ u = 4))))

/-- Concrete BFS spanning tree of `witnessGraph` rooted at `0`: edges `0-1, 0-2, 0-3, 1-4`. -/
@[expose] def witnessBFSTree : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency on `witnessBFSTree`. -/
instance instDecidableRelWitnessBFSTreeAdj : DecidableRel witnessBFSTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4)))

/-- `witnessGraph` is connected. -/
theorem witnessGraph_connected : witnessGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 5, witnessGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide : witnessGraph.Adj 0 1)
    · exact Adj.reachable (by decide : witnessGraph.Adj 0 2)
    · exact Adj.reachable (by decide : witnessGraph.Adj 0 3)
    · exact (Adj.reachable (by decide : witnessGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : witnessGraph.Adj 1 4))
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Every vertex of `witnessGraph` has positive degree (no isolated vertices). -/
theorem witnessGraph_pos_degree : ∀ v : Fin 5, 0 < witnessGraph.degree v := by
  decide

/-- `witnessGraph` has exactly `8` edges and `5` triangles. -/
theorem witnessGraph_edges_and_triangles :
    witnessGraph.edgeFinset.card = 8 ∧ (witnessGraph.cliqueFinset 3).card = 5 := by
  decide

/-- Executable Algorithm 1 (`cetc`) returns the exact triangle count `5` on `witnessGraph`. -/
theorem cetc_witnessGraph : cetc witnessGraph = 5 := by
  rw [cetc_eq_card_cliqueFinset]
  exact witnessGraph_edges_and_triangles.2

/-- Non-uniform 4-processor (`p = 2 ^ 2`) vertex assignment on `witnessGraph`. -/
def witnessVertexOwner (v : Fin 5) : Fin (2 ^ 2) :=
  ⟨v.1 % 4, Nat.mod_lt _ (by decide)⟩

/-- 4-processor (`p = 2 ^ 2`) horizontal-edge assignment on `witnessGraph`. -/
def witnessEdgeOwner (e : Fin 5 × Fin 5) : Fin (2 ^ 2) :=
  ⟨(e.1.1 + e.2.1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Executable Algorithm 2 (`commCetc`) on `4 = 2 ^ 2` processors returns the exact triangle count
`5` on `witnessGraph`. -/
theorem commCetc_witnessGraph :
    commCetc witnessGraph witnessVertexOwner witnessEdgeOwner = 5 := by
  rw [commCetc_eq_card_cliqueFinset]
  exact witnessGraph_edges_and_triangles.2

/-- Joint non-vacuity witness showing that `witnessGraph` and `witnessBFSTree` satisfy every
hypothesis of the BFS tree classification, Lemma 1, Theorem 1, Lemma 2, and all cost bounds,
while exhibiting all three BFS edge types (tree, strut, horizontal). -/
theorem witnessGraph_bfsTree_and_edge_types :
    witnessGraph.IsBFSTree witnessBFSTree 0 ∧
    IsTreeEdge witnessGraph witnessBFSTree s(0, 1) ∧
    IsStrutEdge witnessGraph witnessBFSTree 0 s(2, 4) ∧
    IsHorizontalEdge witnessGraph witnessBFSTree 0 s(1, 2) := by
  have hle : witnessBFSTree ≤ witnessGraph := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [witnessBFSTree, witnessGraph]
  have hTconn : witnessBFSTree.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 5, witnessBFSTree.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide : witnessBFSTree.Adj 0 1)
      · exact Adj.reachable (by decide : witnessBFSTree.Adj 0 2)
      · exact Adj.reachable (by decide : witnessBFSTree.Adj 0 3)
      · exact (Adj.reachable (by decide : witnessBFSTree.Adj 0 1)).trans
          (Adj.reachable (by decide : witnessBFSTree.Adj 1 4))
    exact (h0 u).symm.trans (h0 v)
  have hTtree : witnessBFSTree.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hTconn, ?_⟩
    have hcard_e : Nat.card witnessBFSTree.edgeSet = 4 := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      change witnessBFSTree.edgeFinset.card = 4
      decide
    have hcard_v : Nat.card (Fin 5) = 5 := by simp
    omega
  have hdistG : ∀ u : Fin 5, witnessGraph.dist 0 u =
      match u with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 := by
    intro u
    fin_cases u
    · exact witnessGraph.dist_self
    · exact witnessGraph.dist_eq_one_iff_adj.mpr (by decide)
    · exact witnessGraph.dist_eq_one_iff_adj.mpr (by decide)
    · exact witnessGraph.dist_eq_one_iff_adj.mpr (by decide)
    · have hle2 : witnessGraph.dist 0 4 ≤ 2 := by
        let w : witnessGraph.Walk 0 4 :=
          Walk.cons (by decide : witnessGraph.Adj 0 1)
            (Walk.cons (by decide : witnessGraph.Adj 1 4) Walk.nil)
        simpa [w] using witnessGraph.dist_le w
      have hgt1 : 1 < witnessGraph.dist 0 4 :=
        witnessGraph_connected.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
      change witnessGraph.dist 0 4 = 2
      omega
  have hdistT : ∀ u : Fin 5, witnessBFSTree.dist 0 u = witnessGraph.dist 0 u := by
    intro u
    rw [hdistG u]
    fin_cases u
    · exact witnessBFSTree.dist_self
    · exact witnessBFSTree.dist_eq_one_iff_adj.mpr (by decide)
    · exact witnessBFSTree.dist_eq_one_iff_adj.mpr (by decide)
    · exact witnessBFSTree.dist_eq_one_iff_adj.mpr (by decide)
    · have hle2 : witnessBFSTree.dist 0 4 ≤ 2 := by
        let w : witnessBFSTree.Walk 0 4 :=
          Walk.cons (by decide : witnessBFSTree.Adj 0 1)
            (Walk.cons (by decide : witnessBFSTree.Adj 1 4) Walk.nil)
        simpa [w] using witnessBFSTree.dist_le w
      have hgt1 : 1 < witnessBFSTree.dist 0 4 :=
        hTconn.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
      change witnessBFSTree.dist 0 4 = 2
      omega
  have hBFS : witnessGraph.IsBFSTree witnessBFSTree 0 := ⟨hTtree, hle, hdistT⟩
  refine ⟨hBFS, ?_, ?_, ?_⟩
  · exact isTreeEdge_mk_iff.mpr ⟨by decide, by decide⟩
  · rw [isStrutEdge_mk_iff, SimpleGraph.isInterLayer_def, hdistG 2, hdistG 4]
    exact ⟨by decide, by decide, Or.inl rfl⟩
  · rw [isHorizontalEdge_mk_iff, SimpleGraph.isIntraLayer_def, hdistG 1, hdistG 2]
    exact ⟨by decide, by decide, rfl⟩

/-- Concrete disconnected witness graph on `Fin 6` consisting of two disjoint triangles
`{0, 1, 2}` and `{3, 4, 5}`, demonstrating multi-component CETC correctness. -/
@[expose] def witnessDisconnected : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency on `witnessDisconnected`. -/
instance instDecidableRelWitnessDisconnectedAdj : DecidableRel witnessDisconnected.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))))

/-- Executable Algorithm 1 (`cetc`) accurately counts both triangles (`2`) on the disconnected
graph `witnessDisconnected`. -/
theorem cetc_witnessDisconnected :
    cetc witnessDisconnected = 2 ∧ (witnessDisconnected.cliqueFinset 3).card = 2 := by
  have hcard : (witnessDisconnected.cliqueFinset 3).card = 2 := by decide
  exact ⟨(cetc_eq_card_cliqueFinset witnessDisconnected).trans hcard, hcard⟩

end ConcreteWitnesses

end Papers.arxiv_2210_00389
