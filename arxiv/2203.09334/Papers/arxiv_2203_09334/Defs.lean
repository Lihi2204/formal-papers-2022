module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.ButterflyReachability
public import PaperLib.Combinatorics.SimpleGraph.IrregularMooreBound
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Static $3\mathrm{SUM}$-Indexing Problem, Fine-Grained Conjectures, and Background Recalls

This module establishes the foundational definitions, unconditional basic bounds, fine-grained
hardness conjectures, literature recalls, and carry-free padding combinators for Eldon Chung and
Kasper Green Larsen, *Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`), strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Two-set $3\mathrm{SUM}$-Indexing (`ThreeSumInput`, `threeSumIndexing`)**: Definition 1
   (, `intro.tex:10-12`), preprocessing pairs $(A_1, A_2)$ of
   $n$-element subsets of a finite abelian group $(G, +)$ to answer sumset queries
   $\exists a_1 \in A_1, \exists a_2 \in A_2, a_1 + a_2 = z$.
2. **Butterfly graphs, reachability oracles, Blocked LSD, and irregular Moore girth recalls**:
   1-to-1 recalls in `Papers.arxiv_2203_09334` of Definition 2 (`butterfly.tex:5-9`),
   Definition 3 (`butterfly.tex:11-13`), Lemma 1 (,
   `butterfly.tex:16-18`), Lemma 2 (, `LSD.tex:5-7`), and Lemma 4
   (, `bitprobe.tex:6-8`).
3. **Probe positivity and global sumset-counting space bounds**: sharp $1 \le T$ probe positivity
   when $2n \le |G|$ (`one_le_probes_of_solves_threeSumIndexing`) and $2n \le S w$ when
   $4n^2 \le |G|$ (`two_mul_le_space_mul_word_of_four_mul_sq_le_card`).
4. **Fine-grained $3\mathrm{SUM}$-Indexing Conjectures 1–3 and implication chain**:
   `ThreeSumIndexingConjectureA`, `ThreeSumIndexingConjectureB`,
   `ThreeSumIndexingConjectureC`, non-vacuity witness
   `exists_isThreeSumIndexingScheme`, and the display implication chain
   $\text{Conjecture 3} \Rightarrow \text{Conjecture 2} \Rightarrow \text{Conjecture 1}$
   (`intro.tex:31-33`).
5. **Carry-free cyclic-group and tag-bit XOR-group padding combinators** (`LSD.tex:8`):
   `padZModThreeSumInput` and `padXorThreeSumInput`, padding subsets of cardinality at most $n$ to
   exact cardinality $n$ without spurious cross-sums.

## Main definitions

* `Papers.arxiv_2203_09334.ThreeSumInput`, `Papers.arxiv_2203_09334.threeSumIndexing`:
  Definition 1 (, `intro.tex:10-12`).
* `Papers.arxiv_2203_09334.ButterflyEdge`, `Papers.arxiv_2203_09334.IsButterflyWalk`,
  `Papers.arxiv_2203_09334.butterflyReachability`: Definitions 2 and 3 (`butterfly.tex:5-13`).
* `Papers.arxiv_2203_09334.IsThreeSumIndexingScheme`,
  `Papers.arxiv_2203_09334.ThreeSumIndexingConjectureA`,
  `Papers.arxiv_2203_09334.ThreeSumIndexingConjectureB`,
  `Papers.arxiv_2203_09334.ThreeSumIndexingConjectureC`: Conjectures 1–3 (`intro.tex:16-29`).
* `Papers.arxiv_2203_09334.padZModThreeSumInput`,
  `Papers.arxiv_2203_09334.padXorThreeSumInput`: carry-free padding combinators (`LSD.tex:8`).

## Main results

* `Papers.arxiv_2203_09334.butterfly_reachability_lower_bound`: Lemma 1
  (, `butterfly.tex:16-18`).
* `Papers.arxiv_2203_09334.blocked_lsd_lower_bound`: Lemma 2 (,
  `LSD.tex:5-7`).
* `Papers.arxiv_2203_09334.girth_bound_of_two_lt_averageDegree`: Lemma 4
  (, `bitprobe.tex:6-8`).
* `Papers.arxiv_2203_09334.threeSumIndexingConjectureB_of_conjectureC`,
  `Papers.arxiv_2203_09334.threeSumIndexingConjectureA_of_conjectureB`,
  `Papers.arxiv_2203_09334.threeSumIndexingConjectureA_of_conjectureC`: implication hierarchy
  (`intro.tex:31-33`).
* `Papers.arxiv_2203_09334.one_le_probes_of_solves_threeSumIndexing`,
  `Papers.arxiv_2203_09334.two_mul_le_space_mul_word_of_four_mul_sq_le_card`: unconditional probe
  positivity and sumset-counting space bounds.
* `Papers.arxiv_2203_09334.threeSumIndexing_padZModThreeSumInput`,
  `Papers.arxiv_2203_09334.threeSumIndexing_padXorThreeSumInput`: padding correctness identities.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2203_09334

open PaperLib PaperLib.CellProbe PaperLib.CommunicationComplexity PaperLib.SimpleGraph

/-! ### 1. Definition 1: Two-Set $3\mathrm{SUM}$-Indexing -/

section ThreeSumProblem

/-- Input carrier for two-set $3\mathrm{SUM}$-Indexing (,
`intro.tex:10-12`) over a group `G` at size parameter `n`: pairs `(fst, snd)` of finite subsets of
`G` each of cardinality `n`. -/
@[ext]
structure ThreeSumInput (G : Type*) (n : ℕ) where
  /-- First `n`-element subset `A₁ ⊆ G`. -/
  fst : Finset G
  /-- Second `n`-element subset `A₂ ⊆ G`. -/
  snd : Finset G
  /-- `fst` has cardinality `n`. -/
  card_fst : fst.card = n
  /-- `snd` has cardinality `n`. -/
  card_snd : snd.card = n

attribute [simp, grind =] ThreeSumInput.card_fst ThreeSumInput.card_snd

instance instDecidableEqThreeSumInput {G : Type*} [DecidableEq G] {n : ℕ} :
    DecidableEq (ThreeSumInput G n) :=
  fun x y ↦ decidable_of_iff (x.fst = y.fst ∧ x.snd = y.snd)
    ⟨fun ⟨h₁, h₂⟩ ↦ ThreeSumInput.ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instFintypeThreeSumInput {G : Type*} [Fintype G] {n : ℕ} :
    Fintype (ThreeSumInput G n) :=
  Fintype.ofEquiv {p : Finset G × Finset G // p.1.card = n ∧ p.2.card = n}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      invFun := fun x ↦ ⟨(x.fst, x.snd), x.card_fst, x.card_snd⟩
      left_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, _, _⟩; rfl
      right_inv := fun x ↦ by cases x; rfl }

/-- Exact cardinality of `ThreeSumInput G n`: `(Nat.choose |G| n) * (Nat.choose |G| n)`. -/
theorem card_threeSumInput (G : Type*) [Fintype G] (n : ℕ) :
    Fintype.card (ThreeSumInput G n) =
      Nat.choose (Fintype.card G) n * Nat.choose (Fintype.card G) n := by
  classical
  let S₀ : Finset (Finset G × Finset G) :=
    ((Finset.univ : Finset G).powersetCard n) ×ˢ ((Finset.univ : Finset G).powersetCard n)
  let eqv : ThreeSumInput G n ≃ S₀ :=
    { toFun := fun x ↦ ⟨(x.fst, x.snd), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.card_fst⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.card_snd⟩⟩⟩
      invFun := fun p ↦
        ⟨p.1.1, p.1.2,
         (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.2).1).2,
         (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.2).2).2⟩
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, _⟩; rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe]
  simp [S₀]

/-- **Definition 1 (, `intro.tex:10-12`)**: the static two-set
$3\mathrm{SUM}$-Indexing problem over `(G, +)` at size `n`, deciding for `x = (A₁, A₂)` and query
`z ∈ G` whether `∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ + a₂ = z`. -/
def threeSumIndexing (G : Type*) [Add G] [DecidableEq G] (n : ℕ)
    (x : ThreeSumInput G n) (z : G) : Bool :=
  decide (∃ a₁ ∈ x.fst, ∃ a₂ ∈ x.snd, a₁ + a₂ = z)

/-- `threeSumIndexing G n x z` evaluates to `true` iff `z = a₁ + a₂` for some `a₁ ∈ x.fst` and
`a₂ ∈ x.snd`. -/
theorem threeSumIndexing_eq_true_iff {G : Type*} [Add G] [DecidableEq G] {n : ℕ}
    {x : ThreeSumInput G n} {z : G} :
    threeSumIndexing G n x z = true ↔ ∃ a₁ ∈ x.fst, ∃ a₂ ∈ x.snd, a₁ + a₂ = z :=
  decide_eq_true_iff

/-- `threeSumIndexing G n x z` evaluates to `false` iff no `a₁ ∈ x.fst` and `a₂ ∈ x.snd` satisfy
`a₁ + a₂ = z`. -/
theorem threeSumIndexing_eq_false_iff {G : Type*} [Add G] [DecidableEq G] {n : ℕ}
    {x : ThreeSumInput G n} {z : G} :
    threeSumIndexing G n x z = false ↔ ∀ a₁ ∈ x.fst, ∀ a₂ ∈ x.snd, a₁ + a₂ ≠ z := by
  rw [Bool.eq_false_iff, Ne, threeSumIndexing_eq_true_iff]
  push Not
  rfl

/-- Characterization of `threeSumIndexing` via the pointwise sumset `x.fst + x.snd`. -/
theorem threeSumIndexing_eq_true_iff_mem_add {G : Type*} [Add G] [DecidableEq G] {n : ℕ}
    {x : ThreeSumInput G n} {z : G} :
    threeSumIndexing G n x z = true ↔ z ∈ x.fst + x.snd := by
  rw [threeSumIndexing_eq_true_iff, Finset.mem_add]

end ThreeSumProblem

/-! ### 2. Literature Recalls: Definitions 2–3 and Lemmas 1, 2, 4 -/

section LiteratureRecalls

/-- **Definition 2 (`butterfly.tex:5-9`)**: directed edges of the degree-`B`, depth-`d` Butterfly
graph, recalled 1-to-1 from `PaperLib.CellProbe.ButterflyEdge`. -/
abbrev ButterflyEdge (B d : ℕ) : Type := PaperLib.CellProbe.ButterflyEdge B d

/-- Directed source-to-sink walk predicate in the degree-`B`, depth-`d` Butterfly graph
(`butterfly.tex:5-13`), recalled 1-to-1 from `PaperLib.CellProbe.IsButterflyWalk`. -/
abbrev IsButterflyWalk {B d : ℕ} (E : Finset (ButterflyEdge B d))
    (s t : Fin d → Fin B) (u : Fin (d + 1) → (Fin d → Fin B)) : Prop :=
  PaperLib.CellProbe.IsButterflyWalk E s t u

/-- **Definition 3 (`butterfly.tex:11-13`)**: Reachability Oracles in the Butterfly Graph, recalled
1-to-1 from `PaperLib.CellProbe.butterflyReachability`. -/
abbrev butterflyReachability (B d : ℕ) (E : Finset (ButterflyEdge B d))
    (q : (Fin d → Fin B) × (Fin d → Fin B)) : Bool :=
  PaperLib.CellProbe.butterflyReachability B d E q

/-- **Lemma 1 (, Section 5 of Pătrașcu 2011,
`butterfly.tex:16-18`)**: any static `(S, w)`-cell-probe data structure answering reachability
queries in subgraphs of the degree-`B`, depth-`d` Butterfly graph within `T` probes satisfies
`T = Ω(d)` whenever `B = Ω(w^2)` and `log₂(2 + S * d / (d * B ^ d)) ≤ α * log₂ B`. -/
theorem butterfly_reachability_lower_bound {α : ℝ} (hα : 0 < α) :
    ∃ B₀ : ℕ, 2 ≤ B₀ ∧ ∃ C_w : ℝ, 0 < C_w ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {B d S w T : ℕ},
        1 ≤ d → B₀ ≤ B → C_w * (w : ℝ) ^ 2 ≤ (B : ℝ) →
        Real.logb 2 (2 + (S * d : ℝ) / (d * B ^ d : ℝ)) ≤ α * Real.logb 2 B →
        ∀ {D : StaticScheme (Finset (ButterflyEdge B d))
            ((Fin d → Fin B) × (Fin d → Fin B)) Bool S w},
          D.Solves (butterflyReachability B d) →
          D.WithinProbes T →
          c * (d : ℝ) ≤ (T : ℝ) :=
  PaperLib.CellProbe.butterfly_reachability_lower_bound hα

/-- Alice's block-selector input carrier `Fin N → Fin B` for Blocked Lopsided Set Disjointness
(`LSD.tex:4`), recalled 1-to-1 from `PaperLib.CommunicationComplexity.BlockedAlice`. -/
abbrev BlockedAlice (N B : ℕ) : Type := PaperLib.CommunicationComplexity.BlockedAlice N B

/-- Blocked Lopsided Set Disjointness (`LSD.tex:4`), recalled 1-to-1 from
`PaperLib.CommunicationComplexity.blockedDisjoint`. -/
abbrev blockedDisjoint (N B : ℕ) (x : BlockedAlice N B) (Y : Finset (Fin N × Fin B)) : Bool :=
  PaperLib.CommunicationComplexity.blockedDisjoint N B x Y

/-- **Lemma 2 (, Theorem 4 of Pătrașcu 2011, `LSD.tex:5-7`)**: for
every `0 < δ ≤ 1 / 8`, there exists `B₀ : ℕ` such that for all `B ≥ B₀` and `N ≥ 1`, any
deterministic communication protocol `P` solving `blockedDisjoint N B` has either Alice sending at
least `δ * N * log₂ B` bits or Bob sending at least `N * B ^ (1 - 4 * δ)` bits. -/
theorem blocked_lsd_lower_bound {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) :
    ∃ B₀ : ℕ, ∀ ⦃B N : ℕ⦄, B₀ ≤ B → 1 ≤ N →
      ∀ ⦃P : Cslib.Communication.Protocol (BlockedAlice N B) (Finset (Fin N × Fin B)) Bool⦄,
        P.run = blockedDisjoint N B →
        δ * (N : ℝ) * Real.logb 2 B ≤ (aliceCost P : ℝ) ∨
          (N : ℝ) * (B : ℝ) ^ (1 - 4 * δ) ≤ (bobCost P : ℝ) :=
  PaperLib.CommunicationComplexity.blocked_lsd_lower_bound hδ_pos hδ_le

/-- **Lemma 4 (, Theorem 1 of Alon–Hoory–Linial 2002,
`bitprobe.tex:6-8`)**: any finite simple graph `G` with average degree `d > 2` and girth `r`
satisfies `2 * (d - 2) ^ (r / 2 - 2) ≤ |V|`. -/
theorem girth_bound_of_two_lt_averageDegree {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hd : 2 < G.averageDegree) :
    2 * (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤ (Fintype.card V : ℝ) :=
  PaperLib.SimpleGraph.two_mul_averageDegree_sub_two_rpow_le_card hd

end LiteratureRecalls

/-! ### 3. Sharp Probe Positivity and Global Sumset-Counting Space Bounds -/

section ProbeAndSpaceBounds

private lemma exists_finset_card_eq_mem {G : Type*} [Fintype G] {n : ℕ}
    (hn : 1 ≤ n) (hG : n ≤ Fintype.card G) (g : G) :
    ∃ A : Finset G, A.card = n ∧ g ∈ A := by
  classical
  have herase : n - 1 ≤ ((Finset.univ : Finset G).erase g).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq herase
  have hgB : g ∉ B := fun hg ↦ Finset.notMem_erase g Finset.univ (hBsub hg)
  refine ⟨insert g B, ?_, Finset.mem_insert_self g B⟩
  rw [Finset.card_insert_of_notMem hgB, hBcard]
  omega

/-- **Sharp `1 ≤ T` Probe Positivity Bound**: whenever `1 ≤ n` and `2 * n ≤ |G|`, every adaptive
static cell-probe scheme solving `threeSumIndexing G n` within `T` probes satisfies `1 ≤ T`. -/
theorem one_le_probes_of_solves_threeSumIndexing
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {n S w T : ℕ}
    (hn : 1 ≤ n) (hG : 2 * n ≤ Fintype.card G)
    {D : StaticScheme (ThreeSumInput G n) G Bool S w}
    (hSolves : D.Solves (threeSumIndexing G n)) (hProbes : D.WithinProbes T) :
    1 ≤ T := by
  obtain ⟨A₁, hA₁card, h0A₁⟩ := exists_finset_card_eq_mem hn (by omega) (0 : G)
  let xPos : ThreeSumInput G n := ⟨A₁, A₁, hA₁card, hA₁card⟩
  have hPos : threeSumIndexing G n xPos 0 = true := by
    rw [threeSumIndexing_eq_true_iff]
    exact ⟨0, h0A₁, 0, h0A₁, add_zero 0⟩
  let negA₁ : Finset G := A₁.image (fun a ↦ -a)
  have hneg_card : negA₁.card ≤ n := Finset.card_image_le.trans_eq hA₁card
  have hsdiff : n ≤ ((Finset.univ : Finset G) \ negA₁).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hsdiff
  let xNeg : ThreeSumInput G n := ⟨A₁, A₂, hA₁card, hA₂card⟩
  have hNeg : threeSumIndexing G n xNeg 0 = false := by
    rw [threeSumIndexing_eq_false_iff]
    intro a₁ ha₁ a₂ ha₂ hsum
    have ha₂_eq : a₂ = -a₁ := eq_neg_of_add_eq_zero_right hsum
    have hmem : a₂ ∈ negA₁ := Finset.mem_image.mpr ⟨a₁, ha₁, ha₂_eq.symm⟩
    exact (Finset.mem_sdiff.mp (hA₂sub ha₂)).2 hmem
  refine D.one_le_probes_of_ne hSolves hProbes (x₁ := xPos) (x₂ := xNeg) (q := 0) ?_
  rw [hPos, hNeg]
  decide

private lemma four_pow_mul_choose_le_choose {K M : ℕ} (hKM : 4 * K ≤ M) :
    ∀ k : ℕ, k ≤ K → 4 ^ k * Nat.choose K k ≤ Nat.choose M k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := four_pow_mul_choose_le_choose hKM k (Nat.le_of_succ_le hk)
    have hK_id := Nat.choose_succ_right_eq K k
    have hM_id := Nat.choose_succ_right_eq M k
    have hsub : 4 * (K - k) ≤ M - k := by omega
    have hmul : (4 ^ (k + 1) * Nat.choose K (k + 1)) * (k + 1) ≤
        Nat.choose M (k + 1) * (k + 1) := by
      calc
        (4 ^ (k + 1) * Nat.choose K (k + 1)) * (k + 1)
          = 4 * 4 ^ k * (Nat.choose K (k + 1) * (k + 1)) := by ring
        _ = 4 * 4 ^ k * (Nat.choose K k * (K - k)) := by rw [hK_id]
        _ = (4 ^ k * Nat.choose K k) * (4 * (K - k)) := by ring
        _ ≤ Nat.choose M k * (4 * (K - k)) := Nat.mul_le_mul_right _ ih
        _ ≤ Nat.choose M k * (M - k) := Nat.mul_le_mul_left _ hsub
        _ = Nat.choose M (k + 1) * (k + 1) := hM_id.symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- **Global Sumset-Counting Space Bound**: for any finite additive monoid `G` with
`4 * n ^ 2 ≤ |G|` and `1 ≤ n`, every adaptive `(S, w)`-cell-probe scheme solving
`threeSumIndexing G n` satisfies `2 * n ≤ S * w`. -/
theorem two_mul_le_space_mul_word_of_four_mul_sq_le_card
    {G : Type*} [AddMonoid G] [Fintype G] [DecidableEq G] {n S w : ℕ}
    (hn : 1 ≤ n) (hG : 4 * n ^ 2 ≤ Fintype.card G)
    {D : StaticScheme (ThreeSumInput G n) G Bool S w}
    (hSolves : D.Solves (threeSumIndexing G n)) :
    2 * n ≤ S * w := by
  have hn_le_sq : n ≤ n ^ 2 := by nlinarith
  obtain ⟨A₂, hA₂card, h0A₂⟩ := exists_finset_card_eq_mem hn (by omega) (0 : G)
  let X : Finset (Finset G) := (Finset.univ : Finset G).powersetCard n
  let sumMap : Finset G → Finset G := fun A₁ ↦ A₁ + A₂
  have hsub : X ⊆ (X.image sumMap).biUnion (fun U ↦ U.powersetCard n) := by
    intro A₁ hA₁
    have hcard₁ : A₁.card = n := (Finset.mem_powersetCard.mp hA₁).2
    refine Finset.mem_biUnion.mpr ⟨sumMap A₁, Finset.mem_image_of_mem sumMap hA₁, ?_⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, hcard₁⟩
    intro a₁ ha₁
    exact Finset.mem_add.mpr ⟨a₁, ha₁, 0, h0A₂, add_zero a₁⟩
  have hU_card : ∀ U ∈ X.image sumMap, (U.powersetCard n).card ≤ Nat.choose (n ^ 2) n := by
    intro U hU
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hU
    have hcard₁ : A₁.card = n := (Finset.mem_powersetCard.mp hA₁).2
    have hle : (A₁ + A₂).card ≤ n ^ 2 := by
      calc
        (A₁ + A₂).card ≤ A₁.card * A₂.card := Finset.card_add_le
        _ = n ^ 2 := by rw [hcard₁, hA₂card, sq]
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose n hle
  have hX_le : X.card ≤ (X.image sumMap).card * Nat.choose (n ^ 2) n := by
    calc
      X.card ≤ ((X.image sumMap).biUnion (fun U ↦ U.powersetCard n)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ U ∈ X.image sumMap, (U.powersetCard n).card := Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ X.image sumMap, Nat.choose (n ^ 2) n := Finset.sum_le_sum hU_card
      _ = (X.image sumMap).card * Nat.choose (n ^ 2) n := by simp
  let toAns : Finset G → (G → Bool) := fun U z ↦ decide (z ∈ U)
  have hinj_toAns : Function.Injective toAns := by
    intro U₁ U₂ h
    ext z
    simpa [toAns] using congr_fun h z
  have himg_sub : (X.image sumMap).image toAns ⊆
      Finset.univ.image (threeSumIndexing G n) := by
    intro f hf
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hU
    have hcard₁ : A₁.card = n := (Finset.mem_powersetCard.mp hA₁).2
    refine Finset.mem_image.mpr ⟨⟨A₁, A₂, hcard₁, hA₂card⟩, Finset.mem_univ _, ?_⟩
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [threeSumIndexing_eq_true_iff_mem_add]
    simp [toAns, sumMap]
  have himg_le : (X.image sumMap).card ≤ 2 ^ (S * w) := by
    calc
      (X.image sumMap).card = ((X.image sumMap).image toAns).card :=
        (Finset.card_image_of_injective _ hinj_toAns).symm
      _ ≤ (Finset.univ.image (threeSumIndexing G n)).card := Finset.card_le_card himg_sub
      _ ≤ 2 ^ (S * w) := D.card_answerFunctions_le hSolves
  have hX_card : X.card = Nat.choose (Fintype.card G) n := by
    simp [X]
  have hchoose_pos : 0 < Nat.choose (n ^ 2) n := Nat.choose_pos hn_le_sq
  have hpow_mul : 4 ^ n * Nat.choose (n ^ 2) n ≤ 2 ^ (S * w) * Nat.choose (n ^ 2) n := by
    calc
      4 ^ n * Nat.choose (n ^ 2) n ≤ Nat.choose (Fintype.card G) n :=
        four_pow_mul_choose_le_choose hG n hn_le_sq
      _ = X.card := hX_card.symm
      _ ≤ (X.image sumMap).card * Nat.choose (n ^ 2) n := hX_le
      _ ≤ 2 ^ (S * w) * Nat.choose (n ^ 2) n := Nat.mul_le_mul_right _ himg_le
  have h4_le : 2 ^ (2 * n) ≤ 2 ^ (S * w) := by
    have h4 : 2 ^ (2 * n) = 4 ^ n := by
      rw [pow_mul]
      norm_num
    rw [h4]
    exact Nat.le_of_mul_le_mul_right hpow_mul hchoose_pos
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4_le

/-- Real-ratio form of `two_mul_le_space_mul_word_of_four_mul_sq_le_card`: under `1 ≤ n` and
`4 * n ^ 2 ≤ |G|`, any adaptive solver satisfies `2 ≤ S * w / n`. -/
theorem two_le_space_mul_word_div_of_four_mul_sq_le_card
    {G : Type*} [AddMonoid G] [Fintype G] [DecidableEq G] {n S w : ℕ}
    (hn : 1 ≤ n) (hG : 4 * n ^ 2 ≤ Fintype.card G)
    {D : StaticScheme (ThreeSumInput G n) G Bool S w}
    (hSolves : D.Solves (threeSumIndexing G n)) :
    (2 : ℝ) ≤ ((S : ℝ) * (w : ℝ)) / (n : ℝ) := by
  have hnat := two_mul_le_space_mul_word_of_four_mul_sq_le_card hn hG hSolves
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos]
  exact_mod_cast hnat

/-- Base-`2` logarithm form of `two_mul_le_space_mul_word_of_four_mul_sq_le_card`: under `1 ≤ n`
and `4 * n ^ 2 ≤ |G|`, any adaptive solver satisfies `1 ≤ log₂(S * w / n)`, ensuring a strictly
positive denominator in `log₂ n / log₂(S * w / n)`. -/
theorem one_le_logb_space_mul_word_div_of_four_mul_sq_le_card
    {G : Type*} [AddMonoid G] [Fintype G] [DecidableEq G] {n S w : ℕ}
    (hn : 1 ≤ n) (hG : 4 * n ^ 2 ≤ Fintype.card G)
    {D : StaticScheme (ThreeSumInput G n) G Bool S w}
    (hSolves : D.Solves (threeSumIndexing G n)) :
    (1 : ℝ) ≤ Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ)) := by
  have hdiv := two_le_space_mul_word_div_of_four_mul_sq_le_card hn hG hSolves
  have hlog2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
  rw [hlog2]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hdiv

end ProbeAndSpaceBounds

/-! ### 4. Conjectures 1–3 and Implication Hierarchy (`intro.tex:16-33`) -/

section Conjectures

/-- An asymptotic logarithmic-word cell-probe scheme `(S, w, T)` for $3\mathrm{SUM}$-Indexing uses
word width `w n = O(log₂ n)` and, for all sufficiently large `n` and all finite abelian groups `G`
of polynomial size `|G| ≤ n ^ 3`, solves `threeSumIndexing G n` within `T n` probes in `S n` cells
of `w n` bits. -/
def IsThreeSumIndexingScheme (S w T : ℕ → ℕ) : Prop :=
  (∃ C_w : ℝ, 0 < C_w ∧ ∃ N_w : ℕ, ∀ n ≥ N_w, (w n : ℝ) ≤ C_w * Real.logb 2 (n : ℝ)) ∧
    ∃ N_D : ℕ, ∀ n ≥ N_D, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G ≤ n ^ 3 →
        ∃ D : StaticScheme (ThreeSumInput G n) G Bool (S n) (w n),
          D.Solves (threeSumIndexing G n) ∧ D.WithinProbes (T n)

/-- Logical characterization of `IsThreeSumIndexingScheme`. -/
theorem isThreeSumIndexingScheme_iff {S w T : ℕ → ℕ} :
    IsThreeSumIndexingScheme S w T ↔
      (∃ C_w : ℝ, 0 < C_w ∧ ∃ N_w : ℕ, ∀ n ≥ N_w, (w n : ℝ) ≤ C_w * Real.logb 2 (n : ℝ)) ∧
        ∃ N_D : ℕ, ∀ n ≥ N_D, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
          Fintype.card G ≤ n ^ 3 →
            ∃ D : StaticScheme (ThreeSumInput G n) G Bool (S n) (w n),
              D.Solves (threeSumIndexing G n) ∧ D.WithinProbes (T n) := by rfl

/-- **Non-Vacuity Witness for `IsThreeSumIndexingScheme`**: the indicator-table scheme with
`S n = n ^ 3`, `w n = 1`, and `T n = 1` satisfies `IsThreeSumIndexingScheme`. -/
theorem exists_isThreeSumIndexingScheme :
    ∃ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T := by
  refine ⟨fun n ↦ n ^ 3, fun _ ↦ 1, fun _ ↦ 1, ?_, 2, ?_⟩
  · refine ⟨1, by norm_num, 2, fun n hn ↦ ?_⟩
    have hlog2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [one_mul, ← hlog2] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn2
  · intro n _ G _ _ _ hG
    let e := Fintype.equivFin G
    let N : NonAdaptiveScheme (ThreeSumInput G n) G Bool (n ^ 3) 1 1 :=
      NonAdaptiveScheme.ofTuple
        (fun x i _ ↦
          if hi : i.1 < Fintype.card G then threeSumIndexing G n x (e.symm ⟨i.1, hi⟩) else false)
        (fun z _ ↦ Fin.castLE hG (e z))
        (fun _ ρ ↦ ρ 0 0)
    refine ⟨N.toStaticScheme, N.solves_toStaticScheme_iff.mpr ?_, N.withinProbes_toStaticScheme⟩
    rw [NonAdaptiveScheme.solves_iff]
    intro x z
    simp [N, (e z).2]

/-- **Conjecture 1 (, Goldstein–Kopelowitz–Lewenstein–Porat 2017,
`intro.tex:16-19`)**: any logarithmic-word cell-probe scheme for $3\mathrm{SUM}$-Indexing with
`T n = O(1)` probes requires space `S n = Ω̃(n^2)`. -/
def ThreeSumIndexingConjectureA : Prop :=
  ∀ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T →
    (∃ C_T : ℕ, ∃ N_T : ℕ, ∀ n ≥ N_T, T n ≤ C_T) →
      ∀ ε : ℝ, 0 < ε → ¬ ∃ C_S : ℝ, 0 < C_S ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        (S n : ℝ) ≤ C_S * (n : ℝ) ^ (2 - ε)

/-- Logical characterization of `ThreeSumIndexingConjectureA`. -/
theorem threeSumIndexingConjectureA_iff :
    ThreeSumIndexingConjectureA ↔
      ∀ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T →
        (∃ C_T : ℕ, ∃ N_T : ℕ, ∀ n ≥ N_T, T n ≤ C_T) →
          ∀ ε : ℝ, 0 < ε → ¬ ∃ C_S : ℝ, 0 < C_S ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
            (S n : ℝ) ≤ C_S * (n : ℝ) ^ (2 - ε) := by rfl

/-- **Conjecture 2 (, Demaine–Vadhan 2001, `intro.tex:21-24`)**: any
logarithmic-word cell-probe scheme for $3\mathrm{SUM}$-Indexing with space `S n` and `T n` probes
satisfies `S n * T n = Ω̃(n^2)`. -/
def ThreeSumIndexingConjectureB : Prop :=
  ∀ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T →
    ∀ ε : ℝ, 0 < ε → ¬ ∃ C_ST : ℝ, 0 < C_ST ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (S n : ℝ) * (T n : ℝ) ≤ C_ST * (n : ℝ) ^ (2 - ε)

/-- Logical characterization of `ThreeSumIndexingConjectureB`. -/
theorem threeSumIndexingConjectureB_iff :
    ThreeSumIndexingConjectureB ↔
      ∀ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T →
        ∀ ε : ℝ, 0 < ε → ¬ ∃ C_ST : ℝ, 0 < C_ST ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
          (S n : ℝ) * (T n : ℝ) ≤ C_ST * (n : ℝ) ^ (2 - ε) := by rfl

/-- **Conjecture 3 (, Goldstein–Kopelowitz–Lewenstein–Porat 2017,
`intro.tex:26-29`, refuted by Golovnev et al. 2020)**: any logarithmic-word cell-probe scheme for
$3\mathrm{SUM}$-Indexing with `T n = O(n ^ (1 - δ))` probes for some constant `δ > 0` requires
space `S n = Ω̃(n^2)`. -/
def ThreeSumIndexingConjectureC : Prop :=
  ∀ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T →
    (∃ δ : ℝ, 0 < δ ∧ ∃ C_T : ℝ, 0 < C_T ∧ ∃ N_T : ℕ, ∀ n ≥ N_T,
      (T n : ℝ) ≤ C_T * (n : ℝ) ^ (1 - δ)) →
      ∀ ε : ℝ, 0 < ε → ¬ ∃ C_S : ℝ, 0 < C_S ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        (S n : ℝ) ≤ C_S * (n : ℝ) ^ (2 - ε)

/-- Logical characterization of `ThreeSumIndexingConjectureC`. -/
theorem threeSumIndexingConjectureC_iff :
    ThreeSumIndexingConjectureC ↔
      ∀ S w T : ℕ → ℕ, IsThreeSumIndexingScheme S w T →
        (∃ δ : ℝ, 0 < δ ∧ ∃ C_T : ℝ, 0 < C_T ∧ ∃ N_T : ℕ, ∀ n ≥ N_T,
          (T n : ℝ) ≤ C_T * (n : ℝ) ^ (1 - δ)) →
          ∀ ε : ℝ, 0 < ε → ¬ ∃ C_S : ℝ, 0 < C_S ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
            (S n : ℝ) ≤ C_S * (n : ℝ) ^ (2 - ε) := by rfl

/-- **Second Implication of `intro.tex:31-33`**: Conjecture 2 (`ThreeSumIndexingConjectureB`)
implies Conjecture 1 (`ThreeSumIndexingConjectureA`). -/
theorem threeSumIndexingConjectureA_of_conjectureB
    (hB : ThreeSumIndexingConjectureB) :
    ThreeSumIndexingConjectureA := by
  intro S w T hScheme ⟨C_T, N_T, hT⟩ ε hε ⟨C_S, hCS, N₀, hS⟩
  let M : ℕ := max C_T 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine hB S w T hScheme ε hε ⟨C_S * (M : ℝ), mul_pos hCS hM_pos, max N₀ N_T, ?_⟩
  intro n hn
  have hSn : (S n : ℝ) ≤ C_S * (n : ℝ) ^ (2 - ε) := hS n (le_of_max_le_left hn)
  have hTn : (T n : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (hT n (le_of_max_le_right hn)).trans (le_max_left C_T 1)
  calc
    (S n : ℝ) * (T n : ℝ) ≤ (S n : ℝ) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hTn (Nat.cast_nonneg _)
    _ ≤ (C_S * (n : ℝ) ^ (2 - ε)) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right hSn hM_pos.le
    _ = (C_S * (M : ℝ)) * (n : ℝ) ^ (2 - ε) := by ring

/-- **First Implication of `intro.tex:31-33`**: Conjecture 3 (`ThreeSumIndexingConjectureC`)
implies Conjecture 2 (`ThreeSumIndexingConjectureB`). -/
theorem threeSumIndexingConjectureB_of_conjectureC
    (hC : ThreeSumIndexingConjectureC) :
    ThreeSumIndexingConjectureB := by
  intro S w T hScheme ε hε ⟨C_ST, hCST, N₀, hST⟩
  obtain ⟨hw, N_D, hD⟩ := hScheme
  let T' : ℕ → ℕ := fun n ↦ min (T n) (S n)
  have hScheme' : IsThreeSumIndexingScheme S w T' := by
    refine ⟨hw, N_D, fun n hn G _ _ _ hG ↦ ?_⟩
    obtain ⟨D, hSolves, hProbes⟩ := hD n hn G hG
    exact D.exists_withinProbes_min hSolves hProbes
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let N₁ : ℕ := max (max N₀ N_D) 2
  have hST' : ∀ n ≥ N₁, (S n : ℝ) * (T n : ℝ) ≤ C_ST * (n : ℝ) ^ (2 - ε') := by
    intro n hn
    have hn0 : N₀ ≤ n := (le_max_left N₀ N_D).trans (le_of_max_le_left hn)
    have hn2 : (1 : ℝ) ≤ (n : ℝ) := by
      have h2 : 2 ≤ n := le_of_max_le_right hn
      exact_mod_cast (by omega : 1 ≤ n)
    have hrpow : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - ε') :=
      Real.rpow_le_rpow_of_exponent_le hn2 (by linarith)
    exact (hST n hn0).trans (mul_le_mul_of_nonneg_left hrpow hCST.le)
  let C_T : ℝ := max C_ST 1
  have hCT_pos : 0 < C_T := lt_of_lt_of_le zero_lt_one (le_max_right C_ST 1)
  have hT'_bound : ∃ δ : ℝ, 0 < δ ∧ ∃ C_T : ℝ, 0 < C_T ∧ ∃ N_T : ℕ, ∀ n ≥ N_T,
      (T' n : ℝ) ≤ C_T * (n : ℝ) ^ (1 - δ) := by
    refine ⟨ε' / 2, by positivity, C_T, hCT_pos, N₁, fun n hn ↦ ?_⟩
    have h1 : (T' n : ℝ) ≤ (T n : ℝ) := by exact_mod_cast Nat.min_le_left (T n) (S n)
    have h2 : (T' n : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.min_le_right (T n) (S n)
    have hsq_lhs : (T' n : ℝ) ^ 2 ≤ (S n : ℝ) * (T n : ℝ) := by
      rw [sq]
      exact mul_le_mul h2 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hCST_le_sq : C_ST ≤ C_T ^ 2 := by
      have hle1 : 1 ≤ C_T := le_max_right C_ST 1
      have hleC : C_ST ≤ C_T := le_max_left C_ST 1
      nlinarith
    have hrpow_sq : ((n : ℝ) ^ (1 - ε' / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (2 - ε') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      ring
    have hsq : (T' n : ℝ) ^ 2 ≤ (C_T * (n : ℝ) ^ (1 - ε' / 2)) ^ 2 := by
      calc
        (T' n : ℝ) ^ 2 ≤ (S n : ℝ) * (T n : ℝ) := hsq_lhs
        _ ≤ C_ST * (n : ℝ) ^ (2 - ε') := hST' n hn
        _ ≤ C_T ^ 2 * (n : ℝ) ^ (2 - ε') :=
          mul_le_mul_of_nonneg_right hCST_le_sq (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = C_T ^ 2 * ((n : ℝ) ^ (1 - ε' / 2)) ^ 2 := by rw [hrpow_sq]
        _ = (C_T * (n : ℝ) ^ (1 - ε' / 2)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ C_T * (n : ℝ) ^ (1 - ε' / 2) :=
      mul_nonneg hCT_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    nlinarith [sq_nonneg ((T' n : ℝ) - C_T * (n : ℝ) ^ (1 - ε' / 2))]
  refine hC S w T' hScheme' hT'_bound ε' hε'_pos ⟨C_ST, hCST, N₁, fun n hn ↦ ?_⟩
  have hnD : N_D ≤ n := (le_max_right N₀ N_D).trans (le_of_max_le_left hn)
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have _ : NeZero (n ^ 3) := ⟨by positivity⟩
  have hcard_zmod : Fintype.card (ZMod (n ^ 3)) = n ^ 3 := ZMod.card (n ^ 3)
  obtain ⟨Dz, hDz_solves, hDz_probes⟩ := hD n hnD (ZMod (n ^ 3)) hcard_zmod.le
  have h2n_le : 2 * n ≤ Fintype.card (ZMod (n ^ 3)) := by
    rw [hcard_zmod]
    have h2_le_sq : 2 ≤ n ^ 2 := by nlinarith only [hn2]
    calc
      2 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right n h2_le_sq
      _ = n ^ 3 := by ring
  have h1_le_T : 1 ≤ T n :=
    one_le_probes_of_solves_threeSumIndexing (by omega) h2n_le hDz_solves hDz_probes
  have h1_le_Tr : (1 : ℝ) ≤ (T n : ℝ) := by exact_mod_cast h1_le_T
  calc
    (S n : ℝ) = (S n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (S n : ℝ) * (T n : ℝ) := mul_le_mul_of_nonneg_left h1_le_Tr (Nat.cast_nonneg _)
    _ ≤ C_ST * (n : ℝ) ^ (2 - ε') := hST' n hn

/-- Transitive implication `ThreeSumIndexingConjectureC → ThreeSumIndexingConjectureA`
(`intro.tex:31-33`). -/
theorem threeSumIndexingConjectureA_of_conjectureC
    (hC : ThreeSumIndexingConjectureC) :
    ThreeSumIndexingConjectureA :=
  threeSumIndexingConjectureA_of_conjectureB (threeSumIndexingConjectureB_of_conjectureC hC)

end Conjectures

/-! ### 5. Carry-Free Cyclic-Group and Tag-Bit XOR-Group Padding Combinators (`LSD.tex:8`) -/

section PaddingReductions

private lemma card_image_natCast_union_Ico {m n M : ℕ} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a < M) (hc : A.card ≤ n) (hm : 4 * M + 2 * n ≤ m) :
    (((A ∪ Finset.Ico (2 * M) (2 * M + (n - A.card)))).image (Nat.cast : ℕ → ZMod m)).card = n := by
  have hdisj : Disjoint A (Finset.Ico (2 * M) (2 * M + (n - A.card))) := by
    rw [Finset.disjoint_left]
    intro a ha hIco
    have hlt := hA a ha
    have hge := (Finset.mem_Ico.mp hIco).1
    omega
  have hlt_m : ∀ x ∈ A ∪ Finset.Ico (2 * M) (2 * M + (n - A.card)), x < m := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxIco
    · have hlt := hA x hxA; omega
    · have hlt := (Finset.mem_Ico.mp hxIco).2; omega
  rw [Finset.card_image_of_injOn, Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
  · omega
  · intro x hx y hy hxy
    have hxm : x < m := hlt_m x hx
    have hym : y < m := hlt_m y hy
    have : NeZero m := ⟨by omega⟩
    have hv := congr_arg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hxm, ZMod.val_natCast_of_lt hym] at hv

/-- Carry-free separated-range padding embedding two subsets `A₁, A₂ ⊆ [0, M)` of cardinality at
most `n` into `ThreeSumInput (ZMod m) n` whenever `4 * M + 2 * n ≤ m`, by adjoining dummy elements
in `[2 * M, 2 * M + n)`. -/
def padZModThreeSumInput {m n M : ℕ} (A₁ A₂ : Finset ℕ)
    (hA₁ : ∀ a ∈ A₁, a < M) (hA₂ : ∀ a ∈ A₂, a < M)
    (hc₁ : A₁.card ≤ n) (hc₂ : A₂.card ≤ n) (hm : 4 * M + 2 * n ≤ m) :
    ThreeSumInput (ZMod m) n where
  fst := (A₁ ∪ Finset.Ico (2 * M) (2 * M + (n - A₁.card))).image (Nat.cast : ℕ → ZMod m)
  snd := (A₂ ∪ Finset.Ico (2 * M) (2 * M + (n - A₂.card))).image (Nat.cast : ℕ → ZMod m)
  card_fst := card_image_natCast_union_Ico hA₁ hc₁ hm
  card_snd := card_image_natCast_union_Ico hA₂ hc₂ hm

/-- **Carry-Free `ℕ → ZMod m` Padding Correctness**: for every query `z < 2 * M` under
`4 * M + 2 * n ≤ m`, `threeSumIndexing (ZMod m) n` on `padZModThreeSumInput` agrees with exact
integer sumset membership `∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ + a₂ = z`. -/
@[simp, grind =]
theorem threeSumIndexing_padZModThreeSumInput {m n M : ℕ} (A₁ A₂ : Finset ℕ)
    (hA₁ : ∀ a ∈ A₁, a < M) (hA₂ : ∀ a ∈ A₂, a < M)
    (hc₁ : A₁.card ≤ n) (hc₂ : A₂.card ≤ n) (hm : 4 * M + 2 * n ≤ m)
    {z : ℕ} (hz : z < 2 * M) :
    threeSumIndexing (ZMod m) n (padZModThreeSumInput A₁ A₂ hA₁ hA₂ hc₁ hc₂ hm) (z : ZMod m) =
      decide (∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ + a₂ = z) := by
  apply Bool.eq_iff_iff.mpr
  rw [threeSumIndexing_eq_true_iff, decide_eq_true_iff]
  dsimp only [padZModThreeSumInput]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hsum⟩
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
    have hx₁_bound : x₁ < 2 * M + n := by
      rcases Finset.mem_union.mp hx₁ with h₁ | h₁
      · have := hA₁ x₁ h₁; omega
      · have := (Finset.mem_Ico.mp h₁).2; omega
    have hx₂_bound : x₂ < 2 * M + n := by
      rcases Finset.mem_union.mp hx₂ with h₂ | h₂
      · have := hA₂ x₂ h₂; omega
      · have := (Finset.mem_Ico.mp h₂).2; omega
    have hxy_lt : x₁ + x₂ < m := by omega
    have hz_lt : z < m := by omega
    have : NeZero m := ⟨by omega⟩
    have hcast : ((x₁ + x₂ : ℕ) : ZMod m) = (z : ZMod m) := by
      simpa [Nat.cast_add] using hsum
    have heq_nat : x₁ + x₂ = z := by
      have hv := congr_arg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hxy_lt, ZMod.val_natCast_of_lt hz_lt] at hv
    have hx₁A : x₁ ∈ A₁ := by
      rcases Finset.mem_union.mp hx₁ with h₁ | h₁
      · exact h₁
      · have := (Finset.mem_Ico.mp h₁).1; omega
    have hx₂A : x₂ ∈ A₂ := by
      rcases Finset.mem_union.mp hx₂ with h₂ | h₂
      · exact h₂
      · have := (Finset.mem_Ico.mp h₂).1; omega
    exact ⟨x₁, hx₁A, x₂, hx₂A, heq_nat⟩
  · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine ⟨(a₁ : ZMod m), Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha₁),
      (a₂ : ZMod m), Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha₂), ?_⟩
    rw [Nat.cast_add]

/-- Zero-extends a bit-vector `v : Fin L₀ → ZMod 2` to `Fin L → ZMod 2` by setting coordinates
`i ≥ L₀` to `0`. -/
def embedXor {L₀ : ℕ} (L : ℕ) (v : Fin L₀ → ZMod 2) : Fin L → ZMod 2 :=
  fun i ↦ if hi : i.1 < L₀ then v ⟨i.1, hi⟩ else 0

/-- `embedXor L` is an additive homomorphism on `Fin L₀ → ZMod 2`. -/
@[simp, grind =]
theorem embedXor_add {L₀ : ℕ} (L : ℕ) (u v : Fin L₀ → ZMod 2) :
    embedXor L (u + v) = embedXor L u + embedXor L v := by
  funext i
  by_cases hi : i.1 < L₀ <;> simp [embedXor, hi]

/-- When `L₀ ≤ L`, zero-extension `embedXor L` is injective. -/
theorem injective_embedXor {L₀ L : ℕ} (hL : L₀ ≤ L) :
    Function.Injective (embedXor (L₀ := L₀) L) := by
  intro u v huv
  funext j
  have hj := congr_fun huv ⟨j.1, lt_of_lt_of_le j.2 hL⟩
  simpa [embedXor, j.2] using hj

private def xorDummyVec (L : ℕ) (b₀ b₁ : ZMod 2) (m : ℕ) : Fin L → ZMod 2 :=
  fun i ↦
    if i.1 < L - 2 then (if m.testBit i.1 then 1 else 0)
    else if i.1 = L - 2 then b₀
    else b₁

private lemma injOn_xorDummyVec (L : ℕ) (b₀ b₁ : ZMod 2) {k : ℕ} (hk : k ≤ 2 ^ (L - 2)) :
    Set.InjOn (xorDummyVec L b₀ b₁) ↑(Finset.range k) := by
  intro m₁ hm₁ m₂ hm₂ heq
  have hm₁_lt : m₁ < 2 ^ (L - 2) := (Finset.mem_range.mp hm₁).trans_le hk
  have hm₂_lt : m₂ < 2 ^ (L - 2) := (Finset.mem_range.mp hm₂).trans_le hk
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < L - 2
  · have hcoord := congr_fun heq ⟨j, by omega⟩
    simp only [xorDummyVec, hj, ↓reduceIte] at hcoord
    cases h₁ : m₁.testBit j <;> cases h₂ : m₂.testBit j
    · rfl
    · simp [h₁, h₂] at hcoord
    · simp [h₁, h₂] at hcoord
    · rfl
  · have hge : L - 2 ≤ j := Nat.le_of_not_lt hj
    have hb₁ : m₁.testBit j = false :=
      Nat.testBit_lt_two_pow (hm₁_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
    have hb₂ : m₂.testBit j = false :=
      Nat.testBit_lt_two_pow (hm₂_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
    rw [hb₁, hb₂]

private lemma card_image_embedXor_union_dummy {L₀ L n : ℕ} {b₀ b₁ : ZMod 2}
    (hL : L₀ + 2 ≤ L) (hn : n ≤ 2 ^ (L - 2)) (hb : b₀ = 1 ∨ b₁ = 1)
    {A : Finset (Fin L₀ → ZMod 2)} (hc : A.card ≤ n) :
    (A.image (embedXor L) ∪
      (Finset.range (n - A.card)).image (xorDummyVec L b₀ b₁)).card = n := by
  have hdisj : Disjoint (A.image (embedXor L))
      ((Finset.range (n - A.card)).image (xorDummyVec L b₀ b₁)) := by
    rw [Finset.disjoint_left]
    intro u huA huD
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huA
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp huD
    rcases hb with rfl | rfl
    · have hc₀ := congr_fun hm ⟨L - 2, by omega⟩
      have hnot : ¬ (L - 2 < L₀) := by omega
      simp [embedXor, xorDummyVec, hnot] at hc₀
    · have hc₁ := congr_fun hm ⟨L - 1, by omega⟩
      have hnot₁ : ¬ (L - 1 < L₀) := by omega
      have hnot₂ : ¬ (L - 1 < L - 2) := by omega
      have hne : L - 1 ≠ L - 2 := by omega
      simp [embedXor, xorDummyVec, hnot₁, hnot₂, hne] at hc₁
  have hinjA : Function.Injective (embedXor (L₀ := L₀) L) := injective_embedXor (by omega)
  have hinjD : Set.InjOn (xorDummyVec L b₀ b₁) ↑(Finset.range (n - A.card)) :=
    injOn_xorDummyVec L b₀ b₁ (by omega)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinjA, Finset.card_image_of_injOn hinjD, Finset.card_range]
  omega

/-- Tag-bit padding embedding two subsets `A₁, A₂ ⊆ (Fin L₀ → ZMod 2)` of cardinality at most `n`
into `ThreeSumInput (Fin L → ZMod 2) n` whenever `L₀ + 2 ≤ L` and `n ≤ 2 ^ (L - 2)`, tagging
`A₁`-dummies with `(1, 0)` and `A₂`-dummies with `(0, 1)` on coordinates `(L - 2, L - 1)`. -/
def padXorThreeSumInput {L₀ L n : ℕ} (A₁ A₂ : Finset (Fin L₀ → ZMod 2))
    (hc₁ : A₁.card ≤ n) (hc₂ : A₂.card ≤ n) (hL : L₀ + 2 ≤ L) (hn : n ≤ 2 ^ (L - 2)) :
    ThreeSumInput (Fin L → ZMod 2) n where
  fst := A₁.image (embedXor L) ∪ (Finset.range (n - A₁.card)).image (xorDummyVec L 1 0)
  snd := A₂.image (embedXor L) ∪ (Finset.range (n - A₂.card)).image (xorDummyVec L 0 1)
  card_fst := card_image_embedXor_union_dummy hL hn (Or.inl rfl) hc₁
  card_snd := card_image_embedXor_union_dummy hL hn (Or.inr rfl) hc₂

/-- **Tag-Bit XOR Group Padding Correctness**: for every `z : Fin L₀ → ZMod 2` under
`L₀ + 2 ≤ L` and `n ≤ 2 ^ (L - 2)`, `threeSumIndexing (Fin L → ZMod 2) n` on `padXorThreeSumInput`
at `embedXor L z` equals exact XOR sumset membership on `(A₁, A₂)`. -/
@[simp, grind =]
theorem threeSumIndexing_padXorThreeSumInput {L₀ L n : ℕ}
    (A₁ A₂ : Finset (Fin L₀ → ZMod 2))
    (hc₁ : A₁.card ≤ n) (hc₂ : A₂.card ≤ n) (hL : L₀ + 2 ≤ L) (hn : n ≤ 2 ^ (L - 2))
    (z : Fin L₀ → ZMod 2) :
    threeSumIndexing (Fin L → ZMod 2) n (padXorThreeSumInput A₁ A₂ hc₁ hc₂ hL hn) (embedXor L z) =
      decide (∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ + a₂ = z) := by
  apply Bool.eq_iff_iff.mpr
  rw [threeSumIndexing_eq_true_iff, decide_eq_true_iff]
  dsimp only [padXorThreeSumInput]
  let idx₀ : Fin L := ⟨L - 2, by omega⟩
  let idx₁ : Fin L := ⟨L - 1, by omega⟩
  have hidx₀_not : ¬ (idx₀.1 < L₀) := by dsimp [idx₀]; omega
  have hidx₁_not : ¬ (idx₁.1 < L₀) := by dsimp [idx₁]; omega
  have hidx₁_not_lt : ¬ (idx₁.1 < L - 2) := by dsimp [idx₁]; omega
  have hidx₁_ne : idx₁.1 ≠ L - 2 := by dsimp [idx₁]; omega
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hsum⟩
    have hu₂_idx₀ : u₂ idx₀ = 0 := by
      rcases Finset.mem_union.mp hu₂ with h₂ | h₂
      · obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h₂
        simp [embedXor, hidx₀_not]
      · obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp h₂
        simp [xorDummyVec, idx₀]
    have hu₁_idx₁ : u₁ idx₁ = 0 := by
      rcases Finset.mem_union.mp hu₁ with h₁ | h₁
      · obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h₁
        simp [embedXor, hidx₁_not]
      · obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h₁
        simp [xorDummyVec, hidx₁_not_lt, hidx₁_ne]
    have hu₁A : u₁ ∈ A₁.image (embedXor L) := by
      rcases Finset.mem_union.mp hu₁ with h₁ | h₁
      · exact h₁
      · obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h₁
        have hc₀ := congr_fun hsum idx₀
        simp [embedXor, xorDummyVec, idx₀, hu₂_idx₀, hidx₀_not] at hc₀
    have hu₂A : u₂ ∈ A₂.image (embedXor L) := by
      rcases Finset.mem_union.mp hu₂ with h₂ | h₂
      · exact h₂
      · obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp h₂
        have hc₁ := congr_fun hsum idx₁
        simp [embedXor, xorDummyVec, hidx₁_not_lt, hidx₁_ne, hu₁_idx₁, hidx₁_not] at hc₁
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hu₁A
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hu₂A
    rw [← embedXor_add] at hsum
    exact ⟨a₁, ha₁, a₂, ha₂, injective_embedXor (by omega) hsum⟩
  · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine ⟨embedXor L a₁, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁),
      embedXor L a₂, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂), ?_⟩
    rw [embedXor_add]

end PaddingReductions

end Papers.arxiv_2203_09334
