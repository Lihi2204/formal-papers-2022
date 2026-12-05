module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Marcos M. Vasconcelos,
   Urbashi Mitra, Behrouz Touri, "Maximal Dissent: a State-Dependent Way to Agree in Distributed
   Convex Optimization", arXiv:2205.00647, https://arxiv.org/abs/2205.00647. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00647.ProblemAndLyapunov
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-Dependent Averaging Algorithms and Max-Edge Selection

Formalization of the deterministic and randomized averaging algorithms, load-balancing
acknowledgement characterization, and max-edge conditional expectation lower bounds in
Verma–Vasconcelos–Mitra–Touri (`arXiv:2205.00647`):

1. **Lexicographic max-edge**: `maxEdges`, `maxEdge`, optimality,
   lexicographic minimality, and Borel measurability `measurable_maxEdge`.
2. **Local max-neighbor**: `maxDissentNeighbors`,
   `localMaxNeighbor`, agreement with max-edge endpoints, and `measurable_localMaxNeighbor`.
3. **Load-balancing**: `mutualMaxRequests`, `avgPair`,
   `loadBalancingMatrix`, `IsLoadBalancingAck`, `loadBalancing_necessity`, and
   `loadBalancing_sufficiency`.
4. **Constructive tie-breaking and probabilistic averaging schemes**: `pickMinByPerm`,
`lbAckOfPerm`, `IsGlobalMaxGossip`,
   `IsLocalMaxGossip`, `IsRandomizedGossip`, `IsLoadBalancing`, and conditional expectation
   lower bounds on `(A(t)ᵀ A(t))_{i* j*}`.

## Main declarations

* `maxEdges`, `maxEdge`, `maxEdge_lt`, `maxEdge_ne`, `maxEdge_adj`, `maxEdge_norm_eq`,
  `maxEdge_lex_min`, `measurable_maxEdge`.
* `maxDissentNeighbors`, `localMaxNeighbor`, `localMaxNeighbor_mem`, `localMaxNeighbor_adj`,
  `localMaxNeighbor_maxEdge_fst`, `localMaxNeighbor_maxEdge_snd`, `measurable_localMaxNeighbor`.
* `mutualMaxRequests`, `avgPair`, `loadBalancingMatrix`, `loadBalancingMatrix_isSymm`,
  `loadBalancingMatrix_mem_doublyStochastic`, `loadBalancingMatrix_mul_self`,
  `IsLoadBalancingAck`, `loadBalancing_necessity`, `loadBalancing_sufficiency`.
* `pickMinByPerm`, `card_filter_pickMinByPerm_mul_card`, `lbAckOfPerm`,
  `IsGlobalMaxGossip`, `IsLocalMaxGossip`, `IsRandomizedGossip`, `minEdgeProb`,
  `IsLoadBalancing`, and `*_maxEdge_condExp_ge`.

## Source correspondence

*  (`global-local.tex:7-10`): `maxEdges`, `maxEdge`.
* ,  (`global-local.tex:69-84`): `maxDissentNeighbors`,
  `localMaxNeighbor`.
*  (`arxiv-version.tex:349-359, 690-697`): `loadBalancing_necessity`,
  `loadBalancing_sufficiency`.
*  (`arxiv-version.tex:369-397, 699-745`):
  `globalMaxGossip_maxEdge_condExp_ge`, `localMaxGossip_maxEdge_condExp_ge`,
  `randomizedGossip_maxEdge_condExp_ge`, `loadBalancing_maxEdge_condExp_ge`.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization PaperLib.Optimization Set
open scoped BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_00647

/-! ### 1. Lexicographic Max-Edge (`eq:emax`) -/

section MaxEdge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

private lemma exists_adj_of_walk {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, u ≠ v → G.Walk u v → ∃ b : Fin n, G.Adj u b
  | _, _, hne, .nil => absurd rfl hne
  | _, _, _, .cons hadj _ => ⟨_, hadj⟩

private lemma exists_adj_of_connected {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) : ∃ a b : Fin n, a < b ∧ G.Adj a b := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, hn⟩
  obtain ⟨w⟩ := hconn v0 v1
  obtain ⟨b, hadj⟩ := exists_adj_of_walk (by simp [v0, v1, Fin.ext_iff]) w
  rcases lt_trichotomy v0 b with hab | rfl | hba
  · exact ⟨v0, b, hab, hadj⟩
  · exact absurd rfl (G.ne_of_adj hadj)
  · exact ⟨b, v0, hba, hadj.symm⟩

private lemma continuous_edgeNorm (a b : Fin n) :
    Continuous (fun X : PiLp 2 (fun _ : Fin n ↦ E) ↦ ‖X a - X b‖) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) a).sub
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) b)).norm

private lemma measurableSet_imp_le {Ω : Type*} {m : MeasurableSpace Ω} (P : Prop)
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    MeasurableSet[m] {ω | P → f ω ≤ g ω} := by
  by_cases hP : P <;> simp [hP, measurableSet_le hf hg]

private lemma measurableSet_imp_lt {Ω : Type*} {m : MeasurableSpace Ω} (P : Prop)
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    MeasurableSet[m] {ω | P → f ω < g ω} := by
  by_cases hP : P <;> simp [hP, measurableSet_lt hf hg]

/-- Ordered edges `(i, j)` with `i < j` attaining maximal adjacent distance `graphMaxDist`. -/
noncomputable def maxEdges (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ‖X p.1 - X p.2‖ = graphMaxDist G X

/-- Membership characterization of `maxEdges`. -/
@[simp, grind =]
theorem mem_maxEdges_iff {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {p : Fin n × Fin n} :
    p ∈ maxEdges G X ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ‖X p.1 - X p.2‖ = graphMaxDist G X := by
  classical
  rw [maxEdges]; simp

/-- For a connected graph on `n > 1` vertices, `maxEdges G X` is nonempty. -/
theorem maxEdges_nonempty (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : (maxEdges G X).Nonempty := by
  obtain ⟨a₀, b₀, _, hadj₀⟩ := exists_adj_of_connected hconn hn
  have : Nonempty {p : Fin n × Fin n // G.Adj p.1 p.2} := ⟨⟨(a₀, b₀), hadj₀⟩⟩
  obtain ⟨⟨⟨u, v⟩, huv⟩, heq⟩ := exists_eq_ciSup_of_finite
    (f := fun e : {p : Fin n × Fin n // G.Adj p.1 p.2} ↦ ‖X e.1.1 - X e.1.2‖)
  rcases lt_trichotomy u v with huv_lt | rfl | hvu_lt
  · exact ⟨(u, v), mem_maxEdges_iff.mpr ⟨huv_lt, huv, by rw [graphMaxDist_def, heq]⟩⟩
  · exact absurd rfl (G.ne_of_adj huv)
  · exact ⟨(v, u), mem_maxEdges_iff.mpr
      ⟨hvu_lt, huv.symm, by rw [norm_sub_rev, graphMaxDist_def, heq]⟩⟩

/-- Lexicographically smallest ordered edge `(i*, j*)` with `i* < j*` maximizing `‖X i - X j‖`
across all edges of `G`. -/
noncomputable def maxEdge (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : Fin n × Fin n :=
  ofLex (((maxEdges G X).image toLex).min' ((maxEdges_nonempty G hconn hn X).image _))

/-- Definitional expansion of `maxEdge`. -/
theorem maxEdge_def (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : maxEdge G hconn hn X =
      ofLex (((maxEdges G X).image toLex).min' ((maxEdges_nonempty G hconn hn X).image _)) := by
  rfl

theorem maxEdge_mem (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : maxEdge G hconn hn X ∈ maxEdges G X := by
  rcases Finset.mem_image.mp (Finset.min'_mem ((maxEdges G X).image toLex)
    ((maxEdges_nonempty G hconn hn X).image _)) with ⟨p, hp, hpeq⟩
  rwa [maxEdge_def, ← hpeq, ofLex_toLex]

theorem maxEdge_lt (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : (maxEdge G hconn hn X).1 < (maxEdge G hconn hn X).2 :=
  (mem_maxEdges_iff.mp (maxEdge_mem G hconn hn X)).1

theorem maxEdge_ne (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : (maxEdge G hconn hn X).1 ≠ (maxEdge G hconn hn X).2 :=
  (maxEdge_lt G hconn hn X).ne

theorem maxEdge_adj (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) : G.Adj (maxEdge G hconn hn X).1 (maxEdge G hconn hn X).2 :=
  (mem_maxEdges_iff.mp (maxEdge_mem G hconn hn X)).2.1

theorem maxEdge_norm_eq (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    ‖X (maxEdge G hconn hn X).1 - X (maxEdge G hconn hn X).2‖ = graphMaxDist G X :=
  (mem_maxEdges_iff.mp (maxEdge_mem G hconn hn X)).2.2

theorem maxEdge_lex_min {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {X : PiLp 2 (fun _ : Fin n ↦ E)} {a b : Fin n} (hab : a < b) (hadj : G.Adj a b)
    (hdist : ‖X a - X b‖ = graphMaxDist G X) :
    (maxEdge G hconn hn X).1 < a ∨
      ((maxEdge G hconn hn X).1 = a ∧ (maxEdge G hconn hn X).2 ≤ b) := by
  have hle : toLex (maxEdge G hconn hn X) ≤ toLex (a, b) := by
    rw [maxEdge_def, toLex_ofLex]
    exact Finset.min'_le _ _
      (Finset.mem_image_of_mem toLex (mem_maxEdges_iff.mpr ⟨hab, hadj, hdist⟩))
  exact Prod.Lex.toLex_le_toLex.mp hle

/-- Exact finite-inequality characterization of `maxEdge G hconn hn X = (i, j)`. -/
theorem maxEdge_eq_iff {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {X : PiLp 2 (fun _ : Fin n ↦ E)} {i j : Fin n} :
    maxEdge G hconn hn X = (i, j) ↔
      i < j ∧ G.Adj i j ∧
        (∀ a b : Fin n, a < b → G.Adj a b → ‖X a - X b‖ ≤ ‖X i - X j‖) ∧
        (∀ a b : Fin n, a < b → G.Adj a b → (a < i ∨ (a = i ∧ b < j)) →
          ‖X a - X b‖ < ‖X i - X j‖) := by
  constructor
  · intro h
    have h1 : (maxEdge G hconn hn X).1 = i := congrArg Prod.fst h
    have h2 : (maxEdge G hconn hn X).2 = j := congrArg Prod.snd h
    rw [← h1, ← h2]
    refine ⟨maxEdge_lt G hconn hn X, maxEdge_adj G hconn hn X,
      fun a b _ hadj ↦ by rw [maxEdge_norm_eq]; exact norm_sub_le_graphMaxDist X hadj,
      fun a b hab hadj hlt ↦ lt_of_le_of_ne
        (by rw [maxEdge_norm_eq]; exact norm_sub_le_graphMaxDist X hadj) fun heq ↦ ?_⟩
    rcases maxEdge_lex_min hab hadj (by rw [heq, maxEdge_norm_eq]) with ha | ⟨ha, hb⟩ <;> omega
  · rintro ⟨hij, hadj, hmax, hstrict⟩
    have hdist : ‖X i - X j‖ = graphMaxDist G X := by
      refine le_antisymm (norm_sub_le_graphMaxDist X hadj) ?_
      have : Nonempty {p : Fin n × Fin n // G.Adj p.1 p.2} := ⟨⟨(i, j), hadj⟩⟩
      rw [graphMaxDist_def]; refine ciSup_le fun e ↦ ?_
      rcases lt_trichotomy e.1.1 e.1.2 with hlt | heq | hgt
      · exact hmax e.1.1 e.1.2 hlt e.2
      · simp [heq]
      · rw [norm_sub_rev]; exact hmax e.1.2 e.1.1 hgt e.2.symm
    rcases maxEdge_lex_min hij hadj hdist with hlt | ⟨heq1, hle2⟩
    · have hln := hstrict _ _ (maxEdge_lt G hconn hn X) (maxEdge_adj G hconn hn X) (Or.inl hlt)
      rw [maxEdge_norm_eq, hdist] at hln; exact absurd hln (lt_irrefl _)
    · rcases eq_or_lt_of_le hle2 with heq2 | hlt2
      · exact Prod.ext heq1 heq2
      · have hln := hstrict _ _ (maxEdge_lt G hconn hn X) (maxEdge_adj G hconn hn X)
          (Or.inr ⟨heq1, hlt2⟩)
        rw [maxEdge_norm_eq, hdist] at hln; exact absurd hln (lt_irrefl _)

/-- Measurability of `maxEdge` composed with any `m`-strongly measurable process `X`. -/
theorem measurable_maxEdge_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hX : StronglyMeasurable[m] X) :
    Measurable[m] (fun ω ↦ maxEdge G hconn hn (X ω)) := by
  refine measurable_to_countable' fun p ↦ ?_
  have hnorm : ∀ a b : Fin n, Measurable[m] (fun ω ↦ ‖X ω a - X ω b‖) := fun a b ↦
    ((continuous_edgeNorm a b).comp_stronglyMeasurable hX).measurable
  rw [show (fun ω ↦ maxEdge G hconn hn (X ω)) ⁻¹' {p} =
      {ω | p.1 < p.2 ∧ G.Adj p.1 p.2} ∩
        (⋂ a : Fin n, ⋂ b : Fin n,
          {ω | a < b ∧ G.Adj a b → ‖X ω a - X ω b‖ ≤ ‖X ω p.1 - X ω p.2‖}) ∩
        (⋂ a : Fin n, ⋂ b : Fin n,
          {ω | a < b ∧ G.Adj a b ∧ (a < p.1 ∨ (a = p.1 ∧ b < p.2)) →
            ‖X ω a - X ω b‖ < ‖X ω p.1 - X ω p.2‖}) from by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    have hiff := @maxEdge_eq_iff n E _ G hconn hn (X ω) p.1 p.2
    rw [Prod.eta] at hiff; rw [hiff]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, fun a b ⟨ha, hb⟩ ↦ h3 a b ha hb⟩,
      fun a b ⟨ha, hb, hc⟩ ↦ h4 a b ha hb hc⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, fun a b ha hb ↦ h3 a b ⟨ha, hb⟩,
        fun a b ha hb hc ↦ h4 a b ⟨ha, hb, hc⟩⟩⟩]
  exact ((MeasurableSet.const _).inter (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter
    fun b ↦ measurableSet_imp_le _ (hnorm a b) (hnorm p.1 p.2))).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_imp_lt _ (hnorm a b) (hnorm p.1 p.2))

/-- Strong measurability of `maxEdge` composed with any `m`-strongly measurable process `X`. -/
theorem stronglyMeasurable_maxEdge_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ maxEdge G hconn hn (X ω)) :=
  (measurable_maxEdge_comp hconn hn hX).stronglyMeasurable

/-- Borel measurability of the lexicographic max-edge map `maxEdge G hconn hn`. -/
theorem measurable_maxEdge [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n) :
    Measurable (maxEdge (E := E) G hconn hn) :=
  measurable_maxEdge_comp hconn hn continuous_id.stronglyMeasurable

end MaxEdge

/-! ### 2. Local Max-Neighbor (`eq:max`, `eqn:rsxt`) -/

section LocalMaxNeighbor

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Neighbors of `i` attaining maximal local disagreement. -/
noncomputable def maxDissentNeighbors (G : SimpleGraph (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦
    G.Adj i j ∧ ∀ r : Fin n, G.Adj i r → ‖X i - X r‖ ≤ ‖X i - X j‖

/-- Membership characterization of `maxDissentNeighbors`. -/
@[simp, grind =]
theorem mem_maxDissentNeighbors_iff {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {i j : Fin n} :
    j ∈ maxDissentNeighbors G X i ↔
      G.Adj i j ∧ ∀ r : Fin n, G.Adj i r → ‖X i - X r‖ ≤ ‖X i - X j‖ := by
  classical
  rw [maxDissentNeighbors]; simp

private lemma exists_adj_from {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    (i : Fin n) : ∃ j : Fin n, G.Adj i j := by
  let k : Fin n := if i = ⟨0, by omega⟩ then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hik : i ≠ k := by by_cases hi : i = ⟨0, by omega⟩ <;> simp [k, hi, Fin.ext_iff]
  obtain ⟨w⟩ := hconn i k; exact exists_adj_of_walk hik w

/-- In a connected graph with `n > 1`, every node has at least one max-dissent neighbor. -/
theorem maxDissentNeighbors_nonempty (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) :
    (maxDissentNeighbors G X i).Nonempty := by
  classical
  let nbrs := Finset.univ.filter (fun j : Fin n ↦ G.Adj i j)
  obtain ⟨j₀, hj₀⟩ := exists_adj_from hconn hn i
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image nbrs (fun j ↦ ‖X i - X j‖)
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  rw [Finset.mem_filter] at hj_mem
  exact ⟨j, mem_maxDissentNeighbors_iff.mpr
    ⟨hj_mem.2, fun r hr ↦ hj_max r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩⟩

/-- Smallest-index max-dissent neighbor `r_i(X)`. -/
noncomputable def localMaxNeighbor (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) : Fin n :=
  (maxDissentNeighbors G X i).min' (maxDissentNeighbors_nonempty G hconn hn X i)

/-- Definitional expansion of `localMaxNeighbor`. -/
theorem localMaxNeighbor_def (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) : localMaxNeighbor G hconn hn X i =
      (maxDissentNeighbors G X i).min' (maxDissentNeighbors_nonempty G hconn hn X i) := by rfl

theorem localMaxNeighbor_mem (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) :
    localMaxNeighbor G hconn hn X i ∈ maxDissentNeighbors G X i :=
  Finset.min'_mem _ _

theorem localMaxNeighbor_adj (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) :
    G.Adj i (localMaxNeighbor G hconn hn X i) :=
  (mem_maxDissentNeighbors_iff.mp (localMaxNeighbor_mem G hconn hn X i)).1

theorem localMaxNeighbor_norm_ge (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) {i r : Fin n} (hr : G.Adj i r) :
    ‖X i - X r‖ ≤ ‖X i - X (localMaxNeighbor G hconn hn X i)‖ :=
  (mem_maxDissentNeighbors_iff.mp (localMaxNeighbor_mem G hconn hn X i)).2 r hr

theorem localMaxNeighbor_le_of_mem {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {X : PiLp 2 (fun _ : Fin n ↦ E)} {i j : Fin n} (hj : j ∈ maxDissentNeighbors G X i) :
    localMaxNeighbor G hconn hn X i ≤ j :=
  Finset.min'_le _ _ hj

/-- The first endpoint `i*` of the lexicographic max-edge selects `j*` as its max-neighbor. -/
theorem localMaxNeighbor_maxEdge_fst (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    localMaxNeighbor G hconn hn X (maxEdge G hconn hn X).1 = (maxEdge G hconn hn X).2 := by
  set iStar := (maxEdge G hconn hn X).1; set jStar := (maxEdge G hconn hn X).2
  have hj_mem : jStar ∈ maxDissentNeighbors G X iStar := mem_maxDissentNeighbors_iff.mpr
    ⟨maxEdge_adj G hconn hn X, fun r hr ↦ by
      rw [maxEdge_norm_eq]; exact norm_sub_le_graphMaxDist X hr⟩
  refine le_antisymm (localMaxNeighbor_le_of_mem hj_mem) (not_lt.mp fun hlt ↦ ?_)
  set k := localMaxNeighbor G hconn hn X iStar
  have hadj_k : G.Adj iStar k := localMaxNeighbor_adj G hconn hn X iStar
  have hdist_k : ‖X iStar - X k‖ = graphMaxDist G X := by
    refine le_antisymm (norm_sub_le_graphMaxDist X hadj_k) ?_
    rw [← maxEdge_norm_eq G hconn hn X]
    exact localMaxNeighbor_norm_ge G hconn hn X (maxEdge_adj G hconn hn X)
  rcases lt_or_gt_of_ne (G.ne_of_adj hadj_k).symm with hki | hik
  · rcases maxEdge_lex_min (X := X) hki hadj_k.symm (by rw [norm_sub_rev]; exact hdist_k) with
      h1 | ⟨h1, _⟩ <;> omega
  · rcases maxEdge_lex_min (X := X) hik hadj_k hdist_k with h1 | ⟨_, h2⟩ <;> omega

/-- The second endpoint `j*` of the lexicographic max-edge selects `i*` as its max-neighbor. -/
theorem localMaxNeighbor_maxEdge_snd (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    localMaxNeighbor G hconn hn X (maxEdge G hconn hn X).2 = (maxEdge G hconn hn X).1 := by
  set iStar := (maxEdge G hconn hn X).1; set jStar := (maxEdge G hconn hn X).2
  have hi_mem : iStar ∈ maxDissentNeighbors G X jStar := mem_maxDissentNeighbors_iff.mpr
    ⟨(maxEdge_adj G hconn hn X).symm, fun r hr ↦ by
      rw [norm_sub_rev (X jStar) (X iStar), maxEdge_norm_eq]; exact norm_sub_le_graphMaxDist X hr⟩
  refine le_antisymm (localMaxNeighbor_le_of_mem hi_mem) (not_lt.mp fun hlt ↦ ?_)
  set k := localMaxNeighbor G hconn hn X jStar
  have hadj_k : G.Adj jStar k := localMaxNeighbor_adj G hconn hn X jStar
  have hdist_k : ‖X k - X jStar‖ = graphMaxDist G X := by
    rw [norm_sub_rev]; refine le_antisymm (norm_sub_le_graphMaxDist X hadj_k) ?_
    rw [← maxEdge_norm_eq G hconn hn X, norm_sub_rev (X iStar) (X jStar)]
    exact localMaxNeighbor_norm_ge G hconn hn X (maxEdge_adj G hconn hn X).symm
  rcases maxEdge_lex_min (X := X) (hlt.trans (maxEdge_lt G hconn hn X)) hadj_k.symm hdist_k with
    h1 | ⟨h1, _⟩ <;> omega

/-- Exact finite-inequality characterization of `localMaxNeighbor G hconn hn X i = j`. -/
theorem localMaxNeighbor_eq_iff {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {X : PiLp 2 (fun _ : Fin n ↦ E)} {i j : Fin n} :
    localMaxNeighbor G hconn hn X i = j ↔
      G.Adj i j ∧ (∀ r : Fin n, G.Adj i r → ‖X i - X r‖ ≤ ‖X i - X j‖) ∧
        (∀ r : Fin n, r < j → G.Adj i r → ‖X i - X r‖ < ‖X i - X j‖) := by
  constructor
  · rintro rfl
    refine ⟨localMaxNeighbor_adj G hconn hn X i,
      fun r hr ↦ localMaxNeighbor_norm_ge G hconn hn X hr, fun r hr_lt hr_adj ↦ ?_⟩
    refine lt_of_le_of_ne (localMaxNeighbor_norm_ge G hconn hn X hr_adj) fun heq ↦ ?_
    exact absurd hr_lt (not_lt.mpr (localMaxNeighbor_le_of_mem (mem_maxDissentNeighbors_iff.mpr
      ⟨hr_adj, fun s hs ↦ by rw [heq]; exact localMaxNeighbor_norm_ge G hconn hn X hs⟩)))
  · rintro ⟨hadj, hmax, hstrict⟩
    refine le_antisymm (localMaxNeighbor_le_of_mem (mem_maxDissentNeighbors_iff.mpr ⟨hadj, hmax⟩))
      (not_lt.mp fun hlt ↦ absurd (localMaxNeighbor_norm_ge G hconn hn X hadj)
        (not_le.mpr (hstrict _ hlt (localMaxNeighbor_adj G hconn hn X i))))

/-- Measurability of `localMaxNeighbor` composed with an `m`-strongly measurable process `X`. -/
theorem measurable_localMaxNeighbor_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hX : StronglyMeasurable[m] X) (i : Fin n) :
    Measurable[m] (fun ω ↦ localMaxNeighbor G hconn hn (X ω) i) := by
  refine measurable_to_countable' fun j ↦ ?_
  have hnorm : ∀ r : Fin n, Measurable[m] (fun ω ↦ ‖X ω i - X ω r‖) := fun r ↦
    ((continuous_edgeNorm i r).comp_stronglyMeasurable hX).measurable
  rw [show (fun ω ↦ localMaxNeighbor G hconn hn (X ω) i) ⁻¹' {j} = {ω | G.Adj i j} ∩
      (⋂ r : Fin n, {ω | G.Adj i r → ‖X ω i - X ω r‖ ≤ ‖X ω i - X ω j‖}) ∩
      (⋂ r : Fin n, {ω | r < j ∧ G.Adj i r → ‖X ω i - X ω r‖ < ‖X ω i - X ω j‖}) from by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, localMaxNeighbor_eq_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun r ⟨hr1, hr2⟩ ↦ h3 r hr1 hr2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun r hr1 hr2 ↦ h3 r ⟨hr1, hr2⟩⟩⟩]
  exact ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun r ↦ measurableSet_imp_le _ (hnorm r) (hnorm j))).inter
    (MeasurableSet.iInter fun r ↦ measurableSet_imp_lt _ (hnorm r) (hnorm j))

/-- Strong measurability of `localMaxNeighbor` composed with `X`. -/
theorem stronglyMeasurable_localMaxNeighbor_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hX : StronglyMeasurable[m] X) (i : Fin n) :
    StronglyMeasurable[m] (fun ω ↦ localMaxNeighbor G hconn hn (X ω) i) :=
  (measurable_localMaxNeighbor_comp hconn hn hX i).stronglyMeasurable

/-- Borel measurability of `X ↦ localMaxNeighbor G hconn hn X i`. -/
theorem measurable_localMaxNeighbor [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n) (i : Fin n) :
    Measurable (fun X : PiLp 2 (fun _ : Fin n ↦ E) ↦ localMaxNeighbor G hconn hn X i) :=
  measurable_localMaxNeighbor_comp hconn hn continuous_id.stronglyMeasurable i

end LocalMaxNeighbor

/-! ### 3. Load-Balancing and Proposition `prop:LBNecessity` -/

section LoadBalancing

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Mutual maximal-dissent request set: neighbors `j ∈ 𝒮_i(X)` such that `i ∈ 𝒮_j(X)`. -/
noncomputable def mutualMaxRequests (G : SimpleGraph (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact (maxDissentNeighbors G X i).filter (fun j ↦ i ∈ maxDissentNeighbors G X j)

/-- Membership characterization of `mutualMaxRequests`. -/
@[simp, grind =]
theorem mem_mutualMaxRequests_iff {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {i j : Fin n} :
    j ∈ mutualMaxRequests G X i ↔
      j ∈ maxDissentNeighbors G X i ∧ i ∈ maxDissentNeighbors G X j := by
  classical
  rw [mutualMaxRequests]; simp

theorem mutualMaxRequests_symm {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {i j : Fin n} : j ∈ mutualMaxRequests G X i ↔ i ∈ mutualMaxRequests G X j := by
  simp [and_comm]

theorem not_mem_mutualMaxRequests_self (G : SimpleGraph (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) : i ∉ mutualMaxRequests G X i := by
  simp only [mem_mutualMaxRequests_iff, mem_maxDissentNeighbors_iff]
  exact fun h ↦ G.loopless.irrefl i h.1.1

theorem card_mutualMaxRequests_le (G : SimpleGraph (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) : (mutualMaxRequests G X i).card ≤ n - 1 := by
  have hsub : mutualMaxRequests G X i ⊆ Finset.univ.erase i := fun j hj ↦ Finset.mem_erase.mpr
    ⟨fun hji ↦ not_mem_mutualMaxRequests_self G X i (hji ▸ hj), Finset.mem_univ _⟩
  calc (mutualMaxRequests G X i).card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    _ = n - 1 := by simp [Finset.card_erase_of_mem]

theorem maxEdge_mem_mutualMaxRequests_fst (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    (maxEdge G hconn hn X).2 ∈ mutualMaxRequests G X (maxEdge G hconn hn X).1 :=
  mem_mutualMaxRequests_iff.mpr
    ⟨mem_maxDissentNeighbors_iff.mpr ⟨maxEdge_adj G hconn hn X, fun r hr ↦ by
      rw [maxEdge_norm_eq]; exact norm_sub_le_graphMaxDist X hr⟩,
     mem_maxDissentNeighbors_iff.mpr ⟨(maxEdge_adj G hconn hn X).symm, fun r hr ↦ by
      rw [norm_sub_rev (X (maxEdge G hconn hn X).2) (X (maxEdge G hconn hn X).1), maxEdge_norm_eq]
      exact norm_sub_le_graphMaxDist X hr⟩⟩

theorem maxEdge_mem_mutualMaxRequests_snd (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    (maxEdge G hconn hn X).1 ∈ mutualMaxRequests G X (maxEdge G hconn hn X).2 :=
  mutualMaxRequests_symm.mp (maxEdge_mem_mutualMaxRequests_fst G hconn hn X)

/-- Mutual acknowledgement relation: `i ≠ j` and `ack i = some j` and `ack j = some i`. -/
def avgPair (ack : Fin n → Option (Fin n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ ack i = some j ∧ ack j = some i

/-- Definitional expansion of `avgPair`. -/
theorem avgPair_def (ack : Fin n → Option (Fin n)) (i j : Fin n) :
    avgPair ack i j = (i ≠ j ∧ ack i = some j ∧ ack j = some i) := by rfl

/-- Characterization of `avgPair`. -/
@[simp, grind =]
theorem avgPair_iff {ack : Fin n → Option (Fin n)} {i j : Fin n} :
    avgPair ack i j ↔ i ≠ j ∧ ack i = some j ∧ ack j = some i := by rfl

instance instDecidableAvgPair (ack : Fin n → Option (Fin n)) (i j : Fin n) :
    Decidable (avgPair ack i j) :=
  decidable_of_iff (i ≠ j ∧ ack i = some j ∧ ack j = some i) avgPair_iff.symm

theorem avgPair_symm {ack : Fin n → Option (Fin n)} {i j : Fin n} :
    avgPair ack i j ↔ avgPair ack j i := by
  simp only [avgPair_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩

theorem avgPair.ne {ack : Fin n → Option (Fin n)} {i j : Fin n} (h : avgPair ack i j) : i ≠ j :=
  h.1

theorem avgPair.eq_of_left {ack : Fin n → Option (Fin n)} {i j k : Fin n}
    (hij : avgPair ack i j) (hik : avgPair ack i k) : j = k :=
  Option.some.inj (hij.2.1.symm.trans hik.2.1)

/-- Synchronous Load-Balancing averaging matrix generated by acknowledgement map `ack`. -/
noncomputable def loadBalancingMatrix (ack : Fin n → Option (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if ∃ k, avgPair ack i k then (1 / 2 : ℝ) else 1)
    else (if avgPair ack i j then (1 / 2 : ℝ) else 0)

/-- Definitional expansion of `loadBalancingMatrix`. -/
theorem loadBalancingMatrix_def (ack : Fin n → Option (Fin n)) :
    loadBalancingMatrix ack = Matrix.of fun i j ↦
      if i = j then (if ∃ k, avgPair ack i k then (1 / 2 : ℝ) else 1)
      else (if avgPair ack i j then (1 / 2 : ℝ) else 0) := by rfl

/-- Entry formula for `loadBalancingMatrix`. -/
theorem loadBalancingMatrix_apply (ack : Fin n → Option (Fin n)) (i j : Fin n) :
    loadBalancingMatrix ack i j =
      if i = j then (if ∃ k, avgPair ack i k then (1 / 2 : ℝ) else 1)
      else (if avgPair ack i j then (1 / 2 : ℝ) else 0) := by rfl

theorem loadBalancingMatrix_apply_of_avgPair {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (h : avgPair ack i j) : loadBalancingMatrix ack i j = 1 / 2 := by
  rw [loadBalancingMatrix_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h.1,
    ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]

theorem loadBalancingMatrix_apply_diag_of_exists {ack : Fin n → Option (Fin n)} {i : Fin n}
    (h : ∃ k, avgPair ack i k) : loadBalancingMatrix ack i i = 1 / 2 := by
  rw [loadBalancingMatrix_apply, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0,
    ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]

theorem loadBalancingMatrix_apply_diag_of_not_exists {ack : Fin n → Option (Fin n)} {i : Fin n}
    (h : ¬ ∃ k, avgPair ack i k) : loadBalancingMatrix ack i i = 1 := by
  rw [loadBalancingMatrix_apply, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]

theorem loadBalancingMatrix_apply_of_ne_not_avgPair {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (h : ¬ avgPair ack i j) : loadBalancingMatrix ack i j = 0 := by
  rw [loadBalancingMatrix_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hij,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]

theorem loadBalancingMatrix_apply_eq_half_iff {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hij : i ≠ j) : loadBalancingMatrix ack i j = 1 / 2 ↔ avgPair ack i j := by
  rw [loadBalancingMatrix_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hij]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

theorem loadBalancingMatrix_isSymm (ack : Fin n → Option (Fin n)) :
    (loadBalancingMatrix ack).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, loadBalancingMatrix_apply, loadBalancingMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, avgPair_symm]

private lemma sum_row_loadBalancingMatrix (ack : Fin n → Option (Fin n)) (i : Fin n) :
    ∑ j : Fin n, loadBalancingMatrix ack i j = 1 := by
  by_cases hex : ∃ k, avgPair ack i k
  · obtain ⟨k, hk⟩ := hex
    rw [← Finset.sum_subset (Finset.subset_univ {i, k}) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hj.1)
        fun hjk ↦ hj.2 (hjk.eq_of_left hk),
      Finset.sum_pair hk.1, loadBalancingMatrix_apply_diag_of_exists ⟨k, hk⟩,
      loadBalancingMatrix_apply_of_avgPair hk]
    norm_num
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ loadBalancingMatrix_apply_of_ne_not_avgPair
      (Ne.symm hji) fun hij ↦ hex ⟨j, hij⟩) (fun hi ↦ absurd (Finset.mem_univ i) hi),
      loadBalancingMatrix_apply_diag_of_not_exists hex]

theorem loadBalancingMatrix_mem_doublyStochastic (ack : Fin n → Option (Fin n)) :
    loadBalancingMatrix ack ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by rw [loadBalancingMatrix_apply]; split_ifs <;> norm_num,
    sum_row_loadBalancingMatrix ack, fun j ↦ ?_⟩
  calc ∑ i : Fin n, loadBalancingMatrix ack i j
      = ∑ i : Fin n, loadBalancingMatrix ack j i := Finset.sum_congr rfl fun i _ ↦ by
          rw [← Matrix.transpose_apply (loadBalancingMatrix ack) j i,
            (loadBalancingMatrix_isSymm ack).eq]
    _ = 1 := sum_row_loadBalancingMatrix ack j

theorem loadBalancingMatrix_mul_self (ack : Fin n → Option (Fin n)) :
    loadBalancingMatrix ack * loadBalancingMatrix ack = loadBalancingMatrix ack := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hex : ∃ k, avgPair ack i k
  · obtain ⟨k, hk⟩ := hex
    rw [← Finset.sum_subset (Finset.subset_univ {i, k}) fun l _ hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hl.1)
        fun hil ↦ hl.2 (hil.eq_of_left hk), zero_mul],
      Finset.sum_pair hk.1, loadBalancingMatrix_apply_diag_of_exists ⟨k, hk⟩,
      loadBalancingMatrix_apply_of_avgPair hk]
    by_cases hji : j = i
    · subst hji; rw [loadBalancingMatrix_apply_diag_of_exists ⟨k, hk⟩,
        loadBalancingMatrix_apply_of_avgPair (avgPair_symm.mp hk)]; norm_num
    · by_cases hjk : j = k
      · subst hjk; rw [loadBalancingMatrix_apply_of_avgPair hk,
          loadBalancingMatrix_apply_diag_of_exists ⟨i, avgPair_symm.mp hk⟩]; norm_num
      · rw [loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hji)
          fun hij ↦ hjk (hij.eq_of_left hk),
          loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hjk)
          fun hkj ↦ hji (hkj.eq_of_left (avgPair_symm.mp hk))]; norm_num
  · rw [Finset.sum_eq_single i (fun l _ hli ↦ by
      rw [loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hli) fun hil ↦ hex ⟨l, hil⟩,
        zero_mul]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
      loadBalancingMatrix_apply_diag_of_not_exists hex, one_mul]

theorem loadBalancingMatrix_transpose_mul_self (ack : Fin n → Option (Fin n)) :
    (loadBalancingMatrix ack)ᵀ * loadBalancingMatrix ack = loadBalancingMatrix ack := by
  rw [(loadBalancingMatrix_isSymm ack).eq, loadBalancingMatrix_mul_self]

theorem gossipAction_loadBalancingMatrix_of_avgPair [InnerProductSpace ℝ E]
    {ack : Fin n → Option (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)} {i j : Fin n}
    (h : avgPair ack i j) :
    gossipAction (loadBalancingMatrix ack) X i = (1 / 2 : ℝ) • (X i + X j) := by
  rw [gossipAction_apply, ← Finset.sum_subset (Finset.subset_univ {i, j}) fun l _ hl ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hl.1)
      fun hil ↦ hl.2 (hil.eq_of_left h), zero_smul],
    Finset.sum_pair h.1, loadBalancingMatrix_apply_diag_of_exists ⟨j, h⟩,
    loadBalancingMatrix_apply_of_avgPair h, smul_add]

theorem gossipAction_loadBalancingMatrix_of_not_exists [InnerProductSpace ℝ E]
    {ack : Fin n → Option (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)} {i : Fin n}
    (h : ¬ ∃ k, avgPair ack i k) : gossipAction (loadBalancingMatrix ack) X i = X i := by
  rw [gossipAction_apply, Finset.sum_eq_single i (fun l _ hli ↦ by
    rw [loadBalancingMatrix_apply_of_ne_not_avgPair (Ne.symm hli) fun hil ↦ h ⟨l, hil⟩,
      zero_smul]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    loadBalancingMatrix_apply_diag_of_not_exists h, one_smul]

/-- Validity predicate for Load-Balancing acknowledgement choices: each node `i` acknowledges
at most one neighbor in `mutualMaxRequests G X i`, and must acknowledge one if nonempty. -/
def IsLoadBalancingAck (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E))
    (ack : Fin n → Option (Fin n)) : Prop :=
  ∀ i : Fin n, (∀ j : Fin n, ack i = some j → j ∈ mutualMaxRequests G X i) ∧
    ((mutualMaxRequests G X i).Nonempty → ∃ j : Fin n, ack i = some j)

/-- Definitional expansion of `IsLoadBalancingAck`. -/
theorem isLoadBalancingAck_def (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E))
    (ack : Fin n → Option (Fin n)) :
    IsLoadBalancingAck G X ack = (∀ i : Fin n,
      (∀ j : Fin n, ack i = some j → j ∈ mutualMaxRequests G X i) ∧
        ((mutualMaxRequests G X i).Nonempty → ∃ j : Fin n, ack i = some j)) := by rfl

/-- Characterization of `IsLoadBalancingAck`. -/
theorem isLoadBalancingAck_iff {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {ack : Fin n → Option (Fin n)} :
    IsLoadBalancingAck G X ack ↔ ∀ i : Fin n,
      (∀ j : Fin n, ack i = some j → j ∈ mutualMaxRequests G X i) ∧
        ((mutualMaxRequests G X i).Nonempty → ∃ j : Fin n, ack i = some j) := by rfl

/-- **Proposition `prop:LBNecessity` (Part 1, necessity)**: if `avgPair ack i j`, then `{i, j}` is
an edge of `G` and `‖X i - X j‖` dominates all other neighbor distances at `i` and `j`. -/
theorem loadBalancing_necessity {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hack : IsLoadBalancingAck G X ack) (havg : avgPair ack i j) :
    G.Adj i j ∧ (∀ r : Fin n, G.Adj i r → r ≠ j → ‖X i - X r‖ ≤ ‖X i - X j‖) ∧
      (∀ r : Fin n, G.Adj j r → r ≠ i → ‖X j - X r‖ ≤ ‖X i - X j‖) := by
  rcases mem_mutualMaxRequests_iff.mp ((hack i).1 j havg.2.1) with ⟨hi_max, hj_max⟩
  rcases mem_maxDissentNeighbors_iff.mp hi_max with ⟨hadj, hle_i⟩
  rcases mem_maxDissentNeighbors_iff.mp hj_max with ⟨_, hle_j⟩
  exact ⟨hadj, fun r hr _ ↦ hle_i r hr, fun r hr _ ↦ by
    rw [norm_sub_rev (X i) (X j)]; exact hle_j r hr⟩

/-- Matrix-entry formulation of Proposition `prop:LBNecessity` (Part 1). -/
theorem loadBalancing_necessity_of_matrix_eq_half {G : SimpleGraph (Fin n)}
    {X : PiLp 2 (fun _ : Fin n ↦ E)} {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hack : IsLoadBalancingAck G X ack) (hij : i ≠ j)
    (hmat : loadBalancingMatrix ack i j = 1 / 2) :
    G.Adj i j ∧ (∀ r : Fin n, G.Adj i r → r ≠ j → ‖X i - X r‖ ≤ ‖X i - X j‖) ∧
      (∀ r : Fin n, G.Adj j r → r ≠ i → ‖X j - X r‖ ≤ ‖X i - X j‖) :=
  loadBalancing_necessity hack ((loadBalancingMatrix_apply_eq_half_iff hij).mp hmat)

/-- **Proposition `prop:LBNecessity` (Part 2, sufficiency)**: if `{i, j}` is an edge of `G` and
`‖X i - X j‖` strictly exceeds all other neighbor distances at `i` and `j`, then `i` and `j`
necessarily average their states under any Load-Balancing acknowledgement map. -/
theorem loadBalancing_sufficiency {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hack : IsLoadBalancingAck G X ack) (hadj : G.Adj i j)
    (hstrict_i : ∀ r : Fin n, G.Adj i r → r ≠ j → ‖X i - X r‖ < ‖X i - X j‖)
    (hstrict_j : ∀ r : Fin n, G.Adj j r → r ≠ i → ‖X j - X r‖ < ‖X i - X j‖) :
    avgPair ack i j := by
  have hj_mut : j ∈ mutualMaxRequests G X i := mem_mutualMaxRequests_iff.mpr
    ⟨mem_maxDissentNeighbors_iff.mpr ⟨hadj, fun r hr ↦ by
      by_cases hrj : r = j
      · subst hrj; exact le_rfl
      · exact (hstrict_i r hr hrj).le⟩,
     mem_maxDissentNeighbors_iff.mpr ⟨hadj.symm, fun r hr ↦ by
      by_cases hri : r = i
      · subst hri; exact le_rfl
      · rw [norm_sub_rev (X j) (X i)]; exact (hstrict_j r hr hri).le⟩⟩
  obtain ⟨j', hj'⟩ := (hack i).2 ⟨j, hj_mut⟩
  have hj'_eq : j' = j := by
    by_contra hne
    rcases mem_maxDissentNeighbors_iff.mp (mem_mutualMaxRequests_iff.mp ((hack i).1 j' hj')).1
      with ⟨hadj', hle'⟩
    exact absurd (hle' j hadj) (not_le.mpr (hstrict_i j' hadj' hne))
  obtain ⟨i', hi'⟩ := (hack j).2 ⟨i, mutualMaxRequests_symm.mpr hj_mut⟩
  have hi'_eq : i' = i := by
    by_contra hne
    rcases mem_maxDissentNeighbors_iff.mp (mem_mutualMaxRequests_iff.mp ((hack j).1 i' hi')).1
      with ⟨hadj', hle'⟩
    have hlt := hstrict_j i' hadj' hne
    rw [norm_sub_rev (X i) (X j)] at hlt
    exact absurd (hle' i hadj.symm) (not_le.mpr hlt)
  exact ⟨G.ne_of_adj hadj, hj'_eq ▸ hj', hi'_eq ▸ hi'⟩

theorem loadBalancingMatrix_eq_half_of_strict {G : SimpleGraph (Fin n)}
    {X : PiLp 2 (fun _ : Fin n ↦ E)} {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hack : IsLoadBalancingAck G X ack) (hadj : G.Adj i j)
    (hstrict_i : ∀ r : Fin n, G.Adj i r → r ≠ j → ‖X i - X r‖ < ‖X i - X j‖)
    (hstrict_j : ∀ r : Fin n, G.Adj j r → r ≠ i → ‖X j - X r‖ < ‖X i - X j‖) :
    loadBalancingMatrix ack i j = 1 / 2 :=
  loadBalancingMatrix_apply_of_avgPair (loadBalancing_sufficiency hack hadj hstrict_i hstrict_j)

theorem gossipAction_loadBalancingMatrix_of_strict [InnerProductSpace ℝ E]
    {G : SimpleGraph (Fin n)} {X : PiLp 2 (fun _ : Fin n ↦ E)}
    {ack : Fin n → Option (Fin n)} {i j : Fin n}
    (hack : IsLoadBalancingAck G X ack) (hadj : G.Adj i j)
    (hstrict_i : ∀ r : Fin n, G.Adj i r → r ≠ j → ‖X i - X r‖ < ‖X i - X j‖)
    (hstrict_j : ∀ r : Fin n, G.Adj j r → r ≠ i → ‖X j - X r‖ < ‖X i - X j‖) :
    gossipAction (loadBalancingMatrix ack) X i = (1 / 2 : ℝ) • (X i + X j) :=
  gossipAction_loadBalancingMatrix_of_avgPair
    (loadBalancing_sufficiency hack hadj hstrict_i hstrict_j)

end LoadBalancing

/-! ### 4. Constructive Tie-Breaking, Four Schemes, and `prop:LMLBContracting` -/

section ProbabilisticSchemes

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Given a permutation `σ : Equiv.Perm (Fin n)` and a finset `S : Finset (Fin n)`, returns
`none` if `S = ∅` and `some j` for the unique `j ∈ S` minimizing `σ j` otherwise. -/
def pickMinByPerm (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Option (Fin n) :=
  if h : S.Nonempty then some (σ.symm ((S.image σ).min' (h.image σ))) else none

/-- Definitional expansion of `pickMinByPerm`. -/
theorem pickMinByPerm_def (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    pickMinByPerm σ S =
      if h : S.Nonempty then some (σ.symm ((S.image σ).min' (h.image σ))) else none := by rfl

@[simp, grind =]
theorem pickMinByPerm_eq_none_iff {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} :
    pickMinByPerm σ S = none ↔ S = ∅ := by
  rw [pickMinByPerm_def]; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

@[simp, grind =]
theorem pickMinByPerm_eq_some_iff {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {j : Fin n} :
    pickMinByPerm σ S = some j ↔ j ∈ S ∧ ∀ r ∈ S, σ j ≤ σ r := by
  rw [pickMinByPerm_def]; constructor
  · intro h; split_ifs at h with hne
    rcases Finset.mem_image.mp (Finset.min'_mem (S.image σ) (hne.image σ)) with ⟨r, hr, hr_eq⟩
    have hjeq : j = r := by rw [← Option.some.inj h, ← hr_eq, Equiv.symm_apply_apply]
    subst hjeq
    exact ⟨hr, fun s hs ↦ by rw [hr_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem σ hs)⟩
  · rintro ⟨hj, hmin⟩
    have hne : S.Nonempty := ⟨j, hj⟩
    split_ifs; congr 1
    have hm_eq : (S.image σ).min' (hne.image σ) = σ j := by
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem σ hj)) ?_
      rcases Finset.mem_image.mp (Finset.min'_mem (S.image σ) (hne.image σ)) with ⟨r, hr, hr_eq⟩
      exact hr_eq ▸ hmin r hr
    rw [hm_eq, Equiv.symm_apply_apply]

private lemma swap_mem_of_mem {a b : Fin n} {S : Finset (Fin n)} (ha : a ∈ S) (hb : b ∈ S)
    {q : Fin n} (hq : q ∈ S) : Equiv.swap a b q ∈ S := by
  by_cases hqa : q = a
  · subst hqa; simpa using hb
  · by_cases hqb : q = b
    · subst hqb; simpa using ha
    · simpa [Equiv.swap_apply_of_ne_of_ne hqa hqb] using hq

/-- Exact symmetry counting lemma for uniform permutation tie-breaking: every `j ∈ S` is chosen
by an equal fraction `1 / S.card` of all permutations of `Fin n`. -/
theorem card_filter_pickMinByPerm_mul_card {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ pickMinByPerm σ S = some j)).card * S.card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  let fiber : Fin n → Finset (Equiv.Perm (Fin n)) := fun a ↦
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ pickMinByPerm σ S = some a)
  have hcard_eq : ∀ a ∈ S, (fiber a).card = (fiber j).card := fun a ha ↦
    Finset.card_bij (fun σ _ ↦ σ * Equiv.swap a j)
      (fun σ hσ ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          pickMinByPerm_eq_some_iff] at hσ ⊢
        exact ⟨hj, fun r hr ↦ by
          simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using
            hσ.2 _ (swap_mem_of_mem ha hj hr)⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun τ hτ ↦ ⟨τ * Equiv.swap a j, by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          pickMinByPerm_eq_some_iff] at hτ ⊢
        exact ⟨ha, fun r hr ↦ by
          simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
            hτ.2 _ (swap_mem_of_mem ha hj hr)⟩,
        by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩)
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint fiber := fun a _ b _ hab ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro σ ha hb
    simp only [fiber, Finset.mem_filter] at ha hb
    exact hab (Option.some.inj (ha.2.symm.trans hb.2))
  have huniv : S.biUnion fiber = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, fiber, Finset.mem_filter, true_and]
    have hne : S.Nonempty := ⟨j, hj⟩
    rcases Finset.mem_image.mp (Finset.min'_mem (S.image σ) (hne.image σ)) with ⟨r, hr, hr_eq⟩
    exact ⟨r, hr, pickMinByPerm_eq_some_iff.mpr ⟨hr, fun s hs ↦ by
      rw [hr_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem σ hs)⟩⟩
  calc (fiber j).card * S.card = S.card * (fiber j).card := Nat.mul_comm _ _
    _ = ∑ a ∈ S, (fiber j).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ a ∈ S, (fiber a).card := Finset.sum_congr rfl fun a ha ↦ (hcard_eq a ha).symm
    _ = (S.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [huniv, Finset.card_univ]

/-- Constructive Load-Balancing acknowledgement map induced by tie-breaking permutations `rank`. -/
noncomputable def lbAckOfPerm (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E))
    (rank : Fin n → Equiv.Perm (Fin n)) (i : Fin n) : Option (Fin n) :=
  pickMinByPerm (rank i) (mutualMaxRequests G X i)

/-- Definitional expansion of `lbAckOfPerm`. -/
theorem lbAckOfPerm_def (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E))
    (rank : Fin n → Equiv.Perm (Fin n)) :
    lbAckOfPerm G X rank = fun i ↦ pickMinByPerm (rank i) (mutualMaxRequests G X i) := by rfl

/-- Evaluation formula for `lbAckOfPerm`. -/
@[simp, grind =]
theorem lbAckOfPerm_apply (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E))
    (rank : Fin n → Equiv.Perm (Fin n)) (i : Fin n) :
    lbAckOfPerm G X rank i = pickMinByPerm (rank i) (mutualMaxRequests G X i) := by rfl

theorem isLoadBalancingAck_lbAckOfPerm (G : SimpleGraph (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) (rank : Fin n → Equiv.Perm (Fin n)) :
    IsLoadBalancingAck G X (lbAckOfPerm G X rank) := fun i ↦
  ⟨fun _ hj ↦ (pickMinByPerm_eq_some_iff.mp hj).1, fun hne ↦
    ⟨(rank i).symm (((mutualMaxRequests G X i).image (rank i)).min' (hne.image _)), by
      rw [lbAckOfPerm_apply, pickMinByPerm_def]; split_ifs; rfl⟩⟩

/-- Scoped discrete measurable space on `Equiv.Perm (Fin n)` for Load-Balancing tie-breaking. -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Scoped `DiscreteMeasurableSpace` instance on `Equiv.Perm (Fin n)`. -/
scoped instance instDiscreteMeasurableSpacePerm (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

private lemma stronglyMeasurable_gossipMatrix_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {u v : Ω → Fin n} (huv : Measurable[m] (fun ω ↦ (u ω, v ω))) :
    StronglyMeasurable[m] (fun ω ↦ gossipMatrix (u ω) (v ω)) :=
  (continuous_of_discreteTopology (f := fun p : Fin n × Fin n ↦
    gossipMatrix p.1 p.2)).comp_stronglyMeasurable huv.stronglyMeasurable

/-- Global Max-Gossip averaging scheme (`global-local.tex:4-34`). -/
def IsGlobalMaxGossip {Ω : Type*} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) : Prop :=
  ∀ t ω, A t ω = gossipMatrix (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2

/-- Definitional expansion of `IsGlobalMaxGossip`. -/
theorem isGlobalMaxGossip_def {Ω : Type*} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 1 < n) (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) :
    IsGlobalMaxGossip G hconn hn A X = (∀ t ω,
      A t ω = gossipMatrix (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2) := by rfl

/-- Characterization of `IsGlobalMaxGossip`. -/
@[simp, grind =]
theorem isGlobalMaxGossip_iff {Ω : Type*} {G : SimpleGraph (Fin n)} {hconn : G.Connected}
    {hn : 1 < n} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} :
    IsGlobalMaxGossip G hconn hn A X ↔ ∀ t ω,
      A t ω = gossipMatrix (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 := by rfl

theorem IsGlobalMaxGossip.mem_doublyStochastic {Ω : Type*} {G : SimpleGraph (Fin n)}
    {hconn : G.Connected} {hn : 1 < n} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hA : IsGlobalMaxGossip G hconn hn A X)
    (t : ℕ) (ω : Ω) : A t ω ∈ doublyStochastic ℝ (Fin n) := by
  rw [hA t ω]; exact gossipMatrix_mem_doublyStochastic _ _

theorem IsGlobalMaxGossip.stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {ℱ : Filtration ℕ mΩ} (hX : StronglyAdapted ℱ X)
    (hA : IsGlobalMaxGossip G hconn hn A X) (t : ℕ) : StronglyMeasurable[ℱ (t + 1)] (A t) := by
  rw [show A t = fun ω ↦ gossipMatrix (maxEdge G hconn hn (X t ω)).1
    (maxEdge G hconn hn (X t ω)).2 from funext (hA t)]
  exact stronglyMeasurable_gossipMatrix_comp
    (measurable_maxEdge_comp hconn hn ((hX t).mono (ℱ.mono (Nat.le_succ t))))

/-- Local Max-Gossip averaging scheme (`global-local.tex:67-85`). -/
def IsLocalMaxGossip {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hn : 1 < n) (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (s : ℕ → Ω → Fin n)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  (∀ t, Measurable[ℱ (t + 1)] (s t)) ∧
    (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (s t) inferInstance) (ℱ t) μ) ∧
    (∀ t i, μ.real {ω | s t ω = i} = 1 / (n : ℝ)) ∧
    (∀ t ω, A t ω = gossipMatrix (s t ω) (localMaxNeighbor G hconn hn (X t ω) (s t ω)))

/-- Definitional expansion of `IsLocalMaxGossip`. -/
theorem isLocalMaxGossip_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hn : 1 < n) (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (s : ℕ → Ω → Fin n)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsLocalMaxGossip G hconn hn A X s ℱ μ =
      ((∀ t, Measurable[ℱ (t + 1)] (s t)) ∧
        (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (s t) inferInstance) (ℱ t) μ) ∧
        (∀ t i, μ.real {ω | s t ω = i} = 1 / (n : ℝ)) ∧
        (∀ t ω, A t ω = gossipMatrix (s t ω)
          (localMaxNeighbor G hconn hn (X t ω) (s t ω)))) := by rfl

/-- Characterization of `IsLocalMaxGossip`. -/
@[simp, grind =]
theorem isLocalMaxGossip_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : SimpleGraph (Fin n)}
    {hconn : G.Connected} {hn : 1 < n} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {s : ℕ → Ω → Fin n}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsLocalMaxGossip G hconn hn A X s ℱ μ ↔
      (∀ t, Measurable[ℱ (t + 1)] (s t)) ∧
        (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (s t) inferInstance) (ℱ t) μ) ∧
        (∀ t i, μ.real {ω | s t ω = i} = 1 / (n : ℝ)) ∧
        (∀ t ω, A t ω = gossipMatrix (s t ω)
          (localMaxNeighbor G hconn hn (X t ω) (s t ω))) := by rfl

theorem IsLocalMaxGossip.mem_doublyStochastic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {s : ℕ → Ω → Fin n} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hA : IsLocalMaxGossip G hconn hn A X s ℱ μ) (t : ℕ) (ω : Ω) :
    A t ω ∈ doublyStochastic ℝ (Fin n) := by
  rw [hA.2.2.2 t ω]; exact gossipMatrix_mem_doublyStochastic _ _

private lemma measurable_prod_localMaxNeighbor {Ω : Type*} {m : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hX : StronglyMeasurable[m] X)
    {s : Ω → Fin n} (hs : Measurable[m] s) :
    Measurable[m] (fun ω ↦ (s ω, localMaxNeighbor G hconn hn (X ω) (s ω))) := by
  refine measurable_to_countable' fun p ↦ ?_
  rw [show (fun ω ↦ (s ω, localMaxNeighbor G hconn hn (X ω) (s ω))) ⁻¹' {p} =
      (s ⁻¹' {p.1}) ∩ ((fun ω ↦ localMaxNeighbor G hconn hn (X ω) p.1) ⁻¹' {p.2}) from by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩]
  exact (hs (MeasurableSet.singleton p.1)).inter
    (measurable_localMaxNeighbor_comp hconn hn hX p.1 (MeasurableSet.singleton p.2))

theorem IsLocalMaxGossip.stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {hconn : G.Connected} {hn : 1 < n}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {s : ℕ → Ω → Fin n} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hX : StronglyAdapted ℱ X) (hA : IsLocalMaxGossip G hconn hn A X s ℱ μ) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (A t) := by
  rw [show A t = fun ω ↦ gossipMatrix (s t ω) (localMaxNeighbor G hconn hn (X t ω) (s t ω))
    from funext (hA.2.2.2 t)]
  exact stronglyMeasurable_gossipMatrix_comp (measurable_prod_localMaxNeighbor hconn hn
    ((hX t).mono (ℱ.mono (Nat.le_succ t))) (hA.1 t))

/-- Randomized Gossip averaging scheme (`arxiv-version.tex:306-322`). -/
def IsRandomizedGossip {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : SimpleGraph (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (u v : ℕ → Ω → Fin n) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ i j, 0 < P i j ↔ G.Adj i j) ∧
    (∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (u t ω, v t ω))) ∧
    (∀ t, ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (u t ω, v t ω)) inferInstance) (ℱ t) μ) ∧
    (∀ t i j, μ.real {ω | u t ω = i ∧ v t ω = j} = P i j / (n : ℝ)) ∧
    (∀ t ω, A t ω = gossipMatrix (u t ω) (v t ω))

/-- Definitional expansion of `IsRandomizedGossip`. -/
theorem isRandomizedGossip_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : SimpleGraph (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (u v : ℕ → Ω → Fin n) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsRandomizedGossip G P A u v ℱ μ =
      ((∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ i j, 0 < P i j ↔ G.Adj i j) ∧
        (∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (u t ω, v t ω))) ∧
        (∀ t, ProbabilityTheory.Indep
          (MeasurableSpace.comap (fun ω ↦ (u t ω, v t ω)) inferInstance) (ℱ t) μ) ∧
        (∀ t i j, μ.real {ω | u t ω = i ∧ v t ω = j} = P i j / (n : ℝ)) ∧
        (∀ t ω, A t ω = gossipMatrix (u t ω) (v t ω))) := by rfl

/-- Characterization of `IsRandomizedGossip`. -/
@[simp, grind =]
theorem isRandomizedGossip_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : SimpleGraph (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {u v : ℕ → Ω → Fin n} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsRandomizedGossip G P A u v ℱ μ ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ i j, 0 < P i j ↔ G.Adj i j) ∧
        (∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (u t ω, v t ω))) ∧
        (∀ t, ProbabilityTheory.Indep
          (MeasurableSpace.comap (fun ω ↦ (u t ω, v t ω)) inferInstance) (ℱ t) μ) ∧
        (∀ t i j, μ.real {ω | u t ω = i ∧ v t ω = j} = P i j / (n : ℝ)) ∧
        (∀ t ω, A t ω = gossipMatrix (u t ω) (v t ω)) := by rfl

theorem IsRandomizedGossip.mem_doublyStochastic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {u v : ℕ → Ω → Fin n}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} (hA : IsRandomizedGossip G P A u v ℱ μ)
    (t : ℕ) (ω : Ω) : A t ω ∈ doublyStochastic ℝ (Fin n) := by
  rw [hA.2.2.2.2.2.2 t ω]; exact gossipMatrix_mem_doublyStochastic _ _

theorem IsRandomizedGossip.stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {u v : ℕ → Ω → Fin n}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} (hA : IsRandomizedGossip G P A u v ℱ μ) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (A t) := by
  rw [show A t = fun ω ↦ gossipMatrix (u t ω) (v t ω) from funext (hA.2.2.2.2.2.2 t)]
  exact stronglyMeasurable_gossipMatrix_comp (hA.2.2.2.1 t)

/-- Minimum edge selection probability `P_* = min_{{i,j} ∈ E} P_{ij}` in Randomized Gossip. -/
noncomputable def minEdgeProb (G : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ e : {p : Fin n × Fin n // G.Adj p.1 p.2}, P e.1.1 e.1.2

/-- Definitional expansion of `minEdgeProb`. -/
theorem minEdgeProb_def (G : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    minEdgeProb G P = ⨅ e : {p : Fin n × Fin n // G.Adj p.1 p.2}, P e.1.1 e.1.2 := by rfl

theorem minEdgeProb_le {G : SimpleGraph (Fin n)} (P : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hadj : G.Adj i j) : minEdgeProb G P ≤ P i j :=
  ciInf_le (Finite.bddBelow_range fun e : {p : Fin n × Fin n // G.Adj p.1 p.2} ↦ P e.1.1 e.1.2)
    ⟨(i, j), hadj⟩

theorem minEdgeProb_pos {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ i j, G.Adj i j → 0 < P i j) : 0 < minEdgeProb G P := by
  obtain ⟨a₀, b₀, _, hadj₀⟩ := exists_adj_of_connected hconn hn
  have : Nonempty {p : Fin n × Fin n // G.Adj p.1 p.2} := ⟨⟨(a₀, b₀), hadj₀⟩⟩
  obtain ⟨e, he⟩ := exists_eq_ciInf_of_finite
    (f := fun e : {p : Fin n × Fin n // G.Adj p.1 p.2} ↦ P e.1.1 e.1.2)
  rw [minEdgeProb_def, ← he]; exact hP e.1.1 e.1.2 e.2

/-- Synchronous Load-Balancing averaging scheme (`arxiv-version.tex:324-345`). -/
def IsLoadBalancing {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : SimpleGraph (Fin n))
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E))
    (rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  (∀ t, Measurable[ℱ (t + 1)] (rank t)) ∧
    (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (rank t) inferInstance) (ℱ t) μ) ∧
    (∀ t r, μ.real {ω | rank t ω = r} = 1 / (Fintype.card (Fin n → Equiv.Perm (Fin n)) : ℝ)) ∧
    (∀ t ω, A t ω = loadBalancingMatrix (lbAckOfPerm G (X t ω) (rank t ω)))

/-- Definitional expansion of `IsLoadBalancing`. -/
theorem isLoadBalancing_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : SimpleGraph (Fin n))
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E))
    (rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsLoadBalancing G A X rank ℱ μ =
      ((∀ t, Measurable[ℱ (t + 1)] (rank t)) ∧
        (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (rank t) inferInstance) (ℱ t) μ) ∧
        (∀ t r, μ.real {ω | rank t ω = r} =
          1 / (Fintype.card (Fin n → Equiv.Perm (Fin n)) : ℝ)) ∧
        (∀ t ω, A t ω = loadBalancingMatrix (lbAckOfPerm G (X t ω) (rank t ω)))) := by rfl

/-- Characterization of `IsLoadBalancing`. -/
theorem isLoadBalancing_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : SimpleGraph (Fin n)}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsLoadBalancing G A X rank ℱ μ ↔
      (∀ t, Measurable[ℱ (t + 1)] (rank t)) ∧
        (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (rank t) inferInstance) (ℱ t) μ) ∧
        (∀ t r, μ.real {ω | rank t ω = r} =
          1 / (Fintype.card (Fin n → Equiv.Perm (Fin n)) : ℝ)) ∧
        (∀ t ω, A t ω = loadBalancingMatrix (lbAckOfPerm G (X t ω) (rank t ω))) := by rfl

theorem IsLoadBalancing.mem_doublyStochastic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} (hA : IsLoadBalancing G A X rank ℱ μ) (t : ℕ) (ω : Ω) :
    A t ω ∈ doublyStochastic ℝ (Fin n) := by
  rw [hA.2.2.2 t ω]; exact loadBalancingMatrix_mem_doublyStochastic _

private lemma measurableSet_mem_mutualMaxRequests {Ω : Type*} {m : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    (hX : StronglyMeasurable[m] X) (i j : Fin n) :
    MeasurableSet[m] {ω | j ∈ mutualMaxRequests G (X ω) i} := by
  have hnorm : ∀ a b : Fin n, Measurable[m] (fun ω ↦ ‖X ω a - X ω b‖) := fun a b ↦
    ((continuous_edgeNorm a b).comp_stronglyMeasurable hX).measurable
  rw [show {ω | j ∈ mutualMaxRequests G (X ω) i} = {ω | G.Adj i j} ∩
      (⋂ r : Fin n, {ω | G.Adj i r → ‖X ω i - X ω r‖ ≤ ‖X ω i - X ω j‖}) ∩
      (⋂ r : Fin n, {ω | G.Adj j r → ‖X ω j - X ω r‖ ≤ ‖X ω j - X ω i‖}) from by
    ext ω; simp only [mem_mutualMaxRequests_iff, mem_maxDissentNeighbors_iff, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩ ↦ ⟨⟨h1, h2⟩, h4⟩,
      fun ⟨⟨h1, h2⟩, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1.symm, h4⟩⟩⟩]
  exact ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun r ↦ measurableSet_imp_le _ (hnorm i r) (hnorm i j))).inter
    (MeasurableSet.iInter fun r ↦ measurableSet_imp_le _ (hnorm j r) (hnorm j i))

private lemma measurableSet_avgPair_lbAckOfPerm_const {Ω : Type*} {m : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    (hX : StronglyMeasurable[m] X) (r : Fin n → Equiv.Perm (Fin n)) (i j : Fin n) :
    MeasurableSet[m] {ω | avgPair (lbAckOfPerm G (X ω) r) i j} := by
  have hsome : ∀ a b : Fin n, MeasurableSet[m] {ω | lbAckOfPerm G (X ω) r a = some b} :=
    fun a b ↦ by
      rw [show {ω | lbAckOfPerm G (X ω) r a = some b} = {ω | b ∈ mutualMaxRequests G (X ω) a} ∩
          (⋂ k : Fin n, {ω | k ∈ mutualMaxRequests G (X ω) a → r a b ≤ r a k}) from by
        ext ω; simp only [lbAckOfPerm_apply, pickMinByPerm_eq_some_iff, Set.mem_ofPred_eq,
          Set.mem_inter_iff, Set.mem_iInter]]
      refine (measurableSet_mem_mutualMaxRequests G hX a b).inter (MeasurableSet.iInter fun k ↦ ?_)
      by_cases hle : r a b ≤ r a k
      · rw [show {ω | k ∈ mutualMaxRequests G (X ω) a → r a b ≤ r a k} = Set.univ from
          Set.ext fun ω ↦ by simp [hle]]; exact MeasurableSet.univ
      · rw [show {ω | k ∈ mutualMaxRequests G (X ω) a → r a b ≤ r a k} =
          ({ω | k ∈ mutualMaxRequests G (X ω) a})ᶜ from Set.ext fun ω ↦ by simp [hle]]
        exact (measurableSet_mem_mutualMaxRequests G hX a k).compl
  by_cases hij : i = j
  · subst hij
    rw [show {ω | avgPair (lbAckOfPerm G (X ω) r) i i} = ∅ from Set.ext fun ω ↦ by simp]
    exact MeasurableSet.empty
  · rw [show {ω | avgPair (lbAckOfPerm G (X ω) r) i j} =
      {ω | lbAckOfPerm G (X ω) r i = some j} ∩ {ω | lbAckOfPerm G (X ω) r j = some i} from
      Set.ext fun ω ↦ by simp [hij]]
    exact (hsome i j).inter (hsome j i)

private lemma measurable_loadBalancingMatrix_entry {Ω : Type*} {m : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) {X : Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    (hX : StronglyMeasurable[m] X) {rank : Ω → Fin n → Equiv.Perm (Fin n)}
    (hrank : Measurable[m] rank) (i j : Fin n) :
    Measurable[m] (fun ω ↦ loadBalancingMatrix (lbAckOfPerm G (X ω) (rank ω)) i j) := by
  have havg : ∀ a b : Fin n,
      MeasurableSet[m] {ω | avgPair (lbAckOfPerm G (X ω) (rank ω)) a b} := fun a b ↦ by
    rw [show {ω | avgPair (lbAckOfPerm G (X ω) (rank ω)) a b} =
        ⋃ r : Fin n → Equiv.Perm (Fin n),
          {ω | rank ω = r} ∩ {ω | avgPair (lbAckOfPerm G (X ω) r) a b} from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨rank ω, rfl, h⟩, fun ⟨r, hr, h⟩ ↦ hr ▸ h⟩]
    exact MeasurableSet.iUnion fun r ↦ (hrank (measurableSet_singleton r)).inter
      (measurableSet_avgPair_lbAckOfPerm_const G hX r a b)
  simp_rw [loadBalancingMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [show {ω | ∃ k, avgPair (lbAckOfPerm G (X ω) (rank ω)) i k} =
      ⋃ k : Fin n, {ω | avgPair (lbAckOfPerm G (X ω) (rank ω)) i k} from
      Set.ext fun ω ↦ by simp]
    exact MeasurableSet.iUnion (havg i)
  · simp only [hij, ↓reduceIte]; exact Measurable.ite (havg i j) measurable_const measurable_const

private lemma stronglyMeasurable_matrix_of_entries {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Fin n → Fin n → ℝ} (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    StronglyMeasurable[m] (fun ω ↦ Matrix.of (M ω)) :=
  (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    ).comp_stronglyMeasurable
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr (hM i)).stronglyMeasurable

theorem IsLoadBalancing.stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : SimpleGraph (Fin n)} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} (hX : StronglyAdapted ℱ X)
    (hA : IsLoadBalancing G A X rank ℱ μ) (t : ℕ) : StronglyMeasurable[ℱ (t + 1)] (A t) := by
  rw [show A t = fun ω ↦ Matrix.of (fun i j ↦
    loadBalancingMatrix (lbAckOfPerm G (X t ω) (rank t ω)) i j) from by
    ext ω i j; exact congrFun (congrFun (hA.2.2.2 t ω) i) j]
  exact stronglyMeasurable_matrix_of_entries
    (measurable_loadBalancingMatrix_entry G ((hX t).mono (ℱ.mono (Nat.le_succ t))) (hA.1 t))

private lemma condExp_comp_indep {Ω β : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (t : ℕ)
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z : Ω → β} (hZ_meas : Measurable[ℱ (t + 1)] Z)
    (hZ_indep : ProbabilityTheory.Indep (MeasurableSpace.comap Z inferInstance) (ℱ t) μ)
    {Φ : Ω → β → ℝ} (hΦ_meas : ∀ b, StronglyMeasurable[ℱ t] (fun ω ↦ Φ ω b))
    (hΦ_bdd : ∀ b ω, ‖Φ ω b‖ ≤ 1) :
    μ[fun ω ↦ Φ ω (Z ω) | ℱ t] =ᵐ[μ] fun ω ↦ ∑ b : β, μ.real {ω' | Z ω' = b} * Φ ω b := by
  classical
  have hle₁ : MeasurableSpace.comap Z inferInstance ≤ mΩ := hZ_meas.comap_le.trans (ℱ.le (t + 1))
  have hle₂ : ℱ t ≤ mΩ := ℱ.le t
  let ind : β → Ω → ℝ := fun b ω ↦ if Z ω = b then 1 else 0
  have hind_sm : ∀ b, StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (ind b) :=
    fun b ↦ by
      have hset : MeasurableSet[MeasurableSpace.comap Z inferInstance] {ω | Z ω = b} :=
        ⟨{b}, measurableSet_singleton b, rfl⟩
      exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  have hind_int : ∀ b, Integrable (ind b) μ := fun b ↦
    (integrable_const (1 : ℝ)).mono' ((hind_sm b).mono hle₁).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hprod_int : ∀ b, Integrable (fun ω ↦ ind b ω * Φ ω b) μ := fun b ↦
    (integrable_const (1 : ℝ)).mono'
      (((hind_sm b).mono hle₁).mul ((hΦ_meas b).mono hle₂)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hi : |ind b ω| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
        simpa [one_mul] using mul_le_mul hi (hΦ_bdd b ω) (abs_nonneg _) zero_le_one)
  rw [show (fun ω ↦ Φ ω (Z ω)) = ∑ b : β, fun ω ↦ ind b ω * Φ ω b from by
    ext ω; simp [Finset.sum_apply, ind]]
  refine (MeasureTheory.condExp_finsetSum (fun b _ ↦ hprod_int b) (ℱ t)).trans ?_
  have hterm : ∀ b : β, μ[fun ω ↦ ind b ω * Φ ω b | ℱ t] =ᵐ[μ]
      fun ω ↦ μ.real {ω' | Z ω' = b} * Φ ω b := fun b ↦ by
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_right (hΦ_meas b)
      (hprod_int b) (hind_int b)
    have hindep := MeasureTheory.condExp_indep_eq hle₁ hle₂ (hind_sm b) hZ_indep
    have hint_eq : μ[ind b] = μ.real {ω' | Z ω' = b} := by
      have hset : MeasurableSet {ω' | Z ω' = b} := hle₁ _ ⟨{b}, measurableSet_singleton b, rfl⟩
      rw [show ind b = ({ω' | Z ω' = b}).indicator (fun _ ↦ (1 : ℝ)) from by
        ext ω; simp [ind, Set.indicator], integral_indicator hset, setIntegral_const, smul_eq_mul,
        mul_one]
    filter_upwards [hpull, hindep] with ω h1 h2
    have h1' : μ[fun ω ↦ ind b ω * Φ ω b | ℱ t] ω = μ[ind b | ℱ t] ω * Φ ω b := h1
    rw [h1', h2, hint_eq]
  filter_upwards [ae_all_iff.mpr hterm] with ω hω
  change (∑ b : β, μ[fun ω ↦ ind b ω * Φ ω b | ℱ t]) ω =
    ∑ b : β, μ.real {ω' | Z ω' = b} * Φ ω b
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun b _ ↦ hω b

/-- **Proposition `prop:LMLBContracting` (Global Max-Gossip)**: `δ = 1 / 2`. -/
theorem globalMaxGossip_maxEdge_condExp_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E))
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : IsGlobalMaxGossip G hconn hn A X) (t : ℕ) :
    (fun _ ↦ (1 / 2 : ℝ)) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 | ℱ t] := by
  rw [show (fun ω ↦ ((A t ω)ᵀ * A t ω)
      (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2) =
      fun _ ↦ (1 / 2 : ℝ) from by
    ext ω; set p := maxEdge G hconn hn (X t ω)
    rw [hA t ω, (gossipMatrix_isSymm p.1 p.2).eq, gossipMatrix_mul_self,
      gossipMatrix_apply_of_ne (maxEdge_ne G hconn hn (X t ω))],
    MeasureTheory.condExp_const (ℱ.le t)]

/-- **Proposition `prop:LMLBContracting` (Local Max-Gossip)**: `δ = 1 / n`. -/
theorem localMaxGossip_maxEdge_condExp_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E))
    (s : ℕ → Ω → Fin n) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : StronglyAdapted ℱ X) (hA : IsLocalMaxGossip G hconn hn A X s ℱ μ) (t : ℕ) :
    (fun _ ↦ (1 : ℝ) / n) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 | ℱ t] := by
  let Φ : Ω → Fin n → ℝ := fun ω k ↦
    gossipMatrix k (localMaxNeighbor G hconn hn (X t ω) k)
      (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2
  have hΦ_meas : ∀ k : Fin n, StronglyMeasurable[ℱ t] (fun ω ↦ Φ ω k) := fun k ↦
    (continuous_of_discreteTopology (f := fun q : Fin n × Fin n × Fin n ↦
      gossipMatrix k q.1 q.2.1 q.2.2)).comp_stronglyMeasurable
      ((measurable_localMaxNeighbor_comp hconn hn (hX t) k).prodMk
        (measurable_maxEdge_comp hconn hn (hX t))).stronglyMeasurable
  have hΦ_nonneg : ∀ k ω, 0 ≤ Φ ω k := fun k ω ↦
    nonneg_of_mem_doublyStochastic (gossipMatrix_mem_doublyStochastic _ _)
  have hcond := condExp_comp_indep ℱ t (hA.1 t) (hA.2.1 t) hΦ_meas fun k ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg k ω)]
    exact le_one_of_mem_doublyStochastic (gossipMatrix_mem_doublyStochastic _ _)
  rw [show (fun ω ↦ ((A t ω)ᵀ * A t ω)
      (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2) = fun ω ↦ Φ ω (s t ω) from by
    ext ω; rw [hA.2.2.2 t ω, (gossipMatrix_isSymm _ _).eq, gossipMatrix_mul_self]]
  filter_upwards [hcond] with ω hω
  rw [hω]
  set iStar := (maxEdge G hconn hn (X t ω)).1
  set jStar := (maxEdge G hconn hn (X t ω)).2
  have hne : iStar ≠ jStar := maxEdge_ne G hconn hn (X t ω)
  have hfst : Φ ω iStar = 1 / 2 := by
    dsimp [Φ]; rw [localMaxNeighbor_maxEdge_fst, gossipMatrix_apply_of_ne hne]
  have hsnd : Φ ω jStar = 1 / 2 := by
    dsimp [Φ]
    rw [localMaxNeighbor_maxEdge_snd, gossipMatrix_symm_idx, gossipMatrix_apply_of_ne hne]
  calc (1 : ℝ) / n = (1 / (n : ℝ)) * (1 / 2) + (1 / (n : ℝ)) * (1 / 2) := by ring
    _ = ∑ k ∈ ({iStar, jStar} : Finset (Fin n)), μ.real {ω' | s t ω' = k} * Φ ω k := by
          rw [Finset.sum_pair hne, hA.2.2.1 t iStar, hA.2.2.1 t jStar, hfst, hsnd]
    _ ≤ ∑ k : Fin n, μ.real {ω' | s t ω' = k} * Φ ω k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hΦ_nonneg k ω)

/-- **Proposition `prop:LMLBContracting` (Randomized Gossip)**: `δ = minEdgeProb G P / n`. -/
theorem randomizedGossip_maxEdge_condExp_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (u v : ℕ → Ω → Fin n)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : StronglyAdapted ℱ X) (hA : IsRandomizedGossip G P A u v ℱ μ) (t : ℕ) :
    (fun _ ↦ minEdgeProb G P / n) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 | ℱ t] := by
  let Φ : Ω → Fin n × Fin n → ℝ := fun ω p ↦
    gossipMatrix p.1 p.2 (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2
  have hΦ_meas : ∀ p : Fin n × Fin n, StronglyMeasurable[ℱ t] (fun ω ↦ Φ ω p) := fun p ↦
    (continuous_of_discreteTopology (f := fun e : Fin n × Fin n ↦
      gossipMatrix p.1 p.2 e.1 e.2)).comp_stronglyMeasurable
      (stronglyMeasurable_maxEdge_comp hconn hn (hX t))
  have hΦ_nonneg : ∀ p ω, 0 ≤ Φ ω p := fun p ω ↦
    nonneg_of_mem_doublyStochastic (gossipMatrix_mem_doublyStochastic _ _)
  have hcond := condExp_comp_indep ℱ t (hA.2.2.2.1 t) (hA.2.2.2.2.1 t) hΦ_meas fun p ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg p ω)]
    exact le_one_of_mem_doublyStochastic (gossipMatrix_mem_doublyStochastic _ _)
  rw [show (fun ω ↦ ((A t ω)ᵀ * A t ω)
      (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2) =
      fun ω ↦ Φ ω (u t ω, v t ω) from by
    ext ω; rw [hA.2.2.2.2.2.2 t ω, (gossipMatrix_isSymm _ _).eq, gossipMatrix_mul_self]]
  filter_upwards [hcond] with ω hω
  rw [hω]
  set iStar := (maxEdge G hconn hn (X t ω)).1
  set jStar := (maxEdge G hconn hn (X t ω)).2
  have hne : iStar ≠ jStar := maxEdge_ne G hconn hn (X t ω)
  have hpair_ne : (iStar, jStar) ≠ (jStar, iStar) := fun h ↦ hne (Prod.ext_iff.mp h).1
  have hprob_eq : ∀ p : Fin n × Fin n,
      μ.real {ω' | (u t ω', v t ω') = p} = P p.1 p.2 / (n : ℝ) := fun p ↦ by
    rw [show {ω' | (u t ω', v t ω') = p} = {ω' | u t ω' = p.1 ∧ v t ω' = p.2} from by
      ext ω'; simp [Prod.ext_iff], hA.2.2.2.2.2.1 t p.1 p.2]
  have hadj : G.Adj iStar jStar := maxEdge_adj G hconn hn (X t ω)
  have hmin1 : minEdgeProb G P ≤ P iStar jStar := minEdgeProb_le P hadj
  have hmin2 : minEdgeProb G P ≤ P jStar iStar := minEdgeProb_le P hadj.symm
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hΦ1 : Φ ω (iStar, jStar) = 1 / 2 := by dsimp [Φ]; exact gossipMatrix_apply_of_ne hne
  have hΦ2 : Φ ω (jStar, iStar) = 1 / 2 := by
    dsimp [Φ]; rw [gossipMatrix_symm_idx]; exact gossipMatrix_apply_of_ne hne
  calc minEdgeProb G P / n
      = (minEdgeProb G P / n) * (1 / 2) + (minEdgeProb G P / n) * (1 / 2) := by ring
    _ ≤ (P iStar jStar / n) * (1 / 2) + (P jStar iStar / n) * (1 / 2) := by gcongr
    _ = ∑ p ∈ ({(iStar, jStar), (jStar, iStar)} : Finset (Fin n × Fin n)),
          μ.real {ω' | (u t ω', v t ω') = p} * Φ ω p := by
          rw [Finset.sum_pair hpair_ne, hprob_eq, hprob_eq, hΦ1, hΦ2]
    _ ≤ ∑ p : Fin n × Fin n, μ.real {ω' | (u t ω', v t ω') = p} * Φ ω p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hΦ_nonneg p ω)

private lemma card_filter_pair_lb_mul_cards {S₁ S₂ : Finset (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hj1 : j ∈ S₁) (hi2 : i ∈ S₂) :
    ((Finset.univ : Finset (Fin n → Equiv.Perm (Fin n))).filter
      (fun r ↦ pickMinByPerm (r i) S₁ = some j ∧
        pickMinByPerm (r j) S₂ = some i)).card * (S₁.card * S₂.card) =
      Fintype.card (Fin n → Equiv.Perm (Fin n)) := by
  classical
  let Gf : Fin n × Fin n → Finset (Fin n → Equiv.Perm (Fin n)) := fun p ↦
    (Finset.univ : Finset (Fin n → Equiv.Perm (Fin n))).filter
      (fun r ↦ pickMinByPerm (r i) S₁ = some p.1 ∧ pickMinByPerm (r j) S₂ = some p.2)
  have hcard_eq : ∀ p ∈ S₁ ×ˢ S₂, (Gf p).card = (Gf (j, i)).card := by
    rintro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    let φ : (Fin n → Equiv.Perm (Fin n)) → (Fin n → Equiv.Perm (Fin n)) := fun r ↦
      Function.update (Function.update r i (r i * Equiv.swap p.1 j)) j (r j * Equiv.swap p.2 i)
    have hφ_i : ∀ r, φ r i = r i * Equiv.swap p.1 j := fun r ↦ by
      dsimp [φ]; rw [Function.update_of_ne hij, Function.update_self]
    have hφ_j : ∀ r, φ r j = r j * Equiv.swap p.2 i := fun r ↦ by
      dsimp [φ]; rw [Function.update_self]
    have hφ_invol : ∀ r, φ (φ r) = r := fun r ↦ by
      ext k; by_cases hki : k = i
      · subst hki; rw [hφ_i, hφ_i, mul_assoc, Equiv.swap_mul_self, mul_one]
      · by_cases hkj : k = j
        · subst hkj; rw [hφ_j, hφ_j, mul_assoc, Equiv.swap_mul_self, mul_one]
        · dsimp [φ]; simp only [Function.update_of_ne hkj, Function.update_of_ne hki]
    refine Finset.card_bij (fun r _ ↦ φ r) (fun r hr ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ by rw [← hφ_invol r₁, ← hφ_invol r₂, h]) (fun τ hτ ↦ ⟨φ τ, ?_, hφ_invol τ⟩)
    · simp only [Gf, Finset.mem_filter, Finset.mem_univ, true_and,
        pickMinByPerm_eq_some_iff] at hr ⊢
      exact ⟨⟨hj1, fun q hq ↦ by
        rw [hφ_i, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact hr.1.2 _ (swap_mem_of_mem hp1 hj1 hq)⟩, ⟨hi2, fun q hq ↦ by
        rw [hφ_j, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact hr.2.2 _ (swap_mem_of_mem hp2 hi2 hq)⟩⟩
    · simp only [Gf, Finset.mem_filter, Finset.mem_univ, true_and,
        pickMinByPerm_eq_some_iff] at hτ ⊢
      exact ⟨⟨hp1, fun q hq ↦ by
        rw [hφ_i, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact hτ.1.2 _ (swap_mem_of_mem hp1 hj1 hq)⟩, ⟨hp2, fun q hq ↦ by
        rw [hφ_j, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact hτ.2.2 _ (swap_mem_of_mem hp2 hi2 hq)⟩⟩
  have hdisj : ((S₁ ×ˢ S₂ : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)).PairwiseDisjoint Gf :=
    fun p₁ _ p₂ _ hpne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro r h1 h2
      simp only [Gf, Finset.mem_filter] at h1 h2
      exact hpne (Prod.ext (Option.some.inj (h1.2.1.symm.trans h2.2.1))
        (Option.some.inj (h1.2.2.symm.trans h2.2.2)))
  have huniv : (S₁ ×ˢ S₂).biUnion Gf = Finset.univ := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, iff_true, Gf,
      Finset.mem_filter, true_and]
    have hne1 : S₁.Nonempty := ⟨j, hj1⟩
    have hne2 : S₂.Nonempty := ⟨i, hi2⟩
    rcases Finset.mem_image.mp (Finset.min'_mem (S₁.image (r i)) (hne1.image _)) with
      ⟨a, ha, ha_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem (S₂.image (r j)) (hne2.image _)) with
      ⟨b, hb, hb_eq⟩
    refine ⟨(a, b), ⟨ha, hb⟩, pickMinByPerm_eq_some_iff.mpr ⟨ha, fun q hq ↦ ?_⟩,
      pickMinByPerm_eq_some_iff.mpr ⟨hb, fun q hq ↦ ?_⟩⟩
    · rw [ha_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
    · rw [hb_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
  calc (Gf (j, i)).card * (S₁.card * S₂.card)
      = (S₁ ×ˢ S₂).card * (Gf (j, i)).card := by rw [Finset.card_product, Nat.mul_comm]
    _ = ∑ p ∈ S₁ ×ˢ S₂, (Gf (j, i)).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ p ∈ S₁ ×ˢ S₂, (Gf p).card := Finset.sum_congr rfl fun p hp ↦ (hcard_eq p hp).symm
    _ = ((S₁ ×ˢ S₂).biUnion Gf).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Fin n → Equiv.Perm (Fin n)) := by rw [huniv, Finset.card_univ]

/-- **Proposition `prop:LMLBContracting` (Load-Balancing)**: `δ = 1 / (2 * (n - 1)^2)`. -/
theorem loadBalancing_maxEdge_condExp_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hn : 1 < n)
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E))
    (rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : StronglyAdapted ℱ X)
    (hA : IsLoadBalancing G A X rank ℱ μ) (t : ℕ) :
    (fun _ ↦ 1 / (2 * ((n : ℝ) - 1) ^ 2)) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 | ℱ t] := by
  let R := Fin n → Equiv.Perm (Fin n)
  let Φ : Ω → R → ℝ := fun ω r ↦
    loadBalancingMatrix (lbAckOfPerm G (X t ω) r)
      (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2
  have hΦ_meas : ∀ r : R, StronglyMeasurable[ℱ t] (fun ω ↦ Φ ω r) := fun r ↦ by
    have hme := measurable_maxEdge_comp hconn hn (hX t)
    have hmat := measurable_loadBalancingMatrix_entry G (hX t) measurable_const (rank := fun _ ↦ r)
    rw [show (fun ω ↦ Φ ω r) = fun ω ↦ ∑ p : Fin n × Fin n,
        (if maxEdge G hconn hn (X t ω) = p then (1 : ℝ) else 0) *
          loadBalancingMatrix (lbAckOfPerm G (X t ω) r) p.1 p.2 from by ext ω; simp [Φ]]
    exact (Finset.measurable_sum Finset.univ fun p _ ↦
      (Measurable.ite (hme (measurableSet_singleton p))
        measurable_const measurable_const).mul (hmat p.1 p.2)).stronglyMeasurable
  have hcond := condExp_comp_indep ℱ t (hA.1 t) (hA.2.1 t) hΦ_meas fun r ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (nonneg_of_mem_doublyStochastic (loadBalancingMatrix_mem_doublyStochastic _))]
    exact le_one_of_mem_doublyStochastic (loadBalancingMatrix_mem_doublyStochastic _)
  rw [show (fun ω ↦ ((A t ω)ᵀ * A t ω)
      (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2) =
      fun ω ↦ Φ ω (rank t ω) from by
    ext ω; rw [hA.2.2.2 t ω, loadBalancingMatrix_transpose_mul_self]]
  filter_upwards [hcond] with ω hω
  rw [hω]
  set iStar := (maxEdge G hconn hn (X t ω)).1
  set jStar := (maxEdge G hconn hn (X t ω)).2
  set S₁ := mutualMaxRequests G (X t ω) iStar
  set S₂ := mutualMaxRequests G (X t ω) jStar
  have hne : iStar ≠ jStar := maxEdge_ne G hconn hn (X t ω)
  have hj1 : jStar ∈ S₁ := maxEdge_mem_mutualMaxRequests_fst G hconn hn (X t ω)
  have hi2 : iStar ∈ S₂ := maxEdge_mem_mutualMaxRequests_snd G hconn hn (X t ω)
  let Ggood : Finset R := (Finset.univ : Finset R).filter
    (fun r ↦ pickMinByPerm (r iStar) S₁ = some jStar ∧ pickMinByPerm (r jStar) S₂ = some iStar)
  have hS1_pos : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨jStar, hj1⟩)
  have hS2_pos : (0 : ℝ) < S₂.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨iStar, hi2⟩)
  have hS1_le : (S₁.card : ℝ) ≤ (n : ℝ) - 1 := by
    have hc : (S₁.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_mutualMaxRequests_le G (X t ω) iStar)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hc
  have hS2_le : (S₂.card : ℝ) ≤ (n : ℝ) - 1 := by
    have hc : (S₂.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_mutualMaxRequests_le G (X t ω) jStar)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hc
  have hcardR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∑ r : R, μ.real {ω' | rank t ω' = r} * Φ ω r =
      ((Ggood.card : ℝ) / (2 * (Fintype.card R : ℝ))) := by
    have hterm : ∀ r : R, μ.real {ω' | rank t ω' = r} * Φ ω r =
        if r ∈ Ggood then (1 / (2 * (Fintype.card R : ℝ))) else 0 := fun r ↦ by
      rw [hA.2.2.1 t r]; dsimp [Φ]
      by_cases hr : r ∈ Ggood
      · have hr' : pickMinByPerm (r iStar) S₁ = some jStar ∧
            pickMinByPerm (r jStar) S₂ = some iStar := (Finset.mem_filter.mp hr).2
        rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hr h0),
          loadBalancingMatrix_apply_of_avgPair ⟨hne, hr'.1, hr'.2⟩]; ring
      · have hnot : ¬ avgPair (lbAckOfPerm G (X t ω) r) iStar jStar := fun h ↦
          hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2⟩)
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hr),
          loadBalancingMatrix_apply_of_ne_not_avgPair hne hnot, mul_zero]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  have hratio : (Ggood.card : ℝ) / (2 * (Fintype.card R : ℝ)) =
      1 / (2 * ((S₁.card : ℝ) * (S₂.card : ℝ))) := by
    have hmul : (Ggood.card : ℝ) * ((S₁.card : ℝ) * (S₂.card : ℝ)) = (Fintype.card R : ℝ) := by
      exact_mod_cast card_filter_pair_lb_mul_cards hne hj1 hi2
    have hS12_pos : (0 : ℝ) < (S₁.card : ℝ) * (S₂.card : ℝ) := mul_pos hS1_pos hS2_pos
    field_simp; linarith
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprod_le : (S₁.card : ℝ) * (S₂.card : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by
    rw [sq]; exact mul_le_mul hS1_le hS2_le (le_of_lt hS2_pos) (le_of_lt hn_sub_pos)
  rw [hsum_eq, hratio]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

end ProbabilisticSchemes

end Papers.arxiv_2205_00647

