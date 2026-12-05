module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.Model

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Conditional Edge Independence and Generating Function Identities

This module establishes the master coordinate-product expectation identity for the conditional
random graph law `condGraphMeasure n ε w` of $\mathbf{G}_n(\alpha, \varepsilon)$ given vertex
fitness weights `w : Fin n → ℝ`, and specializes it to:
- Joint edge indicator expectations (for single edges, wedges, and triangles).
- Conditional probability generating functions of a single degree.
- Conditional joint probability generating functions of two degrees.
- Conditional isolated-vertex indicators and pair indicators.

## Source correspondence

- `RevisedversionOct2024.tex`:
  conditional independence of edges and conditional PGF / indicator identities given the weights.

## Formalization notes

None in these finite-$n$ conditional identities.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped Topology Finset ENNReal NNReal

/-- Non-diagonal unordered pair subtype on `Fin n`. -/
abbrev NonDiagPair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Boolean indicator of whether `e.1 ∈ G.edgeSet`. -/
noncomputable def edgeSetBool {n : ℕ} (G : SimpleGraph (Fin n)) (e : NonDiagPair n) : Bool :=
  @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)

lemma edgeInd_eq_of_ne {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    edgeInd G i j =
      if edgeSetBool G ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ then 1 else 0 := by
  classical
  simp [edgeInd_apply, edgeSetBool]

private lemma integral_bernoulliBool (p : unitInterval) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliMeasure true false p) =
      (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  rw [integral_fintype (hf := .of_finite), Fintype.sum_bool]
  simp only [measureReal_def, bernoulliMeasure_apply p (measurableSet_singleton true),
    bernoulliMeasure_apply p (measurableSet_singleton false)]
  simp [unitInterval.coe_symm_eq, smul_eq_mul]

/-- Master conditional expectation identity: for any edge-wise factor
`g : NonDiagPair n → Bool → ℝ`, the expectation of `∏ e, g e (edgeSetBool G e)` under
`condGraphMeasure n ε w` factors over non-diagonal unordered pairs `e`. -/
theorem integral_condGraphMeasure_edge_prod {n : ℕ} (ε : ℝ) (w : Fin n → ℝ)
    (g : NonDiagPair n → Bool → ℝ) :
    ∫ G, (∏ e : NonDiagPair n, g e (edgeSetBool G e)) ∂(condGraphMeasure n ε w) =
      ∏ e : NonDiagPair n,
        ((edgeSym2Prob ε w e : ℝ) * g e true + (1 - (edgeSym2Prob ε w e : ℝ)) * g e false) := by
  rw [integral_condGraphMeasure]
  have h_id : ∀ ω : NonDiagPair n → Bool,
      (∏ e : NonDiagPair n, g e (edgeSetBool
        (SimpleGraph.mk
          (fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
          ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
          ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩) e)) =
      ∏ e : NonDiagPair n, g e (ω e) := by
    intro ω
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(i, j), he⟩ <;> classical simp [edgeSetBool, hij, hval]
  simp_rw [h_id, inhomogeneousBoolMeasure_def]
  rw [integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact integral_bernoulliBool (edgeSym2Prob ε w e) (g e)

/-- Conditional expectation of a product of edge indicators over a `Finset` of distinct unordered
pairs `E : Finset (NonDiagPair n)`. -/
theorem integral_condGraphMeasure_prod_edgeSetBool {n : ℕ} (ε : ℝ) (w : Fin n → ℝ)
    (E : Finset (NonDiagPair n)) :
    ∫ G, (∏ e ∈ E, (if edgeSetBool G e then (1 : ℝ) else 0)) ∂(condGraphMeasure n ε w) =
      ∏ e ∈ E, (edgeSym2Prob ε w e : ℝ) := by
  have hrew : ∀ G : SimpleGraph (Fin n),
      (∏ e ∈ E, (if edgeSetBool G e then (1 : ℝ) else 0)) =
      ∏ e : NonDiagPair n, if e ∈ E then (if edgeSetBool G e then (1 : ℝ) else 0) else 1 := by
    intro G
    rw [← Finset.prod_subset (Finset.subset_univ E)]
    · refine Finset.prod_congr rfl fun e he ↦ by simp [he]
    · intro e _ he
      simp [he]
  simp_rw [hrew]
  rw [integral_condGraphMeasure_edge_prod
    (g := fun e b ↦ if e ∈ E then (if b then 1 else 0) else 1)]
  rw [← Finset.prod_subset (Finset.subset_univ E)]
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    simp [he]
  · intro e _ he
    simp [he]

/-- Conditional expectation of a single edge indicator $a_{ij}$ ($i \ne j$) given non-negative
weights `w`. -/
theorem integral_condGraphMeasure_edgeInd {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {i j : Fin n} (hij : i ≠ j) :
    ∫ G, edgeInd G i j ∂(condGraphMeasure n ε w) = edgeConnProb ε (w i) (w j) := by
  let e₀ : NonDiagPair n := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
  have hrew : ∀ G : SimpleGraph (Fin n),
      edgeInd G i j = ∏ e ∈ ({e₀} : Finset (NonDiagPair n)),
        (if edgeSetBool G e then (1 : ℝ) else 0) := by
    intro G
    rw [Finset.prod_singleton, edgeInd_eq_of_ne G hij]
  simp_rw [hrew]
  rw [integral_condGraphMeasure_prod_edgeSetBool, Finset.prod_singleton]
  change (edgeSym2Prob ε w ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ : ℝ) = _
  rw [edgeSym2Prob_mk ε w hij, edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw j)]

/-- Conditional expectation of a wedge product $a_{ij} a_{ik}$ ($i, j, k$ pairwise distinct). -/
theorem integral_condGraphMeasure_wedge_prod {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ G, edgeInd G i j * edgeInd G i k ∂(condGraphMeasure n ε w) =
      edgeConnProb ε (w i) (w j) * edgeConnProb ε (w i) (w k) := by
  let e₁ : NonDiagPair n := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
  let e₂ : NonDiagPair n := ⟨s(i, k), Sym2.mk_isDiag_iff.not.mpr hik⟩
  have he12 : e₁ ≠ e₂ := by
    intro h
    have heq : s(i, j) = s(i, k) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hjk'⟩ | ⟨hik', _⟩
    · exact hjk hjk'
    · exact hik hik'
  have hrew : ∀ G : SimpleGraph (Fin n),
      edgeInd G i j * edgeInd G i k =
        ∏ e ∈ ({e₁, e₂} : Finset (NonDiagPair n)),
          (if edgeSetBool G e then (1 : ℝ) else 0) := by
    intro G
    rw [Finset.prod_pair he12, edgeInd_eq_of_ne G hij, edgeInd_eq_of_ne G hik]
  simp_rw [hrew]
  rw [integral_condGraphMeasure_prod_edgeSetBool, Finset.prod_pair he12]
  change (edgeSym2Prob ε w ⟨s(i, j), _⟩ : ℝ) * (edgeSym2Prob ε w ⟨s(i, k), _⟩ : ℝ) = _
  rw [edgeSym2Prob_mk ε w hij, edgeSym2Prob_mk ε w hik,
    edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw j),
    edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw k)]

/-- Conditional expectation of a triangle product $a_{ij} a_{ik} a_{jk}$ ($i, j, k$ pairwise
distinct) given non-negative weights `w`. -/
theorem integral_condGraphMeasure_triangle_prod {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ G, edgeInd G i j * edgeInd G i k * edgeInd G j k ∂(condGraphMeasure n ε w) =
      edgeConnProb ε (w i) (w j) * edgeConnProb ε (w i) (w k) * edgeConnProb ε (w j) (w k) := by
  let e₁ : NonDiagPair n := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
  let e₂ : NonDiagPair n := ⟨s(i, k), Sym2.mk_isDiag_iff.not.mpr hik⟩
  let e₃ : NonDiagPair n := ⟨s(j, k), Sym2.mk_isDiag_iff.not.mpr hjk⟩
  have he12 : e₁ ≠ e₂ := by
    intro h; have heq := congrArg Subtype.val h; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hjk'⟩ | ⟨hik', _⟩
    · exact hjk hjk'
    · exact hik hik'
  have he13 : e₁ ≠ e₃ := by
    intro h; have heq := congrArg Subtype.val h; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hij', _⟩ | ⟨hik', _⟩
    · exact hij hij'
    · exact hik hik'
  have he23 : e₂ ≠ e₃ := by
    intro h; have heq := congrArg Subtype.val h; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hij', _⟩ | ⟨_, hjk'⟩
    · exact hij hij'
    · exact hjk hjk'.symm
  have hrew : ∀ G : SimpleGraph (Fin n),
      edgeInd G i j * edgeInd G i k * edgeInd G j k =
        ∏ e ∈ ({e₁, e₂, e₃} : Finset (NonDiagPair n)),
          (if edgeSetBool G e then (1 : ℝ) else 0) := by
    intro G
    rw [Finset.prod_insert (by simp [he12, he13]), Finset.prod_pair he23,
      edgeInd_eq_of_ne G hij, edgeInd_eq_of_ne G hik, edgeInd_eq_of_ne G hjk, mul_assoc]
  simp_rw [hrew]
  rw [integral_condGraphMeasure_prod_edgeSetBool,
    Finset.prod_insert (by simp [he12, he13]), Finset.prod_pair he23, ← mul_assoc]
  change (edgeSym2Prob ε w ⟨s(i, j), _⟩ : ℝ) * (edgeSym2Prob ε w ⟨s(i, k), _⟩ : ℝ) *
    (edgeSym2Prob ε w ⟨s(j, k), _⟩ : ℝ) = _
  rw [edgeSym2Prob_mk ε w hij, edgeSym2Prob_mk ε w hik, edgeSym2Prob_mk ε w hjk,
    edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw j),
    edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw k),
    edgeConnUnitInterval_coe_of_nonneg hε (hw j) (hw k)]

private lemma card_incident_edges_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun e : NonDiagPair n ↦ i ∈ e.1 ∧ edgeSetBool G e = true).card =
      vertexDegree G i := by
  classical
  symm
  simp only [vertexDegree_apply, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset, edgeSetBool]
  refine Finset.card_bij
    (fun j (hj : j ∈ (G.neighborSet i).toFinset) ↦
      (⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj (Set.mem_toFinset.mp hj))⟩ :
        NonDiagPair n))
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun e he ↦ ?_)
  · have hadj : G.Adj i j := Set.mem_toFinset.mp hj
    simp [hadj]
  · have heq : s(i, j₁) = s(i, j₂) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hj12⟩ | ⟨hij2, _⟩
    · exact hj12
    · have hadj : G.Adj i j₂ := Set.mem_toFinset.mp hj₂
      exact absurd hij2 (G.ne_of_adj hadj)
  · rcases e with ⟨e, he_diag⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
        decide_eq_true_eq, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨rfl | rfl, hadj⟩
      · exact ⟨v, Set.mem_toFinset.mpr hadj, rfl⟩
      · exact ⟨u, Set.mem_toFinset.mpr hadj.symm, Subtype.ext Sym2.eq_swap⟩

private lemma degree_pow_eq_prod {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (t : ℝ) :
    t ^ vertexDegree G i =
      ∏ e : NonDiagPair n,
        if i ∈ e.1 then (if edgeSetBool G e then t else 1) else 1 := by
  rw [← card_incident_edges_eq_degree G i, ← Finset.prod_const]
  have hfilt :
      (∏ _x ∈ Finset.univ.filter fun e : NonDiagPair n ↦ i ∈ e.1 ∧ edgeSetBool G e = true, t) =
        ∏ e : NonDiagPair n, if i ∈ e.1 ∧ edgeSetBool G e = true then t else 1 :=
    Finset.prod_filter _ _
  rw [hfilt]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases hi : i ∈ e.1 <;> cases hb : edgeSetBool G e <;> simp [hi]

/-- Conditional probability generating function of `vertexDegree G i` given non-negative weights
`w`: $\mathbf{E}_w[t^{D_n(i)}] = \prod_{j \ne i} ((1 - t) e^{-\varepsilon w_i w_j} + t)$. -/
theorem integral_condGraphMeasure_degree_pgf {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin n) (t : ℝ) :
    ∫ G, t ^ vertexDegree G i ∂(condGraphMeasure n ε w) =
      ∏ j ∈ Finset.univ.erase i, ((1 - t) * Real.exp (-ε * w i * w j) + t) := by
  simp_rw [degree_pow_eq_prod]
  rw [integral_condGraphMeasure_edge_prod
    (g := fun e b ↦ if i ∈ e.1 then (if b then t else 1) else 1)]
  let S := Finset.univ.erase i
  let emb : S ↪ NonDiagPair n :=
    ⟨fun k ↦ ⟨s(i, k.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase k.2).symm⟩,
      fun k₁ k₂ h ↦ by
        have heq : s(i, k₁.1) = s(i, k₂.1) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hk12⟩ | ⟨hik2, _⟩
        · exact Subtype.ext hk12
        · exact absurd hik2 (Finset.ne_of_mem_erase k₂.2).symm⟩
  rw [← Finset.prod_subset (Finset.subset_univ (S.attach.map emb))]
  · rw [Finset.prod_map, ← Finset.prod_attach S (fun j ↦ (1 - t) * Real.exp (-ε * w i * w j) + t)]
    refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hemb : emb ⟨j, hj⟩ = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ := rfl
    rw [hemb, edgeSym2Prob_mk ε w hij, edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw j),
      edgeConnProb_apply]
    have hi : i ∈ s(i, j) := Sym2.mem_mk_left i j
    dsimp only
    simp only [hi, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro e _ he
    have hi : i ∉ e.1 := by
      intro hi
      rcases e with ⟨e, he_diag⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he_diag
        simp only [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl
        · exact he (Finset.mem_map.mpr ⟨⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩⟩,
            Finset.mem_attach _ _, rfl⟩)
        · exact he (Finset.mem_map.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩⟩,
            Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩)
    simp [hi]

/-- Conditional probability that vertex $i$ is isolated given non-negative weights `w`:
$\mathbf{P}_w(D_n(i) = 0) = \prod_{j \ne i} \exp(-\varepsilon w_i w_j)$. -/
theorem integral_condGraphMeasure_isolated {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    ∫ G, (if vertexDegree G i = 0 then (1 : ℝ) else 0) ∂(condGraphMeasure n ε w) =
      ∏ j ∈ Finset.univ.erase i, Real.exp (-ε * w i * w j) := by
  have hzero : ∀ G : SimpleGraph (Fin n),
      (if vertexDegree G i = 0 then (1 : ℝ) else 0) = (0 : ℝ) ^ vertexDegree G i := by
    intro G
    cases vertexDegree G i <;> simp
  simp_rw [hzero]
  rw [integral_condGraphMeasure_degree_pgf hε hw i 0]
  simp

/-- Conditional joint probability generating function of `(vertexDegree G i, vertexDegree G j)`
for distinct vertices $i \ne j$ given non-negative weights `w`. -/
theorem integral_condGraphMeasure_joint_degree_pgf {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {i j : Fin n} (hij : i ≠ j) (t s : ℝ) :
    ∫ G, t ^ vertexDegree G i * s ^ vertexDegree G j ∂(condGraphMeasure n ε w) =
      ((1 - t * s) * Real.exp (-ε * w i * w j) + t * s) *
        ∏ k ∈ (Finset.univ.erase i).erase j,
          (((1 - t) * Real.exp (-ε * w i * w k) + t) *
            ((1 - s) * Real.exp (-ε * w j * w k) + s)) := by
  let g : NonDiagPair n → Bool → ℝ := fun e b ↦
    (if i ∈ e.1 then (if b then t else 1) else 1) *
      (if j ∈ e.1 then (if b then s else 1) else 1)
  have hprod_eq : ∀ G : SimpleGraph (Fin n),
      t ^ vertexDegree G i * s ^ vertexDegree G j =
        ∏ e : NonDiagPair n, g e (edgeSetBool G e) := by
    intro G
    rw [degree_pow_eq_prod G i t, degree_pow_eq_prod G j s, ← Finset.prod_mul_distrib]
  simp_rw [hprod_eq]
  rw [integral_condGraphMeasure_edge_prod]
  let S := (Finset.univ.erase i).erase j
  let e₀ : NonDiagPair n := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
  let embI : S ↪ NonDiagPair n :=
    ⟨fun k ↦ ⟨s(i, k.1), Sym2.mk_isDiag_iff.not.mpr
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase k.2)).symm⟩,
      fun k₁ k₂ h ↦ by
        have heq : s(i, k₁.1) = s(i, k₂.1) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hk12⟩ | ⟨hik2, _⟩
        · exact Subtype.ext hk12
        · exact absurd hik2 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase k₂.2)).symm⟩
  let embJ : S ↪ NonDiagPair n :=
    ⟨fun k ↦ ⟨s(j, k.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase k.2).symm⟩,
      fun k₁ k₂ h ↦ by
        have heq : s(j, k₁.1) = s(j, k₂.1) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hk12⟩ | ⟨hjk2, _⟩
        · exact Subtype.ext hk12
        · exact absurd hjk2 (Finset.ne_of_mem_erase k₂.2).symm⟩
  let E_all : Finset (NonDiagPair n) :=
    insert e₀ (S.attach.map embI ∪ S.attach.map embJ)
  have hnot0 : e₀ ∉ S.attach.map embI ∪ S.attach.map embJ := by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      not_or, not_exists]
    refine ⟨fun k hk h ↦ ?_, fun k hk h ↦ ?_⟩
    · have heq : s(i, k) = s(i, j) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hkj⟩ | ⟨hij', _⟩
      · exact Finset.notMem_erase j _ (hkj ▸ hk)
      · exact hij hij'
    · have heq : s(j, k) = s(i, j) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hji, _⟩ | ⟨_, hki⟩
      · exact hij hji.symm
      · exact Finset.notMem_erase i _ (Finset.mem_of_mem_erase (hki ▸ hk))
  have hdisj : Disjoint (S.attach.map embI) (S.attach.map embJ) := by
    rw [Finset.disjoint_left]
    intro e heI heJ
    rcases Finset.mem_map.mp heI with ⟨⟨k₁, hk₁⟩, _, rfl⟩
    rcases Finset.mem_map.mp heJ with ⟨⟨k₂, hk₂⟩, _, h⟩
    have heq : s(j, k₂) = s(i, k₁) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hji, _⟩ | ⟨hjk1, _⟩
    · exact hij hji.symm
    · exact Finset.notMem_erase j _ (hjk1 ▸ hk₁)
  have hprodI :
      (∏ e ∈ S.attach.map embI,
        ((edgeSym2Prob ε w e : ℝ) * g e true + (1 - (edgeSym2Prob ε w e : ℝ)) * g e false)) =
      ∏ k ∈ S, ((1 - t) * Real.exp (-ε * w i * w k) + t) := by
    rw [Finset.prod_map, ← Finset.prod_attach S (fun k ↦ (1 - t) * Real.exp (-ε * w i * w k) + t)]
    refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hemb : embI ⟨k, hk⟩ = ⟨s(i, k), Sym2.mk_isDiag_iff.not.mpr hik⟩ := rfl
    rw [hemb]
    dsimp only [g]
    rw [edgeSym2Prob_mk ε w hik, edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw k),
      edgeConnProb_apply]
    have hi1 : i ∈ s(i, k) := Sym2.mem_mk_left i k
    have hj1 : j ∉ s(i, k) := by
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hij.symm, hjk⟩
    simp only [hi1, hj1, ↓reduceIte, Bool.false_eq_true]
    ring
  have hprodJ :
      (∏ e ∈ S.attach.map embJ,
        ((edgeSym2Prob ε w e : ℝ) * g e true + (1 - (edgeSym2Prob ε w e : ℝ)) * g e false)) =
      ∏ k ∈ S, ((1 - s) * Real.exp (-ε * w j * w k) + s) := by
    rw [Finset.prod_map, ← Finset.prod_attach S (fun k ↦ (1 - s) * Real.exp (-ε * w j * w k) + s)]
    refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hemb : embJ ⟨k, hk⟩ = ⟨s(j, k), Sym2.mk_isDiag_iff.not.mpr hjk⟩ := rfl
    rw [hemb]
    dsimp only [g]
    rw [edgeSym2Prob_mk ε w hjk, edgeConnUnitInterval_coe_of_nonneg hε (hw j) (hw k),
      edgeConnProb_apply]
    have hi2 : i ∉ s(j, k) := by
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hij, hik⟩
    have hj2 : j ∈ s(j, k) := Sym2.mem_mk_left j k
    simp only [hi2, hj2, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [← Finset.prod_subset (Finset.subset_univ E_all)]
  · rw [Finset.prod_insert hnot0, Finset.prod_union hdisj, hprodI, hprodJ,
      ← Finset.prod_mul_distrib]
    congr 1
    dsimp only [e₀, g]
    rw [edgeSym2Prob_mk ε w hij, edgeConnUnitInterval_coe_of_nonneg hε (hw i) (hw j),
      edgeConnProb_apply]
    have hi0 : i ∈ s(i, j) := Sym2.mem_mk_left i j
    have hj0 : j ∈ s(i, j) := Sym2.mem_mk_right i j
    simp only [hi0, hj0, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro e _ he
    have hni : i ∉ e.1 := by
      intro hi
      rcases e with ⟨e, he_diag⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he_diag
        simp only [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl
        · apply he
          by_cases hvj : v = j
          · have heq0 : (⟨s(i, v), he_diag⟩ : NonDiagPair n) = e₀ :=
              Subtype.ext (by simp [e₀, hvj])
            rw [heq0]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨⟨v, Finset.mem_erase.mpr ⟨hvj,
                Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩⟩⟩,
                Finset.mem_attach _ _, rfl⟩))
        · apply he
          by_cases huj : u = j
          · have heq0 : (⟨s(u, i), he_diag⟩ : NonDiagPair n) = e₀ :=
              Subtype.ext (by simp [e₀, huj, Sym2.eq_swap])
            rw [heq0]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huj,
                Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩⟩⟩,
                Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩))
    have hnj : j ∉ e.1 := by
      intro hj
      rcases e with ⟨e, he_diag⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he_diag
        simp only [Sym2.mem_iff] at hj
        rcases hj with rfl | rfl
        · apply he
          by_cases hvi : v = i
          · have heq0 : (⟨s(j, v), he_diag⟩ : NonDiagPair n) = e₀ :=
              Subtype.ext (by simp [e₀, hvi, Sym2.eq_swap])
            rw [heq0]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨⟨v, Finset.mem_erase.mpr ⟨huv.symm,
                Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩⟩⟩,
                Finset.mem_attach _ _, rfl⟩))
        · apply he
          by_cases hui : u = i
          · have heq0 : (⟨s(u, j), he_diag⟩ : NonDiagPair n) = e₀ :=
              Subtype.ext (by simp [e₀, hui])
            rw [heq0]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huv,
                Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩⟩⟩,
                Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩))
    simp [g, hni, hnj]

/-- Conditional probability that two distinct vertices $i \ne j$ are both isolated given
non-negative weights `w`:
$\mathbf{P}_w(D_n(i) = 0, D_n(j) = 0) =
e^{-\varepsilon w_i w_j} \prod_{k \ne i, j} e^{-\varepsilon w_k (w_i + w_j)}$. -/
theorem integral_condGraphMeasure_two_isolated {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {i j : Fin n} (hij : i ≠ j) :
    ∫ G, (if vertexDegree G i = 0 ∧ vertexDegree G j = 0 then (1 : ℝ) else 0)
      ∂(condGraphMeasure n ε w) =
      Real.exp (-ε * w i * w j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, Real.exp (-ε * w k * (w i + w j)) := by
  have hzero : ∀ G : SimpleGraph (Fin n),
      (if vertexDegree G i = 0 ∧ vertexDegree G j = 0 then (1 : ℝ) else 0) =
        (0 : ℝ) ^ vertexDegree G i * (0 : ℝ) ^ vertexDegree G j := by
    intro G
    cases vertexDegree G i <;> cases vertexDegree G j <;> simp
  simp_rw [hzero]
  rw [integral_condGraphMeasure_joint_degree_pgf hε hw hij 0 0]
  simp only [mul_zero, sub_zero, one_mul, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Papers.arxiv_2212_08462
