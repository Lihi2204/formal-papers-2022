module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.AKLTTheorem
public import Papers.arxiv_2206_15292.MainTheorems
public import Papers.arxiv_2206_15292.ColoringProtocol

/-!
# Multi-Site AKLT Frustration-Free Hamiltonian and Local Bond Protocol

This module formalizes the Section 5 multi-site AKLT constructions of Zhu,
Li, and Chen (`arXiv:2206.15292v3`) under standard Lean axioms: undirected AKLT edge projectors
`P_e`, lifted bond verification operators `Ω_e(μ)`, first-principles valence-bond
frustration-freeness on arbitrary finite simple graphs, local bond protocol compatibility, and
spherical-design optimality on each edge.

## Main declarations

- `akltEdgeProj`, `akltEdgeBondOp`, `akltEdgeProj_isOrthProj`, `akltEdgeProj_commute_of_disjoint`,
  `akltEdgeBondOp_isSubspaceTest`, `akltEdgeBondOp_commute_of_disjoint`,
  `akltEdgeBondOp_commute_akltEdgeProj_of_disjoint`, `akltEdgeBondOp_subspaceSpectralGap`:
  undirected AKLT edge projectors and bond verification operators on `GraphSpinSpace G'`.
- `aklt_nontrivial_groundSpace`, `akltHam`, `akltLocalBondProtocol`,
  `akltEdgeBondOp_subspaceSpectralGap_eq_iff_isSphericalDesign`,
  `akltEdgeBondOp_subspaceSpectralGap_le_isotropic`,
  `akltEdgeProj_not_commute_of_adj`: first-principles frustration-freeness via the
  valence-bond state, canonical `FrustrationFreeHam` and `IsLocalBondProtocol` instances, bond
  spectral-gap optimality, and non-commutativity of adjacent edge projectors.

## Source correspondence

- Section 5 (`EVGS.tex:1030-1095, 1128`):
  `akltEdgeProj`, `akltEdgeBondOp`, `aklt_nontrivial_groundSpace`, `akltHam`,
  `akltLocalBondProtocol`, `akltEdgeBondOp_subspaceSpectralGap`,
  `akltEdgeBondOp_subspaceSpectralGap_eq_iff_isSphericalDesign`,
  `akltEdgeBondOp_subspaceSpectralGap_le_isotropic`, `akltEdgeProj_not_commute_of_adj`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex InnerProductSpace
open scoped ENNReal BigOperators Finset Hypergraph

namespace Papers.arxiv_2206_15292

section UndirectedAKLTGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma exists_endpoints_of_hypergraphEdge {G' : SimpleGraph V}
    (e : E(hypergraphOfSimpleGraph G')) : ∃ u v : V, G'.Adj u v ∧ e.1 = {u, v} :=
  e.2

omit [DecidableEq V] in
private lemma one_le_degree_add_of_adj {G' : SimpleGraph V} [DecidableRel G'.Adj] {u v : V}
    (huv : G'.Adj u v) : 1 ≤ G'.degree u + G'.degree v := by
  have hmem : v ∈ G'.neighborFinset u := (G'.mem_neighborFinset u v).mpr huv
  have hpos : 0 < G'.degree u := by
    rw [← G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, hmem⟩
  omega

/-- AKLT maximum-spin projector `P_e` (`S_e = S_u + S_v`) on edge `e` of
`hypergraphOfSimpleGraph G'` (`EVGS.tex:1032`). -/
noncomputable def akltEdgeProj (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (e : E(hypergraphOfSimpleGraph G')) : GraphSpinSpace G' →L[ℂ] GraphSpinSpace G' :=
  let u := Classical.choose (exists_endpoints_of_hypergraphEdge e)
  let v := Classical.choose (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  let h := Classical.choose_spec (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  liftBondOp G' u v (G'.ne_of_adj h.1) (bondMaxSpinProj (G'.degree u) (G'.degree v))

/-- Unfolding `akltEdgeProj G' e` along any oriented representative `(u, v)` of `e`. -/
theorem akltEdgeProj_eq_liftBondOp (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {e : E(hypergraphOfSimpleGraph G')} {u v : V} (huv : G'.Adj u v) (he : e.1 = {u, v}) :
    akltEdgeProj G' e =
      liftBondOp G' u v (G'.ne_of_adj huv) (bondMaxSpinProj (G'.degree u) (G'.degree v)) := by
  dsimp only [akltEdgeProj]
  set u₀ := Classical.choose (exists_endpoints_of_hypergraphEdge e)
  set v₀ := Classical.choose (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  have h₀ := Classical.choose_spec (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  have hpair : ({u₀, v₀} : Set V) = {u, v} := h₀.2.symm.trans he
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [← bondSwapEquiv_conj_bondMaxSpinProj (G'.degree v₀) (G'.degree u₀),
      liftBondOp_swap G' v₀ u₀ (G'.ne_of_adj huv)]

/-- AKLT bond verification operator `Ω_e(μ)` lifted to `GraphSpinSpace G'` for an edge `e`
(`EVGS.tex:1063-1065`). -/
noncomputable def akltEdgeBondOp (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (μ : Measure Sphere3) (e : E(hypergraphOfSimpleGraph G')) :
    GraphSpinSpace G' →L[ℂ] GraphSpinSpace G' :=
  let u := Classical.choose (exists_endpoints_of_hypergraphEdge e)
  let v := Classical.choose (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  let h := Classical.choose_spec (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  liftBondOp G' u v (G'.ne_of_adj h.1) (bondVerificationOp (G'.degree u) (G'.degree v) μ)

/-- Unfolding `akltEdgeBondOp G' μ e` along any oriented representative `(u, v)` of `e`. -/
theorem akltEdgeBondOp_eq_liftBondOp (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (μ : Measure Sphere3) [IsFiniteMeasure μ]
    {e : E(hypergraphOfSimpleGraph G')} {u v : V} (huv : G'.Adj u v) (he : e.1 = {u, v}) :
    akltEdgeBondOp G' μ e =
      liftBondOp G' u v (G'.ne_of_adj huv) (bondVerificationOp (G'.degree u) (G'.degree v) μ) := by
  dsimp only [akltEdgeBondOp]
  set u₀ := Classical.choose (exists_endpoints_of_hypergraphEdge e)
  set v₀ := Classical.choose (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  have h₀ := Classical.choose_spec (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  have hpair : ({u₀, v₀} : Set V) = {u, v} := h₀.2.symm.trans he
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [← bondSwapEquiv_conj_bondVerificationOp (G'.degree v₀) (G'.degree u₀) μ,
      liftBondOp_swap G' v₀ u₀ (G'.ne_of_adj huv)]

/-- Every edge term `akltEdgeProj G' e` is an orthogonal projector. -/
theorem akltEdgeProj_isOrthProj (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (e : E(hypergraphOfSimpleGraph G')) : IsOrthProj (akltEdgeProj G' e) := by
  obtain ⟨u, v, huv, he⟩ := exists_endpoints_of_hypergraphEdge e
  rw [akltEdgeProj_eq_liftBondOp G' huv he]
  exact liftBondOp_isOrthProj G' u v (G'.ne_of_adj huv)
    (isOrthProj_bondMaxSpinProj (G'.degree u) (G'.degree v))

/-- Edge projectors `akltEdgeProj G' e₁` and `akltEdgeProj G' e₂` on vertex-disjoint edges
commute. -/
theorem akltEdgeProj_commute_of_disjoint (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {e₁ e₂ : E(hypergraphOfSimpleGraph G')} (hdisj : Disjoint e₁.1 e₂.1) :
    Commute (akltEdgeProj G' e₁) (akltEdgeProj G' e₂) := by
  obtain ⟨u₁, v₁, huv₁, he₁⟩ := exists_endpoints_of_hypergraphEdge e₁
  obtain ⟨u₂, v₂, huv₂, he₂⟩ := exists_endpoints_of_hypergraphEdge e₂
  rw [akltEdgeProj_eq_liftBondOp G' huv₁ he₁, akltEdgeProj_eq_liftBondOp G' huv₂ he₂]
  rw [he₁, he₂] at hdisj
  exact liftBondOp_commute_of_disjoint G' (G'.ne_of_adj huv₁) (G'.ne_of_adj huv₂) hdisj _ _

/-- Every lifted bond operator `akltEdgeBondOp G' μ e` is a subspace test for
`1 - akltEdgeProj G' e` when `μ` is a probability measure on `S²`. -/
theorem akltEdgeBondOp_isSubspaceTest (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] (e : E(hypergraphOfSimpleGraph G')) :
    IsSubspaceTest (1 - akltEdgeProj G' e) (akltEdgeBondOp G' μ e) := by
  obtain ⟨u, v, huv, he⟩ := exists_endpoints_of_hypergraphEdge e
  rw [akltEdgeProj_eq_liftBondOp G' huv he, akltEdgeBondOp_eq_liftBondOp G' μ huv he,
    ← liftBondOp_one G' u v (G'.ne_of_adj huv), ← liftBondOp_sub, ← bondLowSpinProj_def]
  exact liftBondOp_isSubspaceTest G' u v (G'.ne_of_adj huv)
    (isSubspaceTest_bondVerificationOp (one_le_degree_add_of_adj huv) μ)

/-- Bond verification operators `akltEdgeBondOp G' μ e₁` and `akltEdgeBondOp G' μ e₂` on
vertex-disjoint edges commute. -/
theorem akltEdgeBondOp_commute_of_disjoint (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (μ : Measure Sphere3) [IsFiniteMeasure μ]
    {e₁ e₂ : E(hypergraphOfSimpleGraph G')} (hdisj : Disjoint e₁.1 e₂.1) :
    Commute (akltEdgeBondOp G' μ e₁) (akltEdgeBondOp G' μ e₂) := by
  obtain ⟨u₁, v₁, huv₁, he₁⟩ := exists_endpoints_of_hypergraphEdge e₁
  obtain ⟨u₂, v₂, huv₂, he₂⟩ := exists_endpoints_of_hypergraphEdge e₂
  rw [akltEdgeBondOp_eq_liftBondOp G' μ huv₁ he₁, akltEdgeBondOp_eq_liftBondOp G' μ huv₂ he₂]
  rw [he₁, he₂] at hdisj
  exact liftBondOp_commute_of_disjoint G' (G'.ne_of_adj huv₁) (G'.ne_of_adj huv₂) hdisj _ _

/-- `akltEdgeBondOp G' μ e₁` commutes with `akltEdgeProj G' e₂` on vertex-disjoint edges. -/
theorem akltEdgeBondOp_commute_akltEdgeProj_of_disjoint (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (μ : Measure Sphere3) [IsFiniteMeasure μ]
    {e₁ e₂ : E(hypergraphOfSimpleGraph G')} (hdisj : Disjoint e₁.1 e₂.1) :
    Commute (akltEdgeBondOp G' μ e₁) (akltEdgeProj G' e₂) := by
  obtain ⟨u₁, v₁, huv₁, he₁⟩ := exists_endpoints_of_hypergraphEdge e₁
  obtain ⟨u₂, v₂, huv₂, he₂⟩ := exists_endpoints_of_hypergraphEdge e₂
  rw [akltEdgeBondOp_eq_liftBondOp G' μ huv₁ he₁, akltEdgeProj_eq_liftBondOp G' huv₂ he₂]
  rw [he₁, he₂] at hdisj
  exact liftBondOp_commute_of_disjoint G' (G'.ne_of_adj huv₁) (G'.ne_of_adj huv₂) hdisj _ _

/-- The spectral gap of the lifted bond verification operator `akltEdgeBondOp G' μ e` equals the
two-site bond spectral gap on `BondSpace (G'.degree u) (G'.degree v)`. -/
theorem akltEdgeBondOp_subspaceSpectralGap (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (μ : Measure Sphere3) [IsFiniteMeasure μ]
    {e : E(hypergraphOfSimpleGraph G')} {u v : V} (huv : G'.Adj u v) (he : e.1 = {u, v}) :
    subspaceSpectralGap (1 - akltEdgeProj G' e) (akltEdgeBondOp G' μ e) =
      subspaceSpectralGap (bondLowSpinProj (G'.degree u) (G'.degree v))
        (bondVerificationOp (G'.degree u) (G'.degree v) μ) := by
  rw [subspaceSpectralGap_def, subspaceSpectralGap_def, subspaceBeta_def, subspaceBeta_def,
    akltEdgeBondOp_eq_liftBondOp G' μ huv he, akltEdgeProj_eq_liftBondOp G' huv he,
    ← liftBondOp_one G' u v (G'.ne_of_adj huv), ← liftBondOp_sub, ← bondLowSpinProj_def,
    ← liftBondOp_sub, liftBondOp_norm]

end UndirectedAKLTGraph

/-! ### Valence-Bond Ground State and Frustration-Freeness of the AKLT Hamiltonian -/

section ValenceBond

private lemma bondMaxSpinProj_eq_zero_of_inner_bondCoherentPlus_eq_zero {d₁ d₂ : ℕ}
    {φ : BondSpace d₁ d₂} (hφ : ∀ r : Sphere3, inner ℂ (bondCoherentPlus d₁ d₂ r) φ = 0) :
    bondMaxSpinProj d₁ d₂ φ = 0 := by
  have htest : ∀ r : Sphere3, bondTestProj d₁ d₂ r φ = φ := fun r ↦ by
    have hm : inner ℂ (bondCoherentMinus d₁ d₂ r) φ = 0 := by
      rw [← bondCoherentPlus_neg]; exact hφ (-r)
    rw [bondTestProj_def, sub_apply, sub_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, hφ r, hm,
      zero_smul, zero_smul, sub_zero, sub_zero]
  have hint : Integrable (bondTestProj d₁ d₂) isotropicSphereMeasure :=
    (continuous_bondTestProj d₁ d₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hver : bondVerificationOp d₁ d₂ isotropicSphereMeasure φ = φ := by
    rw [bondVerificationOp_def, ContinuousLinearMap.integral_apply hint φ]
    simp_rw [htest]
    simp
  rw [bondVerificationOp_isotropic d₁ d₂, bondLowSpinProj_def, add_apply, sub_apply,
    one_apply_eq_self, smul_apply] at hver
  have hcoeff : (((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) - 1) •
      bondMaxSpinProj d₁ d₂ φ = 0 := by
    rw [sub_smul, one_smul]
    calc
      ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂ φ -
          bondMaxSpinProj d₁ d₂ φ
          = (φ - bondMaxSpinProj d₁ d₂ φ +
              ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) •
                bondMaxSpinProj d₁ d₂ φ) - φ := by abel
      _ = 0 := by rw [hver, sub_self]
  have hden : (d₁ : ℂ) + (d₂ : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (d₁ : ℝ) + d₂ + 1).ne'
  have hc_ne : (((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) - 1) ≠ 0 := by
    push_cast
    intro h0
    have h2 : (-2 : ℂ) / ((d₁ : ℂ) + (d₂ : ℂ) + 1) = 0 := by
      calc
        (-2 : ℂ) / ((d₁ : ℂ) + (d₂ : ℂ) + 1) =
            ((d₁ : ℂ) + (d₂ : ℂ) - 1) / ((d₁ : ℂ) + (d₂ : ℂ) + 1) - 1 := by
          field_simp [hden]; ring
        _ = 0 := h0
    rcases div_eq_zero_iff.mp h2 with h20 | hden0
    · norm_num at h20
    · exact hden hden0
  exact (smul_eq_zero.mp hcoeff).resolve_left hc_ne

private noncomputable def vbEdgeContrib {V : Type*} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] (σ : G'.edgeSet → Bool) (x y : V) : ℕ := by
  classical
  exact if h : G'.Adj x y then
    if x < y then (if σ ⟨s(x, y), G'.mem_edgeSet.mpr h⟩ then 1 else 0)
    else (if σ ⟨s(x, y), G'.mem_edgeSet.mpr h⟩ then 0 else 1)
  else 0

private lemma vbEdgeContrib_le_one {V : Type*} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] (σ : G'.edgeSet → Bool) (x y : V) :
    vbEdgeContrib G' σ x y ≤ 1 := by
  classical
  dsimp only [vbEdgeContrib]
  split_ifs <;> norm_num

private lemma vbEdgeContrib_of_lt {V : Type*} {G' : SimpleGraph V} [DecidableRel G'.Adj]
    [LinearOrder V] (σ : G'.edgeSet → Bool) {x y : V} (h : G'.Adj x y) (hlt : x < y) :
    vbEdgeContrib G' σ x y = if σ ⟨s(x, y), G'.mem_edgeSet.mpr h⟩ then 1 else 0 := by
  classical
  dsimp only [vbEdgeContrib]
  simp only [h, hlt, ↓reduceDIte, ↓reduceIte]

private lemma vbEdgeContrib_of_gt {V : Type*} {G' : SimpleGraph V} [DecidableRel G'.Adj]
    [LinearOrder V] (σ : G'.edgeSet → Bool) {x y : V} (h : G'.Adj x y) (hlt : y < x) :
    vbEdgeContrib G' σ x y = if σ ⟨s(y, x), G'.mem_edgeSet.mpr h.symm⟩ then 0 else 1 := by
  classical
  dsimp only [vbEdgeContrib]
  have hsym : (⟨s(x, y), G'.mem_edgeSet.mpr h⟩ : G'.edgeSet) =
      ⟨s(y, x), G'.mem_edgeSet.mpr h.symm⟩ := Subtype.ext Sym2.eq_swap
  simp only [h, not_lt.mpr hlt.le, ↓reduceDIte, ↓reduceIte, hsym]

private lemma vbEdgeContrib_update_ne {V : Type*} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] [DecidableEq G'.edgeSet] (σ : G'.edgeSet → Bool) {u v x y : V}
    (huv : G'.Adj u v) (hne : (s(x, y) : Sym2 V) ≠ s(u, v)) :
    vbEdgeContrib G'
      (Function.update σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩
        (!σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩)) x y = vbEdgeContrib G' σ x y := by
  dsimp only [vbEdgeContrib]
  by_cases hAdj : G'.Adj x y
  · have hsub : (⟨s(x, y), G'.mem_edgeSet.mpr hAdj⟩ : G'.edgeSet) ≠
        ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
    simp only [hAdj, ↓reduceDIte, Function.update_of_ne hsub]
  · simp only [hAdj, ↓reduceDIte]

private lemma vbEdgeContrib_pair_add {V : Type*} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] (σ : G'.edgeSet → Bool) {u v : V} (huv : G'.Adj u v) (hlt : u < v) :
    vbEdgeContrib G' σ u v + vbEdgeContrib G' σ v u = 1 := by
  rw [vbEdgeContrib_of_lt σ huv hlt, vbEdgeContrib_of_gt σ huv.symm hlt]
  cases σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩ <;> simp

private noncomputable def vbInDegree {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] (σ : G'.edgeSet → Bool) (v : V) : ℕ :=
  ∑ w ∈ G'.neighborFinset v, vbEdgeContrib G' σ v w

private lemma vbInDegree_le_degree {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] (σ : G'.edgeSet → Bool) (v : V) :
    vbInDegree G' σ v ≤ G'.degree v := by
  rw [vbInDegree, ← G'.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ ↦ vbEdgeContrib_le_one G' σ v w

private noncomputable def vbSign {V : Type*} (G' : SimpleGraph V) [Fintype G'.edgeSet]
    (σ : G'.edgeSet → Bool) : ℂ :=
  ∏ e : G'.edgeSet, if σ e then (-1 : ℂ) else 1

private lemma vbSign_update_not {V : Type*} (G' : SimpleGraph V) [Fintype G'.edgeSet]
    [DecidableEq G'.edgeSet] (σ : G'.edgeSet → Bool) (e₀ : G'.edgeSet) :
    vbSign G' (Function.update σ e₀ (!σ e₀)) = -vbSign G' σ := by
  rw [vbSign, vbSign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  have hrest :
      (∏ e ∈ Finset.univ.erase e₀, if Function.update σ e₀ (!σ e₀) e then (-1 : ℂ) else 1) =
        ∏ e ∈ Finset.univ.erase e₀, if σ e then (-1 : ℂ) else 1 :=
    Finset.prod_congr rfl fun e he ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [Function.update_self, hrest]
  cases σ e₀ <;> simp

private lemma vbInDegree_update_ne {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] [DecidableEq G'.edgeSet]
    (σ : G'.edgeSet → Bool) {u v w : V} (huv : G'.Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    vbInDegree G' (Function.update σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩
      (!σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩)) w = vbInDegree G' σ w := by
  refine Finset.sum_congr rfl fun z _ ↦ vbEdgeContrib_update_ne G' σ huv ?_
  intro hsym
  have hmem : w ∈ (s(u, v) : Sym2 V) := hsym ▸ Sym2.mem_mk_left w z
  simp only [Sym2.mem_iff] at hmem
  exact hmem.elim hwu hwv

private lemma vbInDegree_update_add {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] [DecidableEq G'.edgeSet]
    (σ : G'.edgeSet → Bool) {u v : V} (huv : G'.Adj u v)
    (hlt : u < v) :
    let e₀ : G'.edgeSet := ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩
    vbInDegree G' (Function.update σ e₀ (!σ e₀)) u +
        vbInDegree G' (Function.update σ e₀ (!σ e₀)) v =
      vbInDegree G' σ u + vbInDegree G' σ v := by
  intro e₀
  set σ' := Function.update σ e₀ (!σ e₀)
  have hsplit : ∀ τ : G'.edgeSet → Bool,
      vbInDegree G' τ u + vbInDegree G' τ v =
        (∑ w ∈ (G'.neighborFinset u).erase v, vbEdgeContrib G' τ u w) +
          (∑ w ∈ (G'.neighborFinset v).erase u, vbEdgeContrib G' τ v w) + 1 := fun τ ↦ by
    dsimp only [vbInDegree]
    rw [← Finset.add_sum_erase _ _ ((G'.mem_neighborFinset u v).mpr huv),
      ← Finset.add_sum_erase _ _ ((G'.mem_neighborFinset v u).mpr huv.symm)]
    have hpair := vbEdgeContrib_pair_add G' τ huv hlt
    omega
  rw [hsplit σ', hsplit σ]
  have h1 : (∑ w ∈ (G'.neighborFinset u).erase v, vbEdgeContrib G' σ' u w) =
      ∑ w ∈ (G'.neighborFinset u).erase v, vbEdgeContrib G' σ u w := by
    refine Finset.sum_congr rfl fun w hw ↦ vbEdgeContrib_update_ne G' σ huv fun hsym ↦ ?_
    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Finset.ne_of_mem_erase hw h2
    · exact Finset.ne_of_mem_erase hw (h2.trans h1)
  have h2 : (∑ w ∈ (G'.neighborFinset v).erase u, vbEdgeContrib G' σ' v w) =
      ∑ w ∈ (G'.neighborFinset v).erase u, vbEdgeContrib G' σ v w := by
    refine Finset.sum_congr rfl fun w hw ↦ vbEdgeContrib_update_ne G' σ huv fun hsym ↦ ?_
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact Finset.ne_of_mem_erase hw (h2.trans h1)
    · exact Finset.ne_of_mem_erase hw h2
  rw [h1, h2]

end ValenceBond

section AKLTGroundState

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def akltValenceBondState (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] [Fintype G'.edgeSet] : GraphSpinSpace G' :=
  WithLp.toLp 2 fun c : GraphSpinConfig G' ↦
    (∏ v : V, ((((G'.degree v).choose (c v).1 : ℝ).sqrt)⁻¹ : ℂ)) *
      ∑ σ : G'.edgeSet → Bool,
        if ∀ v : V, vbInDegree G' σ v = (c v).1 then vbSign G' σ else 0

private lemma akltValenceBondState_ne_zero (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] [Fintype G'.edgeSet] : akltValenceBondState G' ≠ 0 := by
  classical
  let σ₀ : G'.edgeSet → Bool := fun _ ↦ false
  let c₀ : GraphSpinConfig G' := fun v ↦
    ⟨vbInDegree G' σ₀ v, Nat.lt_succ_of_le (vbInDegree_le_degree G' σ₀ v)⟩
  have huniq : ∀ σ : G'.edgeSet → Bool,
      (∀ v : V, vbInDegree G' σ v = (c₀ v).1) → σ = σ₀ := by
    intro σ hσ
    have hclaim : ∀ v w : V, G'.Adj v w → v < w →
        ∀ hmem, σ ⟨s(v, w), hmem⟩ = false := by
      intro v
      induction v using WellFoundedLT.induction with
      | ind v ih =>
        intro w hvw hlt hmem
        have hsum_eq : vbInDegree G' σ v = vbInDegree G' σ₀ v := hσ v
        have hsplit : ∀ τ : G'.edgeSet → Bool,
            vbInDegree G' τ v =
              (∑ z ∈ (G'.neighborFinset v).filter (· < v), vbEdgeContrib G' τ v z) +
              (∑ z ∈ (G'.neighborFinset v).filter (fun z ↦ ¬z < v), vbEdgeContrib G' τ v z) :=
          fun τ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit σ, hsplit σ₀] at hsum_eq
        have hlt_part :
            (∑ z ∈ (G'.neighborFinset v).filter (· < v), vbEdgeContrib G' σ v z) =
              ∑ z ∈ (G'.neighborFinset v).filter (· < v), vbEdgeContrib G' σ₀ v z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzv : z < v := (Finset.mem_filter.mp hz).2
          have hAdj_zv : G'.Adj z v :=
            ((G'.mem_neighborFinset v z).mp (Finset.mem_filter.mp hz).1).symm
          rw [vbEdgeContrib_of_gt σ hAdj_zv.symm hzv, vbEdgeContrib_of_gt σ₀ hAdj_zv.symm hzv,
            ih z hzv v hAdj_zv hzv _]
        have hge_zero :
            (∑ z ∈ (G'.neighborFinset v).filter (fun z ↦ ¬z < v),
              vbEdgeContrib G' σ₀ v z) = 0 := by
          refine Finset.sum_eq_zero fun z hz ↦ ?_
          have hAdj : G'.Adj v z := (G'.mem_neighborFinset v z).mp (Finset.mem_filter.mp hz).1
          have hvz : v < z :=
            lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hz).2) (G'.ne_of_adj hAdj)
          rw [vbEdgeContrib_of_lt σ₀ hAdj hvz]
          simp [σ₀]
        rw [hlt_part, hge_zero] at hsum_eq
        have hrem_zero :
            (∑ z ∈ (G'.neighborFinset v).filter (fun z ↦ ¬z < v), vbEdgeContrib G' σ v z) = 0 :=
          by omega
        have hw_mem : w ∈ (G'.neighborFinset v).filter (fun z ↦ ¬z < v) :=
          Finset.mem_filter.mpr ⟨(G'.mem_neighborFinset v w).mpr hvw, not_lt.mpr hlt.le⟩
        have hw_term := (Finset.sum_eq_zero_iff.mp hrem_zero) w hw_mem
        rw [vbEdgeContrib_of_lt σ hvw hlt] at hw_term
        cases hval : σ ⟨s(v, w), hmem⟩ <;> simp_all
    ext e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : G'.Adj a b := G'.mem_edgeSet.mp hs
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hclaim a b hab hlt hs
      · exact absurd rfl (G'.ne_of_adj hab)
      · have he' : (⟨s(a, b), hs⟩ : G'.edgeSet) = ⟨s(b, a), G'.mem_edgeSet.mpr hab.symm⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [he']
        exact hclaim b a hab.symm hgt (G'.mem_edgeSet.mpr hab.symm)
  intro hzero
  have hc0 : akltValenceBondState G' c₀ = 0 := congrArg (fun ψ : GraphSpinSpace G' ↦ ψ c₀) hzero
  dsimp only [akltValenceBondState] at hc0
  rw [Finset.sum_eq_single σ₀] at hc0
  · have hsign : vbSign G' σ₀ = 1 := Finset.prod_eq_one fun e _ ↦ by simp [σ₀]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ ↦ rfl) h), hsign, mul_one] at hc0
    rcases Finset.prod_eq_zero_iff.mp hc0 with ⟨v, _, hv0⟩
    have hpos : (0 : ℝ) < ((G'.degree v).choose (c₀ v).1 : ℝ).sqrt :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (vbInDegree_le_degree G' σ₀ v)))
    exact (by exact_mod_cast (inv_ne_zero hpos.ne') :
      ((((G'.degree v).choose (c₀ v).1 : ℝ).sqrt)⁻¹ : ℂ) ≠ 0) hv0
  · intro σ _ hne
    exact ite_eq_right_iff.mpr fun hcond ↦ absurd (huniq σ hcond) hne
  · intro hσ₀; exact absurd (Finset.mem_univ σ₀) hσ₀

private noncomputable def vbPairTerm (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] [Fintype G'.edgeSet] (u v : V)
    (c : GraphSpinConfig G') (restProd z₁ z₂ : ℂ) (σ : G'.edgeSet → Bool) : ℂ :=
  if ∀ w : V, w ≠ u → w ≠ v → vbInDegree G' σ w = (c w).1 then
    restProd *
      star (z₁ ^ (vbInDegree G' σ u + vbInDegree G' σ v) *
        z₂ ^ ((G'.degree u + G'.degree v) - (vbInDegree G' σ u + vbInDegree G' σ v))) *
      vbSign G' σ
  else 0

private lemma vbPairTerm_flip_neg (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] [Fintype G'.edgeSet] [DecidableEq G'.edgeSet]
    {u v : V} (huv : G'.Adj u v) (hlt : u < v)
    (c : GraphSpinConfig G') (restProd z₁ z₂ : ℂ) (σ : G'.edgeSet → Bool) :
    vbPairTerm G' u v c restProd z₁ z₂
        (Function.update σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩
          (!σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩)) =
      -vbPairTerm G' u v c restProd z₁ z₂ σ := by
  have hrest_iff :
      (∀ w : V, w ≠ u → w ≠ v →
        vbInDegree G' (Function.update σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩
          (!σ ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩)) w = (c w).1) ↔
        (∀ w : V, w ≠ u → w ≠ v → vbInDegree G' σ w = (c w).1) :=
    forall₃_congr fun w hwu hwv ↦ by rw [vbInDegree_update_ne G' σ huv hwu hwv]
  have hdeg_sum := vbInDegree_update_add G' σ huv hlt
  dsimp only at hdeg_sum
  dsimp only [vbPairTerm]
  simp only [hrest_iff]
  split_ifs
  · rw [hdeg_sum, vbSign_update_not]
    ring
  · exact neg_zero.symm

private lemma sum_vbPairTerm_eq_zero (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [LinearOrder V] [Fintype G'.edgeSet] [DecidableEq G'.edgeSet]
    {u v : V} (huv : G'.Adj u v) (hlt : u < v)
    (c : GraphSpinConfig G') (restProd z₁ z₂ : ℂ) :
    ∑ σ : G'.edgeSet → Bool, vbPairTerm G' u v c restProd z₁ z₂ σ = 0 := by
  let e₀ : G'.edgeSet := ⟨s(u, v), G'.mem_edgeSet.mpr huv⟩
  let flipEquiv : (G'.edgeSet → Bool) ≃ (G'.edgeSet → Bool) :=
    { toFun := fun σ ↦ Function.update σ e₀ (!σ e₀)
      invFun := fun σ ↦ Function.update σ e₀ (!σ e₀)
      left_inv := fun σ ↦ by ext e; by_cases he : e = e₀ <;> simp [he]
      right_inv := fun σ ↦ by ext e; by_cases he : e = e₀ <;> simp [he] }
  have hflip_neg : ∀ σ : G'.edgeSet → Bool,
      vbPairTerm G' u v c restProd z₁ z₂ (flipEquiv σ) =
        -vbPairTerm G' u v c restProd z₁ z₂ σ := fun σ ↦ by
    change vbPairTerm G' u v c restProd z₁ z₂ (Function.update σ e₀ (!σ e₀)) = _
    exact vbPairTerm_flip_neg G' huv hlt c restProd z₁ z₂ σ
  have hsum_eq : ∑ σ : G'.edgeSet → Bool, vbPairTerm G' u v c restProd z₁ z₂ (flipEquiv σ) =
      ∑ σ : G'.edgeSet → Bool, vbPairTerm G' u v c restProd z₁ z₂ σ :=
    Fintype.sum_equiv flipEquiv
      (fun σ ↦ vbPairTerm G' u v c restProd z₁ z₂ (flipEquiv σ))
      (vbPairTerm G' u v c restProd z₁ z₂) fun _ ↦ rfl
  have h2 : (2 : ℂ) * ∑ σ : G'.edgeSet → Bool, vbPairTerm G' u v c restProd z₁ z₂ σ = 0 := by
    calc
      (2 : ℂ) * ∑ σ : G'.edgeSet → Bool, vbPairTerm G' u v c restProd z₁ z₂ σ =
          (∑ σ : G'.edgeSet → Bool, vbPairTerm G' u v c restProd z₁ z₂ σ) +
            ∑ σ : G'.edgeSet → Bool,
              vbPairTerm G' u v c restProd z₁ z₂ (flipEquiv σ) := by
        rw [hsum_eq]; ring
      _ = ∑ σ : G'.edgeSet → Bool,
            (vbPairTerm G' u v c restProd z₁ z₂ σ +
              vbPairTerm G' u v c restProd z₁ z₂ (flipEquiv σ)) := by
        rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun σ _ ↦ by rw [hflip_neg σ, add_neg_cancel]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma akltEdgeProj_akltValenceBondState (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [LinearOrder V] [Fintype G'.edgeSet] (e : E(hypergraphOfSimpleGraph G')) :
    akltEdgeProj G' e (akltValenceBondState G') = 0 := by
  obtain ⟨u₀, v₀, huv₀, he₀⟩ := exists_endpoints_of_hypergraphEdge e
  obtain ⟨u, v, huv, huv_lt, he⟩ : ∃ u v : V, G'.Adj u v ∧ u < v ∧ e.1 = {u, v} := by
    rcases lt_or_gt_of_ne (G'.ne_of_adj huv₀) with hlt | hgt
    · exact ⟨u₀, v₀, huv₀, hlt, he₀⟩
    · exact ⟨v₀, u₀, huv₀.symm, hgt, he₀.trans (Set.pair_comm u₀ v₀)⟩
  rw [akltEdgeProj_eq_liftBondOp G' huv he]
  apply PiLp.ext; intro c
  rw [liftBondOp_apply, PiLp.zero_apply]
  set d_u := G'.degree u
  set d_v := G'.degree v
  have hzero_slice :
      bondMaxSpinProj d_u d_v
        (WithLp.toLp 2 fun p : Fin (d_u + 1) × Fin (d_v + 1) ↦
          akltValenceBondState G' (Function.update (Function.update c u p.1) v p.2)) = 0 := by
    refine bondMaxSpinProj_eq_zero_of_inner_bondCoherentPlus_eq_zero fun r ↦ ?_
    rw [PiLp.inner_apply]
    set z₁ := (spinHalfPlus r).ofLp.1
    set z₂ := (spinHalfPlus r).ofLp.2
    set restProd : ℂ :=
      ∏ w ∈ (Finset.univ.erase u).erase v, ((((G'.degree w).choose (c w).1 : ℝ).sqrt)⁻¹ : ℂ)
    have hterm_p : ∀ p : Fin (d_u + 1) × Fin (d_v + 1),
        inner ℂ (bondCoherentPlus d_u d_v r p)
          (akltValenceBondState G' (Function.update (Function.update c u p.1) v p.2)) =
          ∑ σ : G'.edgeSet → Bool,
            if ∀ w : V, vbInDegree G' σ w =
                ((Function.update (Function.update c u p.1) v p.2) w).1 then
              restProd *
                star (z₁ ^ (p.1.1 + p.2.1) * z₂ ^ ((d_u + d_v) - (p.1.1 + p.2.1))) *
                vbSign G' σ
            else 0 := fun p ↦ by
      let cp := Function.update (Function.update c u p.1) v p.2
      have hcu : cp u = p.1 := by
        dsimp only [cp]; rw [Function.update_of_ne (G'.ne_of_adj huv), Function.update_self]
      have hcv : cp v = p.2 := by dsimp only [cp]; rw [Function.update_self]
      have hprod_split :
          (∏ w : V, ((((G'.degree w).choose (cp w).1 : ℝ).sqrt)⁻¹ : ℂ)) =
            restProd * ((((d_u.choose p.1.1 : ℝ).sqrt)⁻¹ : ℂ) *
              (((d_v.choose p.2.1 : ℝ).sqrt)⁻¹ : ℂ)) := by
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨(G'.ne_of_adj huv).symm, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
        have hrest_eq :
            (∏ w ∈ (Finset.univ.erase u).erase v,
              ((((G'.degree w).choose (cp w).1 : ℝ).sqrt)⁻¹ : ℂ)) = restProd :=
          Finset.prod_congr rfl fun w hw ↦ by
            have hwv : w ≠ v := Finset.ne_of_mem_erase hw
            have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
            dsimp only [cp]; rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
        rw [hrest_eq, hcu, hcv]; ring
      have hcoh :
          star (bondCoherentPlus d_u d_v r p) =
            ((d_u.choose p.1.1 : ℝ).sqrt : ℂ) * ((d_v.choose p.2.1 : ℝ).sqrt : ℂ) *
              star (z₁ ^ (p.1.1 + p.2.1) * z₂ ^ ((d_u + d_v) - (p.1.1 + p.2.1))) := by
        rw [bondCoherentPlus_def, bondTensorVec_apply, spinCoherentPlus_apply,
          spinCoherentPlus_apply]
        simp only [star_mul, Complex.star_def, conj_ofReal]
        have hexp2 : d_u - p.1.1 + (d_v - p.2.1) = d_u + d_v - (p.1.1 + p.2.1) := by omega
        rw [← hexp2, pow_add, pow_add]
        simp only [map_mul, z₁, z₂]; ring
      have hsqrt_u : ((d_u.choose p.1.1 : ℝ).sqrt : ℂ) *
          ((((d_u.choose p.1.1 : ℝ).sqrt)⁻¹ : ℂ)) = 1 := by
        have hpos : (0 : ℝ) < (d_u.choose p.1.1 : ℝ).sqrt :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp p.1.2)))
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
      have hsqrt_v : ((d_v.choose p.2.1 : ℝ).sqrt : ℂ) *
          ((((d_v.choose p.2.1 : ℝ).sqrt)⁻¹ : ℂ)) = 1 := by
        have hpos : (0 : ℝ) < (d_v.choose p.2.1 : ℝ).sqrt :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp p.2.2)))
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
      change akltValenceBondState G' cp * star (bondCoherentPlus d_u d_v r p) = _
      dsimp only [akltValenceBondState]
      rw [hprod_split, hcoh, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs with hσ
      · calc
          restProd * ((((d_u.choose p.1.1 : ℝ).sqrt)⁻¹ : ℂ) *
              (((d_v.choose p.2.1 : ℝ).sqrt)⁻¹ : ℂ)) *
              vbSign G' σ * (((d_u.choose p.1.1 : ℝ).sqrt : ℂ) *
                ((d_v.choose p.2.1 : ℝ).sqrt : ℂ) *
                star (z₁ ^ (p.1.1 + p.2.1) * z₂ ^ ((d_u + d_v) - (p.1.1 + p.2.1))))
              = restProd *
                (((d_u.choose p.1.1 : ℝ).sqrt : ℂ) * (((d_u.choose p.1.1 : ℝ).sqrt)⁻¹ : ℂ)) *
                (((d_v.choose p.2.1 : ℝ).sqrt : ℂ) * (((d_v.choose p.2.1 : ℝ).sqrt)⁻¹ : ℂ)) *
                star (z₁ ^ (p.1.1 + p.2.1) * z₂ ^ ((d_u + d_v) - (p.1.1 + p.2.1))) *
                vbSign G' σ := by ring
          _ = _ := by rw [hsqrt_u, hsqrt_v, mul_one, mul_one]
      · simp
    simp_rw [hterm_p]
    rw [Finset.sum_comm]
    have hcollapse : ∀ σ : G'.edgeSet → Bool,
        (∑ p : Fin (d_u + 1) × Fin (d_v + 1),
          if ∀ w : V, vbInDegree G' σ w =
              ((Function.update (Function.update c u p.1) v p.2) w).1 then
            restProd *
              star (z₁ ^ (p.1.1 + p.2.1) * z₂ ^ ((d_u + d_v) - (p.1.1 + p.2.1))) *
              vbSign G' σ
          else 0) = vbPairTerm G' u v c restProd z₁ z₂ σ := fun σ ↦ by
      let pσ : Fin (d_u + 1) × Fin (d_v + 1) :=
        (⟨vbInDegree G' σ u, Nat.lt_succ_of_le (vbInDegree_le_degree G' σ u)⟩,
         ⟨vbInDegree G' σ v, Nat.lt_succ_of_le (vbInDegree_le_degree G' σ v)⟩)
      rw [Finset.sum_eq_single pσ]
      · have hcond : (∀ w : V, vbInDegree G' σ w =
            ((Function.update (Function.update c u pσ.1) v pσ.2) w).1) ↔
            ∀ w : V, w ≠ u → w ≠ v → vbInDegree G' σ w = (c w).1 := by
          constructor
          · intro h w hwu hwv
            have hw := h w
            rwa [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
          · intro h w
            by_cases hwv : w = v
            · subst hwv; simp [pσ]
            · by_cases hwu : w = u
              · subst hwu; simp [pσ, G'.ne_of_adj huv]
              · rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
                exact h w hwu hwv
        dsimp only [vbPairTerm]
        simp only [hcond]
        split_ifs
        · simp [pσ, d_u, d_v]
        · rfl
      · intro p _ hne_p
        rw [ite_eq_right_iff]; intro hcond
        apply absurd _ hne_p
        ext
        · have hu := hcond u
          rw [Function.update_of_ne (G'.ne_of_adj huv), Function.update_self] at hu
          exact hu.symm
        · have hv := hcond v
          rw [Function.update_self] at hv
          exact hv.symm
      · intro hpσ; exact absurd (Finset.mem_univ pσ) hpσ
    rw [Finset.sum_congr rfl fun σ _ ↦ hcollapse σ]
    exact sum_vbPairTerm_eq_zero G' huv huv_lt c restProd z₁ z₂
  rw [hzero_slice, PiLp.zero_apply]

/-- **Frustration-freeness of the AKLT Hamiltonian**: for every finite simple graph `G'`, the
common ground space `⋂ e, ker P_e` is nontrivial (`akltValenceBondState G' ≠ 0`) (`EVGS.tex:1034`).
-/
theorem aklt_nontrivial_groundSpace (G' : SimpleGraph V) [DecidableRel G'.Adj] :
    (⨅ e : E(hypergraphOfSimpleGraph G'), (akltEdgeProj G' e).ker) ≠ ⊥ := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _linV : LinearOrder V := LinearOrder.lift' eV eV.injective
  let _fE : Fintype G'.edgeSet := Fintype.ofFinite _
  intro hbot
  have hmem :
      akltValenceBondState G' ∈ ⨅ e : E(hypergraphOfSimpleGraph G'), (akltEdgeProj G' e).ker :=
    (Submodule.mem_iInf _).mpr fun e ↦ akltEdgeProj_akltValenceBondState G' e
  rw [hbot, Submodule.mem_bot] at hmem
  exact akltValenceBondState_ne_zero G' hmem

/-- Canonical frustration-free AKLT Hamiltonian `H_G = ∑_{e ∈ E} P_e` on `GraphSpinSpace G'`
(`EVGS.tex:1033-1034`). -/
noncomputable def akltHam (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] :
    FrustrationFreeHam E(hypergraphOfSimpleGraph G') (GraphSpinSpace G') where
  proj := akltEdgeProj G'
  isOrthProj_proj := akltEdgeProj_isOrthProj G'
  nontrivial_groundSpace := aklt_nontrivial_groundSpace G'

@[simp]
theorem akltHam_proj (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (e : E(hypergraphOfSimpleGraph G')) :
    (akltHam G').proj e = akltEdgeProj G' e := by
  rfl

/-- The lifted AKLT bond verification operators `{akltEdgeBondOp G' μ e}` form a valid local bond
protocol for `akltHam G'` for every probability distribution `μ` on `S²` (`EVGS.tex:1037-1065`). -/
theorem akltLocalBondProtocol (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    IsLocalBondProtocol (hypergraphOfSimpleGraph G') (akltHam G') (akltEdgeBondOp G' μ) where
  isSubspaceTest_bond e := akltEdgeBondOp_isSubspaceTest G' μ e
  commute_proj _ _ hdisj := akltEdgeProj_commute_of_disjoint G' hdisj
  commute_bond _ _ hdisj := akltEdgeBondOp_commute_of_disjoint G' μ hdisj
  commute_bond_proj _ _ hdisj := akltEdgeBondOp_commute_akltEdgeProj_of_disjoint G' μ hdisj

/-- Each AKLT edge operator `akltEdgeBondOp G' μ e` achieves spectral gap
`2 / (deg(u) + deg(v) + 1)` iff `symmetrizeSphereMeasure μ` is a `(deg(u) + deg(v))`-design. -/
theorem akltEdgeBondOp_subspaceSpectralGap_eq_iff_isSphericalDesign
    (G' : SimpleGraph V) [DecidableRel G'.Adj] (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    {e : E(hypergraphOfSimpleGraph G')} {u v : V} (huv : G'.Adj u v) (he : e.1 = {u, v}) :
    subspaceSpectralGap (1 - akltEdgeProj G' e) (akltEdgeBondOp G' μ e) =
        2 / ((G'.degree u + G'.degree v : ℝ) + 1) ↔
      IsSphericalDesign (G'.degree u + G'.degree v) (symmetrizeSphereMeasure μ) := by
  rw [akltEdgeBondOp_subspaceSpectralGap G' μ huv he]
  exact subspaceSpectralGap_bondVerificationOp_eq_iff_isSphericalDesign
    (one_le_degree_add_of_adj huv) μ

/-- Universal AKLT bond spectral gap upper bound on any edge `e = {u, v}`:
`ν(Ω_e(μ)) ≤ 2 / (deg(u) + deg(v) + 1)`. -/
theorem akltEdgeBondOp_subspaceSpectralGap_le_isotropic
    (G' : SimpleGraph V) [DecidableRel G'.Adj] (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    {e : E(hypergraphOfSimpleGraph G')} {u v : V} (huv : G'.Adj u v) (he : e.1 = {u, v}) :
    subspaceSpectralGap (1 - akltEdgeProj G' e) (akltEdgeBondOp G' μ e) ≤
      2 / ((G'.degree u + G'.degree v : ℝ) + 1) := by
  rw [akltEdgeBondOp_subspaceSpectralGap G' μ huv he]
  exact subspaceSpectralGap_bondVerificationOp_le_isotropic (one_le_degree_add_of_adj huv) μ

private lemma inner_single_bondMaxSpinProj_single (d₁ d₂ : ℕ)
    (q p : Fin (d₁ + 1) × Fin (d₂ + 1)) :
    inner ℂ (EuclideanSpace.single q (1 : ℂ))
      (bondMaxSpinProj d₁ d₂ (EuclideanSpace.single p (1 : ℂ))) =
      if h : p.1.1 + p.2.1 = q.1.1 + q.2.1 then
        bondMaxSpinBasisVec d₁ d₂ ⟨q.1.1 + q.2.1, by omega⟩ p *
        bondMaxSpinBasisVec d₁ d₂ ⟨q.1.1 + q.2.1, by omega⟩ q
      else 0 := by
  rw [bondMaxSpinProj_def, sum_apply, inner_sum]
  have hterm : ∀ M : Fin (d₁ + d₂ + 1),
      inner ℂ (EuclideanSpace.single q (1 : ℂ))
        (rankOne ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ M)
          (EuclideanSpace.single p (1 : ℂ))) =
        bondMaxSpinBasisVec d₁ d₂ M q * bondMaxSpinBasisVec d₁ d₂ M p := fun M ↦ by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
    simp only [map_one, one_mul, bondMaxSpinBasisVec_apply]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  split_ifs with h
  · let M₀ : Fin (d₁ + d₂ + 1) := ⟨q.1.1 + q.2.1, by omega⟩
    rw [Finset.sum_eq_single M₀]
    · exact mul_comm _ _
    · intro M _ hMM₀
      have hne : q.1.1 + q.2.1 ≠ M.1 := fun heq ↦ hMM₀ (Fin.ext heq.symm)
      simp [bondMaxSpinBasisVec_apply, hne]
    · intro hM₀; exact absurd (Finset.mem_univ M₀) hM₀
  · refine Finset.sum_eq_zero fun M _ ↦ ?_
    simp only [bondMaxSpinBasisVec_apply]
    split_ifs with hq hp
    · exact absurd (hp.trans hq.symm) h
    · simp
    · simp
    · simp

/-- Explicit positive entry of `bondMaxSpinBasisVec`. -/
theorem bondMaxSpinBasisVec_pos {d₁ d₂ : ℕ} (M : Fin (d₁ + d₂ + 1))
    (p : Fin (d₁ + 1) × Fin (d₂ + 1)) (hp : p.1.1 + p.2.1 = M.1) :
    ∃ r : ℝ, 0 < r ∧ bondMaxSpinBasisVec d₁ d₂ M p = (r : ℂ) := by
  rw [bondMaxSpinBasisVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  have hp1 : p.1.1 ≤ d₁ := Nat.lt_succ_iff.mp p.1.2
  have hp2 : p.2.1 ≤ d₂ := Nat.lt_succ_iff.mp p.2.2
  have hM : M.1 ≤ d₁ + d₂ := Nat.lt_succ_iff.mp M.2
  have hpos : 0 < ((d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) /
      ((d₁ + d₂).choose M.1 : ℝ)).sqrt :=
    Real.sqrt_pos.mpr (div_pos
      (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hp1)) (Nat.cast_pos.mpr (Nat.choose_pos hp2)))
      (Nat.cast_pos.mpr (Nat.choose_pos hM)))
  exact ⟨_, hpos, rfl⟩

/-- Any two distinct edges sharing a vertex `u` have non-commuting AKLT edge projectors. -/
theorem akltEdgeProj_not_commute_of_adj (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] {u v w : V}
    (huv : G'.Adj u v) (huw : G'.Adj u w) (hvw : v ≠ w) :
    let e₁ : E(hypergraphOfSimpleGraph G') := ⟨{u, v}, ⟨u, v, huv, rfl⟩⟩
    let e₂ : E(hypergraphOfSimpleGraph G') := ⟨{u, w}, ⟨u, w, huw, rfl⟩⟩
    (akltHam G').proj e₁ * (akltHam G').proj e₂ ≠
      (akltHam G').proj e₂ * (akltHam G').proj e₁ := by
  classical
  have hunv : u ≠ v := G'.ne_of_adj huv
  have hunw : u ≠ w := G'.ne_of_adj huw
  let e₁ : E(hypergraphOfSimpleGraph G') := ⟨{u, v}, ⟨u, v, huv, rfl⟩⟩
  let e₂ : E(hypergraphOfSimpleGraph G') := ⟨{u, w}, ⟨u, w, huw, rfl⟩⟩
  set d_u := G'.degree u
  set d_v := G'.degree v
  set d_w := G'.degree w
  have hdu2 : 2 ≤ d_u := by
    dsimp [d_u]; rw [← G'.card_neighborFinset_eq_degree]
    have hsub : ({v, w} : Finset V) ⊆ G'.neighborFinset u := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxv | hxw
      · rw [hxv]; exact (G'.mem_neighborFinset u v).mpr huv
      · rw [hxw]; exact (G'.mem_neighborFinset u w).mpr huw
    exact (Finset.card_pair hvw).symm.trans_le (Finset.card_le_card hsub)
  have hdv1 : 1 ≤ d_v := by
    dsimp [d_v]; rw [← G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr huv.symm⟩
  have hdw1 : 1 ≤ d_w := by
    dsimp [d_w]; rw [← G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset w u).mpr huw.symm⟩
  let fu0 : Fin (d_u + 1) := ⟨0, Nat.succ_pos _⟩
  let fu1 : Fin (d_u + 1) := ⟨1, by omega⟩
  let fvPred : Fin (d_v + 1) := ⟨d_v - 1, by omega⟩
  let fvTop : Fin (d_v + 1) := ⟨d_v, Nat.lt_succ_self _⟩
  let fw0 : Fin (d_w + 1) := ⟨0, Nat.succ_pos _⟩
  let fw1 : Fin (d_w + 1) := ⟨1, by omega⟩
  have hfu10 : fu1 ≠ fu0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [fu1, fu0] at hv; omega
  have hfw10 : fw1 ≠ fw0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [fw1, fw0] at hv; omega
  let c₀ : GraphSpinConfig G' := Function.update (fun _ ↦ ⟨0, Nat.succ_pos _⟩) v fvTop
  have hc₀_u : c₀ u = fu0 := by
    dsimp only [c₀]; rw [Function.update_of_ne hunv]
  have hc₀_v : c₀ v = fvTop := Function.update_self _ _ _
  have hc₀_w : c₀ w = fw0 := by
    dsimp only [c₀]; rw [Function.update_of_ne hvw.symm]
  let c₁ : GraphSpinConfig G' := Function.update (Function.update c₀ u fu1) v fvPred
  let c₂ : GraphSpinConfig G' := Function.update (Function.update c₁ u fu0) w fw1
  have hc₁_u : c₁ u = fu1 := by
    dsimp only [c₁]; rw [Function.update_of_ne hunv, Function.update_self]
  have hc₁_v : c₁ v = fvPred := by dsimp only [c₁]; rw [Function.update_self]
  have hc₁_w : c₁ w = fw0 := by
    dsimp only [c₁]; rw [Function.update_of_ne hvw.symm, Function.update_of_ne hunw.symm, hc₀_w]
  have hc₂_u : c₂ u = fu0 := by
    dsimp only [c₂]; rw [Function.update_of_ne hunw, Function.update_self]
  have hc₂_w : c₂ w = fw1 := by dsimp only [c₂]; rw [Function.update_self]
  let ψ₀ : GraphSpinSpace G' := EuclideanSpace.single c₀ (1 : ℂ)
  have hψ₀_apply : ∀ c : GraphSpinConfig G', ψ₀ c = if c = c₀ then 1 else 0 := fun c ↦ by
    dsimp [ψ₀]; exact Pi.single_apply _ _ _
  let P₁ := akltEdgeProj G' e₁
  let P₂ := akltEdgeProj G' e₂
  have hP₁_def : P₁ = liftBondOp G' u v hunv (bondMaxSpinProj d_u d_v) :=
    akltEdgeProj_eq_liftBondOp G' huv rfl
  have hP₂_def : P₂ = liftBondOp G' u w hunw (bondMaxSpinProj d_u d_w) :=
    akltEdgeProj_eq_liftBondOp G' huw rfl
  have hP₂_fix : P₂ ψ₀ = ψ₀ := by
    ext c
    rw [hP₂_def, liftBondOp_apply_sum]
    have hterm : ∀ p : Fin (d_u + 1) × Fin (d_w + 1),
        inner ℂ (EuclideanSpace.single (c u, c w) (1 : ℂ))
            (bondMaxSpinProj d_u d_w (EuclideanSpace.single p (1 : ℂ))) *
          ψ₀ (Function.update (Function.update c u p.1) w p.2) =
          if p = (fu0, fw0) ∧ c = c₀ then 1 else 0 := fun p ↦ by
      rw [hψ₀_apply]
      by_cases hcond : Function.update (Function.update c u p.1) w p.2 = c₀
      · have hp1 : p.1 = fu0 := by
          have h := congrFun hcond u
          rwa [Function.update_of_ne hunw, Function.update_self, hc₀_u] at h
        have hp2 : p.2 = fw0 := by
          have h := congrFun hcond w
          rwa [Function.update_self, hc₀_w] at h
        have hp_eq : p = (fu0, fw0) := Prod.ext hp1 hp2
        simp only [hcond, ite_true, mul_one]
        rw [hp_eq, inner_single_bondMaxSpinProj_single]
        by_cases hsum : fu0.1 + fw0.1 = (c u).1 + (c w).1
        · have hcu0 : (c u).1 = 0 := by dsimp [fu0, fw0] at hsum; omega
          have hcw0 : (c w).1 = 0 := by dsimp [fu0, fw0] at hsum; omega
          have hcu : c u = fu0 := Fin.ext hcu0
          have hcw : c w = fw0 := Fin.ext hcw0
          have hc_eq : c = c₀ := by
            funext x
            by_cases hxw : x = w
            · subst hxw; rw [hcw, hc₀_w]
            · by_cases hxu : x = u
              · subst hxu; rw [hcu, hc₀_u]
              · have h := congrFun hcond x
                rwa [Function.update_of_ne hxw, Function.update_of_ne hxu] at h
          subst hc_eq
          have hsum₀ : fu0.1 + fw0.1 = (c₀ u).1 + (c₀ w).1 := by simp [hc₀_u, hc₀_w]
          rw [dite_eq_left hsum₀, ite_eq_left ⟨rfl, rfl⟩]
          simp [hc₀_u, hc₀_w, fu0, fw0, bondMaxSpinBasisVec_apply]
        · have hne_c : c ≠ c₀ := by
            intro hceq; subst hceq; apply hsum; simp [hc₀_u, hc₀_w]
          rw [dite_eq_right hsum, ite_eq_right (by simp [hne_c])]
      · simp only [hcond, ite_false, mul_zero]
        have hfalse : ¬ (p = (fu0, fw0) ∧ c = c₀) := by
          rintro ⟨hp_eq, hc_eq⟩
          apply hcond; subst hc_eq; rw [hp_eq]
          funext x
          by_cases hxw : x = w
          · subst hxw; rw [Function.update_self, hc₀_w]
          · by_cases hxu : x = u
            · subst hxu; rw [Function.update_of_ne hunw, Function.update_self, hc₀_u]
            · rw [Function.update_of_ne hxw, Function.update_of_ne hxu]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
    simp_rw [hterm]
    by_cases hc : c = c₀
    · subst hc
      rw [Finset.sum_eq_single (fu0, fw0), hψ₀_apply]
      · simp
      · intro p _ hp; simp [hp]
      · intro hp; exact absurd (Finset.mem_univ (fu0, fw0)) hp
    · rw [Finset.sum_eq_zero, hψ₀_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      intro p _; simp [hc]
  have hP₁P₂_c₂ : (P₁ * P₂) ψ₀ c₂ = 0 := by
    change P₁ (P₂ ψ₀) c₂ = 0
    rw [hP₂_fix, hP₁_def, liftBondOp_apply_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hupd_w : Function.update (Function.update c₂ u p.1) v p.2 w = fw1 := by
      rw [Function.update_of_ne hvw.symm, Function.update_of_ne hunw.symm, hc₂_w]
    have hne : Function.update (Function.update c₂ u p.1) v p.2 ≠ c₀ := fun heq ↦ by
      have hw_eq := congrFun heq w
      rw [hupd_w, hc₀_w] at hw_eq
      exact hfw10 hw_eq
    rw [hψ₀_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  have hP₁_c₁ : ∃ r : ℝ, 0 < r ∧ P₁ ψ₀ c₁ = (r : ℂ) := by
    rw [hP₁_def, liftBondOp_apply_sum]
    have hterm_zero : ∀ p : Fin (d_u + 1) × Fin (d_v + 1), p ≠ (fu0, fvTop) →
        inner ℂ (EuclideanSpace.single (c₁ u, c₁ v) (1 : ℂ))
            (bondMaxSpinProj d_u d_v (EuclideanSpace.single p (1 : ℂ))) *
          ψ₀ (Function.update (Function.update c₁ u p.1) v p.2) = 0 := by
      intro p hp
      have hne : Function.update (Function.update c₁ u p.1) v p.2 ≠ c₀ := by
        intro heq
        apply hp; refine Prod.ext ?_ ?_
        · have hu_eq := congrFun heq u
          rwa [Function.update_of_ne hunv, Function.update_self, hc₀_u] at hu_eq
        · have hv_eq := congrFun heq v
          rwa [Function.update_self, hc₀_v] at hv_eq
      rw [hψ₀_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    rw [Finset.sum_eq_single (fu0, fvTop) (fun p _ hp ↦ hterm_zero p hp)
      (fun hp ↦ absurd (Finset.mem_univ (fu0, fvTop)) hp)]
    have hupd_eq : Function.update (Function.update c₁ u fu0) v fvTop = c₀ := by
      funext x
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self, hc₀_v]
      · by_cases hxu : x = u
        · subst hxu; rw [Function.update_of_ne hunv, Function.update_self, hc₀_u]
        · rw [Function.update_of_ne hxv, Function.update_of_ne hxu]
          dsimp only [c₁]
          rw [Function.update_of_ne hxv, Function.update_of_ne hxu]
    rw [hupd_eq, hψ₀_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
      hc₁_u, hc₁_v, inner_single_bondMaxSpinProj_single]
    have hsum : fu0.1 + fvTop.1 = fu1.1 + fvPred.1 := by
      dsimp [fu0, fvTop, fu1, fvPred]; omega
    dsimp only
    rw [dite_eq_left hsum]
    obtain ⟨r₁, hr₁_pos, hr₁_eq⟩ :=
      bondMaxSpinBasisVec_pos ⟨fu1.1 + fvPred.1, by omega⟩ (fu0, fvTop) hsum
    obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ :=
      bondMaxSpinBasisVec_pos ⟨fu1.1 + fvPred.1, by omega⟩ (fu1, fvPred) rfl
    rw [hr₁_eq, hr₂_eq]
    exact ⟨r₁ * r₂, mul_pos hr₁_pos hr₂_pos, by push_cast; ring⟩
  have hP₂P₁_c₂ : (P₂ * P₁) ψ₀ c₂ ≠ 0 := by
    change P₂ (P₁ ψ₀) c₂ ≠ 0
    rw [hP₂_def, liftBondOp_apply_sum]
    have hterm_zero : ∀ q : Fin (d_u + 1) × Fin (d_w + 1), q ≠ (fu1, fw0) →
        inner ℂ (EuclideanSpace.single (c₂ u, c₂ w) (1 : ℂ))
            (bondMaxSpinProj d_u d_w (EuclideanSpace.single q (1 : ℂ))) *
          P₁ ψ₀ (Function.update (Function.update c₂ u q.1) w q.2) = 0 := by
      intro q hq
      by_cases hqw : q.2 = fw0
      · have hqu : q.1 ≠ fu1 := fun h ↦ hq (Prod.ext h hqw)
        have hsum_ne : q.1.1 + q.2.1 ≠ (c₂ u).1 + (c₂ w).1 := by
          rw [hc₂_u, hc₂_w, hqw]; dsimp [fu0, fw0, fw1, fu1] at hqu ⊢
          intro heq; apply hqu; ext; omega
        rw [inner_single_bondMaxSpinProj_single, dite_eq_right_iff.mpr fun h ↦ absurd h hsum_ne,
          zero_mul]
      · have hP₁_zero : P₁ ψ₀ (Function.update (Function.update c₂ u q.1) w q.2) = 0 := by
          rw [hP₁_def, liftBondOp_apply_sum]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hupd_w :
              Function.update (Function.update
                (Function.update (Function.update c₂ u q.1) w q.2) u p.1) v p.2 w = q.2 := by
            rw [Function.update_of_ne hvw.symm, Function.update_of_ne hunw.symm,
              Function.update_self]
          have hne : Function.update (Function.update
              (Function.update (Function.update c₂ u q.1) w q.2) u p.1) v p.2 ≠ c₀ := fun heq ↦ by
            have hw_eq := congrFun heq w
            rw [hupd_w, hc₀_w] at hw_eq
            exact hqw hw_eq
          rw [hψ₀_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
        rw [hP₁_zero, mul_zero]
    rw [Finset.sum_eq_single (fu1, fw0) (fun q _ hq ↦ hterm_zero q hq)
      (fun hq ↦ absurd (Finset.mem_univ (fu1, fw0)) hq)]
    have hupd_c₁ : Function.update (Function.update c₂ u fu1) w fw0 = c₁ := by
      funext x
      by_cases hxw : x = w
      · subst hxw; rw [Function.update_self, hc₁_w]
      · by_cases hxu : x = u
        · subst hxu; rw [Function.update_of_ne hunw, Function.update_self, hc₁_u]
        · rw [Function.update_of_ne hxw, Function.update_of_ne hxu]
          dsimp only [c₂]
          rw [Function.update_of_ne hxw, Function.update_of_ne hxu]
    rw [hupd_c₁, hc₂_u, hc₂_w, inner_single_bondMaxSpinProj_single]
    have hsum : fu1.1 + fw0.1 = fu0.1 + fw1.1 := rfl
    dsimp only
    rw [dite_eq_left hsum]
    obtain ⟨r₁, hr₁_pos, hr₁_eq⟩ :=
      bondMaxSpinBasisVec_pos ⟨fu0.1 + fw1.1, by omega⟩ (fu1, fw0) hsum
    obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ :=
      bondMaxSpinBasisVec_pos ⟨fu0.1 + fw1.1, by omega⟩ (fu0, fw1) rfl
    obtain ⟨r₃, hr₃_pos, hr₃_eq⟩ := hP₁_c₁
    rw [hr₁_eq, hr₂_eq, hr₃_eq]
    have hprod_pos : 0 < r₁ * r₂ * r₃ := mul_pos (mul_pos hr₁_pos hr₂_pos) hr₃_pos
    exact_mod_cast (by exact hprod_pos.ne' : r₁ * r₂ * r₃ ≠ 0)
  exact fun heq ↦ hP₂P₁_c₂ <| by
    simp only [akltHam_proj] at heq
    have h1 := congrArg (fun T : GraphSpinSpace G' →L[ℂ] GraphSpinSpace G' ↦ T ψ₀ c₂) heq
    change (P₁ * P₂) ψ₀ c₂ = (P₂ * P₁) ψ₀ c₂ at h1
    rwa [hP₁P₂_c₂, eq_comm] at h1

end AKLTGroundState

end Papers.arxiv_2206_15292
