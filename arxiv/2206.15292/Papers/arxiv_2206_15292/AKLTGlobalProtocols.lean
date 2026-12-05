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

public import Papers.arxiv_2206_15292.AKLTGraphProtocol
public import Papers.arxiv_2206_15292.MainTheorems
public import Papers.arxiv_2206_15292.ColoringProtocol

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Global AKLT Verification Protocols and Sample-Complexity Bounds

This module formalizes the global multi-site AKLT verification bounds in Section 5 of Zhu, Li,
and Chen (`arXiv:2206.15292v1`) under standard Lean axioms:

- monotonicity and center-symmetrization stability of `IsSphericalDesign`;
- doubled edge spins `2 S_e = deg(u) + deg(v)` and maximum spin `2 S_E = max_{e ∈ E} (2 S_e)`
  satisfying `2 S_E ≤ 2 Δ(G')` (`S_E ≤ Δ(G')`);
- non-triviality of `akltHam`, strict positivity of its non-commutation index when `2 ≤ Δ(G')`,
  upper bound `g(H_G) ≤ 2 S_E - 2 ≤ 2 Δ(G') - 2`, unconditional spectral-gap upper bound
  `γ(H_G) ≤ 2 Δ(G') - 1` when `1 ≤ Δ(G')`, and exact minimum bond spectral gap
  `ν_E = 2 / (2 S_E + 1)` for `(2 S_E)`-designs;
- matching-protocol bounds (Eqs. (69)–(70)) giving
  `ν(Ω(μ, M)) ≥ γ / (24 Δ(G')⁴)` and `N ≤ ⌈24 Δ(G')⁴ ln(δ⁻¹) / (γ ε)⌉` for all `1 ≤ Δ(G')`;
- edge-coloring bounds (Eqs. (71)–(72)) giving
  `ν(Ω(μ, M, p)) ≥ 4 γ / (n Δ(G')(2 Δ(G') + 1)) ≥ 2 γ / n³` and
  `N ≤ ⌈n³ ln(δ⁻¹) / (2 γ ε)⌉`;
- existential realizations via optimal edge colorings (`chromaticIndex ≤ Δ(G') + 1`), plus a joint
  intended-domain non-vacuity witness on the triangle graph `K_3`.

## Main declarations

- `IsSphericalDesign.mono`, `IsSphericalDesign.symmetrize`: design degree monotonicity and
  center-symmetrization invariance.
- `akltTwoEdgeSpin`, `akltMaxTwoEdgeSpin`, `akltTwoEdgeSpin_le_two_mul_maxDegree`,
  `akltMaxTwoEdgeSpin_le_two_mul_maxDegree`, `nonempty_edge_of_one_le_maxDegree`: edge spins
  `2 S_e` and `2 S_E`.
- `akltHam_groundProjector_ne_one`, `one_le_akltHam_nonCommuteIndex`, `aklt_nonCommuteIndex_le`,
  `akltHam_spectralGap_le`, `aklt_minBondSpectralGap_le`, `aklt_minBondSpectralGap_eq`:
  Hamiltonian spectral and non-commutation properties and optimal bond spectral gap
  `2 / (2 S_E + 1)`.
- `aklt_matchingVerificationOp_spectralGap_ge`, `aklt_matchingVerificationOp_spectralGap_eq69`,
  `aklt_exists_matchingVerificationOp_spectralGap_eq69`: matching-protocol AKLT bounds (Eqs.
  (69)–(70)).
- `aklt_coloringVerificationOp_spectralGap_eq71`,
  `aklt_exists_coloringVerificationOp_spectralGap_eq71`: edge-coloring AKLT bounds (Eqs.
  (71)–(72)).
- `aklt_triangle_nonvacuity_witness`: joint non-vacuity witness on `K_3`.

## Source correspondence

- `\label{sec:AKLT}`, `\label{eq:SpectralGapAKLT}` (`EVGS.tex:1031`,
  `1127-1153`): `akltTwoEdgeSpin`, `akltMaxTwoEdgeSpin`, `aklt_nonCommuteIndex_le`,
  `akltHam_spectralGap_le`, `aklt_minBondSpectralGap_eq`,
  `aklt_matchingVerificationOp_spectralGap_eq69`,
  `aklt_exists_matchingVerificationOp_spectralGap_eq69`,
  `aklt_coloringVerificationOp_spectralGap_eq71`,
  `aklt_exists_coloringVerificationOp_spectralGap_eq71`.

## Formalization Notes

At `EVGS.tex:1128`, the derivation writes `g = 2 S_E - 2` for general-graph AKLT Hamiltonians,
whereas non-regular graphs satisfy the inequality `g ≤ 2 S_E - 2` (`aklt_nonCommuteIndex_le`).
In addition, `EVGS.tex:1128` applies the linearized `γ / (6 m g²)` Theorem 1 bound (whose general
form requires `γ ≤ g²`; see `MainTheorems.lean`). For the AKLT Hamiltonian itself,
`akltHam_spectralGap_le` proves `γ(H_G) ≤ 2 Δ(G') - 1` whenever `1 ≤ Δ(G')` (yielding
`γ(H_G) ≤ (2 Δ(G') - 2)²` for `2 ≤ Δ(G')` and `γ(H_G) ≤ 1` for `Δ(G') = 1`), so the global AKLT
matching bounds Eqs. (69)–(70) (`aklt_matchingVerificationOp_spectralGap_eq69`,
`aklt_exists_matchingVerificationOp_spectralGap_eq69`) hold unconditionally for all `1 ≤ Δ(G')`.
-/

public section

open MeasureTheory ProbabilityTheory Complex InnerProductSpace
open scoped ENNReal BigOperators Finset Hypergraph

namespace Papers.arxiv_2206_15292

section DesignHelpers

/-- Monotonicity of spherical `t`-designs: every `t₂`-design is also a `t₁`-design for
`t₁ ≤ t₂`. -/
theorem IsSphericalDesign.mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {μ : Measure Sphere3}
    (hdes : IsSphericalDesign t₂ μ) : IsSphericalDesign t₁ μ :=
  (isSphericalDesign_iff t₁ μ).mpr fun p hp ↦ (isSphericalDesign_iff t₂ μ).mp hdes p (hp.trans ht)

private lemma continuous_eval_sphere3 (p : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun r : Sphere3 ↦ MvPolynomial.eval (fun i ↦ r.1 i) p) := by
  have hmon : ∀ (d : Fin 3 →₀ ℕ) (c : ℝ),
      Continuous (fun r : Sphere3 ↦
        MvPolynomial.eval (fun i ↦ r.1 i) (MvPolynomial.monomial d c)) := fun d c ↦ by
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hc : ∀ i : Fin 3, Continuous (fun r : Sphere3 ↦ r.1 i) :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    fun_prop
  have hsum : (fun r : Sphere3 ↦ MvPolynomial.eval (fun i ↦ r.1 i) p) =
      fun r : Sphere3 ↦ ∑ d ∈ p.support,
        MvPolynomial.eval (fun i ↦ r.1 i) (MvPolynomial.monomial d (p.coeff d)) := by
    funext r
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hsum]
  fun_prop

/-- Center-symmetrizing a spherical `t`-design yields a spherical `t`-design. -/
theorem IsSphericalDesign.symmetrize {t : ℕ} {μ : Measure Sphere3} [IsFiniteMeasure μ]
    (hdes : IsSphericalDesign t μ) : IsSphericalDesign t (symmetrizeSphereMeasure μ) := by
  rw [isSphericalDesign_iff]
  intro p hp
  let q : MvPolynomial (Fin 3) ℝ :=
    ∑ d ∈ p.support, MvPolynomial.monomial d ((-1 : ℝ) ^ (d.sum fun _ n ↦ n) * p.coeff d)
  have hq_deg : q.totalDegree ≤ t := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun d hd ↦ ?_)
    have h1 : (MvPolynomial.monomial d
        ((-1 : ℝ) ^ (d.sum fun _ n ↦ n) * p.coeff d)).totalDegree ≤ d.sum fun _ n ↦ n :=
      MvPolynomial.totalDegree_monomial_le d _
    exact h1.trans ((MvPolynomial.le_totalDegree hd).trans hp)
  have heval_neg : ∀ r : Sphere3,
      MvPolynomial.eval (fun i ↦ (-r).1 i) p = MvPolynomial.eval (fun i ↦ r.1 i) q := by
    intro r
    conv_lhs => rw [p.as_sum, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hcoord : ∀ i : Fin 3, (-r).1 i = (-1 : ℝ) * r.1 i := fun i ↦ by
      change -(r.1 i) = _; ring
    simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    ring
  have h_iso_sym : isotropicSphereMeasure.map (-·) = isotropicSphereMeasure := by
    have hfun : Subtype.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))
        (fun x hx ↦ by simpa using hx) = (fun x : Sphere3 ↦ -x) := by ext x i; rfl
    rw [← hfun]
    exact LinearIsometryEquiv.map_uniformSphereMeasure _
  have h_iso_neg : (∫ r, MvPolynomial.eval (fun i ↦ (-r).1 i) p ∂isotropicSphereMeasure) =
      ∫ r, MvPolynomial.eval (fun i ↦ r.1 i) p ∂isotropicSphereMeasure := by
    conv_rhs => rw [← h_iso_sym]
    exact (integral_map continuous_neg.measurable.aemeasurable
      (continuous_eval_sphere3 p).aestronglyMeasurable).symm
  rw [integral_symmetrizeSphereMeasure μ (continuous_eval_sphere3 p)]
  have h1 := (isSphericalDesign_iff t μ).mp hdes p hp
  have h2 : (∫ r, MvPolynomial.eval (fun i ↦ (-r).1 i) p ∂μ) =
      ∫ r, MvPolynomial.eval (fun i ↦ r.1 i) p ∂isotropicSphereMeasure := by
    simp_rw [heval_neg]
    rw [(isSphericalDesign_iff t μ).mp hdes q hq_deg]
    simp_rw [← heval_neg]
    exact h_iso_neg
  rw [h1, h2]
  ring

end DesignHelpers

private lemma exists_vizing_matchingCover {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] :
    let G := hypergraphOfSimpleGraph G'
    ∃ M : Fin G.chromaticIndex → Set (Set V),
      G.chromaticIndex ≤ G'.maxDegree + 1 ∧
      IsHypergraphMatchingCover G G.chromaticIndex M ∧
      Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂) := by
  let G := hypergraphOfSimpleGraph G'
  obtain ⟨M, hM, hdisj⟩ :=
    exists_pairwiseDisjoint_matchingCover_chromaticIndex G (Set.toFinite E(G))
  exact ⟨M, (vizing_chromaticIndex_bounds G').2, hM, hdisj⟩

section AKLTGlobalProtocols

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma exists_endpoints_of_hypergraphEdge {G' : SimpleGraph V}
    (e : E(hypergraphOfSimpleGraph G')) : ∃ u v : V, G'.Adj u v ∧ e.1 = {u, v} :=
  e.2

/-- Doubled total edge spin `2 S_e = deg(u) + deg(v)` on edge `e = {u, v}` of
`hypergraphOfSimpleGraph G'` (`EVGS.tex:1031`). -/
noncomputable def akltTwoEdgeSpin (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (e : E(hypergraphOfSimpleGraph G')) : ℕ :=
  let u := Classical.choose (exists_endpoints_of_hypergraphEdge e)
  let v := Classical.choose (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  G'.degree u + G'.degree v

/-- Unfolding `akltTwoEdgeSpin G' e` along any oriented representative `(u, v)` of `e`. -/
theorem akltTwoEdgeSpin_eq (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {e : E(hypergraphOfSimpleGraph G')} {u v : V} (huv : G'.Adj u v) (he : e.1 = {u, v}) :
    akltTwoEdgeSpin G' e = G'.degree u + G'.degree v := by
  dsimp only [akltTwoEdgeSpin]
  set u₀ := Classical.choose (exists_endpoints_of_hypergraphEdge e)
  set v₀ := Classical.choose (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  have h₀ := Classical.choose_spec (Classical.choose_spec (exists_endpoints_of_hypergraphEdge e))
  have hpair : ({u₀, v₀} : Set V) = {u, v} := h₀.2.symm.trans he
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

/-- Every edge of a simple graph has `1 ≤ akltTwoEdgeSpin G' e`. -/
theorem one_le_akltTwoEdgeSpin (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (e : E(hypergraphOfSimpleGraph G')) : 1 ≤ akltTwoEdgeSpin G' e := by
  obtain ⟨u, v, huv, he⟩ := exists_endpoints_of_hypergraphEdge e
  rw [akltTwoEdgeSpin_eq G' huv he]
  have hpos : 0 < G'.degree u := by
    rw [← G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr huv⟩
  omega

/-- Every edge of a simple graph satisfies `2 S_e ≤ 2 Δ(G')`. -/
theorem akltTwoEdgeSpin_le_two_mul_maxDegree (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (e : E(hypergraphOfSimpleGraph G')) : akltTwoEdgeSpin G' e ≤ 2 * G'.maxDegree := by
  obtain ⟨u, v, huv, he⟩ := exists_endpoints_of_hypergraphEdge e
  rw [akltTwoEdgeSpin_eq G' huv he]
  have hu := G'.degree_le_maxDegree u
  have hv := G'.degree_le_maxDegree v
  omega

/-- Doubled maximum edge spin `2 S_E = max_{e ∈ E} (2 S_e)` (`EVGS.tex:1031`). -/
noncomputable def akltMaxTwoEdgeSpin (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] : ℕ :=
  Finset.univ.sup (akltTwoEdgeSpin G')

lemma akltMaxTwoEdgeSpin_def (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] :
    akltMaxTwoEdgeSpin G' = Finset.univ.sup (akltTwoEdgeSpin G') := by rfl

/-- Every edge satisfies `akltTwoEdgeSpin G' e ≤ akltMaxTwoEdgeSpin G'`. -/
theorem akltTwoEdgeSpin_le_akltMaxTwoEdgeSpin (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (e : E(hypergraphOfSimpleGraph G')) :
    akltTwoEdgeSpin G' e ≤ akltMaxTwoEdgeSpin G' :=
  Finset.le_sup (Finset.mem_univ e)

/-- `2 S_E ≤ 2 Δ(G')`, i.e., `S_E ≤ Δ(G')` (`EVGS.tex:1031`). -/
theorem akltMaxTwoEdgeSpin_le_two_mul_maxDegree (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] :
    akltMaxTwoEdgeSpin G' ≤ 2 * G'.maxDegree :=
  Finset.sup_le fun e _ ↦ akltTwoEdgeSpin_le_two_mul_maxDegree G' e

/-- On a graph with at least one edge, some edge attains
`akltTwoEdgeSpin G' e = akltMaxTwoEdgeSpin G'`. -/
theorem exists_edge_akltTwoEdgeSpin_eq_max (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] [Nonempty E(hypergraphOfSimpleGraph G')] :
    ∃ e : E(hypergraphOfSimpleGraph G'), akltTwoEdgeSpin G' e = akltMaxTwoEdgeSpin G' := by
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset E(hypergraphOfSimpleGraph G'))
    Finset.univ_nonempty (akltTwoEdgeSpin G')
  exact ⟨e, he.symm⟩

private lemma exists_maximal_degree_vertex_of_pos (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (hΔ : 1 ≤ G'.maxDegree) : ∃ u : V, G'.degree u = G'.maxDegree := by
  have hV_ne : Nonempty V := by
    by_contra hempty
    have h0 : G'.maxDegree = 0 := G'.maxDegree_eq_zero_iff.mpr (by
      ext x; exact False.elim (hempty ⟨x⟩))
    omega
  exact G'.exists_maximal_degree_vertex.imp fun _ h ↦ h.symm

/-- Any simple graph with `1 ≤ G'.maxDegree` has at least one edge in
`hypergraphOfSimpleGraph G'`. -/
theorem nonempty_edge_of_one_le_maxDegree (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (hΔ : 1 ≤ G'.maxDegree) : Nonempty E(hypergraphOfSimpleGraph G') := by
  obtain ⟨u, hu⟩ := exists_maximal_degree_vertex_of_pos G' hΔ
  have hdeg_pos : 0 < G'.degree u := by omega
  rw [← G'.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
  obtain ⟨v, hv⟩ := hdeg_pos
  exact ⟨⟨{u, v}, ⟨u, v, (G'.mem_neighborFinset u v).mp hv, rfl⟩⟩⟩

private lemma three_le_akltMaxTwoEdgeSpin (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 2 ≤ G'.maxDegree) :
    3 ≤ akltMaxTwoEdgeSpin G' := by
  obtain ⟨u, hu⟩ := exists_maximal_degree_vertex_of_pos G' (by omega)
  have hdeg_pos : 0 < G'.degree u := by omega
  rw [← G'.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
  obtain ⟨v, hv⟩ := hdeg_pos
  have huv : G'.Adj u v := (G'.mem_neighborFinset u v).mp hv
  have hv_deg : 1 ≤ G'.degree v := by
    rw [← G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr huv.symm⟩
  let e : E(hypergraphOfSimpleGraph G') := ⟨{u, v}, ⟨u, v, huv, rfl⟩⟩
  have he : 3 ≤ akltTwoEdgeSpin G' e := by
    rw [akltTwoEdgeSpin_eq G' huv rfl]; omega
  exact he.trans (akltTwoEdgeSpin_le_akltMaxTwoEdgeSpin G' e)

variable [DecidableEq V]

/-- For every simple graph with at least one edge, the AKLT ground-state projector
`(akltHam G').groundProjector` is not the identity operator (`γ > 0`). -/
theorem akltHam_groundProjector_ne_one (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] [Nonempty E(hypergraphOfSimpleGraph G')] :
    (akltHam G').groundProjector ≠ 1 := by
  obtain ⟨e₀⟩ := ‹Nonempty E(hypergraphOfSimpleGraph G')›
  obtain ⟨u, v, huv, he⟩ := exists_endpoints_of_hypergraphEdge e₀
  intro h1
  have hP0 : akltEdgeProj G' e₀ = 0 := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    have hmem : ψ ∈ (akltHam G').groundSpace := by
      have h := (akltHam G').groundSpace.starProjection_apply_mem ψ
      change (akltHam G').groundProjector ψ ∈ (akltHam G').groundSpace at h
      rwa [h1, one_apply_eq_self] at h
    have hker : ψ ∈ ((akltHam G').proj e₀).ker := (Submodule.mem_iInf _).mp hmem e₀
    rw [akltHam_proj] at hker
    exact hker
  have hnorm0 : ‖akltEdgeProj G' e₀‖ = 0 := by rw [hP0, norm_zero]
  rw [akltEdgeProj_eq_liftBondOp G' huv he,
    liftBondOp_norm G' u v (G'.ne_of_adj huv)] at hnorm0
  have hbond0 : bondMaxSpinProj (G'.degree u) (G'.degree v) = 0 := norm_eq_zero.mp hnorm0
  apply bondLowSpinProj_ne_one (G'.degree u) (G'.degree v)
  rw [bondLowSpinProj_def, hbond0, sub_zero]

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

private lemma bondMaxSpinBasisVec_pos {d₁ d₂ : ℕ} (M : Fin (d₁ + d₂ + 1))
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

/-- Every simple graph with `2 ≤ G'.maxDegree` has non-commuting adjacent AKLT edge projectors,
so `1 ≤ (akltHam G').nonCommuteIndex`. -/
theorem one_le_akltHam_nonCommuteIndex (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 2 ≤ G'.maxDegree) :
    1 ≤ (akltHam G').nonCommuteIndex := by
  classical
  obtain ⟨u, hu⟩ := exists_maximal_degree_vertex_of_pos G' (by omega)
  have hcard_u : 2 ≤ #(G'.neighborFinset u) := by
    rw [G'.card_neighborFinset_eq_degree, hu]; exact hΔ
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 < #(G'.neighborFinset u))
  have huv : G'.Adj u v := (G'.mem_neighborFinset u v).mp hv
  have huw : G'.Adj u w := (G'.mem_neighborFinset u w).mp hw
  have hunv : u ≠ v := G'.ne_of_adj huv
  have hunw : u ≠ w := G'.ne_of_adj huw
  let e₁ : E(hypergraphOfSimpleGraph G') := ⟨{u, v}, ⟨u, v, huv, rfl⟩⟩
  let e₂ : E(hypergraphOfSimpleGraph G') := ⟨{u, w}, ⟨u, w, huw, rfl⟩⟩
  have he12 : e₁ ≠ e₂ := fun heq ↦ by
    have hset : ({u, v} : Set V) = {u, w} := congrArg Subtype.val heq
    have hvmem : v ∈ ({u, w} : Set V) := hset ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
    rcases hvmem with rfl | h
    · exact hunv rfl
    · exact hvw h
  set d_u := G'.degree u
  set d_v := G'.degree v
  set d_w := G'.degree w
  have hdu2 : 2 ≤ d_u := by dsimp [d_u]; omega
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
  have hnc : (akltHam G').proj e₁ * (akltHam G').proj e₂ ≠
      (akltHam G').proj e₂ * (akltHam G').proj e₁ := fun heq ↦ by
    apply hP₂P₁_c₂
    simp only [akltHam_proj] at heq
    have h1 := congrArg (fun T : GraphSpinSpace G' →L[ℂ] GraphSpinSpace G' ↦ T ψ₀ c₂) heq
    change (P₁ * P₂) ψ₀ c₂ = (P₂ * P₁) ψ₀ c₂ at h1
    rwa [hP₁P₂_c₂, eq_comm] at h1
  rw [FrustrationFreeHam.nonCommuteIndex_def]
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ e₂))
  calc 1 = #({e₁} : Finset E(hypergraphOfSimpleGraph G')) := by simp
    _ ≤ _ := Finset.card_le_card fun j hj ↦ by
      rw [Finset.mem_singleton.mp hj]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he12, hnc⟩

private noncomputable def akltAdjSet (G' : SimpleGraph V) [DecidableRel G'.Adj] (a b : V) :
    Finset E(hypergraphOfSimpleGraph G') := by
  classical
  exact ((G'.neighborFinset a).erase b).attach.image fun w ↦
    ⟨{a, w.1}, ⟨a, w.1, (G'.mem_neighborFinset a w.1).mp (Finset.mem_of_mem_erase w.2), rfl⟩⟩

private lemma card_akltAdjSet_le (G' : SimpleGraph V) [DecidableRel G'.Adj] {a b : V}
    (hab : G'.Adj a b) : #(akltAdjSet G' a b) ≤ G'.degree a - 1 := by
  classical
  calc #(akltAdjSet G' a b) ≤ #(((G'.neighborFinset a).erase b).attach) := Finset.card_image_le
    _ = #(G'.neighborFinset a) - 1 := by
      rw [Finset.card_attach, Finset.card_erase_of_mem ((G'.mem_neighborFinset a b).mpr hab)]
    _ = G'.degree a - 1 := by rw [G'.card_neighborFinset_eq_degree a]

private lemma mem_akltAdjSet_union_of_not_disjoint (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {e e' : E(hypergraphOfSimpleGraph G')} {u v : V} (he : e.1 = {u, v})
    (hne : e' ≠ e) (hndisj : ¬ Disjoint e'.1 e.1) :
    e' ∈ akltAdjSet G' u v ∪ akltAdjSet G' v u := by
  classical
  have hmem : ∀ {a b : V} (z : V), G'.Adj a z → z ≠ b → ({a, z} : Set V) = e'.1 →
      e' ∈ akltAdjSet G' a b := by
    intro a b z haz hzb hset
    refine Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr
      ⟨hzb, (G'.mem_neighborFinset a z).mpr haz⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext hset
  obtain ⟨w, hwe', hwe⟩ := Set.not_disjoint_iff.mp hndisj
  obtain ⟨x, y, hxy, he'_eq⟩ := exists_endpoints_of_hypergraphEdge e'
  rw [he] at hwe; rw [he'_eq] at hwe'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwe hwe'
  rw [Finset.mem_union]
  rcases hwe with rfl | rfl
  · left
    rcases hwe' with rfl | rfl
    · exact hmem y hxy (fun hy ↦ hne (Subtype.ext (by rw [he'_eq, he, hy]))) he'_eq.symm
    · exact hmem x hxy.symm (fun hx ↦ hne (Subtype.ext (by
        rw [he'_eq, he, hx, Set.pair_comm]))) (by rw [he'_eq, Set.pair_comm])
  · right
    rcases hwe' with rfl | rfl
    · exact hmem y hxy (fun hy ↦ hne (Subtype.ext (by
        rw [he'_eq, he, hy, Set.pair_comm]))) he'_eq.symm
    · exact hmem x hxy.symm (fun hx ↦ hne (Subtype.ext (by rw [he'_eq, he, hx])))
        (by rw [he'_eq, Set.pair_comm])

/-- For every finite simple graph `G'`, `(akltHam G').nonCommuteIndex ≤ akltMaxTwoEdgeSpin G' - 2 ≤
2 * G'.maxDegree - 2` (`EVGS.tex:1128`). -/
theorem aklt_nonCommuteIndex_le (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] :
    (akltHam G').nonCommuteIndex ≤ akltMaxTwoEdgeSpin G' - 2 ∧
      akltMaxTwoEdgeSpin G' - 2 ≤ 2 * G'.maxDegree - 2 := by
  classical
  have hle_twoSE : (akltHam G').nonCommuteIndex ≤ akltMaxTwoEdgeSpin G' - 2 := by
    rw [FrustrationFreeHam.nonCommuteIndex_def]
    refine Finset.sup_le fun e _ ↦ ?_
    obtain ⟨u, v, huv, he_eq⟩ := exists_endpoints_of_hypergraphEdge e
    have hdu : 1 ≤ G'.degree u := by
      rw [← G'.card_neighborFinset_eq_degree u]
      exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr huv⟩
    have hdv : 1 ≤ G'.degree v := by
      rw [← G'.card_neighborFinset_eq_degree v]
      exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr huv.symm⟩
    have hcard_union : #(akltAdjSet G' u v ∪ akltAdjSet G' v u) ≤ akltMaxTwoEdgeSpin G' - 2 := by
      have h1 := Nat.add_le_add (card_akltAdjSet_le G' huv) (card_akltAdjSet_le G' huv.symm)
      have he_eq' : akltTwoEdgeSpin G' e = G'.degree u + G'.degree v :=
        akltTwoEdgeSpin_eq G' huv he_eq
      have hle_max := akltTwoEdgeSpin_le_akltMaxTwoEdgeSpin G' e
      exact (Finset.card_union_le _ _).trans (by omega)
    refine (Finset.card_le_card fun e' he' ↦ ?_).trans hcard_union
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, akltHam_proj] at he'
    exact mem_akltAdjSet_union_of_not_disjoint G' he_eq he'.1 fun hd ↦
      he'.2 (akltEdgeProj_commute_of_disjoint G' hd).eq
  exact ⟨hle_twoSE, Nat.sub_le_sub_right (akltMaxTwoEdgeSpin_le_two_mul_maxDegree G') 2⟩

/-- Unconditional spectral-gap upper bound for the AKLT Hamiltonian on any finite simple graph
with `1 ≤ G'.maxDegree`: `(akltHam G').spectralGap ≤ 2 * (G'.maxDegree : ℝ) - 1`. -/
theorem akltHam_spectralGap_le (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 1 ≤ G'.maxDegree) :
    (akltHam G').spectralGap ≤ 2 * (G'.maxDegree : ℝ) - 1 := by
  classical
  obtain ⟨u, hu⟩ := exists_maximal_degree_vertex_of_pos G' hΔ
  have hdeg_pos : 0 < G'.degree u := by omega
  rw [← G'.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
  obtain ⟨v, hv⟩ := hdeg_pos
  have huv : G'.Adj u v := (G'.mem_neighborFinset u v).mp hv
  have hunv : u ≠ v := G'.ne_of_adj huv
  let e₀ : E(hypergraphOfSimpleGraph G') := ⟨{u, v}, ⟨u, v, huv, rfl⟩⟩
  have hground_ne : (akltHam G').groundSpace ≠ ⊥ := (akltHam G').nontrivial_groundSpace
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_ne⟩ := (Submodule.ne_bot_iff _).mp hground_ne
  have hc₀_ex : ∃ c₀ : GraphSpinConfig G', ψ₀ c₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ₀_ne (PiLp.ext h)
  obtain ⟨c₀, hc₀_nz⟩ := hc₀_ex
  set d_u := G'.degree u
  set d_v := G'.degree v
  let u0 : Fin (d_u + 1) := ⟨0, Nat.succ_pos _⟩
  let Oψ₀ : GraphSpinSpace G' := WithLp.toLp 2 fun c : GraphSpinConfig G' ↦
    if c u = u0 then ψ₀ (Function.update c u (c₀ u)) else 0
  let φ : GraphSpinSpace G' := akltEdgeProj G' e₀ Oψ₀
  have hφ_orth : φ ∈ (akltHam G').groundSpaceᗮ := by
    rw [Submodule.mem_orthogonal]
    intro ξ hξ
    have hker : akltEdgeProj G' e₀ ξ = 0 := by
      have h := (Submodule.mem_iInf _).mp hξ e₀
      rwa [akltHam_proj] at h
    have hadj : (akltEdgeProj G' e₀).adjoint = akltEdgeProj G' e₀ :=
      (akltEdgeProj_isOrthProj G' e₀).1.adjoint_eq
    calc
      inner ℂ ξ φ = inner ℂ ξ (akltEdgeProj G' e₀ Oψ₀) := rfl
      _ = inner ℂ ((akltEdgeProj G' e₀).adjoint ξ) Oψ₀ :=
        (ContinuousLinearMap.adjoint_inner_left (akltEdgeProj G' e₀) Oψ₀ ξ).symm
      _ = inner ℂ (akltEdgeProj G' e₀ ξ) Oψ₀ := by rw [hadj]
      _ = inner ℂ (0 : GraphSpinSpace G') Oψ₀ := by rw [hker]
      _ = 0 := inner_zero_left _
  let M₀ : Fin (d_u + d_v + 1) := ⟨(c₀ v).1, by have := (c₀ v).2; omega⟩
  let vM₀ : BondSpace d_u d_v := bondMaxSpinBasisVec d_u d_v M₀
  let χ : GraphSpinSpace G' := WithLp.toLp 2 fun c : GraphSpinConfig G' ↦
    if ∀ w : V, w ≠ u → w ≠ v → c w = c₀ w then vM₀ (c u, c v) else 0
  have hproj_v : bondMaxSpinProj d_u d_v vM₀ = inner ℂ vM₀ vM₀ • vM₀ := by
    rw [bondMaxSpinProj_def, sum_apply, Finset.sum_eq_single M₀]
    · rw [InnerProductSpace.rankOne_apply]
    · intro N _ hNM
      rw [InnerProductSpace.rankOne_apply]
      have h0 : inner ℂ (bondMaxSpinBasisVec d_u d_v N) vM₀ = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp only [vM₀, bondMaxSpinBasisVec_apply]
        split_ifs with h1 h2
        · exact absurd (Fin.ext (h1.symm.trans h2)) hNM
        · simp
        · simp
        · simp
      rw [h0, zero_smul]
    · intro hM₀; exact absurd (Finset.mem_univ M₀) hM₀
  have hPχ : akltEdgeProj G' e₀ χ = inner ℂ vM₀ vM₀ • χ := by
    rw [akltEdgeProj_eq_liftBondOp G' huv rfl]
    apply PiLp.ext; intro c
    rw [liftBondOp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → c w = c₀ w
    · have hslice : (WithLp.toLp 2 fun p : Fin (d_u + 1) × Fin (d_v + 1) ↦
          χ (Function.update (Function.update c u p.1) v p.2)) = vM₀ := by
        apply PiLp.ext; intro p
        have hrest_p : ∀ w : V, w ≠ u → w ≠ v →
            Function.update (Function.update c u p.1) v p.2 w = c₀ w := fun w hwu hwv ↦ by
          rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
          exact hrest w hwu hwv
        have hpu : Function.update (Function.update c u p.1) v p.2 u = p.1 := by
          rw [Function.update_of_ne hunv, Function.update_self]
        have hpv : Function.update (Function.update c u p.1) v p.2 v = p.2 :=
          Function.update_self _ _ _
        dsimp only [χ]
        rw [ite_eq_left hrest_p, hpu, hpv]
      have hχc : χ c = vM₀ (c u, c v) := by dsimp only [χ]; exact ite_eq_left hrest
      rw [hslice, hproj_v, PiLp.smul_apply, smul_eq_mul, hχc]
    · have hslice0 : (WithLp.toLp 2 fun p : Fin (d_u + 1) × Fin (d_v + 1) ↦
          χ (Function.update (Function.update c u p.1) v p.2)) = 0 := by
        apply PiLp.ext; intro p
        have hrest_not : ¬ ∀ w : V, w ≠ u → w ≠ v →
            Function.update (Function.update c u p.1) v p.2 w = c₀ w := fun h ↦
          hrest fun w hwu hwv ↦ by
            have hw := h w hwu hwv
            rwa [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
        dsimp only [χ]
        exact ite_eq_right hrest_not
      have hχc : χ c = 0 := by dsimp only [χ]; exact ite_eq_right hrest
      rw [hslice0, map_zero, PiLp.zero_apply, hχc, mul_zero]
  obtain ⟨r, hr_pos, hr_eq⟩ := bondMaxSpinBasisVec_pos M₀ (u0, c₀ v) (by simp [u0, M₀])
  let c₁ : GraphSpinConfig G' := Function.update c₀ u u0
  have hc₁_u : c₁ u = u0 := Function.update_self _ _ _
  have hc₁_v : c₁ v = c₀ v := by dsimp only [c₁]; rw [Function.update_of_ne hunv.symm]
  have hc₁_rest : ∀ w : V, w ≠ u → w ≠ v → c₁ w = c₀ w := fun w hwu _ ↦ by
    dsimp only [c₁]; rw [Function.update_of_ne hwu]
  have hinner_χ_O : inner ℂ χ Oψ₀ = (r : ℂ) * ψ₀ c₀ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single c₁]
    · have hχ_c1 : χ c₁ = (r : ℂ) := by
        dsimp only [χ]
        rw [ite_eq_left hc₁_rest, hc₁_u, hc₁_v]
        exact hr_eq
      have hupd_c1 : Function.update c₁ u (c₀ u) = c₀ := by
        funext w
        by_cases hwu : w = u
        · subst hwu; rw [Function.update_self]
        · rw [Function.update_of_ne hwu]; dsimp only [c₁]; rw [Function.update_of_ne hwu]
      have hO_c1 : Oψ₀ c₁ = ψ₀ c₀ := by
        dsimp only [Oψ₀]
        rw [ite_eq_left hc₁_u, hupd_c1]
      rw [hχ_c1, hO_c1, RCLike.inner_apply, Complex.conj_ofReal]
      ring
    · intro c _ hc_ne
      by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → c w = c₀ w
      · by_cases hcu : c u = u0
        · by_cases hsum : (c u).1 + (c v).1 = M₀.1
          · exfalso; apply hc_ne; funext w
            by_cases hwu : w = u
            · subst hwu; rw [hcu, hc₁_u]
            · by_cases hwv : w = v
              · rw [hwv]
                have hcu0 : (c u).1 = 0 := by rw [hcu]
                have hcv_eq : c v = c₀ v := Fin.ext (by dsimp [M₀] at hsum; omega)
                rw [hcv_eq, hc₁_v]
              · rw [hrest w hwu hwv, hc₁_rest w hwu hwv]
          · have hχ0 : χ c = 0 := by
              dsimp only [χ]
              rw [ite_eq_left hrest]; dsimp [vM₀]; rw [bondMaxSpinBasisVec_apply, ite_eq_right hsum]
            rw [hχ0, inner_zero_left]
        · have hO0 : Oψ₀ c = 0 := by dsimp only [Oψ₀]; exact ite_eq_right hcu
          rw [hO0, inner_zero_right]
      · have hχ0 : χ c = 0 := by dsimp only [χ]; exact ite_eq_right hrest
        rw [hχ0, inner_zero_left]
    · intro hc₁; exact absurd (Finset.mem_univ c₁) hc₁
  have hvM₀_ne : vM₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : BondSpace d_u d_v ↦ x (u0, c₀ v)) h
    change vM₀ (u0, c₀ v) = 0 at h0
    rw [hr_eq] at h0
    exact (by exact_mod_cast hr_pos.ne' : (r : ℂ) ≠ 0) h0
  have hvM₀_sq_pos : 0 < ‖vM₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvM₀_ne)
  have hinner_χ_φ : inner ℂ χ φ ≠ 0 := by
    have hadj : (akltEdgeProj G' e₀).adjoint = akltEdgeProj G' e₀ :=
      (akltEdgeProj_isOrthProj G' e₀).1.adjoint_eq
    have heq : inner ℂ χ φ = ((‖vM₀‖ ^ 2 : ℝ) : ℂ) * ((r : ℂ) * ψ₀ c₀) := by
      calc
        inner ℂ χ φ = inner ℂ χ (akltEdgeProj G' e₀ Oψ₀) := rfl
        _ = inner ℂ ((akltEdgeProj G' e₀).adjoint χ) Oψ₀ :=
          (ContinuousLinearMap.adjoint_inner_left (akltEdgeProj G' e₀) Oψ₀ χ).symm
        _ = inner ℂ (akltEdgeProj G' e₀ χ) Oψ₀ := by rw [hadj]
        _ = inner ℂ (inner ℂ vM₀ vM₀ • χ) Oψ₀ := by rw [hPχ]
        _ = starRingEnd ℂ (inner ℂ vM₀ vM₀) * inner ℂ χ Oψ₀ := inner_smul_left _ _ _
        _ = ((‖vM₀‖ ^ 2 : ℝ) : ℂ) * ((r : ℂ) * ψ₀ c₀) := by
          rw [inner_self_eq_norm_sq_to_K, hinner_χ_O]
          simp
    have h1 : ((‖vM₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hvM₀_sq_pos.ne'
    have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    rw [heq]
    exact mul_ne_zero h1 (mul_ne_zero h2 hc₀_nz)
  have hφ_ne : φ ≠ 0 := fun h ↦ hinner_χ_φ (by rw [h, inner_zero_right])
  let S : Finset E(hypergraphOfSimpleGraph G') :=
    insert e₀ (akltAdjSet G' u v ∪ akltAdjSet G' v u)
  have hcard_S : #S ≤ 2 * G'.maxDegree - 1 := by
    have h1 := (card_akltAdjSet_le G' huv).trans (Nat.sub_le_sub_right (G'.degree_le_maxDegree u) 1)
    have h2 :=
      (card_akltAdjSet_le G' huv.symm).trans (Nat.sub_le_sub_right (G'.degree_le_maxDegree v) 1)
    have h3 : #(akltAdjSet G' u v ∪ akltAdjSet G' v u) ≤
        #(akltAdjSet G' u v) + #(akltAdjSet G' v u) := Finset.card_union_le _ _
    have h4 : #S ≤ #(akltAdjSet G' u v ∪ akltAdjSet G' v u) + 1 := Finset.card_insert_le _ _
    omega
  have hproj_zero : ∀ {e : E(hypergraphOfSimpleGraph G')}, e ∉ S → akltEdgeProj G' e φ = 0 := by
    intro e heS
    have hdisj : Disjoint e.1 e₀.1 := by
      by_contra hndisj
      have hne : e ≠ e₀ := fun heq ↦ heS (heq ▸ Finset.mem_insert_self _ _)
      exact heS (Finset.mem_insert_of_mem (mem_akltAdjSet_union_of_not_disjoint G' rfl hne hndisj))
    have hO_zero : akltEdgeProj G' e Oψ₀ = 0 := by
      obtain ⟨x, y, hxy, he_eq⟩ := exists_endpoints_of_hypergraphEdge e
      have hxu : x ≠ u := fun h ↦ Set.disjoint_left.mp hdisj
        (by rw [he_eq, h]; exact Set.mem_insert u {y}) (Set.mem_insert u {v})
      have hyu : y ≠ u := fun h ↦ Set.disjoint_left.mp hdisj
        (by rw [he_eq, h]; exact Set.mem_insert_of_mem x rfl) (Set.mem_insert u {v})
      have hψ₀_e : akltEdgeProj G' e ψ₀ = 0 := by
        have hmem := (Submodule.mem_iInf _).mp hψ₀_mem e
        rwa [akltHam_proj] at hmem
      rw [akltEdgeProj_eq_liftBondOp G' hxy he_eq] at hψ₀_e ⊢
      apply PiLp.ext; intro c
      rw [liftBondOp_apply_sum, PiLp.zero_apply]
      by_cases hcu : c u = u0
      · let c' : GraphSpinConfig G' := Function.update c u (c₀ u)
        have hcx : c' x = c x := by dsimp only [c']; rw [Function.update_of_ne hxu]
        have hcy : c' y = c y := by dsimp only [c']; rw [Function.update_of_ne hyu]
        have hsum_c' : liftBondOp G' x y (G'.ne_of_adj hxy)
            (bondMaxSpinProj (G'.degree x) (G'.degree y)) ψ₀ c' = 0 := by
          rw [hψ₀_e, PiLp.zero_apply]
        rw [liftBondOp_apply_sum] at hsum_c'
        rw [← hsum_c']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hupd_u : Function.update (Function.update c x p.1) y p.2 u = u0 := by
          rw [Function.update_of_ne hyu.symm, Function.update_of_ne hxu.symm, hcu]
        have hupd_eq :
            Function.update (Function.update (Function.update c x p.1) y p.2) u (c₀ u) =
              Function.update (Function.update c' x p.1) y p.2 := by
          dsimp only [c']
          rw [Function.update_comm hyu, Function.update_comm hxu]
        have hO_term : Oψ₀ (Function.update (Function.update c x p.1) y p.2) =
            ψ₀ (Function.update (Function.update c' x p.1) y p.2) := by
          dsimp only [Oψ₀]
          rw [ite_eq_left hupd_u, hupd_eq]
        rw [hcx, hcy, hO_term]
      · refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hupd_u : Function.update (Function.update c x p.1) y p.2 u ≠ u0 := by
          rw [Function.update_of_ne hyu.symm, Function.update_of_ne hxu.symm]; exact hcu
        have hO_term : Oψ₀ (Function.update (Function.update c x p.1) y p.2) = 0 := by
          dsimp only [Oψ₀]; exact ite_eq_right hupd_u
        rw [hO_term, mul_zero]
    have hcomm := akltEdgeProj_commute_of_disjoint G' hdisj
    calc
      akltEdgeProj G' e φ = (akltEdgeProj G' e * akltEdgeProj G' e₀) Oψ₀ := rfl
      _ = (akltEdgeProj G' e₀ * akltEdgeProj G' e) Oψ₀ := by rw [hcomm.eq]
      _ = akltEdgeProj G' e₀ (akltEdgeProj G' e Oψ₀) := rfl
      _ = 0 := by rw [hO_zero, map_zero]
  have hre_le : Complex.re (inner ℂ φ ((akltHam G').op φ)) ≤
      (2 * (G'.maxDegree : ℝ) - 1) * ‖φ‖ ^ 2 := by
    rw [FrustrationFreeHam.op_def, sum_apply, inner_sum, Complex.re_sum]
    calc
      ∑ e : E(hypergraphOfSimpleGraph G'), Complex.re (inner ℂ φ ((akltHam G').proj e φ))
        = ∑ e ∈ S, Complex.re (inner ℂ φ ((akltHam G').proj e φ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro e _ heS
          rw [akltHam_proj, hproj_zero heS, inner_zero_right, Complex.zero_re]
      _ ≤ ∑ _e ∈ S, ‖φ‖ ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [akltHam_proj, ← (akltEdgeProj_isOrthProj G' e).norm_sq_eq_re_inner φ]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((akltEdgeProj_isOrthProj G' e).norm_apply_le φ) 2
      _ = (#S : ℝ) * ‖φ‖ ^ 2 := by simp
      _ ≤ (2 * (G'.maxDegree : ℝ) - 1) * ‖φ‖ ^ 2 := by
          have hS_real : (#S : ℝ) ≤ 2 * (G'.maxDegree : ℝ) - 1 := by
            have hcast : (#S : ℝ) ≤ ((2 * G'.maxDegree - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_S
            have hsub : ((2 * G'.maxDegree - 1 : ℕ) : ℝ) = 2 * (G'.maxDegree : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ 2 * G'.maxDegree), Nat.cast_mul]; norm_num
            exact hcast.trans_eq hsub
          exact mul_le_mul_of_nonneg_right hS_real (sq_nonneg _)
  have hgap_mul :
      (akltHam G').spectralGap * ‖φ‖ ^ 2 ≤ (2 * (G'.maxDegree : ℝ) - 1) * ‖φ‖ ^ 2 :=
    ((akltHam G').spectralGap_mul_norm_sq_le hφ_orth).trans hre_le
  exact le_of_mul_le_mul_right hgap_mul (sq_pos_of_pos (norm_pos_iff.mpr hφ_ne))

/-- Universal upper bound on the minimum AKLT bond spectral gap: for every probability measure
`μ` on `S²`, `minBondSpectralGap (hypergraphOfSimpleGraph G') (akltHam G') (akltEdgeBondOp G' μ) ≤
2 / (2 S_E + 1)`. -/
theorem aklt_minBondSpectralGap_le (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] [Nonempty E(hypergraphOfSimpleGraph G')]
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    minBondSpectralGap (hypergraphOfSimpleGraph G') (akltHam G') (akltEdgeBondOp G' μ) ≤
      2 / ((akltMaxTwoEdgeSpin G' : ℝ) + 1) := by
  obtain ⟨e, he⟩ := exists_edge_akltTwoEdgeSpin_eq_max G'
  obtain ⟨u, v, huv, he_eq⟩ := exists_endpoints_of_hypergraphEdge e
  have hle := minBondSpectralGap_le_bond (hypergraphOfSimpleGraph G')
    (akltHam G') (akltEdgeBondOp G' μ) e
  have hiso := akltEdgeBondOp_subspaceSpectralGap_le_isotropic G' μ huv he_eq
  have hdeg : ((G'.degree u + G'.degree v : ℝ) + 1) = (akltMaxTwoEdgeSpin G' : ℝ) + 1 := by
    have hnat : G'.degree u + G'.degree v = akltMaxTwoEdgeSpin G' := by
      rw [← akltTwoEdgeSpin_eq G' huv he_eq, he]
    exact_mod_cast congrArg (· + 1) hnat
  rw [hdeg, ← akltHam_proj G' e] at hiso
  exact hle.trans hiso

/-- Exact minimum AKLT bond spectral gap: when `symmetrizeSphereMeasure μ` is a spherical
`(2 S_E)`-design (`akltMaxTwoEdgeSpin G'`), `minBondSpectralGap = 2 / (2 S_E + 1)`. -/
theorem aklt_minBondSpectralGap_eq (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] [Nonempty E(hypergraphOfSimpleGraph G')]
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ)) :
    minBondSpectralGap (hypergraphOfSimpleGraph G') (akltHam G') (akltEdgeBondOp G' μ) =
      2 / ((akltMaxTwoEdgeSpin G' : ℝ) + 1) := by
  refine le_antisymm (aklt_minBondSpectralGap_le G' μ) ?_
  have hmaxβ : maxBondBeta (hypergraphOfSimpleGraph G') (akltHam G') (akltEdgeBondOp G' μ) ≤
      1 - 2 / ((akltMaxTwoEdgeSpin G' : ℝ) + 1) := by
    rw [maxBondBeta_def]
    split_ifs with h
    · refine (Finset.sup'_le_iff h _).mpr fun e _ ↦ ?_
      obtain ⟨u, v, huv, he_eq⟩ := exists_endpoints_of_hypergraphEdge e
      have hdeg_le : G'.degree u + G'.degree v ≤ akltMaxTwoEdgeSpin G' := by
        rw [← akltTwoEdgeSpin_eq G' huv he_eq]
        exact akltTwoEdgeSpin_le_akltMaxTwoEdgeSpin G' e
      have hgap := (akltEdgeBondOp_subspaceSpectralGap_eq_iff_isSphericalDesign G' μ huv he_eq).mpr
        (hdes.mono hdeg_le)
      rw [akltHam_proj]
      have h1 : subspaceBeta (1 - akltEdgeProj G' e) (akltEdgeBondOp G' μ e) =
          1 - 2 / ((G'.degree u + G'.degree v : ℝ) + 1) := by
        rw [← hgap, subspaceSpectralGap_def]; ring
      have hdiv : 2 / ((akltMaxTwoEdgeSpin G' : ℝ) + 1) ≤
          2 / ((G'.degree u + G'.degree v : ℝ) + 1) := by
        have hpos : (0 : ℝ) < (G'.degree u + G'.degree v : ℝ) + 1 := by positivity
        have hcast : (G'.degree u + G'.degree v : ℝ) + 1 ≤ (akltMaxTwoEdgeSpin G' : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hdeg_le 1
        exact div_le_div_of_nonneg_left (by norm_num) hpos hcast
      linarith
    · exact absurd Finset.univ_nonempty h
  rw [minBondSpectralGap_def]; linarith

/-- Matching-protocol spectral gap bound for multi-site AKLT verification using the exact bond gap
`2 / (2 S_E + 1)` and `g ≤ 2 S_E - 2`. -/
theorem aklt_matchingVerificationOp_spectralGap_ge (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 2 ≤ G'.maxDegree)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ))
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M) :
    let γ := (akltHam G').spectralGap
    let s := maxPairwiseNonUnitSingular (akltHam G').proj
    let g := ((akltHam G').nonCommuteIndex : ℝ)
    let twoSE := (akltMaxTwoEdgeSpin G' : ℝ)
    (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / (twoSE - 2) ^ 2) ≤
        (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / g ^ 2) ∧
      (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / g ^ 2) ≤
        (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) ∧
      (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) ≤
        subspaceSpectralGap (akltHam G').groundProjector
          (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') (akltEdgeBondOp G' μ) M) := by
  intro γ s g twoSE
  have _ : Nonempty E(hypergraphOfSimpleGraph G') :=
    nonempty_edge_of_one_le_maxDegree G' (by omega)
  have hne : (akltHam G').groundProjector ≠ 1 := akltHam_groundProjector_ne_one G'
  have hg_pos_nat : 1 ≤ (akltHam G').nonCommuteIndex := one_le_akltHam_nonCommuteIndex G' hΔ
  have hg_le_nat := (aklt_nonCommuteIndex_le G').1
  have h3_le : 3 ≤ akltMaxTwoEdgeSpin G' := three_le_akltMaxTwoEdgeSpin G' hΔ
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos (hypergraphOfSimpleGraph G')
    (akltLocalBondProtocol G' μ).commute_proj hM hg_pos_nat
  have hν_eq := aklt_minBondSpectralGap_eq G' μ hdes
  have hthm1 := matchingVerificationOp_spectralGap_ge (hypergraphOfSimpleGraph G')
    (akltLocalBondProtocol G' μ) hM hne hg_pos_nat
  have hcoeff : minBondSpectralGap (hypergraphOfSimpleGraph G') (akltHam G')
      (akltEdgeBondOp G' μ) / (m : ℝ) = 2 / ((twoSE + 1) * (m : ℝ)) := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hse_ne : twoSE + 1 ≠ 0 := by dsimp [twoSE]; positivity
    rw [hν_eq]; dsimp only [twoSE] at hse_ne ⊢; field_simp [hm_ne, hse_ne]
  rw [hcoeff] at hthm1
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one (akltHam G')).mpr hne
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast hg_pos_nat
  have hg_le : g ≤ twoSE - 2 := by
    have hcast : ((akltHam G').nonCommuteIndex : ℝ) ≤ ((akltMaxTwoEdgeSpin G' - 2 : ℕ) : ℝ) := by
      exact_mod_cast hg_le_nat
    have hsub : ((akltMaxTwoEdgeSpin G' - 2 : ℕ) : ℝ) = twoSE - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ akltMaxTwoEdgeSpin G')]; norm_num [twoSE]
    exact hcast.trans_eq hsub
  have hdiv_le : γ / (twoSE - 2) ^ 2 ≤ γ / g ^ 2 :=
    div_le_div_of_nonneg_left hγ_pos.le (sq_pos_of_pos hg_pos)
      (pow_le_pow_left₀ hg_pos.le hg_le 2)
  have h1 : (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / (twoSE - 2) ^ 2) ≤
      (2 / ((twoSE + 1) * (m : ℝ))) * gapAuxFn m (γ / g ^ 2) :=
    mul_le_mul_of_nonneg_left (gapAuxFn_mono (by positivity) hdiv_le) (by positivity)
  exact ⟨h1, hthm1.2, hthm1.1⟩

/-- **AKLT global matching bound (Eqs. (69)–(70))**: when
`1 ≤ Δ(G')`, `m ≤ Δ(G') + 1`, and `symmetrizeSphereMeasure μ` is a `(2 S_E)`-design, the
verification spectral gap satisfies `ν(Ω(μ, M)) ≥ γ / (24 Δ(G')⁴)` and the sample complexity
satisfies `N ≤ ⌈24 Δ(G')⁴ ln(δ⁻¹) / (γ ε)⌉`. -/
theorem aklt_matchingVerificationOp_spectralGap_eq69 (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 1 ≤ G'.maxDegree)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ))
    {m : ℕ} (hm_le : m ≤ G'.maxDegree + 1) {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M) :
    let γ := (akltHam G').spectralGap
    let Δ := (G'.maxDegree : ℝ)
    let ν := subspaceSpectralGap (akltHam G').groundProjector
      (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') (akltEdgeBondOp G' μ) M)
    γ / (24 * Δ ^ 4) ≤ ν ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        minSampleCount ν ε δ ≤ Nat.ceil (24 * Δ ^ 4 * Real.log δ⁻¹ / (γ * ε)) := by
  intro γ Δ ν
  let G := hypergraphOfSimpleGraph G'
  have _ : Nonempty E(G) := nonempty_edge_of_one_le_maxDegree G' hΔ
  have hne : (akltHam G').groundProjector ≠ 1 := akltHam_groundProjector_ne_one G'
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one (akltHam G')).mpr hne
  have hν_eq := aklt_minBondSpectralGap_eq G' μ hdes
  have hSE_le : (akltMaxTwoEdgeSpin G' : ℝ) ≤ 2 * Δ := by
    dsimp only [Δ]; exact_mod_cast akltMaxTwoEdgeSpin_le_two_mul_maxDegree G'
  have hν_ge : 2 / (2 * Δ + 1) ≤ minBondSpectralGap G (akltHam G') (akltEdgeBondOp G' μ) := by
    rw [hν_eq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hγ_le_2Δ : γ ≤ 2 * Δ - 1 := akltHam_spectralGap_le G' hΔ
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by dsimp only [Δ]; exact_mod_cast hΔ
  have hgap_ge : γ / (24 * Δ ^ 4) ≤ ν := by
    by_cases hΔ2 : 2 ≤ G'.maxDegree
    · have hg : 1 ≤ (akltHam G').nonCommuteIndex := one_le_akltHam_nonCommuteIndex G' hΔ2
      have hΔ2_real : (2 : ℝ) ≤ Δ := by dsimp only [Δ]; exact_mod_cast hΔ2
      have hγ_le_sq : γ ≤ (2 * Δ - 2) ^ 2 := by
        have hpoly : 2 * Δ - 1 ≤ (2 * Δ - 2) ^ 2 := by nlinarith
        exact hγ_le_2Δ.trans hpoly
      have hvizing := matchingVerificationOp_spectralGap_twoLocal_vizing_ge G'
        (akltLocalBondProtocol G' μ) hM hm_le hne hg hΔ2 hγ_le_sq
      have hstep1 : 2 * γ / ((2 * Δ + 1) * (24 * (Δ + 1) * (Δ - 1) ^ 2)) ≤ ν := by
        have hmul : (2 / (2 * Δ + 1)) * γ / (24 * (Δ + 1) * (Δ - 1) ^ 2) ≤
            minBondSpectralGap G (akltHam G') (akltEdgeBondOp G' μ) * γ /
              (24 * (Δ + 1) * (Δ - 1) ^ 2) := by
          have hden_pos : 0 < 24 * (Δ + 1) * (Δ - 1) ^ 2 := by
            have : 0 < Δ - 1 := by linarith
            positivity
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hν_ge hγ_pos.le)
            hden_pos.le
        have heq : 2 * γ / ((2 * Δ + 1) * (24 * (Δ + 1) * (Δ - 1) ^ 2)) =
            (2 / (2 * Δ + 1)) * γ / (24 * (Δ + 1) * (Δ - 1) ^ 2) := by
          field_simp [show (2 * Δ + 1) ≠ 0 by linarith, show (Δ + 1) ≠ 0 by linarith,
            show (Δ - 1) ≠ 0 by linarith]
        rw [heq]
        exact hmul.trans hvizing.1
      have hstep2 : γ / (24 * Δ ^ 4) ≤ 2 * γ / ((2 * Δ + 1) * (24 * (Δ + 1) * (Δ - 1) ^ 2)) := by
        have hpoly : 12 * (2 * Δ + 1) * (Δ + 1) * (Δ - 1) ^ 2 ≤ 24 * Δ ^ 4 := by
          have hdiff : 24 * Δ ^ 4 - 12 * (2 * Δ + 1) * (Δ + 1) * (Δ - 1) ^ 2 =
              12 * (Δ ^ 2 * (Δ - 1) + (4 * Δ + 3) * (Δ - 1) + 2) := by ring
          have hnn : 0 ≤ 12 * (Δ ^ 2 * (Δ - 1) + (4 * Δ + 3) * (Δ - 1) + 2) := by
            have hΔ1 : 0 ≤ Δ - 1 := by linarith
            nlinarith [sq_nonneg Δ]
          linarith
        have heq : 2 * γ / ((2 * Δ + 1) * (24 * (Δ + 1) * (Δ - 1) ^ 2)) =
            γ / (12 * (2 * Δ + 1) * (Δ + 1) * (Δ - 1) ^ 2) := by
          field_simp [show (2 * Δ + 1) ≠ 0 by linarith, show (Δ + 1) ≠ 0 by linarith,
            show (Δ - 1) ≠ 0 by linarith]; ring
        have hden_pos : 0 < 12 * (2 * Δ + 1) * (Δ + 1) * (Δ - 1) ^ 2 := by
          have h1 : 0 < 2 * Δ + 1 := by linarith
          have h2 : 0 < Δ + 1 := by linarith
          have h3 : 0 < Δ - 1 := by linarith
          positivity
        rw [heq]
        exact div_le_div_of_nonneg_left hγ_pos.le hden_pos hpoly
      exact hstep2.trans hstep1
    · have hΔ1 : G'.maxDegree = 1 := by omega
      have hΔ_real : Δ = 1 := by dsimp only [Δ]; rw [hΔ1]; norm_num
      have hg0 : (akltHam G').nonCommuteIndex = 0 := by
        have hle := nonCommuteIndex_le_two_mul_maxDegree_sub_two G' (akltHam G')
          (akltLocalBondProtocol G' μ).commute_proj
        rw [hΔ1] at hle; omega
      obtain ⟨e₀⟩ := ‹Nonempty E(G)›
      obtain ⟨l₀, _⟩ := Set.mem_iUnion.mp (by rw [hM.2]; exact e₀.2)
      have hm_pos_nat : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos l₀)
      have hm_le2_nat : m ≤ 2 := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm_le2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm_le2_nat
      obtain ⟨M', hsub, hM', hdisj⟩ := exists_disjoint_sub_matchingCover G hM
      have hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 →
          Commute ((akltHam G').proj e₁) ((akltHam G').proj e₂) :=
        (akltLocalBondProtocol G' μ).commute_proj
      let Q₀ := (akltHam G').groundProjector
      let PiBar : Fin m → (GraphSpinSpace G' →L[ℂ] GraphSpinSpace G') :=
        fun l ↦ (1 - Q₀) * idealMatchingProj G (akltHam G') (M' l) * (1 - Q₀)
      have hPi_orth : ∀ l, IsOrthProj (PiBar l) := fun l ↦ by
        have h := idealMatchingProj_isOrthProj G hcomm (hM'.1 l)
        dsimp only [PiBar]; rw [h.2.1]; exact h.2.2
      have hPiBar_eq : ∀ l, PiBar l = idealMatchingProj G (akltHam G') (M' l) - Q₀ := fun l ↦
        (idealMatchingProj_isOrthProj G hcomm (hM'.1 l)).2.1
      let M_fin : Fin m → Finset E(G) := fun l ↦ edgeFinsetOfSet G (M' l)
      have hdisj_fin : Pairwise fun l₁ l₂ ↦ Disjoint (M_fin l₁) (M_fin l₂) := by
        intro l₁ l₂ hne_l; rw [Finset.disjoint_left]; intro e he₁ he₂
        exact Set.disjoint_left.mp (hdisj hne_l)
          ((mem_edgeFinsetOfSet G (M' l₁) e).mp he₁) ((mem_edgeFinsetOfSet G (M' l₂) e).mp he₂)
      have hcov_fin : ∀ e : E(G), ∃ l : Fin m, e ∈ M_fin l := fun e ↦ by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (by rw [hM'.2]; exact e.2)
        exact ⟨l, (mem_edgeFinsetOfSet G (M' l) e).mpr hl⟩
      have hPi_list : ∀ l : Fin m,
          ∃ es : List E(G), es.Nodup ∧ (∀ e, e ∈ es ↔ e ∈ M_fin l) ∧
            idealMatchingProj G (akltHam G') (M' l) =
              prodListOp (es.map (fun e ↦ 1 - (akltHam G').proj e)) := fun l ↦
        ⟨(M_fin l).toList, Finset.nodup_toList _, fun _ ↦ Finset.mem_toList, by
          rw [idealMatchingProj_def, matchingTestOp_def]⟩
      have hdl := (norm_sq_prod_coarseComplementProj_le (akltHam G') hne hdisj_fin hcov_fin
        hPi_list).1
      have hprod_zero : ‖prodListOp (List.ofFn PiBar)‖ = 0 := by
        have h0 : ‖prodListOp (List.ofFn PiBar)‖ ^ 2 ≤ 0 := by
          simpa [PiBar, Q₀, hg0] using hdl
        exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
      have hΩ_sub : idealMatchingVerificationOp G (akltHam G') M' - Q₀ =
          ((1 / (m : ℝ) : ℝ) : ℂ) • ∑ l : Fin m, PiBar l := by
        rw [idealMatchingVerificationOp_def, uniformMatchingVerificationOp_def,
          matchingVerificationOp_def, verificationOp_def, Finset.smul_sum]
        have hQ_eq : Q₀ = ∑ _l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) • Q₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
            smul_smul, show (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) = 1 by
              exact_mod_cast mul_one_div_cancel hm_pos.ne', one_smul]
        conv_lhs => rw [hQ_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← smul_sub, ← idealMatchingProj_def, ← hPiBar_eq l]
      have hgap_M' : (1 : ℝ) / (m : ℝ) ≤
          subspaceSpectralGap Q₀ (idealMatchingVerificationOp G (akltHam G') M') := by
        rw [subspaceSpectralGap_def, subspaceBeta_def, hΩ_sub]
        have hqub := one_sub_norm_avg_proj_ge hm_pos_nat hPi_orth
        rw [hprod_zero] at hqub
        simpa [one_div] using hqub
      have hgap_M : (1 / 2 : ℝ) ≤
          subspaceSpectralGap Q₀ (idealMatchingVerificationOp G (akltHam G') M) := by
        have h12 : (1 / 2 : ℝ) ≤ 1 / (m : ℝ) := by
          rw [one_div, one_div]
          exact inv_anti₀ hm_pos hm_le2
        exact h12.trans (hgap_M'.trans
          (idealMatchingVerificationOp_le_of_subset G (akltHam G') hcomm hM.1 hsub).2)
      have hred := uniformMatchingVerificationOp_spectralGap_ge G (akltLocalBondProtocol G' μ)
        hm_pos_nat hM.1
      have hν_ge_23 : (2 / 3 : ℝ) ≤ minBondSpectralGap G (akltHam G') (akltEdgeBondOp G' μ) := by
        rw [hΔ_real] at hν_ge; norm_num at hν_ge; exact hν_ge
      have hν_ge_third : (1 / 3 : ℝ) ≤ ν := by
        calc (1 / 3 : ℝ) = (2 / 3 : ℝ) * (1 / 2 : ℝ) := by norm_num
          _ ≤ minBondSpectralGap G (akltHam G') (akltEdgeBondOp G' μ) *
              subspaceSpectralGap Q₀ (idealMatchingVerificationOp G (akltHam G') M) :=
            mul_le_mul hν_ge_23 hgap_M (by norm_num) (le_trans (by norm_num) hν_ge_23)
          _ ≤ ν := hred
      have hγ_le1 : γ ≤ 1 := by linarith [hγ_le_2Δ, hΔ_real]
      calc γ / (24 * Δ ^ 4) = γ / 24 := by rw [hΔ_real]; norm_num
        _ ≤ 1 / 24 := by linarith
        _ ≤ 1 / 3 := by norm_num
        _ ≤ ν := hν_ge_third
  refine ⟨hgap_ge, fun {ε δ} hε0 hε1 hδ0 hδ1 ↦ ?_⟩
  have hlow_pos : 0 < γ / (24 * Δ ^ 4) := by positivity
  have hν_pos : 0 < ν := hlow_pos.trans_le hgap_ge
  have hν_le1 : ν ≤ 1 := by
    dsimp [ν]; rw [subspaceSpectralGap_def, subspaceBeta_def]
    linarith [norm_nonneg (uniformMatchingVerificationOp G (akltEdgeBondOp G' μ) M -
      (akltHam G').groundProjector)]
  have hsample := minSampleCount_le_div hδ0 hδ1 (mul_pos hν_pos hε0) (by nlinarith)
  have hlog_nn : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ0).mpr hδ1.le)
  have heq : 24 * Δ ^ 4 * Real.log δ⁻¹ / (γ * ε) = Real.log δ⁻¹ / (γ / (24 * Δ ^ 4) * ε) := by
    field_simp [hγ_pos.ne', hε0.ne', show Δ ≠ 0 by linarith]
  rw [heq]
  exact hsample.trans (Nat.ceil_mono (div_le_div_of_nonneg_left hlog_nn
    (mul_pos hlow_pos hε0) (mul_le_mul_of_nonneg_right hgap_ge hε0.le)))

/-- Existential Vizing realization of the AKLT global matching protocol (Eqs. (69)–(70)):
using an optimal edge coloring of size `m = χ'(G') ≤ Δ(G') + 1`. -/
theorem aklt_exists_matchingVerificationOp_spectralGap_eq69 (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 1 ≤ G'.maxDegree)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ)) :
    let G := hypergraphOfSimpleGraph G'
    let m := G.chromaticIndex
    ∃ M : Fin m → Set (Set V),
      m ≤ G'.maxDegree + 1 ∧
      IsHypergraphMatchingCover G m M ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) ∧
      (akltHam G').spectralGap / (24 * (G'.maxDegree : ℝ) ^ 4) ≤
        subspaceSpectralGap (akltHam G').groundProjector
          (uniformMatchingVerificationOp G (akltEdgeBondOp G' μ) M) ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        minSampleCount (subspaceSpectralGap (akltHam G').groundProjector
          (uniformMatchingVerificationOp G (akltEdgeBondOp G' μ) M)) ε δ ≤
          Nat.ceil (24 * (G'.maxDegree : ℝ) ^ 4 * Real.log δ⁻¹ /
            ((akltHam G').spectralGap * ε)) := by
  obtain ⟨M, hm_le, hM, hdisj⟩ := exists_vizing_matchingCover G'
  have h69 := aklt_matchingVerificationOp_spectralGap_eq69 G' hΔ μ hdes hm_le hM
  exact ⟨M, hm_le, hM, hdisj, h69.1, h69.2⟩

/-- **AKLT global edge-coloring bound (Eqs. (71)–(72))**: when `1 ≤ Δ(G')` and
`symmetrizeSphereMeasure μ` is a `(2 S_E)`-design, for any pairwise-disjoint matching cover `M`
with edge-count weights `p_l = |M_l| / |E|`, the verification spectral gap satisfies
`ν(Ω(μ, M, p)) ≥ 4 γ / (n Δ(G')(2 Δ(G') + 1)) ≥ 2 γ / n³` and the sample complexity satisfies
`N ≤ ⌈n³ ln(δ⁻¹) / (2 γ ε)⌉`. -/
theorem aklt_coloringVerificationOp_spectralGap_eq71 (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 1 ≤ G'.maxDegree)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ))
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) :
    let γ := (akltHam G').spectralGap
    let Δ := (G'.maxDegree : ℝ)
    let n := (Fintype.card V : ℝ)
    let ν := subspaceSpectralGap (akltHam G').groundProjector
      (matchingVerificationOp (hypergraphOfSimpleGraph G') (akltEdgeBondOp G' μ) M
        (edgeColoringWeights (hypergraphOfSimpleGraph G') M))
    4 * γ / (n * Δ * (2 * Δ + 1)) ≤ ν ∧
      2 * γ / n ^ 3 ≤ 4 * γ / (n * Δ * (2 * Δ + 1)) ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        minSampleCount ν ε δ ≤ Nat.ceil (n ^ 3 * Real.log δ⁻¹ / (2 * γ * ε)) := by
  intro γ Δ n ν
  have _ : Nonempty E(hypergraphOfSimpleGraph G') := nonempty_edge_of_one_le_maxDegree G' hΔ
  obtain ⟨e₀⟩ := nonempty_edge_of_one_le_maxDegree G' hΔ
  obtain ⟨u₀, v₀, huv₀, _⟩ := exists_endpoints_of_hypergraphEdge e₀
  have hne : (akltHam G').groundProjector ≠ 1 := akltHam_groundProjector_ne_one G'
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one (akltHam G')).mpr hne
  have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, G'.ne_of_adj huv₀⟩
  have hΔ_le_V_sub : G'.maxDegree ≤ Fintype.card V - 1 :=
    Nat.le_pred_of_lt (@SimpleGraph.maxDegree_lt_card_verts V G' _ _ ⟨u₀⟩)
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by dsimp only [Δ]; exact_mod_cast hΔ
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hV2
  have hΔ_le_n : Δ ≤ n := by
    have hnat : G'.maxDegree ≤ Fintype.card V := hΔ_le_V_sub.trans (Nat.sub_le _ _)
    dsimp only [Δ, n]; exact_mod_cast hnat
  have h2Δ1_le_2n : 2 * Δ + 1 ≤ 2 * n := by
    have hnat : 2 * G'.maxDegree + 1 ≤ 2 * Fintype.card V := by omega
    dsimp only [Δ, n]; exact_mod_cast hnat
  have hcol := coloringVerificationOp_spectralGap_twoLocal_ge G' (akltLocalBondProtocol G' μ)
    hM hdisj
  have hν_eq := aklt_minBondSpectralGap_eq G' μ hdes
  have hSE_le : (akltMaxTwoEdgeSpin G' : ℝ) ≤ 2 * Δ := by
    dsimp only [Δ]; exact_mod_cast akltMaxTwoEdgeSpin_le_two_mul_maxDegree G'
  have hν_ge : 2 / (2 * Δ + 1) ≤ minBondSpectralGap (hypergraphOfSimpleGraph G')
      (akltHam G') (akltEdgeBondOp G' μ) := by
    rw [hν_eq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h1 : 4 * γ / (n * Δ * (2 * Δ + 1)) ≤ ν := by
    have hden_pos : 0 < n * Δ := by positivity
    have hmul : 2 * (2 / (2 * Δ + 1)) * γ / (n * Δ) ≤
        2 * minBondSpectralGap (hypergraphOfSimpleGraph G') (akltHam G')
          (akltEdgeBondOp G' μ) * γ / (n * Δ) := by
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      nlinarith [hν_ge, hγ_pos]
    have heq : 4 * γ / (n * Δ * (2 * Δ + 1)) = 2 * (2 / (2 * Δ + 1)) * γ / (n * Δ) := by
      field_simp [show (2 * Δ + 1) ≠ 0 by linarith, show n ≠ 0 by linarith, show Δ ≠ 0 by linarith]
      ring
    rw [heq]
    exact hmul.trans hcol.1
  have h2 : 2 * γ / n ^ 3 ≤ 4 * γ / (n * Δ * (2 * Δ + 1)) := by
    have hden_le : n * Δ * (2 * Δ + 1) ≤ 2 * n ^ 3 := by
      calc n * Δ * (2 * Δ + 1) ≤ n * n * (2 * n) := by
            have h12 : n * Δ ≤ n * n := mul_le_mul_of_nonneg_left hΔ_le_n (by positivity)
            exact mul_le_mul h12 h2Δ1_le_2n (by positivity) (by positivity)
        _ = 2 * n ^ 3 := by ring
    have heq : 2 * γ / n ^ 3 = 4 * γ / (2 * n ^ 3) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  refine ⟨h1, h2, fun {ε δ} hε0 hε1 hδ0 hδ1 ↦ ?_⟩
  have hgap_ge : 2 * γ / n ^ 3 ≤ ν := h2.trans h1
  have hlow_pos : 0 < 2 * γ / n ^ 3 := by positivity
  have hν_pos : 0 < ν := hlow_pos.trans_le hgap_ge
  have hν_le1 : ν ≤ 1 := by
    dsimp [ν]; rw [subspaceSpectralGap_def, subspaceBeta_def]
    linarith [norm_nonneg (matchingVerificationOp (hypergraphOfSimpleGraph G')
      (akltEdgeBondOp G' μ) M (edgeColoringWeights (hypergraphOfSimpleGraph G') M) -
      (akltHam G').groundProjector)]
  have hsample := minSampleCount_le_div hδ0 hδ1 (mul_pos hν_pos hε0) (by nlinarith)
  have hlog_nn : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ0).mpr hδ1.le)
  have heq : n ^ 3 * Real.log δ⁻¹ / (2 * γ * ε) = Real.log δ⁻¹ / (2 * γ / n ^ 3 * ε) := by
    field_simp [hγ_pos.ne', hε0.ne', show n ≠ 0 by linarith]
  rw [heq]
  exact hsample.trans (Nat.ceil_mono (div_le_div_of_nonneg_left hlog_nn
    (mul_pos hlow_pos hε0) (mul_le_mul_of_nonneg_right hgap_ge hε0.le)))

/-- Existential Vizing realization of the AKLT global edge-coloring protocol (Eqs. (71)–(72)):
using an optimal edge coloring of size `m = χ'(G') ≤ Δ(G') + 1`. -/
theorem aklt_exists_coloringVerificationOp_spectralGap_eq71 (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [Fintype E(hypergraphOfSimpleGraph G')] (hΔ : 1 ≤ G'.maxDegree)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ)) :
    let G := hypergraphOfSimpleGraph G'
    let m := G.chromaticIndex
    let γ := (akltHam G').spectralGap
    let Δ := (G'.maxDegree : ℝ)
    let n := (Fintype.card V : ℝ)
    ∃ M : Fin m → Set (Set V),
      m ≤ G'.maxDegree + 1 ∧
      IsHypergraphMatchingCover G m M ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) ∧
      4 * γ / (n * Δ * (2 * Δ + 1)) ≤
        subspaceSpectralGap (akltHam G').groundProjector
          (matchingVerificationOp G (akltEdgeBondOp G' μ) M (edgeColoringWeights G M)) ∧
      2 * γ / n ^ 3 ≤ 4 * γ / (n * Δ * (2 * Δ + 1)) ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        minSampleCount (subspaceSpectralGap (akltHam G').groundProjector
          (matchingVerificationOp G (akltEdgeBondOp G' μ) M (edgeColoringWeights G M))) ε δ ≤
          Nat.ceil (n ^ 3 * Real.log δ⁻¹ / (2 * γ * ε)) := by
  obtain ⟨M, hm_le, hM, hdisj⟩ := exists_vizing_matchingCover G'
  have h71 := aklt_coloringVerificationOp_spectralGap_eq71 G' hΔ μ hdes hM hdisj
  exact ⟨M, hm_le, hM, hdisj, h71.1, h71.2.1, h71.2.2⟩

end AKLTGlobalProtocols

section NonVacuity

/-- **Intended-domain non-vacuity witness** on the complete triangle graph `K_3`
(`⊤ : SimpleGraph (Fin 3)`) with the isotropic distribution `isotropicSphereMeasure`: all
hypotheses of `aklt_matchingVerificationOp_spectralGap_eq69` (Eqs. (69)–(70)) and
`aklt_coloringVerificationOp_spectralGap_eq71` (Eqs. (71)–(72)) hold simultaneously on a
nontrivial 27-dimensional spin-1 AKLT system with `Δ = 2`, `2 S_E = 4`, `ν_E = 2 / 5`, `1 ≤ g ≤ 2`,
`0 < γ ≤ 3 ≤ 4 = (2 Δ - 2)²`, and a 3-edge-coloring achieving both global spectral-gap and
sample-complexity bounds. -/
theorem aklt_triangle_nonvacuity_witness :
    let G' : SimpleGraph (Fin 3) := ⊤
    let μ : Measure Sphere3 := isotropicSphereMeasure
    ∃ (inst : Fintype E(hypergraphOfSimpleGraph G')) (m : ℕ) (M : Fin m → Set (Set (Fin 3))),
      G'.maxDegree = 2 ∧
      @akltMaxTwoEdgeSpin (Fin 3) _ G' _ inst = 4 ∧
      @minBondSpectralGap _ _ _ _ (hypergraphOfSimpleGraph G') inst _
        (@akltHam (Fin 3) _ _ G' _ inst) (akltEdgeBondOp G' μ) = 2 / 5 ∧
      1 ≤ (@akltHam (Fin 3) _ _ G' _ inst).nonCommuteIndex ∧
      (@akltHam (Fin 3) _ _ G' _ inst).nonCommuteIndex ≤ 2 ∧
      0 < (@akltHam (Fin 3) _ _ G' _ inst).spectralGap ∧
      (@akltHam (Fin 3) _ _ G' _ inst).spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2 ∧
      m ≤ G'.maxDegree + 1 ∧
      IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) ∧
      (@akltHam (Fin 3) _ _ G' _ inst).spectralGap / (24 * (G'.maxDegree : ℝ) ^ 4) ≤
        subspaceSpectralGap (@akltHam (Fin 3) _ _ G' _ inst).groundProjector
          (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') (akltEdgeBondOp G' μ) M) ∧
      4 * (@akltHam (Fin 3) _ _ G' _ inst).spectralGap /
          ((Fintype.card (Fin 3) : ℝ) * (G'.maxDegree : ℝ) * (2 * (G'.maxDegree : ℝ) + 1)) ≤
        subspaceSpectralGap (@akltHam (Fin 3) _ _ G' _ inst).groundProjector
          (matchingVerificationOp (hypergraphOfSimpleGraph G') (akltEdgeBondOp G' μ) M
            (edgeColoringWeights (hypergraphOfSimpleGraph G') M)) := by
  classical
  let G' : SimpleGraph (Fin 3) := ⊤
  let μ : Measure Sphere3 := isotropicSphereMeasure
  let inst : Fintype E(hypergraphOfSimpleGraph G') := Fintype.ofFinite _
  have hΔ_eq : G'.maxDegree = 2 := by rw [SimpleGraph.maxDegree_top]; decide
  have hdeg_all : ∀ x : Fin 3, G'.degree x = 2 := fun x ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases x <;> decide
  have htwoSE_eq : akltMaxTwoEdgeSpin G' = 4 := by
    have _ : Nonempty E(hypergraphOfSimpleGraph G') :=
      nonempty_edge_of_one_le_maxDegree G' (by omega)
    obtain ⟨e, he⟩ := exists_edge_akltTwoEdgeSpin_eq_max G'
    obtain ⟨u, v, huv, he_eq⟩ := e.2
    rw [← he, akltTwoEdgeSpin_eq G' huv he_eq, hdeg_all u, hdeg_all v]
  have hdes : IsSphericalDesign (akltMaxTwoEdgeSpin G') (symmetrizeSphereMeasure μ) := by
    have h_iso_neg : μ.map (-·) = μ := by
      have hfun : Subtype.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))
          (fun x hx ↦ by simpa using hx) = (fun x : Sphere3 ↦ -x) := by ext x i; rfl
      rw [← hfun]
      exact LinearIsometryEquiv.map_uniformSphereMeasure _
    have hsym : symmetrizeSphereMeasure μ = μ := by
      rw [symmetrizeSphereMeasure_def, h_iso_neg, ← add_smul]
      have hhalf : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [hhalf, one_smul]
    rw [hsym]
    exact isSphericalDesign_isotropic _
  have _ : Nonempty E(hypergraphOfSimpleGraph G') :=
    nonempty_edge_of_one_le_maxDegree G' (by omega)
  have hν_eq : minBondSpectralGap (hypergraphOfSimpleGraph G')
      (akltHam G') (akltEdgeBondOp G' μ) = 2 / 5 := by
    rw [aklt_minBondSpectralGap_eq G' μ hdes, htwoSE_eq]; norm_num
  have hg_ge1 : 1 ≤ (akltHam G').nonCommuteIndex :=
    one_le_akltHam_nonCommuteIndex G' (by omega)
  have hg_le2 : (akltHam G').nonCommuteIndex ≤ 2 := by
    have h := (aklt_nonCommuteIndex_le G').1
    rw [htwoSE_eq] at h
    exact h
  have hne : (akltHam G').groundProjector ≠ 1 := akltHam_groundProjector_ne_one G'
  have hγ_pos : 0 < (akltHam G').spectralGap :=
    (spectralGap_pos_iff_groundProjector_ne_one (akltHam G')).mpr hne
  let edgeFn : E(hypergraphOfSimpleGraph G') → G'.edgeFinset := fun e ↦
    let u := Classical.choose e.2
    let v := Classical.choose (Classical.choose_spec e.2)
    have h := Classical.choose_spec (Classical.choose_spec e.2)
    ⟨s(u, v), G'.mem_edgeFinset.mpr h.1⟩
  have hcard_le : Fintype.card E(hypergraphOfSimpleGraph G') ≤ #G'.edgeFinset := by
    rw [← Fintype.card_coe G'.edgeFinset]
    refine Fintype.card_le_of_injective edgeFn fun e₁ e₂ heq ↦ ?_
    have h1 := Classical.choose_spec (Classical.choose_spec e₁.2)
    have h2 := Classical.choose_spec (Classical.choose_spec e₂.2)
    have hsym : (s(Classical.choose e₁.2, Classical.choose (Classical.choose_spec e₁.2)) :
        Sym2 (Fin 3)) =
        s(Classical.choose e₂.2, Classical.choose (Classical.choose_spec e₂.2)) :=
      congrArg Subtype.val heq
    have hset : ({Classical.choose e₁.2, Classical.choose (Classical.choose_spec e₁.2)} :
        Set (Fin 3)) =
        {Classical.choose e₂.2, Classical.choose (Classical.choose_spec e₂.2)} := by
      rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact congrArg₂ (fun x y : Fin 3 ↦ ({x, y} : Set (Fin 3))) ha hb
      · exact (congrArg₂ (fun x y : Fin 3 ↦ ({x, y} : Set (Fin 3))) ha hb).trans
          (Set.pair_comm _ _)
    exact Subtype.ext (h1.2.trans (hset.trans h2.2.symm))
  have hE_le3 : (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ) ≤ 3 := by
    have h3 : #G'.edgeFinset = 3 := by decide
    exact_mod_cast hcard_le.trans_eq h3
  have hγ_le_card := spectralGap_le_card (akltHam G') hne
  have hγ_le_4 : (akltHam G').spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2 :=
    calc (akltHam G').spectralGap ≤ (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ) := hγ_le_card
      _ ≤ 3 := hE_le3
      _ ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2 := by rw [hΔ_eq]; norm_num
  obtain ⟨M, hm_le, hM, hdisj⟩ := exists_vizing_matchingCover G'
  have h69 := aklt_matchingVerificationOp_spectralGap_eq69 G' (by omega) μ hdes hm_le hM
  have h71 := aklt_coloringVerificationOp_spectralGap_eq71 G' (by omega) μ hdes hM hdisj
  exact ⟨inst, (hypergraphOfSimpleGraph G').chromaticIndex, M, hΔ_eq, htwoSE_eq, hν_eq,
    hg_ge1, hg_le2, hγ_pos, hγ_le_4, hm_le, hM, hdisj, h69.1, h71.1⟩

end NonVacuity

end Papers.arxiv_2206_15292
