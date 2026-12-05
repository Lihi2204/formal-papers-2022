module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.CycleTiltedMoments
public import Papers.arxiv_2210_12103.SecondMomentAsymptotics
public import Papers.arxiv_2210_12103.SmallSubgraphConditioning

import PaperLib.Analysis.Asymptotics.MultivariateGaussianSum

/-!
# Main Theorems: Asymptotic Almost Sure Modulo-5 Orientations of 9-Regular Graphs

This module combines the first-moment asymptotics, joint untwisted and tilted cycle factorial
moments, second-moment Laplace asymptotics, and the small subgraph conditioning method to prove
the main theorems of Michelle Delcourt, Reaz Huq, and Paweł Prałat, *"Almost all 9-regular graphs
have a modulo-5 orientation"* (`arXiv:2210.12103`, Theorem 1.1 and Section 3):

1. **Configuration-model modulo-5 orientation
   (`tendsto_nineConfigMeasure_hasModuloPairingOrientation`)**:
   asymptotically almost all `9`-regular pairings in $\mathcal{P}_{2m, 9}$ admit a modulo-`5`
   pairing orientation as $m \to \infty$.
2. **Main theorem for random 9-regular graphs (`thm_jaegp`)**:
   asymptotically almost all simple `9`-regular graphs in $\mathcal{G}_{2m, 9}$ admit a
   modulo-`5` orientation as $m \to \infty$ (Theorem 1.1 of `arXiv:2210.12103`).
3. **Asymptotic almost sure 8-edge-connectivity
   (`tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight`)**:
   asymptotically almost all simple `9`-regular graphs in $\mathcal{G}_{2m, 9}$ are
   `8`-edge-connected as $m \to \infty$.
4. **Conditional theorem on 8-edge-connected 9-regular graphs (`thm_jaegp_eight_edge_connected`)**:
   conditioned on `8`-edge-connectivity (the hypothesis class of Jaeger's conjecture for $p = 2$),
   asymptotically almost all simple `9`-regular graphs in $\mathcal{G}_{2m, 9}$ admit a
   modulo-`5` orientation as $m \to \infty$.

## Main declarations

* `Papers.arxiv_2210_12103.tendsto_nineConfigMeasure_hasModuloPairingOrientation`.
* `Papers.arxiv_2210_12103.thm_jaegp`.
* `Papers.arxiv_2210_12103.tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight`.
* `Papers.arxiv_2210_12103.thm_jaegp_eight_edge_connected`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 1
Theorem 1.1 and Section 3).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Nat ProbabilityTheory

namespace Papers.arxiv_2210_12103

/-! ### 1. Asymptotic Almost Sure Modulo-5 Orientations in $\mathcal{P}_{2m, 9}$ and
$\mathcal{G}_{2m, 9}$ -/

/-- Asymptotically almost every pairing in $\mathcal{P}_{2m, 9}$ admits a modulo-`5` pairing
orientation as $m \to \infty$. -/
theorem tendsto_nineConfigMeasure_hasModuloPairingOrientation :
    Tendsto
      (fun m : ℕ ↦
        (nineConfigMeasure (2 * m)).real
          {σ : NinePairing (2 * m) | ∃ O, SimpleGraph.IsModuloPairingOrientation 5 σ O})
      atTop (𝓝 1) := by
  have : ∀ m : ℕ, IsProbabilityMeasure (nineConfigMeasure (2 * m)) :=
    fun m ↦ isProbabilityMeasure_nineConfigMeasure (even_two_mul m)
  have hssc := tendsto_measure_pos_of_smallSubgraphConditioning
    (Ω := fun m ↦ NinePairing (2 * m))
    (ℙ := fun m ↦ nineConfigMeasure (2 * m))
    (Y := fun m σ ↦ (validOrientationCount (2 * m) σ : ℝ))
    (fun m σ ↦ Nat.cast_nonneg _)
    (fun m ↦ by
      rw [integral_validOrientationCount_even]
      positivity)
    (X := fun m i σ ↦ @cycleCount (2 * m) (i + 1) ⟨Nat.succ_ne_zero i⟩ σ)
    (lam := lambdaCycle)
    (mu := muCycle)
    (delta := deltaCycle)
    lambdaCycle_pos
    one_add_deltaCycle_pos
    muCycle_eq_lambdaCycle_mul_one_add_deltaCycle
    tendsto_integral_prod_descFactorial_cycleCount
    tendsto_integral_validOrientationCount_mul_prod_descFactorial_div
    (Real.log (9 / 7))
    hasSum_lambdaCycle_mul_deltaCycle_sq
    (by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 9 / 7)]
      exact tendsto_second_moment_ratio)
  refine hssc.congr fun m ↦ ?_
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Nat.cast_pos, validOrientationCount_pos_iff,
    isValidPairingOrientation_def]

/-- **Main Theorem (`arXiv:2210.12103`, Theorem 1.1)**:
Asymptotically almost all `9`-regular simple graphs in $\mathcal{G}_{2m, 9}$ admit a modulo-`5`
orientation as $m \to \infty$. -/
theorem thm_jaegp :
    Tendsto
      (fun m : ℕ ↦
        (SimpleGraph.uniformPrescribedDegreeMeasure (Function.const (Fin (2 * m)) 9)).real
          {G : SimpleGraph (Fin (2 * m)) | G.HasModuloOrientation 5})
      atTop (𝓝 1) := by
  let instMS : ∀ n : ℕ,
      MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (Function.const (Fin n) 9))) :=
    instMeasurableSpaceNinePairing
  have instMSC : ∀ n : ℕ,
      MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (Function.const (Fin n) 9))) :=
    instMeasurableSingletonClassNinePairing
  let l : Filter ℕ := Filter.map (fun m : ℕ ↦ 2 * m) atTop
  have hl : l ≤ atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩
  have htrans := SimpleGraph.tendsto_uniformRegularMeasure_of_configPairingMeasure
    (l := l) (d := 9) (by norm_num) hl
    (P := fun n G ↦ G.HasModuloOrientation 5)
    (Q := fun n σ ↦ ∃ O, SimpleGraph.IsModuloPairingOrientation 5 σ O)
    (eventually_map.mpr (Eventually.of_forall fun m ↦ ⟨m * 9, by ring⟩))
    (fun n σ hσ ↦ SimpleGraph.exists_isModuloPairingOrientation_iff_hasModuloOrientation hσ 5)
    (Filter.tendsto_map'_iff.mpr tendsto_nineConfigMeasure_hasModuloPairingOrientation)
  exact Filter.tendsto_map'_iff.mp htrans

/-! ### 2. Asymptotic Almost Sure 8-Edge-Connectivity of $\mathcal{G}_{2m, 9}$ -/

/-- Any non-empty vertex subset `S` of size `1 ≤ #S ≤ 9` in a `9`-regular simple graph has at least
`9` boundary edges (`#(G.edgeBoundaryFinset S) ≥ 9 > 7`). -/
private lemma nineRegular_card_edgeBoundaryFinset_ge_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 9)
    {S : Finset V} (hs1 : 1 ≤ #S) (hs9 : #S ≤ 9) :
    9 ≤ #(G.edgeBoundaryFinset S) := by
  classical
  have hand := G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset S
  have hdeg : ∑ v ∈ S, G.degree v = 9 * #S := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
  have hind : #(G.induce (S : Set V)).edgeFinset ≤ (#S).choose 2 := by
    have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G.induce (S : Set V))
    simpa [Fintype.card_coe] using hle
  set s := #S
  have hs_bound : 9 + 2 * s.choose 2 ≤ 9 * s := by
    interval_cases s <;> decide
  omega

/-- For a simple pairing `σ` and vertex subset `S`, the number of half-edges incident to `S`
whose partner lies outside `S` equals `#((pairingToSimpleGraph σ).edgeBoundaryFinset S)`. -/
private lemma card_crossHalfEdges_eq_card_edgeBoundaryFinset {n : ℕ}
    {σ : NinePairing n} (hσ : SimpleGraph.IsSimplePairing σ) (S : Finset (Fin n)) :
    #{x : NineHalfEdge n | x.1 ∈ S ∧ (σ x).1 ∉ S} =
      #((SimpleGraph.pairingToSimpleGraph σ).edgeBoundaryFinset S) := by
  classical
  refine Finset.card_bij (fun x _ ↦ s(x.1, (σ x).1)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hxS, hσS⟩
    rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
    exact ⟨hσ.pairingToSimpleGraph_adj.mpr ⟨x.2, rfl⟩, Or.inl ⟨hxS, hσS⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hx1S, _⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, _, hσ2S⟩
    rcases Sym2.eq_iff.mp heq with ⟨hv, hv'⟩ | ⟨hv, _⟩
    · have h12 : x₁.1 = x₂.1 := hv
      have hidx : x₁.2 = x₂.2 := by
        apply hσ.fst_apply_inj x₁.1
        have h2 : Sigma.mk x₁.1 x₂.2 = x₂ := Sigma.ext h12 (heq_of_eq rfl)
        change (σ x₁).1 = (σ (Sigma.mk x₁.1 x₂.2)).1
        rw [h2]
        exact hv'
      exact Sigma.ext h12 (heq_of_eq hidx)
    · exact absurd (hv ▸ hx1S) hσ2S
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff] at he
      rcases he with ⟨hadj, ⟨huS, hvS⟩ | ⟨hvS, huS⟩⟩
      · rcases hσ.pairingToSimpleGraph_adj.mp hadj with ⟨h, hh⟩
        refine ⟨⟨u, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, ?_⟩, ?_⟩
        · rw [hh]; exact hvS
        · rw [hh]
      · rcases hσ.pairingToSimpleGraph_adj.mp hadj.symm with ⟨h, hh⟩
        refine ⟨⟨v, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, ?_⟩, ?_⟩
        · rw [hh]; exact huS
        · rw [hh, Sym2.eq_swap]

/-- Upper bound on the number of pairings on `NineHalfEdge (2 * m)` having exactly `c` crossing
half-edges out of a vertex subset `S` of size `s ≤ m`. -/
private lemma card_pairingFinset_cross_eq_le {m : ℕ} (S : Finset (Fin (2 * m)))
    (hs : #S ≤ m) (c : ℕ) (hc : c ≤ 9 * #S) :
    #((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
        #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c) ≤
      if Even (9 * #S - c) then
        (9 * #S).choose c * (9 * #S - c - 1)‼ *
          ((9 * (2 * m - #S)).descFactorial c * (9 * (2 * m - #S) - c - 1)‼)
      else 0 := by
  classical
  let HS : Finset (NineHalfEdge (2 * m)) := Finset.univ.filter fun x ↦ x.1 ∈ S
  have hHS_card : #HS = 9 * #S := by
    have hbij : #HS = Fintype.card (S × Fin 9) := by
      refine Finset.card_bij (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩, x.2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ heq
        have hv : x₁.1 = x₂.1 := congrArg Subtype.val (Prod.mk.inj heq).1
        have hi : x₁.2 = x₂.2 := (Prod.mk.inj heq).2
        exact Sigma.ext hv (heq_of_eq hi)
      · intro ⟨v, i⟩ _
        exact ⟨⟨v.1, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
    rw [hbij, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  have hHS_compl : Fintype.card {y : NineHalfEdge (2 * m) // y ∉ HS} = 9 * (2 * m - #S) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hHS_card, card_nineHalfEdge]
    omega
  by_cases hpar : Even (9 * #S - c)
  · obtain ⟨a, ha⟩ := hpar
    have heven : Even (9 * #S - c) := ⟨a, ha⟩
    have ha2 : 9 * #S - c = 2 * a := by omega
    have hcompl_even : Even (9 * (2 * m - #S) - c) := by
      have htot : (9 * #S - c) + (9 * (2 * m - #S) - c) = 2 * (9 * m - c) := by omega
      exact ⟨9 * m - c - a, by omega⟩
    rcases hcompl_even with ⟨b, hb⟩
    have hb2 : 9 * (2 * m - #S) - c = 2 * b := by omega
    let Fib := {σ : NinePairing (2 * m) //
      σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) ∧
        #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c}
    let BType := {B : Finset (NineHalfEdge (2 * m)) // B ⊆ HS ∧ #B = c}
    let CType := {y : NineHalfEdge (2 * m) // y ∉ HS}
    let Target := Σ (B : BType) (f_cross : B.1 ↪ CType),
      SimpleGraph.pairingFinset {x : NineHalfEdge (2 * m) // x ∈ HS \ B.1} ×
      SimpleGraph.pairingFinset {y : CType // y ∉ Finset.univ.image f_cross}
    let BOf (u : Fib) : Finset (NineHalfEdge (2 * m)) := HS.filter fun x ↦ (u.1 x).1 ∉ S
    let enc (u : Fib) : Target :=
      have hσ := SimpleGraph.mem_pairingFinset.mp u.2.1
      have hB_sub : BOf u ⊆ HS := Finset.filter_subset _ _
      have hB_card : #(BOf u) = c := by
        have hBeq : BOf u =
            Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ x.1 ∈ S ∧ (u.1 x).1 ∉ S := by
          ext x; simp [BOf, HS]
        rw [hBeq, u.2.2]
      have h_in_pres : ∀ x : NineHalfEdge (2 * m), x ∈ HS \ BOf u → u.1 x ∈ HS \ BOf u := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxHS, hxnotB⟩
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp hxHS).2
        have hσxS : (u.1 x).1 ∈ S := by
          by_contra hnotS
          exact hxnotB (Finset.mem_filter.mpr ⟨hxHS, hnotS⟩)
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσxS⟩, fun hmemB ↦ ?_⟩
        have hnotS2 : (u.1 (u.1 x)).1 ∉ S := (Finset.mem_filter.mp hmemB).2
        rw [hσ.1] at hnotS2
        exact hnotS2 hxS
      let ρ_in : Equiv.Perm {x : NineHalfEdge (2 * m) // x ∈ HS \ BOf u} :=
        { toFun := fun x ↦ ⟨u.1 x.1, h_in_pres x.1 x.2⟩
          invFun := fun x ↦ ⟨u.1 x.1, h_in_pres x.1 x.2⟩
          left_inv := fun x ↦ Subtype.ext (hσ.1 x.1)
          right_inv := fun x ↦ Subtype.ext (hσ.1 x.1) }
      have hρ_in_mem :
          ρ_in ∈ SimpleGraph.pairingFinset {x : NineHalfEdge (2 * m) // x ∈ HS \ BOf u} :=
        SimpleGraph.mem_pairingFinset.mpr
          ⟨fun x ↦ Subtype.ext (hσ.1 x.1), fun x h ↦ hσ.2 x.1 (congrArg Subtype.val h)⟩
      let f_cross : BOf u ↪ CType :=
        { toFun := fun x ↦ ⟨u.1 x.1, fun hmem ↦
            (Finset.mem_filter.mp x.2).2 (Finset.mem_filter.mp hmem).2⟩
          inj' := fun x₁ x₂ h ↦ Subtype.ext (u.1.injective (congrArg Subtype.val h)) }
      let R : Finset CType := Finset.univ.image f_cross
      have h_out_pres : ∀ y : CType, y ∉ R → u.1 y.1 ∉ HS := by
        intro y hyR hmemHS
        have hmemB : u.1 y.1 ∈ BOf u := by
          refine Finset.mem_filter.mpr ⟨hmemHS, ?_⟩
          rw [hσ.1]
          exact fun hyS ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩)
        apply hyR
        refine Finset.mem_image.mpr ⟨⟨u.1 y.1, hmemB⟩, Finset.mem_univ _, ?_⟩
        exact Subtype.ext (hσ.1 y.1)
      have h_out_notR : ∀ y : CType, (hyR : y ∉ R) →
          (⟨u.1 y.1, h_out_pres y hyR⟩ : CType) ∉ R := by
        intro y hyR hmemR
        rcases Finset.mem_image.mp hmemR with ⟨z, _, hz⟩
        have hzy : z.1 = y.1 := u.1.injective (congrArg Subtype.val hz)
        exact y.2 (hzy ▸ hB_sub z.2)
      let ρ_out : Equiv.Perm {y : CType // y ∉ R} :=
        { toFun := fun y ↦ ⟨⟨u.1 y.1.1, h_out_pres y.1 y.2⟩, h_out_notR y.1 y.2⟩
          invFun := fun y ↦ ⟨⟨u.1 y.1.1, h_out_pres y.1 y.2⟩, h_out_notR y.1 y.2⟩
          left_inv := fun y ↦ Subtype.ext (Subtype.ext (hσ.1 y.1.1))
          right_inv := fun y ↦ Subtype.ext (Subtype.ext (hσ.1 y.1.1)) }
      have hρ_out_mem : ρ_out ∈ SimpleGraph.pairingFinset {y : CType // y ∉ R} :=
        SimpleGraph.mem_pairingFinset.mpr
          ⟨fun y ↦ Subtype.ext (Subtype.ext (hσ.1 y.1.1)),
           fun y h ↦ hσ.2 y.1.1 (congrArg (fun z ↦ z.1.1) h)⟩
      ⟨⟨BOf u, hB_sub, hB_card⟩, f_cross, ⟨ρ_in, hρ_in_mem⟩, ⟨ρ_out, hρ_out_mem⟩⟩
    let readCross (t : Target) (x : NineHalfEdge (2 * m)) : Option (NineHalfEdge (2 * m)) :=
      if hx : x ∈ t.1.1 then some (t.2.1 ⟨x, hx⟩).1 else none
    let readIn (t : Target) (x : NineHalfEdge (2 * m)) : Option (NineHalfEdge (2 * m)) :=
      if hx : x ∈ HS \ t.1.1 then some (t.2.2.1.1 ⟨x, hx⟩).1 else none
    let readOut (t : Target) (y : CType) : Option (NineHalfEdge (2 * m)) :=
      if hy : y ∉ Finset.univ.image t.2.1 then some (t.2.2.2.1 ⟨y, hy⟩).1.1 else none
    have hreadCross_enc : ∀ (u : Fib) (x : NineHalfEdge (2 * m)),
        readCross (enc u) x = if x ∈ BOf u then some (u.1 x) else none := by
      intro u x; dsimp only [readCross, enc]; split_ifs <;> rfl
    have hreadIn_enc : ∀ (u : Fib) (x : NineHalfEdge (2 * m)),
        readIn (enc u) x = if x ∈ HS \ BOf u then some (u.1 x) else none := by
      intro u x; dsimp only [readIn, enc]; split_ifs <;> rfl
    have hreadOut_enc : ∀ (u : Fib) (y : CType),
        readOut (enc u) y = if y ∉ Finset.univ.image (enc u).2.1 then some (u.1 y.1) else none := by
      intro u y; dsimp only [readOut, enc]; split_ifs <;> rfl
    have henc_inj : Function.Injective enc := by
      intro u₁ u₂ heq
      have hσ₁ := SimpleGraph.mem_pairingFinset.mp u₁.2.1
      have hσ₂ := SimpleGraph.mem_pairingFinset.mp u₂.2.1
      have hBval : BOf u₁ = BOf u₂ := congrArg (fun t : Target ↦ t.1.1) heq
      refine Subtype.ext <| Equiv.ext fun x ↦ ?_
      by_cases hxHS : x ∈ HS
      · by_cases hxB1 : x ∈ BOf u₁
        · have hxB2 : x ∈ BOf u₂ := hBval ▸ hxB1
          have hrc := congrArg (fun t ↦ readCross t x) heq
          rw [hreadCross_enc, hreadCross_enc] at hrc
          simp only [hxB1, hxB2, ↓reduceIte] at hrc
          exact Option.some.inj hrc
        · have hxB2 : x ∉ BOf u₂ := hBval ▸ hxB1
          have hri := congrArg (fun t ↦ readIn t x) heq
          have hm1 : x ∈ HS \ BOf u₁ := Finset.mem_sdiff.mpr ⟨hxHS, hxB1⟩
          have hm2 : x ∈ HS \ BOf u₂ := Finset.mem_sdiff.mpr ⟨hxHS, hxB2⟩
          rw [hreadIn_enc, hreadIn_enc] at hri
          simp only [hm1, hm2, ↓reduceIte] at hri
          exact Option.some.inj hri
      · by_cases hx_img1 : ∃ z ∈ BOf u₁, u₁.1 z = x
        · rcases hx_img1 with ⟨z, hzB1, hzx⟩
          have hzB2 : z ∈ BOf u₂ := hBval ▸ hzB1
          have hrc := congrArg (fun t ↦ readCross t z) heq
          rw [hreadCross_enc, hreadCross_enc] at hrc
          simp only [hzB1, hzB2, ↓reduceIte] at hrc
          have hu2z : u₂.1 z = x := (Option.some.inj hrc).symm.trans hzx
          calc u₁.1 x = u₁.1 (u₁.1 z) := by rw [hzx]
            _ = z := hσ₁.1 z
            _ = u₂.1 (u₂.1 z) := (hσ₂.1 z).symm
            _ = u₂.1 x := by rw [hu2z]
        · have hx_notR1 : (⟨x, hxHS⟩ : CType) ∉ Finset.univ.image (enc u₁).2.1 := by
            intro hmemR
            rcases Finset.mem_image.mp hmemR with ⟨z, _, hz⟩
            exact hx_img1 ⟨z.1, z.2, congrArg Subtype.val hz⟩
          have hx_notR2 : (⟨x, hxHS⟩ : CType) ∉ Finset.univ.image (enc u₂).2.1 := by
            intro hmemR
            rcases Finset.mem_image.mp hmemR with ⟨z, _, hz⟩
            have hzB1 : z.1 ∈ BOf u₁ := hBval ▸ z.2
            have hzB2 : z.1 ∈ BOf u₂ := z.2
            have hrc := congrArg (fun t ↦ readCross t z.1) heq
            rw [hreadCross_enc, hreadCross_enc] at hrc
            simp only [hzB1, hzB2, ↓reduceIte] at hrc
            have hu1z : u₁.1 z.1 = x := (Option.some.inj hrc).trans (congrArg Subtype.val hz)
            exact hx_img1 ⟨z.1, hzB1, hu1z⟩
          have hro := congrArg (fun t ↦ readOut t ⟨x, hxHS⟩) heq
          rw [hreadOut_enc, hreadOut_enc] at hro
          simp only [hx_notR1, hx_notR2] at hro
          exact Option.some.inj hro
    have hcard_le : Fintype.card Fib ≤ Fintype.card Target :=
      Fintype.card_le_of_injective enc henc_inj
    have hB_card_eq : Fintype.card BType = (9 * #S).choose c := by
      have hbij_B : Fintype.card BType = #(HS.powersetCard c) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun B ↦ ⟨B.1, Finset.mem_powersetCard.mpr ⟨B.2.1, B.2.2⟩⟩
            invFun := fun B ↦ ⟨B.1, (Finset.mem_powersetCard.mp B.2).1,
              (Finset.mem_powersetCard.mp B.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hbij_B, Finset.card_powersetCard, hHS_card]
    have hTarget_card : Fintype.card Target =
        (9 * #S).choose c * (2 * a - 1)‼ *
          ((9 * (2 * m - #S)).descFactorial c * (2 * b - 1)‼) := by
      rw [Fintype.card_sigma]
      have hterm1 : ∀ B : BType,
          Fintype.card (Σ f_cross : B.1 ↪ CType,
            SimpleGraph.pairingFinset {x // x ∈ HS \ B.1} ×
            SimpleGraph.pairingFinset {y : CType // y ∉ Finset.univ.image f_cross}) =
          (9 * (2 * m - #S)).descFactorial c * ((2 * a - 1)‼ * (2 * b - 1)‼) := by
        intro B
        rw [Fintype.card_sigma]
        have hterm2 : ∀ f_cross : B.1 ↪ CType,
            Fintype.card (SimpleGraph.pairingFinset {x // x ∈ HS \ B.1} ×
              SimpleGraph.pairingFinset {y : CType // y ∉ Finset.univ.image f_cross}) =
            (2 * a - 1)‼ * (2 * b - 1)‼ := by
          intro f_cross
          rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
          have hcard_in : Fintype.card {x // x ∈ HS \ B.1} = 2 * a := by
            rw [Fintype.card_coe, Finset.card_sdiff_of_subset B.2.1, hHS_card, B.2.2]
            exact ha2
          have hcard_out : Fintype.card {y : CType // y ∉ Finset.univ.image f_cross} = 2 * b := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe,
              Finset.card_image_of_injective _ f_cross.injective, Finset.card_univ,
              Fintype.card_coe, B.2.2, hHS_compl]
            exact hb2
          rw [SimpleGraph.card_pairingFinset hcard_in, SimpleGraph.card_pairingFinset hcard_out]
        rw [Finset.sum_congr rfl fun f _ ↦ hterm2 f, Finset.sum_const, Finset.card_univ,
          Fintype.card_embedding_eq, Fintype.card_coe, B.2.2, hHS_compl, smul_eq_mul]
      rw [Finset.sum_congr rfl fun B _ ↦ hterm1 B, Finset.sum_const, Finset.card_univ,
        hB_card_eq, smul_eq_mul]
      ring
    rw [← Fintype.card_coe]
    have hcoe_eq : Fintype.card
        ↥((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
          #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c) = Fintype.card Fib := by
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2.1, x.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcoe_eq]
    simp only [heven, ↓reduceIte]
    refine hcard_le.trans ?_
    rw [hTarget_card, ha2, hb2]
  · have hemp : IsEmpty {σ : NinePairing (2 * m) //
        σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) ∧
          #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c} := by
      refine ⟨fun u ↦ hpar ?_⟩
      have hσ := SimpleGraph.mem_pairingFinset.mp u.2.1
      let B := HS.filter fun x ↦ (u.1 x).1 ∉ S
      have hB_sub : B ⊆ HS := Finset.filter_subset _ _
      have hB_card : #B = c := by
        have hBeq : B =
            Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ x.1 ∈ S ∧ (u.1 x).1 ∉ S := by
          ext x; simp [B, HS]
        rw [hBeq, u.2.2]
      have h_in_pres : ∀ x : NineHalfEdge (2 * m), x ∈ HS \ B → u.1 x ∈ HS \ B := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxHS, hxnotB⟩
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp hxHS).2
        have hσxS : (u.1 x).1 ∈ S := by
          by_contra hnotS
          exact hxnotB (Finset.mem_filter.mpr ⟨hxHS, hnotS⟩)
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσxS⟩, fun hmemB ↦ ?_⟩
        have hnotS2 : (u.1 (u.1 x)).1 ∉ S := (Finset.mem_filter.mp hmemB).2
        rw [hσ.1] at hnotS2
        exact hnotS2 hxS
      let ρ_in : Equiv.Perm {x : NineHalfEdge (2 * m) // x ∈ HS \ B} :=
        { toFun := fun x ↦ ⟨u.1 x.1, h_in_pres x.1 x.2⟩
          invFun := fun x ↦ ⟨u.1 x.1, h_in_pres x.1 x.2⟩
          left_inv := fun x ↦ Subtype.ext (hσ.1 x.1)
          right_inv := fun x ↦ Subtype.ext (hσ.1 x.1) }
      have hρ_in : SimpleGraph.IsPairing ρ_in :=
        ⟨fun x ↦ Subtype.ext (hσ.1 x.1), fun x h ↦ hσ.2 x.1 (congrArg Subtype.val h)⟩
      have hev := SimpleGraph.even_card_of_isPairing hρ_in
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset hB_sub, hHS_card, hB_card] at hev
      exact hev
    have hemp_filt : IsEmpty
        ↥((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
          #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c) :=
      ⟨fun x ↦ hemp.false ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩⟩
    simp only [hpar, ↓reduceIte]
    rw [← Fintype.card_coe, Fintype.card_eq_zero]

/-- Double-factorial recurrence `(2(n + 1) - 1)‼ = (2n + 1) * (2n - 1)‼`. -/
private lemma doubleFactorial_two_mul_add_one (n : ℕ) :
    (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
  cases n with
  | zero => decide
  | succ k =>
    have h1 : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h3 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two, h3]

/-- Simultaneous one-step and two-step monotonicity of double factorials. -/
private lemma doubleFactorial_le_succ_and_two (n : ℕ) :
    n‼ ≤ (n + 1)‼ ∧ (n + 1)‼ ≤ (n + 2)‼ := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) ih.1

/-- One-step monotonicity of double factorials: `n‼ ≤ (n + 1)‼`. -/
private lemma doubleFactorial_le_succ (n : ℕ) : n‼ ≤ (n + 1)‼ :=
  (doubleFactorial_le_succ_and_two n).1

/-- Monotonicity of double factorials: `x ≤ y → x‼ ≤ y‼`. -/
private lemma doubleFactorial_mono {x y : ℕ} (h : x ≤ y) : x‼ ≤ y‼ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans (doubleFactorial_le_succ (x + d))

/-- Exact binomial identity
`(2a - 1)‼ * (2b - 1)‼ / (2(a + b) - 1)‼ = choose(a + b, a) / choose(2(a + b), 2a)`. -/
private lemma doubleFactorial_mul_div_eq_choose_div (a b : ℕ) :
    (((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((2 * (a + b) - 1)‼ : ℝ) =
      (((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ)) := by
  induction a with
  | zero =>
    have hne : ((2 * b - 1)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * b - 1)).ne'
    simp [Nat.doubleFactorial, div_self hne]
  | succ a ih =>
    have hstep_df : (2 * (a + 1) - 1)‼ = (2 * a + 1) * (2 * a - 1)‼ :=
      doubleFactorial_two_mul_add_one a
    have hstep_df_tot : (2 * (a + 1 + b) - 1)‼ =
        (2 * (a + b) + 1) * (2 * (a + b) - 1)‼ := by
      have htot : a + 1 + b = (a + b) + 1 := by omega
      rw [htot]
      exact doubleFactorial_two_mul_add_one (a + b)
    have hch1 : ((a + 1 + b).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
        ((a + b).choose a : ℝ) * ((a + b + 1 : ℕ) : ℝ) := by
      have hnat : (a + 1 + b).choose (a + 1) * (a + 1) = (a + b).choose a * (a + b + 1) := by
        have h := Nat.add_one_mul_choose_eq (a + b) a
        have hadd : a + b + 1 = a + 1 + b := by omega
        rw [hadd] at h
        linarith
      exact_mod_cast hnat
    have hch2 : ((2 * (a + 1 + b)).choose (2 * (a + 1)) : ℝ) *
        (((2 * a + 2 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ)) =
        ((2 * (a + b)).choose (2 * a) : ℝ) *
          (((2 * (a + b) + 2 : ℕ) : ℝ) * ((2 * (a + b) + 1 : ℕ) : ℝ)) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * (a + b) + 1) (2 * a + 1)
      have h2 := Nat.add_one_mul_choose_eq (2 * (a + b)) (2 * a)
      have htot : 2 * (a + 1 + b) = 2 * (a + b) + 2 := by omega
      have ha2 : 2 * (a + 1) = 2 * a + 2 := by omega
      rw [htot, ha2]
      have hnat : (2 * (a + b) + 2).choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1)) =
          (2 * (a + b)).choose (2 * a) * ((2 * (a + b) + 2) * (2 * (a + b) + 1)) := by
        have h1' : (2 * (a + b) + 2) * (2 * (a + b) + 1).choose (2 * a + 1) =
            (2 * (a + b) + 2).choose (2 * a + 2) * (2 * a + 2) := by
          simpa [Nat.add_assoc] using h1
        calc (2 * (a + b) + 2).choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1))
            = ((2 * (a + b) + 2).choose (2 * a + 2) * (2 * a + 2)) * (2 * a + 1) := by ring
          _ = (2 * (a + b) + 2) * ((2 * (a + b) + 1).choose (2 * a + 1) * (2 * a + 1)) := by
              rw [← h1']; ring
          _ = (2 * (a + b) + 2) * ((2 * (a + b) + 1) * (2 * (a + b)).choose (2 * a)) := by
              rw [← h2]
          _ = (2 * (a + b)).choose (2 * a) * ((2 * (a + b) + 2) * (2 * (a + b) + 1)) := by ring
      exact_mod_cast hnat
    rw [hstep_df, hstep_df_tot, Nat.cast_mul, Nat.cast_mul]
    have hne_tot : ((2 * (a + b) - 1)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * (a + b) - 1)).ne'
    have hne_2ab1 : ((2 * (a + b) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_ch2a : ((2 * (a + b)).choose (2 * a) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hne_ch2a2 : ((2 * (a + 1 + b)).choose (2 * (a + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hne_a1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_2a2 : ((2 * a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_2a1 : ((2 * a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep_eq : (((2 * a + 1 : ℕ) : ℝ) * ((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) /
        (((2 * (a + b) + 1 : ℕ) : ℝ) * ((2 * (a + b) - 1)‼ : ℝ)) =
        (((2 * a + 1 : ℕ) : ℝ) / ((2 * (a + b) + 1 : ℕ) : ℝ)) *
          ((((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((2 * (a + b) - 1)‼ : ℝ)) := by
      ring
    rw [hstep_eq, ih, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hne_2ab1 hne_ch2a) hne_ch2a2]
    have hprod_ch :
        (((a + b).choose a : ℝ) * ((a + b + 1 : ℕ) : ℝ)) *
          (((2 * (a + 1 + b)).choose (2 * (a + 1)) : ℝ) *
            (((2 * a + 2 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ))) =
        (((a + 1 + b).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) *
          (((2 * (a + b)).choose (2 * a) : ℝ) *
            (((2 * (a + b) + 2 : ℕ) : ℝ) * ((2 * (a + b) + 1 : ℕ) : ℝ))) := by
      rw [hch1, hch2]
    have hcast_ab : ((a + b + 1 : ℕ) : ℝ) = (a + b : ℝ) + 1 := by push_cast; ring
    have hcast_2ab2 : ((2 * (a + b) + 2 : ℕ) : ℝ) = 2 * ((a + b : ℝ) + 1) := by push_cast; ring
    have hcast_a1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
    have hcast_2a2 : ((2 * a + 2 : ℕ) : ℝ) = 2 * ((a : ℝ) + 1) := by push_cast; ring
    rw [hcast_ab, hcast_2ab2, hcast_a1, hcast_2a2] at hprod_ch
    have hne_ab1_R : (a + b : ℝ) + 1 ≠ 0 := by positivity
    have hne_a1_R : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (2 : ℝ) * ((a + b : ℝ) + 1) * ((a : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hfac_ne
    linear_combination hprod_ch

/-- Product formula for `choose(B, a) / choose(2B, 2a)`. -/
private lemma choose_div_choose_two_mul_eq_prod {B a : ℕ} (haB : a ≤ B) :
    ((B.choose a : ℝ) / ((2 * B).choose (2 * a) : ℝ)) =
      (∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range a, ((2 * B - 2 * j - 1 : ℕ) : ℝ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← div_mul_div_comm, ← ih (by omega),
      mul_comm ((B.choose a : ℝ) / ((2 * B).choose (2 * a) : ℝ))]
    have hstep_num : ((B.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) =
        (B.choose a : ℝ) * ((B - a : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq B a
    have hstep_den : (((2 * B).choose (2 * (a + 1)) : ℝ) *
        (((2 * a + 2 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ))) =
        ((2 * B).choose (2 * a) : ℝ) *
          (((2 * B - 2 * a : ℕ) : ℝ) * ((2 * B - 2 * a - 1 : ℕ) : ℝ)) := by
      have h1 := Nat.choose_succ_right_eq (2 * B) (2 * a + 1)
      have h2 := Nat.choose_succ_right_eq (2 * B) (2 * a)
      have ha2 : 2 * (a + 1) = 2 * a + 2 := by omega
      have hs1 : 2 * B - (2 * a + 1) = 2 * B - 2 * a - 1 := by omega
      rw [ha2]
      have hnat : (2 * B).choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1)) =
          (2 * B).choose (2 * a) * ((2 * B - 2 * a) * (2 * B - 2 * a - 1)) := by
        have h1' : (2 * B).choose (2 * a + 2) * (2 * a + 2) =
            (2 * B).choose (2 * a + 1) * (2 * B - 2 * a - 1) := by
          simpa [Nat.add_assoc, hs1] using h1
        calc (2 * B).choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1))
            = ((2 * B).choose (2 * a + 2) * (2 * a + 2)) * (2 * a + 1) := by ring
          _ = ((2 * B).choose (2 * a + 1) * (2 * a + 1)) * (2 * B - 2 * a - 1) := by
              rw [h1']; ring
          _ = (2 * B).choose (2 * a) * ((2 * B - 2 * a) * (2 * B - 2 * a - 1)) := by
              rw [h2]; ring
      exact_mod_cast hnat
    have hne1 : ((2 * B).choose (2 * (a + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hne2 : ((2 * B - 2 * a - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ 2 * B - 2 * a - 1 := by omega
      positivity
    have hne3 : ((2 * B).choose (2 * a) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [div_mul_div_comm, div_eq_div_iff hne1 (mul_ne_zero hne2 hne3)]
    have hcast_a : ((2 * a + 2 : ℕ) : ℝ) = 2 * ((a + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast_b : ((2 * B - 2 * a : ℕ) : ℝ) = 2 * ((B - a : ℕ) : ℝ) := by
      have hnat_b : 2 * B - 2 * a = 2 * (B - a) := by omega
      rw [hnat_b, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast_a, hcast_b] at hstep_den
    have hne_a1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc (B.choose (a + 1) : ℝ) * (((2 * B - 2 * a - 1 : ℕ) : ℝ) * ((2 * B).choose (2 * a) : ℝ))
        = ((B.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) *
            (((2 * B - 2 * a - 1 : ℕ) : ℝ) * ((2 * B).choose (2 * a) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
            field_simp [hne_a1]
      _ = ((B.choose a : ℝ) * ((B - a : ℕ) : ℝ)) *
            (((2 * B - 2 * a - 1 : ℕ) : ℝ) * ((2 * B).choose (2 * a) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
            rw [hstep_num]
      _ = (B.choose a : ℝ) *
            (((2 * B).choose (2 * a) : ℝ) *
              (2 * ((B - a : ℕ) : ℝ) * ((2 * B - 2 * a - 1 : ℕ) : ℝ))) /
            (2 * ((a + 1 : ℕ) : ℝ)) := by
            field_simp [hne_a1]
      _ = (B.choose a : ℝ) *
            (((2 * B).choose (2 * (a + 1)) : ℝ) *
              (2 * ((a + 1 : ℕ) : ℝ) * ((2 * a + 1 : ℕ) : ℝ))) /
            (2 * ((a + 1 : ℕ) : ℝ)) := by
            rw [← hstep_den]
      _ = ((2 * a + 1 : ℕ) : ℝ) * (B.choose a : ℝ) * ((2 * B).choose (2 * (a + 1)) : ℝ) := by
            field_simp [hne_a1]

/-- Monotonicity of finite products of non-negative reals. -/
private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Upper bound `choose(B, a) / choose(2B, 2a) ≤ (a / B) ^ a` whenever `2 * a ≤ B` and `1 ≤ B`. -/
private lemma choose_div_choose_two_mul_le {B a : ℕ} (hAB : 2 * a ≤ B) (hB : 1 ≤ B) :
    ((B.choose a : ℝ) / ((2 * B).choose (2 * a) : ℝ)) ≤ ((a : ℝ) / (B : ℝ)) ^ a := by
  rw [choose_div_choose_two_mul_eq_prod (by omega), div_pow]
  have hnum_le : ∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ) ≤ (a : ℝ) ^ a := by
    have hsq : (∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ)) ^ 2 ≤ ((a : ℝ) ^ a) ^ 2 := by
      have hrefl : (∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range a, ((2 * (a - 1 - j) + 1 : ℕ) : ℝ) := by
        refine Finset.prod_bij (fun j _ ↦ a - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨a - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          congr 2; omega
      calc (∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ)) ^ 2
          = (∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ)) *
              (∏ j ∈ Finset.range a, ((2 * (a - 1 - j) + 1 : ℕ) : ℝ)) := by
              rw [sq, ← hrefl]
        _ = ∏ j ∈ Finset.range a,
              (((2 * j + 1 : ℕ) : ℝ) * ((2 * (a - 1 - j) + 1 : ℕ) : ℝ)) := by
              rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ _j ∈ Finset.range a, (a : ℝ) ^ 2 := by
              refine finset_prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              have hnat : (2 * j + 1) * (2 * (a - 1 - j) + 1) ≤ a ^ 2 := by
                have hsum : (2 * j + 1) + (2 * (a - 1 - j) + 1) = 2 * a := by omega
                nlinarith [sq_nonneg ((2 * j + 1 : ℤ) - (2 * (a - 1 - j) + 1 : ℤ))]
              exact_mod_cast hnat
        _ = ((a : ℝ) ^ a) ^ 2 := by
              rw [Finset.prod_const, Finset.card_range]; ring
    nlinarith [Finset.prod_nonneg (s := Finset.range a)
        (fun (j : ℕ) (_ : j ∈ Finset.range a) ↦ (Nat.cast_nonneg (2 * j + 1) : (0 : ℝ) ≤ _)),
      pow_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) a]
  have hden_ge : (B : ℝ) ^ a ≤ ∏ j ∈ Finset.range a, ((2 * B - 2 * j - 1 : ℕ) : ℝ) := by
    have hsq : ((B : ℝ) ^ a) ^ 2 ≤ (∏ j ∈ Finset.range a, ((2 * B - 2 * j - 1 : ℕ) : ℝ)) ^ 2 := by
      have hrefl : (∏ j ∈ Finset.range a, ((2 * B - 2 * j - 1 : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range a, ((2 * B - 2 * (a - 1 - j) - 1 : ℕ) : ℝ) := by
        refine Finset.prod_bij (fun j _ ↦ a - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨a - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          congr 2; omega
      calc ((B : ℝ) ^ a) ^ 2
          = ∏ _j ∈ Finset.range a, (B : ℝ) ^ 2 := by
              rw [Finset.prod_const, Finset.card_range]; ring
        _ ≤ ∏ j ∈ Finset.range a,
              (((2 * B - 2 * j - 1 : ℕ) : ℝ) * ((2 * B - 2 * (a - 1 - j) - 1 : ℕ) : ℝ)) := by
              refine finset_prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              have hnat : B ^ 2 ≤ (2 * B - 2 * j - 1) * (2 * B - 2 * (a - 1 - j) - 1) := by
                have hz : ((B : ℤ)) ^ 2 ≤
                    (2 * (B : ℤ) - 2 * (j : ℤ) - 1) *
                      (2 * (B : ℤ) - 2 * ((a : ℤ) - 1 - (j : ℤ)) - 1) := by
                  have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
                  have hja : (j : ℤ) + 1 ≤ a := by exact_mod_cast hj
                  have haB : 2 * (a : ℤ) ≤ B := by exact_mod_cast hAB
                  nlinarith [sq_nonneg
                    ((2 * (B : ℤ) - 2 * (j : ℤ) - 1) -
                      (2 * (B : ℤ) - 2 * ((a : ℤ) - 1 - (j : ℤ)) - 1))]
                have hcast :
                    (((2 * B - 2 * j - 1) * (2 * B - 2 * (a - 1 - j) - 1) : ℕ) : ℤ) =
                    (2 * (B : ℤ) - 2 * (j : ℤ) - 1) *
                      (2 * (B : ℤ) - 2 * ((a : ℤ) - 1 - (j : ℤ)) - 1) := by
                  have hc1 : (((2 * B - 2 * j - 1 : ℕ)) : ℤ) =
                      2 * (B : ℤ) - 2 * (j : ℤ) - 1 := by omega
                  have hc2 : (((2 * B - 2 * (a - 1 - j) - 1 : ℕ)) : ℤ) =
                      2 * (B : ℤ) - 2 * ((a : ℤ) - 1 - (j : ℤ)) - 1 := by omega
                  rw [Nat.cast_mul, hc1, hc2]
                exact_mod_cast (hz.trans_eq hcast.symm)
              exact_mod_cast hnat
        _ = (∏ j ∈ Finset.range a, ((2 * B - 2 * j - 1 : ℕ) : ℝ)) *
              (∏ j ∈ Finset.range a, ((2 * B - 2 * (a - 1 - j) - 1 : ℕ) : ℝ)) := by
              rw [← Finset.prod_mul_distrib]
        _ = (∏ j ∈ Finset.range a, ((2 * B - 2 * j - 1 : ℕ) : ℝ)) ^ 2 := by
              rw [sq, ← hrefl]
    nlinarith [Finset.prod_nonneg (s := Finset.range a)
        (fun (j : ℕ) (_ : j ∈ Finset.range a) ↦
          (Nat.cast_nonneg (2 * B - 2 * j - 1) : (0 : ℝ) ≤ _)),
      pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) a]
  have hBpow_pos : (0 : ℝ) < (B : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hB) a
  exact div_le_div₀ (by positivity) hnum_le hBpow_pos hden_ge

/-- Elementary binomial upper bound `n.choose i * 2 ^ (i - 1) ≤ n ^ i` for `1 ≤ i`. -/
private lemma choose_mul_two_pow_le (n i : ℕ) (hi : 1 ≤ i) :
    n.choose i * 2 ^ (i - 1) ≤ n ^ i := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hch : n.choose (j + 2) * (j + 2) ≤ n.choose (j + 1) * n := by
        have hnat : n.choose (j + 2) * (j + 2) = n.choose (j + 1) * (n - (j + 1)) :=
          Nat.choose_succ_right_eq n (j + 1)
        have hsub : n - (j + 1) ≤ n := by omega
        rw [hnat]
        exact Nat.mul_le_mul_left _ hsub
      have h2 : n.choose (j + 2) * 2 ≤ n.choose (j + 1) * n := by
        have : n.choose (j + 2) * 2 ≤ n.choose (j + 2) * (j + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        exact this.trans hch
      calc n.choose (j + 2) * 2 ^ (j + 1)
          = (n.choose (j + 2) * 2) * 2 ^ j := by rw [pow_succ']; ring
        _ ≤ (n.choose (j + 1) * n) * 2 ^ j := Nat.mul_le_mul_right _ h2
        _ = (n.choose (j + 1) * 2 ^ j) * n := by ring
        _ ≤ n ^ (j + 1) * n := Nat.mul_le_mul_right _ (ih (by omega))
        _ = n ^ (j + 2) := by ring

/-- Sum of descending powers of two:
`(∑ i ∈ Finset.range (k + 1), 2 ^ (k - i)) + 1 ≤ 2 ^ (k + 1)`. -/
private lemma sum_two_pow_sub_le (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), 2 ^ (k - i)) + 1 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self _
    have hrew : ∑ i ∈ Finset.range (k + 1), 2 ^ (k + 1 - i) =
        2 * ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have heq : k + 1 - i = (k - i) + 1 := by omega
      rw [heq, pow_succ']
    rw [hsub, hrew, pow_succ']
    omega

/-- Elementary factorial lower bound `s ^ s ≤ 3 ^ s * s !`. -/
private lemma pow_le_three_pow_mul_factorial (s : ℕ) : s ^ s ≤ 3 ^ s * s ! := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hbin : (s + 1) ^ (s + 1) ≤ 3 * (s + 1) * s ^ s := by
      cases s with
      | zero => simp
      | succ k =>
        have hstep : 2 ^ k * (k + 2) ^ (k + 1) ≤ 2 ^ k * (3 * (k + 1) ^ (k + 1)) := by
          have hexp : (k + 2) ^ (k + 1) =
              ∑ i ∈ Finset.range (k + 2),
                (k + 1).choose i * (k + 1) ^ (k + 1 - i) * 1 ^ i := by
            calc (k + 2) ^ (k + 1) = (1 + (k + 1)) ^ (k + 1) := by congr 1; omega
              _ = ∑ i ∈ Finset.range (k + 1 + 1),
                    1 ^ i * (k + 1) ^ (k + 1 - i) * (k + 1).choose i :=
                  add_pow 1 (k + 1) (k + 1)
              _ = ∑ i ∈ Finset.range (k + 2),
                    (k + 1).choose i * (k + 1) ^ (k + 1 - i) * 1 ^ i := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  ring
          rw [hexp, Finset.mul_sum, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, one_mul, pow_zero, mul_one, Nat.sub_zero]
          have htail : (∑ i ∈ Finset.range (k + 1),
              2 ^ k * ((k + 1).choose (i + 1) * (k + 1) ^ (k + 1 - (i + 1)) * 1 ^ (i + 1))) ≤
              2 ^ (k + 1) * (k + 1) ^ (k + 1) := by
            calc (∑ i ∈ Finset.range (k + 1),
                  2 ^ k * ((k + 1).choose (i + 1) * (k + 1) ^ (k + 1 - (i + 1)) * 1 ^ (i + 1)))
                ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) * (k + 1) ^ (k + 1) := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  have hch := choose_mul_two_pow_le (k + 1) (i + 1) (by omega)
                  have hsub_i : k + 1 - (i + 1) = k - i := by omega
                  rw [hsub_i]
                  simp only [one_pow, mul_one]
                  have hpow2 : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
                    rw [← pow_add]; congr 1; omega
                  have hpowk : (k + 1) ^ (k + 1) = (k + 1) ^ (i + 1) * (k + 1) ^ (k - i) := by
                    rw [← pow_add]; congr 1; omega
                  calc 2 ^ k * ((k + 1).choose (i + 1) * (k + 1) ^ (k - i))
                      = ((k + 1).choose (i + 1) * 2 ^ i) * (2 ^ (k - i) * (k + 1) ^ (k - i)) := by
                          rw [hpow2]; ring
                    _ ≤ (k + 1) ^ (i + 1) * (2 ^ (k - i) * (k + 1) ^ (k - i)) :=
                          Nat.mul_le_mul_right _ hch
                    _ = 2 ^ (k - i) * (k + 1) ^ (k + 1) := by rw [hpowk]; ring
              _ = (∑ i ∈ Finset.range (k + 1), 2 ^ (k - i)) * (k + 1) ^ (k + 1) := by
                  rw [Finset.sum_mul]
              _ ≤ 2 ^ (k + 1) * (k + 1) ^ (k + 1) :=
                  Nat.mul_le_mul_right _ (Nat.le_of_succ_le (sum_two_pow_sub_le k))
          have h3 : 2 ^ k * (3 * (k + 1) ^ (k + 1)) =
              2 ^ (k + 1) * (k + 1) ^ (k + 1) + 2 ^ k * (k + 1) ^ (k + 1) := by
            rw [pow_succ']; ring
          rw [h3]
          exact Nat.add_le_add_right htail _
        have hpos2 : 0 < 2 ^ k := Nat.two_pow_pos k
        have hle := Nat.le_of_mul_le_mul_left hstep hpos2
        have hadd : k + 1 + 1 = k + 2 := by omega
        rw [hadd, pow_succ']
        have hmul := Nat.mul_le_mul_left (k + 2) hle
        linarith
    calc (s + 1) ^ (s + 1) ≤ 3 * (s + 1) * s ^ s := hbin
      _ ≤ 3 * (s + 1) * (3 ^ s * s !) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (s + 1) * (s + 1) ! := by rw [Nat.factorial_succ, pow_succ']; ring

/-- Upper bound `((2 * m).choose s : ℝ) ≤ (6 * m / s) ^ s` for `1 ≤ s`. -/
private lemma choose_two_mul_le_six_mul_div_pow (m s : ℕ) (hs : 1 ≤ s) :
    ((2 * m).choose s : ℝ) ≤ (6 * (m : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hdesc : ((2 * m).choose s : ℝ) * (s ! : ℝ) ≤ (2 * (m : ℝ)) ^ s := by
    have h1 : (2 * m).choose s * s ! = (2 * m).descFactorial s := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : (2 * m).descFactorial s ≤ (2 * m) ^ s := Nat.descFactorial_le_pow (2 * m) s
    exact_mod_cast (h1.trans_le h2)
  have hfac : (s : ℝ) ^ s ≤ 3 ^ s * (s ! : ℝ) := by
    exact_mod_cast pow_le_three_pow_mul_factorial s
  rw [div_pow, le_div_iff₀ (pow_pos hs_pos s)]
  calc ((2 * m).choose s : ℝ) * (s : ℝ) ^ s
      ≤ ((2 * m).choose s : ℝ) * (3 ^ s * (s ! : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
    _ = 3 ^ s * (((2 * m).choose s : ℝ) * (s ! : ℝ)) := by ring
    _ ≤ 3 ^ s * (2 * (m : ℝ)) ^ s := mul_le_mul_of_nonneg_left hdesc (by positivity)
    _ = (6 * (m : ℝ)) ^ s := by rw [← mul_pow]; congr 1; ring

/-- Upper bound on the summed cut probability for fixed cut-side size `10 ≤ s ≤ m` and crossing
count `0 ≤ c ≤ 7` with `Even (9 * s - c)`. -/
private lemma cut_pair_term_bound {m s c : ℕ} (hs10 : 10 ≤ s) (hsm : s ≤ m) (hc7 : c ≤ 7)
    (hpar : Even (9 * s - c)) :
    (((2 * m).choose s : ℝ) * ((9 * s).choose c : ℝ) * ((9 * s - c - 1)‼ : ℝ) *
      (((9 * (2 * m - s)).descFactorial c : ℝ) * ((9 * (2 * m - s) - c - 1)‼ : ℝ))) /
      ((18 * m - 1)‼ : ℝ) ≤
      (9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7 *
        ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hpar with ⟨a, ha⟩
  have ha2 : 9 * s - c = 2 * a := by omega
  have hcompl_even : Even (9 * (2 * m - s) - c) := by
    have htot : (9 * s - c) + (9 * (2 * m - s) - c) = 2 * (9 * m - c) := by omega
    exact ⟨9 * m - c - a, by omega⟩
  rcases hcompl_even with ⟨b, hb⟩
  have hb2 : 9 * (2 * m - s) - c = 2 * b := by omega
  have hab : a + b = 9 * m - c := by omega
  have ha_ge : 4 * s ≤ a := by omega
  have ha_le : 2 * a ≤ 9 * s := by omega
  have hab_ge : 9 * m - 7 ≤ a + b := by omega
  have hdf_mon : ((2 * (a + b) - 1)‼ : ℝ) ≤ ((18 * m - 1)‼ : ℝ) := by
    exact_mod_cast doubleFactorial_mono (by omega : 2 * (a + b) - 1 ≤ 18 * m - 1)
  have hdf_ratio :
      (((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ) ≤
        ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s) := by
    have h1 : (((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ) ≤
        (((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((2 * (a + b) - 1)‼ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)) hdf_mon
    rw [doubleFactorial_mul_div_eq_choose_div] at h1
    have h2 := choose_div_choose_two_mul_le (by omega : 2 * a ≤ a + b) (by omega)
    have hbase_le : (a : ℝ) / ((a + b : ℕ) : ℝ) ≤ (9 * (s : ℝ)) / (16 * (m : ℝ)) := by
      have hd1 : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
        have : 1 ≤ a + b := by omega
        positivity
      have hd2 : (0 : ℝ) < 16 * (m : ℝ) := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      have hnat : a * (16 * m) ≤ (9 * s) * (a + b) := by
        have h1' : a * (16 * m) = 8 * ((2 * a) * m) := by ring
        have h2' : (2 * a) * m ≤ (9 * s) * m := Nat.mul_le_mul_right m ha_le
        have hm7 : 7 ≤ m := by omega
        have hsm_le : 63 * s ≤ 9 * (s * m) := by nlinarith
        have hab7 : 9 * m ≤ a + b + 7 := by omega
        have hsm2 : 81 * (s * m) ≤ 9 * s * (a + b + 7) := by nlinarith
        linarith
      exact_mod_cast hnat
    have hpow_a : ((a : ℝ) / ((a + b : ℕ) : ℝ)) ^ a ≤
        ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ a :=
      pow_le_pow_left₀ (by positivity) hbase_le a
    have hbase_le1 : (9 * (s : ℝ)) / (16 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 9 * s ≤ 16 * m)
    have hpow_4s : ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ a ≤
        ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s) :=
      pow_le_pow_of_le_one (by positivity) hbase_le1 ha_ge
    exact h1.trans (h2.trans (hpow_a.trans hpow_4s))
  have hch_c : ((9 * s).choose c : ℝ) ≤ (9 * (s : ℝ)) ^ 7 := by
    have h1 : (9 * s).choose c ≤ (9 * s) ^ c := Nat.choose_le_pow (9 * s) c
    have h2 : (9 * s) ^ c ≤ (9 * s) ^ 7 := Nat.pow_le_pow_right (by omega) hc7
    exact_mod_cast (h1.trans h2)
  have hdesc_c : ((9 * (2 * m - s)).descFactorial c : ℝ) ≤ (18 * (m : ℝ)) ^ 7 := by
    have h1 : (9 * (2 * m - s)).descFactorial c ≤ (9 * (2 * m - s)) ^ c :=
      Nat.descFactorial_le_pow _ _
    have h2 : (9 * (2 * m - s)) ^ c ≤ (18 * m) ^ c := Nat.pow_le_pow_left (by omega) c
    have h3 : (18 * m) ^ c ≤ (18 * m) ^ 7 := Nat.pow_le_pow_right (by omega) hc7
    exact_mod_cast (h1.trans (h2.trans h3))
  have hbin_s := choose_two_mul_le_six_mul_div_pow m s (by omega)
  have hprod_le :
      ((6 * (m : ℝ) / (s : ℝ)) ^ s) * ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s) ≤
        ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s := by
    have h4s : ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s) =
        (((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ 4) ^ s := by
      rw [← pow_mul, mul_comm]
    rw [h4s, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have hid : (6 * (m : ℝ) / (s : ℝ)) * ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ 4 =
        (39366 / 65536 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3 := by
      field_simp [hm_pos.ne', hs_pos.ne']
      ring
    rw [hid]
    have hcub_nn : 0 ≤ ((s : ℝ) / (m : ℝ)) ^ 3 := by positivity
    nlinarith
  rw [ha2, hb2]
  have h12 : ((9 * s).choose c : ℝ) * ((9 * (2 * m - s)).descFactorial c : ℝ) ≤
      (9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7 := by
    calc ((9 * s).choose c : ℝ) * ((9 * (2 * m - s)).descFactorial c : ℝ)
        ≤ (9 * (s : ℝ)) ^ 7 * ((9 * (2 * m - s)).descFactorial c : ℝ) :=
          mul_le_mul_of_nonneg_right hch_c (Nat.cast_nonneg _)
      _ ≤ (9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7 :=
          mul_le_mul_of_nonneg_left hdesc_c (by positivity)
  have h34 : ((2 * m).choose s : ℝ) *
      ((((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ)) ≤
      ((6 * (m : ℝ) / (s : ℝ)) ^ s) * ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s) := by
    calc ((2 * m).choose s : ℝ) *
          ((((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ))
        ≤ ((6 * (m : ℝ) / (s : ℝ)) ^ s) *
            ((((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ)) :=
          mul_le_mul_of_nonneg_right hbin_s (by positivity)
      _ ≤ ((6 * (m : ℝ) / (s : ℝ)) ^ s) * ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s) :=
          mul_le_mul_of_nonneg_left hdf_ratio (by positivity)
  calc (((2 * m).choose s : ℝ) * ((9 * s).choose c : ℝ) * ((2 * a - 1)‼ : ℝ) *
        (((9 * (2 * m - s)).descFactorial c : ℝ) * ((2 * b - 1)‼ : ℝ))) / ((18 * m - 1)‼ : ℝ)
      = (((9 * s).choose c : ℝ) * ((9 * (2 * m - s)).descFactorial c : ℝ)) *
          (((2 * m).choose s : ℝ) *
            ((((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ))) := by ring
    _ ≤ ((9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7) *
          (((2 * m).choose s : ℝ) *
            ((((2 * a - 1)‼ : ℝ) * ((2 * b - 1)‼ : ℝ)) / ((18 * m - 1)‼ : ℝ))) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
    _ ≤ ((9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7) *
          (((6 * (m : ℝ) / (s : ℝ)) ^ s) * ((9 * (s : ℝ)) / (16 * (m : ℝ))) ^ (4 * s)) :=
        mul_le_mul_of_nonneg_left h34 (by positivity)
    _ ≤ ((9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7) *
          (((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7 *
          ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s := by ring

/-- **Asymptotic almost sure 8-edge-connectivity**:
Asymptotically almost all `9`-regular simple graphs in $\mathcal{G}_{2m, 9}$ are
`8`-edge-connected as $m \to \infty$. -/
theorem tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight :
    Tendsto
      (fun m : ℕ ↦
        (SimpleGraph.uniformPrescribedDegreeMeasure (Function.const (Fin (2 * m)) 9)).real
          {G : SimpleGraph (Fin (2 * m)) | G.IsEdgeConnected 8})
      atTop (𝓝 1) := by
  classical
  let l : Filter ℕ := Filter.map (fun m : ℕ ↦ 2 * m) atTop
  have hl : l ≤ atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩
  have hconfig : Tendsto
      (fun m : ℕ ↦
        (nineConfigMeasure (2 * m)).real
          {σ : NinePairing (2 * m) |
            SimpleGraph.IsSimplePairing σ →
              (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8})
      atTop (𝓝 1) := by
    suffices hbad : Tendsto
        (fun m : ℕ ↦
          (nineConfigMeasure (2 * m)).real
            {σ : NinePairing (2 * m) |
              SimpleGraph.IsSimplePairing σ ∧
                ¬ (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8})
        atTop (𝓝 0) by
      have hcomp : ∀ m : ℕ,
          (nineConfigMeasure (2 * m)).real
            {σ : NinePairing (2 * m) |
              SimpleGraph.IsSimplePairing σ →
                (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8} =
          1 - (nineConfigMeasure (2 * m)).real
            {σ : NinePairing (2 * m) |
              SimpleGraph.IsSimplePairing σ ∧
                ¬ (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8} := by
        intro m
        have : IsProbabilityMeasure (nineConfigMeasure (2 * m)) :=
          isProbabilityMeasure_nineConfigMeasure (even_two_mul m)
        have huniv :
            ({σ : NinePairing (2 * m) |
              SimpleGraph.IsSimplePairing σ →
                (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8} :
              Set (NinePairing (2 * m))) =
            {σ : NinePairing (2 * m) |
              SimpleGraph.IsSimplePairing σ ∧
                ¬ (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8}ᶜ := by
          ext σ
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          tauto
        rw [huniv, probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]
      simp_rw [hcomp]
      simpa using tendsto_const_nhds.sub hbad
    let C0 : ℝ := 8 * (9 : ℝ) ^ 7 * (18 : ℝ) ^ 7
    have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
    have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
        ⟨b ^ 2, fun m hm ↦ Nat.le_sqrt.mpr (by simpa [sq] using hm)⟩
    have hupper_lim : Tendsto
        (fun m : ℕ ↦ C0 / (m : ℝ) ^ 3 +
          C0 * (2 : ℝ) ^ 15 * ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ) *
            Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ C0 / (m : ℝ) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      have hc_log : 0 < -Real.log (2 / 3) := by
        rw [neg_pos]
        exact Real.log_neg (by norm_num) (by norm_num)
      have h30 : Tendsto (fun x : ℝ ↦ x ^ (30 : ℝ) * Real.exp (-(-Real.log (2 / 3)) * x))
          atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 30 (-Real.log (2 / 3)) hc_log
      have h2 := (h30.comp (tendsto_natCast_atTop_atTop.comp hsqrt_atTop)).const_mul
        (C0 * (2 : ℝ) ^ 15)
      simpa [mul_assoc] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 100] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let BadSet := {σ : NinePairing (2 * m) |
      SimpleGraph.IsSimplePairing σ ∧
        ¬ (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8}
    let Cuts := (Finset.Icc 10 m).biUnion fun s ↦
      ((Finset.univ : Finset (Fin (2 * m))).powersetCard s).biUnion fun S ↦
        (Finset.range 8).biUnion fun c ↦
          (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
            #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c
    have hsub_cuts : ∀ σ ∈ BadSet, σ ∈ Cuts := by
      intro σ ⟨hsimple, hnotconn⟩
      change ¬ (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected ((8 : ℕ) : ℕ∞) at hnotconn
      rw [SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset] at hnotconn
      push Not at hnotconn
      rcases hnotconn with ⟨S₀, hS₀_ne, hS₀_univ, hcut₀⟩
      have hS₀_pos : 1 ≤ #S₀ := Finset.card_pos.mpr hS₀_ne
      have hS₀_lt : #S₀ < 2 * m := by
        rcases hS₀_univ with ⟨w, hw⟩
        have hw' : w ∉ S₀ := Finset.mem_compl.mp hw
        have hlt := Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr fun (h : S₀ = Finset.univ) ↦
            hw' (by rw [h]; exact Finset.mem_univ w))
        simpa using hlt
      let S : Finset (Fin (2 * m)) := if #S₀ ≤ m then S₀ else S₀ᶜ
      have hs_le : #S ≤ m := by
        dsimp only [S]
        split_ifs with h
        · exact h
        · rw [Finset.card_compl, Fintype.card_fin]; omega
      have hs_pos : 1 ≤ #S := by
        dsimp only [S]
        split_ifs with h
        · exact hS₀_pos
        · rw [Finset.card_compl, Fintype.card_fin]; omega
      have hcut_S : #((SimpleGraph.pairingToSimpleGraph σ).edgeBoundaryFinset S) < 8 := by
        dsimp only [S]
        split_ifs with h
        · exact hcut₀
        · rw [SimpleGraph.edgeBoundaryFinset_compl]; exact hcut₀
      have hs10 : 10 ≤ #S := by
        by_contra hlt10
        have h9 := nineRegular_card_edgeBoundaryFinset_ge_nine
          (fun v ↦ hsimple.degree_pairingToSimpleGraph v) hs_pos (by omega)
        omega
      let c := #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S}
      have hc8 : c < 8 := by
        dsimp only [c]
        rw [card_crossHalfEdges_eq_card_edgeBoundaryFinset hsimple S]
        exact hcut_S
      dsimp only [Cuts]
      rw [Finset.mem_biUnion]
      refine ⟨#S, Finset.mem_Icc.mpr ⟨hs10, hs_le⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_range.mpr hc8, ?_⟩
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_pairingFinset.mpr hsimple.isPairing, rfl⟩
    have hprob_le : (nineConfigMeasure (2 * m)).real BadSet ≤
        (#Cuts : ℝ) / ((18 * m - 1)‼ : ℝ) := by
      have hcard_tot : #(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) = (18 * m - 1)‼ := by
        have hcard_he : Fintype.card (NineHalfEdge (2 * m)) = 2 * (9 * m) := by
          rw [card_nineHalfEdge]; ring
        have h := SimpleGraph.card_pairingFinset hcard_he
        have heq : 2 * (9 * m) - 1 = 18 * m - 1 := by omega
        rwa [heq] at h
      have hmeas_eq : (nineConfigMeasure (2 * m)).real BadSet =
          (#((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦ σ ∈ BadSet) : ℝ) /
            ((18 * m - 1)‼ : ℝ) := by
        have hBadCoe : BadSet =
            ((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦ σ ∈ BadSet :
              Finset (NinePairing (2 * m))) := by
          ext σ
          simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_pairingFinset]
          exact ⟨fun h ↦ ⟨h.1.isPairing, h⟩, fun h ↦ h.2⟩
        conv_lhs => rw [hBadCoe]
        rw [nineConfigMeasure_def, SimpleGraph.configPairingMeasure_def, Measure.real_def,
          ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, hcard_tot]
        congr 1
        refine Nat.cast_inj.mpr (congrArg Finset.card ?_)
        ext σ; simp
      rw [hmeas_eq]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card fun σ hσ ↦
        hsub_cuts σ (Finset.mem_filter.mp hσ).2
    have hCuts_bound : (#Cuts : ℝ) / ((18 * m - 1)‼ : ℝ) ≤
        ∑ s ∈ Finset.Icc 10 m,
          C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
            ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s := by
      have hcard_le : (#Cuts : ℝ) ≤
          ∑ s ∈ Finset.Icc 10 m,
            ((2 * m).choose s : ℝ) *
              ∑ c ∈ Finset.range 8,
                if Even (9 * s - c) then
                  ((9 * s).choose c : ℝ) * ((9 * s - c - 1)‼ : ℝ) *
                    (((9 * (2 * m - s)).descFactorial c : ℝ) * ((9 * (2 * m - s) - c - 1)‼ : ℝ))
                else 0 := by
        have hnat : #Cuts ≤ ∑ s ∈ Finset.Icc 10 m,
            (2 * m).choose s *
              ∑ c ∈ Finset.range 8,
                if Even (9 * s - c) then
                  (9 * s).choose c * (9 * s - c - 1)‼ *
                    ((9 * (2 * m - s)).descFactorial c * (9 * (2 * m - s) - c - 1)‼)
                else 0 := by
          dsimp only [Cuts]
          refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun s hs ↦ ?_)
          have hs_ic := Finset.mem_Icc.mp hs
          refine (Finset.card_biUnion_le).trans ?_
          calc ∑ S ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard s,
                #((Finset.range 8).biUnion fun c ↦
                  (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
                    #{x : NineHalfEdge (2 * m) | x.1 ∈ S ∧ (σ x).1 ∉ S} = c)
              ≤ ∑ S ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard s,
                  ∑ c ∈ Finset.range 8,
                    if Even (9 * s - c) then
                      (9 * s).choose c * (9 * s - c - 1)‼ *
                        ((9 * (2 * m - s)).descFactorial c * (9 * (2 * m - s) - c - 1)‼)
                    else 0 := by
                refine Finset.sum_le_sum fun S hS ↦ ?_
                have hScard : #S = s := (Finset.mem_powersetCard.mp hS).2
                refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun c hc ↦ ?_)
                have hc8 : c < 8 := Finset.mem_range.mp hc
                have hb := card_pairingFinset_cross_eq_le S (by omega) c (by omega)
                rwa [hScard] at hb
            _ = _ := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]
        exact_mod_cast hnat
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))]
      refine hcard_le.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_ic := Finset.mem_Icc.mp hs
      rw [← div_le_iff₀ (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)), Finset.mul_sum,
        Finset.sum_div]
      have hterm_c : ∀ c ∈ Finset.range 8,
          (((2 * m).choose s : ℝ) *
            if Even (9 * s - c) then
              ((9 * s).choose c : ℝ) * ((9 * s - c - 1)‼ : ℝ) *
                (((9 * (2 * m - s)).descFactorial c : ℝ) * ((9 * (2 * m - s) - c - 1)‼ : ℝ))
            else 0) /
            ((18 * m - 1)‼ : ℝ) ≤
          (9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7 *
            ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s := by
        intro c hc
        have hc7 : c ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        by_cases hpar : Even (9 * s - c)
        · simp only [hpar, ↓reduceIte]
          have hb := cut_pair_term_bound hs_ic.1 hs_ic.2 hc7 hpar
          linarith [show (((2 * m).choose s : ℝ) *
              (((9 * s).choose c : ℝ) * ((9 * s - c - 1)‼ : ℝ) *
                (((9 * (2 * m - s)).descFactorial c : ℝ) * ((9 * (2 * m - s) - c - 1)‼ : ℝ)))) /
              ((18 * m - 1)‼ : ℝ) =
            (((2 * m).choose s : ℝ) * ((9 * s).choose c : ℝ) * ((9 * s - c - 1)‼ : ℝ) *
              (((9 * (2 * m - s)).descFactorial c : ℝ) * ((9 * (2 * m - s) - c - 1)‼ : ℝ))) /
              ((18 * m - 1)‼ : ℝ) by ring]
        · simp only [hpar, ↓reduceIte, mul_zero, zero_div]
          positivity
      refine (Finset.sum_le_sum hterm_c).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [C0]
      have hpow_eq : (9 * (s : ℝ)) ^ 7 * (18 * (m : ℝ)) ^ 7 =
          (9 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 := by ring
      rw [hpow_eq]
      linarith
    have hsum_split :
        (∑ s ∈ Finset.Icc 10 m,
          C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
            ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s) ≤
        C0 / (m : ℝ) ^ 3 +
          C0 * (2 : ℝ) ^ 15 * ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ) *
            Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 10 m) (fun s ↦ s ^ 2 ≤ m)
        (fun s ↦ C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
          ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s)
      rw [← hsplit]
      refine add_le_add ?_ ?_
      · have hterm_small : ∀ s ∈ (Finset.Icc 10 m).filter (fun s ↦ s ^ 2 ≤ m),
            C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
              ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s ≤ C0 / (m : ℝ) ^ 4 := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hs_ic, hsq_le⟩
          have hs_ge := (Finset.mem_Icc.mp hs_ic).1
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
          have h23_le1 : ((2 / 3 : ℝ)) ^ s ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          have hnat_pow : s ^ (6 * s + 14) * m ^ 22 ≤ m ^ (6 * s) := by
            have h1 : s ^ (6 * s + 14) = (s ^ 2) ^ (3 * s + 7) := by rw [← pow_mul]; ring
            have h2 : (s ^ 2) ^ (3 * s + 7) ≤ m ^ (3 * s + 7) := Nat.pow_le_pow_left hsq_le _
            have h3 : m ^ (3 * s + 7) * m ^ 22 = m ^ (3 * s + 29) := by rw [← pow_add]
            have h4 : m ^ (3 * s + 29) ≤ m ^ (6 * s) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            calc s ^ (6 * s + 14) * m ^ 22
                ≤ m ^ (3 * s + 7) * m ^ 22 := Nat.mul_le_mul_right _ (h1.trans_le h2)
              _ = m ^ (3 * s + 29) := h3
              _ ≤ m ^ (6 * s) := h4
          have hreal_pow : (s : ℝ) ^ (3 * s + 7) / (m : ℝ) ^ (3 * s) ≤ 1 / (m : ℝ) ^ 11 := by
            rw [div_le_div_iff₀ (pow_pos hm_pos _) (pow_pos hm_pos _), one_mul]
            have hsq_ineq :
                ((s : ℝ) ^ (3 * s + 7) * (m : ℝ) ^ 11) ^ 2 ≤ ((m : ℝ) ^ (3 * s)) ^ 2 := by
              have hcast : ((s : ℝ) ^ (3 * s + 7) * (m : ℝ) ^ 11) ^ 2 =
                  ((s ^ (6 * s + 14) * m ^ 22 : ℕ) : ℝ) := by
                push_cast; ring
              have hcast2 : ((m : ℝ) ^ (3 * s)) ^ 2 = ((m ^ (6 * s) : ℕ) : ℝ) := by
                push_cast; ring
              rw [hcast, hcast2]
              exact_mod_cast hnat_pow
            nlinarith [pow_nonneg hs_pos.le (3 * s + 7), pow_nonneg hm_pos.le 11,
              pow_nonneg hm_pos.le (3 * s)]
          have hrew : C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
              ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s =
              C0 * ((2 / 3 : ℝ) ^ s) * (m : ℝ) ^ 7 *
                ((s : ℝ) ^ (3 * s + 7) / (m : ℝ) ^ (3 * s)) := by
            rw [mul_pow, div_pow, ← pow_mul ((s : ℝ) / (m : ℝ)) 3 s]
            have hsp : (s : ℝ) ^ (3 * s + 7) = (s : ℝ) ^ 7 * (s : ℝ) ^ (3 * s) := by
              rw [pow_add]; ring
            rw [hsp]
            ring
          rw [hrew]
          calc C0 * ((2 / 3 : ℝ) ^ s) * (m : ℝ) ^ 7 *
                ((s : ℝ) ^ (3 * s + 7) / (m : ℝ) ^ (3 * s))
              ≤ C0 * 1 * (m : ℝ) ^ 7 * (1 / (m : ℝ) ^ 11) := by gcongr
            _ = C0 / (m : ℝ) ^ 4 := by
                have hm11 : (m : ℝ) ^ 11 = (m : ℝ) ^ 7 * (m : ℝ) ^ 4 := by rw [← pow_add]
                rw [hm11]
                field_simp [hm_pos.ne']
        refine (Finset.sum_le_sum hterm_small).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le_m : (((Finset.Icc 10 m).filter (fun s ↦ s ^ 2 ≤ m)).card : ℝ) ≤ (m : ℝ) := by
          have h1 : ((Finset.Icc 10 m).filter (fun s ↦ s ^ 2 ≤ m)).card ≤ (Finset.Icc 10 m).card :=
            Finset.card_filter_le _ _
          have h2 : (Finset.Icc 10 m).card ≤ m := by rw [Nat.card_Icc]; omega
          exact_mod_cast (h1.trans h2)
        calc (((Finset.Icc 10 m).filter (fun s ↦ s ^ 2 ≤ m)).card : ℝ) * (C0 / (m : ℝ) ^ 4)
            ≤ (m : ℝ) * (C0 / (m : ℝ) ^ 4) := by gcongr
          _ = C0 / (m : ℝ) ^ 3 := by
              have hm4 : (m : ℝ) ^ 4 = (m : ℝ) * (m : ℝ) ^ 3 := by rw [pow_succ']
              rw [hm4]
              field_simp [hm_pos.ne']
      · have hterm_large : ∀ s ∈ (Finset.Icc 10 m).filter (fun s ↦ ¬ s ^ 2 ≤ m),
            C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
              ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s ≤
            C0 * (m : ℝ) ^ 14 * (2 / 3 : ℝ) ^ (Nat.sqrt m) := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hs_ic, hsq_gt⟩
          rcases Finset.mem_Icc.mp hs_ic with ⟨_, hsm⟩
          have hs_le_m : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hsm
          have hsm_div : ((s : ℝ) / (m : ℝ)) ^ 3 ≤ 1 :=
            pow_le_one₀ (by positivity) ((div_le_one hm_pos).mpr hs_le_m)
          have hbase_le : ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s ≤ (2 / 3 : ℝ) ^ s :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) s
          have hsqrt_le : Nat.sqrt m ≤ s := by
            by_contra hlt
            have h1 : s ≤ Nat.sqrt m := by omega
            have h2 : s ^ 2 ≤ (Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left h1 2
            have h3 : (Nat.sqrt m) ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
            omega
          have h23_pow : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ (Nat.sqrt m) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hsqrt_le
          have hs7 : (s : ℝ) ^ 7 ≤ (m : ℝ) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_m 7
          calc C0 * (s : ℝ) ^ 7 * (m : ℝ) ^ 7 *
                ((2 / 3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 3) ^ s
              ≤ C0 * (m : ℝ) ^ 7 * (m : ℝ) ^ 7 * (2 / 3 : ℝ) ^ (Nat.sqrt m) := by
                gcongr
                exact hbase_le.trans h23_pow
            _ = C0 * (m : ℝ) ^ 14 * (2 / 3 : ℝ) ^ (Nat.sqrt m) := by ring
        refine (Finset.sum_le_sum hterm_large).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le_m :
            (((Finset.Icc 10 m).filter (fun s ↦ ¬ s ^ 2 ≤ m)).card : ℝ) ≤ (m : ℝ) := by
          have h1 :
              ((Finset.Icc 10 m).filter (fun s ↦ ¬ s ^ 2 ≤ m)).card ≤ (Finset.Icc 10 m).card :=
            Finset.card_filter_le _ _
          have h2 : (Finset.Icc 10 m).card ≤ m := by rw [Nat.card_Icc]; omega
          exact_mod_cast (h1.trans h2)
        have hm_le_sq : (m : ℝ) ≤ 2 * ((Nat.sqrt m : ℕ) : ℝ) ^ 2 := by
          have hsq10 : 10 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
          have hlt_sq : m < (Nat.sqrt m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
          have h2sq : (Nat.sqrt m + 1) ^ 2 ≤ 2 * (Nat.sqrt m) ^ 2 := by nlinarith
          exact_mod_cast (lt_of_lt_of_le hlt_sq h2sq).le
        have hm15 : (m : ℝ) * (m : ℝ) ^ 14 ≤
            (2 : ℝ) ^ 15 * ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ) := by
          have hpow15 : (m : ℝ) ^ 15 ≤ (2 * ((Nat.sqrt m : ℕ) : ℝ) ^ 2) ^ 15 :=
            pow_le_pow_left₀ hm_pos.le hm_le_sq 15
          have hrpow : ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ) =
              (((Nat.sqrt m : ℕ) : ℝ) ^ 2) ^ 15 := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
          rw [mul_pow, ← hrpow] at hpow15
          calc (m : ℝ) * (m : ℝ) ^ 14 = (m : ℝ) ^ 15 := by ring
            _ ≤ (2 : ℝ) ^ 15 * ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ) := hpow15
        have h23_exp : (2 / 3 : ℝ) ^ (Nat.sqrt m) =
            Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
          congr 1
          ring
        rw [h23_exp]
        calc (((Finset.Icc 10 m).filter (fun s ↦ ¬ s ^ 2 ≤ m)).card : ℝ) *
              (C0 * (m : ℝ) ^ 14 * Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)))
            ≤ (m : ℝ) *
                (C0 * (m : ℝ) ^ 14 * Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ))) := by
              gcongr
          _ = C0 * ((m : ℝ) * (m : ℝ) ^ 14) *
                Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)) := by ring
          _ ≤ C0 * ((2 : ℝ) ^ 15 * ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ)) *
                Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)) := by
              gcongr
          _ = C0 * (2 : ℝ) ^ 15 * ((Nat.sqrt m : ℕ) : ℝ) ^ (30 : ℝ) *
                Real.exp (-(-Real.log (2 / 3)) * ((Nat.sqrt m : ℕ) : ℝ)) := by ring
    exact hprob_le.trans (hCuts_bound.trans hsum_split)
  let instMS : ∀ n : ℕ,
      MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (Function.const (Fin n) 9))) :=
    instMeasurableSpaceNinePairing
  have instMSC : ∀ n : ℕ,
      MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (Function.const (Fin n) 9))) :=
    instMeasurableSingletonClassNinePairing
  have htrans := SimpleGraph.tendsto_uniformRegularMeasure_of_configPairingMeasure
    (l := l) (d := 9) (by norm_num) hl
    (P := fun n G ↦ G.IsEdgeConnected 8)
    (Q := fun n σ ↦ SimpleGraph.IsSimplePairing σ →
      (SimpleGraph.pairingToSimpleGraph σ).IsEdgeConnected 8)
    (eventually_map.mpr (Eventually.of_forall fun m ↦ ⟨m * 9, by ring⟩))
    (fun _ _ hσ ↦ ⟨fun h ↦ h hσ, fun h _ ↦ h⟩)
    (Filter.tendsto_map'_iff.mpr hconfig)
  exact Filter.tendsto_map'_iff.mp htrans

/-- **Conditional Theorem on 8-Edge-Connected 9-Regular Graphs (`arXiv:2210.12103`, Section 3)**:
Conditioned on `8`-edge-connectivity (the hypothesis class of Jaeger's conjecture for $p = 2$),
asymptotically almost all simple `9`-regular graphs in $\mathcal{G}_{2m, 9}$ admit a modulo-`5`
orientation as $m \to \infty$. -/
theorem thm_jaegp_eight_edge_connected :
    Tendsto
      (fun m : ℕ ↦
        (ProbabilityTheory.cond
          (SimpleGraph.uniformPrescribedDegreeMeasure (Function.const (Fin (2 * m)) 9))
          {G : SimpleGraph (Fin (2 * m)) | G.IsEdgeConnected 8}).real
          {G : SimpleGraph (Fin (2 * m)) | G.HasModuloOrientation 5})
      atTop (𝓝 1) := by
  have hprob : ∀ᶠ m : ℕ in atTop,
      IsProbabilityMeasure
        (SimpleGraph.uniformPrescribedDegreeMeasure (Function.const (Fin (2 * m)) 9)) := by
    have hEhalf := tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight.eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hEhalf] with m hm
    refine SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure ?_
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [SimpleGraph.uniformPrescribedDegreeMeasure_def, hemp, Measure.real_def,
      ProbabilityTheory.uniformOn] at hm
    norm_num at hm
  refine SimpleGraph.tendsto_cond_measure_real_of_tendsto_one
    (fun m ↦ SimpleGraph.uniformPrescribedDegreeMeasure (Function.const (Fin (2 * m)) 9))
    (fun m ↦ {G : SimpleGraph (Fin (2 * m)) | G.IsEdgeConnected 8})
    (fun m ↦ {G : SimpleGraph (Fin (2 * m)) | G.HasModuloOrientation 5})
    hprob
    (fun _ ↦ ⟨SimpleGraph.Adj '' _, MeasurableSet.of_discrete,
      Set.preimage_image_eq _ SimpleGraph.adj_injective⟩)
    (fun _ ↦ ⟨SimpleGraph.Adj '' _, MeasurableSet.of_discrete,
      Set.preimage_image_eq _ SimpleGraph.adj_injective⟩)
    tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight
    thm_jaegp

end Papers.arxiv_2210_12103

