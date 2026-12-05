module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-!
# Weighted Chromatic Polynomials and Deletion-Contraction Recurrences

Weighted chromatic polynomial theory, monochromatic-coloring characterization, deletion-contraction
recurrences, loop/bridge specializations, and the four-vertex, four-edge worked example under
standard Lean axioms (`arXiv:2203.14366`).

## Main declarations
- `monochromaticColoringCount`, `monochromaticColoringCount_eq_pow_componentCount`,
  `eval_natCard_weightedChromaticPolyWith`, `weightedChromaticPoly_unique_of_eval_fin`,
  `weightedChromaticPoly_constSlice`, `univChromaticPoly_congr_iso`,
  `weightedChromaticPolyWith_congr_iso`, `weightedChromaticPoly_congr_iso`.
- `univChromaticPoly_of_edgeSet_eq_empty`, `weightedChromaticPolyWith_of_edgeSet_eq_empty`,
  `weightedChromaticPoly_of_edgeSet_eq_empty`, `weightedChromaticPoly_noEdge`.
- `univChromaticPoly_delete_sub_contract`, `weightedChromaticPolyWith_delete_sub_contract`,
  `weightedChromaticPoly_delete_sub_contract`, `weightedChromaticPoly_delete_sub_contract_mapPoly`.
- `loopContractIsoDelete`, `univChromaticPoly_of_isLoopAt`, `weightedChromaticPoly_of_isLoopAt`,
  `univChromaticPoly_of_not_isLoopAt`, `weightedChromaticPoly_of_not_isLoopAt`,
  `univChromaticPoly_step`, `weightedChromaticPoly_step`,
  `univChromaticPoly_deleteEdges_of_isBridge`, `weightedChromaticPoly_deleteEdges_of_isBridge`,
  `X_mul_weightedChromaticPoly_of_isBridge`.
- `linWeightFin4`, `linWeightFin4_mem_harmonicSpace_iff`, `weightedChromaticPoly_exampleGraphG44`,
  `weightedChromaticPoly_exampleGraphG44_of_mem_harmonicSpace`.

## Source correspondence (`main.tex`)
- `\label{Sec:WeightedChrom}`: `monochromaticColoringCount`,
  `eval_natCard_weightedChromaticPolyWith`, `weightedChromaticPoly_unique_of_eval_fin`,
  `weightedChromaticPoly_constSlice`, `univChromaticPoly_congr_iso`,
  `weightedChromaticPoly_congr_iso`.
- `\label{Rem:harmchromempty}`: `univChromaticPoly_of_edgeSet_eq_empty`,
  `weightedChromaticPoly_of_edgeSet_eq_empty`, `weightedChromaticPoly_noEdge`.
- `\label{Ex:WeightedChrom}`, `\label{Fig:G44}`: `linWeightFin4`,
  `linWeightFin4_mem_harmonicSpace_iff`, `weightedChromaticPoly_exampleGraphG44`,
  `weightedChromaticPoly_exampleGraphG44_of_mem_harmonicSpace`.
- `\label{Prop:harmchrominduc}`: `univChromaticPoly_delete_sub_contract`,
  `weightedChromaticPoly_delete_sub_contract`, `weightedChromaticPoly_delete_sub_contract_mapPoly`.
- `\label{Prop:HarmChromInduc}`: `loopContractIsoDelete`, `univChromaticPoly_of_isLoopAt`,
  `weightedChromaticPoly_of_isLoopAt`, `weightedChromaticPoly_of_not_isLoopAt`,
  `weightedChromaticPoly_step`, `univChromaticPoly_deleteEdges_of_isBridge`,
  `weightedChromaticPoly_deleteEdges_of_isBridge`, `X_mul_weightedChromaticPoly_of_isBridge`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid

@[instance_reducible]
private noncomputable def fintypePowerset {γ : Type*} (S : Set γ) (hS : S.Finite) :
    Fintype {A : Set γ // A ⊆ S} := @Fintype.ofFinite _ hS.powerset.to_subtype

/-! ### Monochromatic-coloring formulation, linearity, and isomorphism invariance -/

section MonochromaticAndIso
variable {α β α' β' Ω : Type*} [Fintype Ω]

/-- Number $N_A(C)$ of vertex colorings `V(G) → C` monochromatic along every link in `A`. -/
noncomputable def monochromaticColoringCount (G : Graph α β) (A : Set β) (C : Type*) : ℕ :=
  Nat.card {c : V(G) → C // G.IsMonochromaticOn A c}
/-- Definitional expansion of `monochromaticColoringCount`. -/
theorem monochromaticColoringCount_def (G : Graph α β) (A : Set β) (C : Type*) :
    monochromaticColoringCount G A C = Nat.card {c : V(G) → C // G.IsMonochromaticOn A c} := by
  rfl
/-- For finite `V(G)` and `C`, $N_A(C) = |C|^{k(G_A)}$. -/
@[simp] theorem monochromaticColoringCount_eq_pow_componentCount (G : Graph α β) (A : Set β)
    (C : Type*) [Finite V(G)] [Finite C] :
    monochromaticColoringCount G A C = (Nat.card C) ^ (G.restrict A).componentCount :=
  G.natCard_isMonochromaticOn A C

/-- Evaluating `weightedChromaticPolyWith w G s` at `(Nat.card C : ℝ)` recovers the `w`-weighted
alternating sum of `A`-monochromatic vertex colorings `V(G) → C`. -/
theorem eval_natCard_weightedChromaticPolyWith (w : Finset Ω → ℝ) (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (C : Type*) [Finite C] :
    (weightedChromaticPolyWith w G s).eval (Nat.card C : ℝ) = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      w (labelImage s (E(G) \ (A : Set β))) * (-1 : ℝ) ^ (A : Set β).ncard *
        (Nat.card {c : V(G) → C // G.IsMonochromaticOn (A : Set β) c} : ℝ) := by
  let _ := fintypePowerset E(G) (Set.toFinite E(G))
  rw [weightedChromaticPolyWith_eq_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Polynomial.coe_evalRingHom, map_sum]
  exact sum_congr rfl fun A _ ↦ by rw [G.natCard_isMonochromaticOn (A : Set β) C]; simp

/-- Evaluating `weightedChromaticPoly f G s` at `(Nat.card C : ℝ)` equals the `upwardExt f`
weighted sum of `monochromaticColoringCount G (A : Set β) C`. -/
theorem eval_natCard_weightedChromaticPoly_eq_monochromaticColoringCount {d : ℕ}
    (f : Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω)
    (C : Type*) [Finite C] :
    (weightedChromaticPoly f G s).eval (Nat.card C : ℝ) = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      upwardExt f (labelImage s (E(G) \ (A : Set β))) * (-1 : ℝ) ^ (A : Set β).ncard *
        (monochromaticColoringCount G (A : Set β) C : ℝ) := by
  simp_rw [monochromaticColoringCount_def]; exact eval_natCard_weightedChromaticPoly f G s C

/-- `weightedChromaticPoly f G s` is uniquely determined in `Polynomial ℝ` by its monochromatic
coloring-count evaluations on finite palettes `Fin k` (`k : ℕ`). -/
theorem weightedChromaticPoly_unique_of_eval_fin {d : ℕ} (f : Space Ω d) (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, P.eval (k : ℝ) = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      upwardExt f (labelImage s (E(G) \ (A : Set β))) * (-1 : ℝ) ^ (A : Set β).ncard *
        (Nat.card {c : V(G) → Fin k // G.IsMonochromaticOn (A : Set β) c} : ℝ)) :
    P = weightedChromaticPoly f G s := by
  refine Polynomial.eq_of_infinite_eval_eq P (weightedChromaticPoly f G s)
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨k, rfl⟩; have hk := eval_natCard_weightedChromaticPoly f G s (Fin k)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hk; exact (hP k).trans hk.symm

/-- At the unit weight `constOne Ω`, evaluating `weightedChromaticPoly` at `(Nat.card C : ℝ)`
counts proper vertex colorings `V(G) → C`. -/
theorem eval_natCard_weightedChromaticPoly_constOne (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) (C : Type*) [Finite C] :
    (weightedChromaticPoly (constOne Ω) G s).eval (Nat.card C : ℝ) =
      (Nat.card {c : V(G) → C // G.IsProperColoring c} : ℝ) := by
  have hcast : ∀ p : Polynomial ℤ,
      (p.map (Int.castRingHom ℝ)).eval (Nat.card C : ℝ) = ((p.eval (Nat.card C : ℤ) : ℤ) : ℝ) :=
    fun p ↦ by induction p using Polynomial.induction_on' <;> simp_all
  rw [weightedChromaticPoly_constOne, hcast, G.eval_natCard_chromaticPolynomial C]; simp

@[simp] theorem weightedChromaticPoly_zero {d : ℕ} (G : Graph α β) [Finite E(G)]
    (s : ↥E(G) → Ω) : weightedChromaticPoly (0 : Space Ω d) G s = 0 := by
  let _ := fintypePowerset E(G) (Set.toFinite E(G))
  rw [weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype]
  exact sum_eq_zero fun _ _ ↦ by simp

/-- Additivity of `weightedChromaticPoly` in the slice weight `f : Space Ω d`. -/
theorem weightedChromaticPoly_add {d : ℕ} (f g : Space Ω d) (G : Graph α β) [Finite E(G)]
    (s : ↥E(G) → Ω) : weightedChromaticPoly (f + g) G s =
      weightedChromaticPoly f G s + weightedChromaticPoly g G s := by
  let _ := fintypePowerset E(G) (Set.toFinite E(G))
  rw [weightedChromaticPoly_eq_finsum, weightedChromaticPoly_eq_finsum,
    weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← sum_add_distrib]
  exact sum_congr rfl fun A _ ↦ by rw [upwardExt_add, map_add]; ring

/-- Scalar homogeneity of `weightedChromaticPoly` in the slice weight `f : Space Ω d`. -/
theorem weightedChromaticPoly_smul {d : ℕ} (c : ℝ) (f : Space Ω d) (G : Graph α β) [Finite E(G)]
    (s : ↥E(G) → Ω) :
    weightedChromaticPoly (c • f) G s = Polynomial.C c * weightedChromaticPoly f G s := by
  let _ := fintypePowerset E(G) (Set.toFinite E(G))
  rw [weightedChromaticPoly_eq_finsum, weightedChromaticPoly_eq_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
  exact sum_congr rfl fun A _ ↦ by rw [upwardExt_smul, map_mul]; ring

/-- Under any bijective edge labeling `s : ↥E(G) ≃ Ω`, `weightedChromaticPoly (constSlice Ω d)`
coincides with the `d`-edge deletion-chromatic sum `G.deletionChromaticSum d`. -/
theorem weightedChromaticPoly_constSlice (d : ℕ) (G : Graph α β) [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    weightedChromaticPoly (constSlice Ω d) G (⇑s) =
      (G.deletionChromaticSum d).map (Int.castRingHom ℝ) := by
  have hfinE : E(G).Finite := Set.toFinite E(G)
  let _ := fintypePowerset E(G) hfinE
  rw [weightedChromaticPoly_eq_finsum, G.deletionChromaticSum_eq_finsum_choose,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Polynomial.map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [upwardExt_constSlice, card_labelImage_of_equiv s Set.sdiff_subset,
    Set.ncard_sdiff A.2 (hfinE.subset A.2)]; simp

private def isoRestrictLocal {G : Graph α β} {H : Graph α' β'} (φ : G.Iso H) (A : Set β) :
    (G.restrict A).Iso (H.restrict (φ.mapEdgeSet A)) where
  vertexEquiv :=
    { toFun x := ⟨_, (H.vertexSet_restrict _).symm.subset
        (φ.vertexEquiv ⟨x.1, (G.vertexSet_restrict A).subset x.2⟩).2⟩
      invFun y := ⟨_, (G.vertexSet_restrict A).symm.subset
        (φ.symm.vertexEquiv ⟨y.1, (H.vertexSet_restrict _).subset y.2⟩).2⟩
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
  edgeEquiv :=
    { toFun e := ⟨_, (H.edgeSet_restrict _).symm.subset ⟨(φ.edgeEquiv ⟨e.1,
        ((G.edgeSet_restrict A).subset e.2).1⟩).2, (φ.mem_mapEdgeSet_iff A _).mpr
          (by simpa using ((G.edgeSet_restrict A).subset e.2).2)⟩⟩
      invFun d := ⟨_, (G.edgeSet_restrict A).symm.subset ⟨(φ.symm.edgeEquiv ⟨d.1,
        ((H.edgeSet_restrict _).subset d.2).1⟩).2, by
          simpa using (φ.mem_mapEdgeSet_iff A
            ⟨d.1, ((H.edgeSet_restrict _).subset d.2).1⟩).mp
            ((H.edgeSet_restrict _).subset d.2).2⟩⟩
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
  map_isLink_iff e x y := by
    simp only [Graph.restrict_isLink]; have he := (G.edgeSet_restrict A).subset e.2
    have hmem := (φ.mem_mapEdgeSet_iff A (φ.edgeEquiv ⟨e.1, he.1⟩)).mpr (by simpa using he.2)
    have hlink := φ.map_isLink_iff ⟨e.1, he.1⟩ ⟨x.1, (G.vertexSet_restrict A).subset x.2⟩
      ⟨y.1, (G.vertexSet_restrict A).subset y.2⟩
    exact ⟨fun ⟨_, hl⟩ ↦ ⟨he.2, hlink.mp hl⟩, fun ⟨_, hl⟩ ↦ ⟨hmem, hlink.mpr hl⟩⟩

private theorem iso_ncard_mapEdgeSet_local {G : Graph α β} {H : Graph α' β'} (φ : G.Iso H)
    {A : Set β} (hA : A ⊆ E(G)) : (φ.mapEdgeSet A).ncard = A.ncard := by
  have heqG : E(G.restrict A) = A := by rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr hA]
  have heqH : E(H.restrict (φ.mapEdgeSet A)) = φ.mapEdgeSet A := by
    rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr (φ.mapEdgeSet_subset_edgeSet A)]
  calc (φ.mapEdgeSet A).ncard = E(H.restrict (φ.mapEdgeSet A)).ncard := congrArg Set.ncard heqH.symm
    _ = E(G.restrict A).ncard := (Nat.card_congr (isoRestrictLocal φ A).edgeEquiv).symm
    _ = A.ncard := congrArg Set.ncard heqG

/-- Transport of `univChromaticPoly` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem univChromaticPoly_congr_iso [DecidableEq Ω] {G : Graph α β} {H : Graph α' β'}
    (φ : G.Iso H) (s : ↥E(H) → Ω) :
    univChromaticPoly G (s ∘ ⇑φ.edgeEquiv) = univChromaticPoly H s := by
  let eSub : {A : Set β // A ⊆ E(G)} ≃ {B : Set β' // B ⊆ E(H)} :=
    { toFun A := ⟨φ.mapEdgeSet A.1, φ.mapEdgeSet_subset_edgeSet A.1⟩
      invFun B := ⟨φ.symm.mapEdgeSet B.1, φ.symm.mapEdgeSet_subset_edgeSet B.1⟩
      left_inv A := Subtype.ext (φ.symm_mapEdgeSet_mapEdgeSet A.2)
      right_inv B := Subtype.ext (by
        have h := φ.symm.symm_mapEdgeSet_mapEdgeSet B.2; rwa [φ.symm_symm] at h) }
  rw [univChromaticPoly_def, univChromaticPoly_def, ← finsum_comp_equiv eSub]
  refine finsum_congr fun A ↦ ?_
  have hlab : labelImage s (E(H) \ φ.mapEdgeSet A.1) =
      labelImage (s ∘ ⇑φ.edgeEquiv) (E(G) \ A.1) :=
    labelImage_congr_equiv φ.edgeEquiv s fun y ↦ by
      simp only [Set.mem_sdiff, y.2, (φ.edgeEquiv.symm y).2, true_and]
      exact not_congr (φ.mem_mapEdgeSet_iff A.1 y)
  simp only [eSub, Equiv.coe_fn_mk]
  rw [hlab, iso_ncard_mapEdgeSet_local φ A.2, (isoRestrictLocal φ A.1).componentCount_congr]

/-- Transport of `weightedChromaticPolyWith` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedChromaticPolyWith_congr_iso (w : Finset Ω → ℝ) {G : Graph α β}
    {H : Graph α' β'} (φ : G.Iso H) (s : ↥E(H) → Ω) :
    weightedChromaticPolyWith w G (s ∘ ⇑φ.edgeEquiv) = weightedChromaticPolyWith w H s := by
  classical
  rw [weightedChromaticPolyWith_def, weightedChromaticPolyWith_def, univChromaticPoly_congr_iso φ s]

/-- Transport of `weightedChromaticPoly` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedChromaticPoly_congr_iso {d : ℕ} (f : Space Ω d) {G : Graph α β}
    {H : Graph α' β'} (φ : G.Iso H) (s : ↥E(H) → Ω) :
    weightedChromaticPoly f G (s ∘ ⇑φ.edgeEquiv) = weightedChromaticPoly f H s := by
  rw [weightedChromaticPoly_def, weightedChromaticPoly_def,
    weightedChromaticPolyWith_congr_iso (upwardExt f) φ s]

end MonochromaticAndIso

/-! ### Edgeless graphs (Remark 3.1) -/

section EmptyEdgeSet
variable {α β Ω : Type*} [Fintype Ω]

/-- On an edgeless multigraph (`E(G) = ∅`), `univChromaticPoly G s` equals `X ^ V(G).ncard`. -/
theorem univChromaticPoly_of_edgeSet_eq_empty [DecidableEq Ω] {G : Graph α β}
    (hE : E(G) = ∅) (s : ↥E(G) → Ω) : univChromaticPoly G s = Polynomial.X ^ V(G).ncard := by
  have hres : G.restrict (∅ : Set β) = Graph.noEdge V(G) β := by ext <;> simp
  rw [univChromaticPoly_def, finsum_eq_single _ ⟨∅, Set.empty_subset _⟩]
  · simp [hE, hres]
  · exact fun ⟨A, hA⟩ hne ↦ absurd (Subtype.ext (Set.eq_empty_of_subset hA hE)) hne

@[simp] theorem univChromaticPoly_noEdge [DecidableEq Ω] (V : Set α)
    (s : ↥E(Graph.noEdge V β) → Ω) :
    univChromaticPoly (Graph.noEdge V β) s = Polynomial.X ^ V.ncard := by
  simpa using univChromaticPoly_of_edgeSet_eq_empty (Graph.edgeSet_noEdge V β) s

/-- On an edgeless multigraph (`E(G) = ∅`), `weightedChromaticPolyWith w G s` equals
`C (w ∅) * X ^ V(G).ncard`. -/
theorem weightedChromaticPolyWith_of_edgeSet_eq_empty (w : Finset Ω → ℝ) {G : Graph α β}
    (hE : E(G) = ∅) (s : ↥E(G) → Ω) :
    weightedChromaticPolyWith w G s = Polynomial.C (w ∅) * Polynomial.X ^ V(G).ncard := by
  classical
  rw [weightedChromaticPolyWith_def, univChromaticPoly_of_edgeSet_eq_empty hE,
    SubsetUnionAlgebra.mapPoly_X_pow]

@[simp] theorem weightedChromaticPolyWith_noEdge (w : Finset Ω → ℝ) (V : Set α)
    (s : ↥E(Graph.noEdge V β) → Ω) : weightedChromaticPolyWith w (Graph.noEdge V β) s =
      Polynomial.C (w ∅) * Polynomial.X ^ V.ncard := by
  simpa using weightedChromaticPolyWith_of_edgeSet_eq_empty w (Graph.edgeSet_noEdge V β) s

/-- On an edgeless multigraph (`E(G) = ∅`), `weightedChromaticPoly f G s` equals
`C (upwardExt f ∅) * X ^ V(G).ncard`. -/
theorem weightedChromaticPoly_of_edgeSet_eq_empty {d : ℕ} (f : Space Ω d) {G : Graph α β}
    (hE : E(G) = ∅) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s = Polynomial.C (upwardExt f ∅) * Polynomial.X ^ V(G).ncard := by
  rw [weightedChromaticPoly_def, weightedChromaticPolyWith_of_edgeSet_eq_empty (upwardExt f) hE s]

@[simp] theorem weightedChromaticPoly_noEdge {d : ℕ} (f : Space Ω d) (V : Set α)
    (s : ↥E(Graph.noEdge V β) → Ω) : weightedChromaticPoly f (Graph.noEdge V β) s =
      Polynomial.C (upwardExt f ∅) * Polynomial.X ^ V.ncard := by
  simpa using weightedChromaticPoly_of_edgeSet_eq_empty f (Graph.edgeSet_noEdge V β) s

/-- Parameterized-cardinality form of the edgeless weighted chromatic polynomial formula. -/
theorem weightedChromaticPoly_of_edgeSet_eq_empty_of_ncard_eq {d m : ℕ} (f : Space Ω d)
    {G : Graph α β} (hV : V(G).ncard = m) (hE : E(G) = ∅) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s = Polynomial.C (upwardExt f ∅) * Polynomial.X ^ m := by
  rw [weightedChromaticPoly_of_edgeSet_eq_empty f hE s, hV]

end EmptyEdgeSet

/-! ### Universal deletion-contraction recurrence (Proposition 3.1) -/

section DeletionContraction
variable {α β Ω : Type*} [Fintype Ω]

private theorem restrict_deleteEdges_of_disjoint (G : Graph α β) {D A : Set β}
    (hAD : Disjoint A D) : (G.deleteEdges D).restrict A = G.restrict A :=
  Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink]
    exact ⟨fun ⟨hdA, hxy, _⟩ ↦ ⟨hdA, hxy⟩,
      fun ⟨hdA, hxy⟩ ↦ ⟨hdA, hxy, Set.disjoint_left.mp hAD hdA⟩⟩

private theorem restrict_contractEdges_reachable_iff (G : Graph α β) (C A : Set β) {x y : α}
    (hx : x ∈ V(G)) :
    ((G.contractEdges C).restrict A).Reachable (G.contractProj C x) (G.contractProj C y) ↔
      (G.restrict (C ∪ A)).Reachable x y := by
  have hsub : G.restrict C ≤ G.restrict (C ∪ A) :=
    ⟨by simp, fun {_ _ _} h ↦ ⟨Set.mem_union_left A h.1, h.2⟩⟩
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp hr; clear hr
    have hlift : ∀ {u v} (w : ((G.contractEdges C).restrict A).Walk u v) {a b : α},
        a ∈ V(G) → G.contractProj C a = u → G.contractProj C b = v →
          (G.restrict (C ∪ A)).Reachable a b := by
      intro u v w; induction w with
      | nil => exact fun ha hau hbv ↦
          ((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hbv.symm)).mono hsub
      | cons d hd _ ih =>
        intro a b ha hau hbv
        obtain ⟨x₁, y₁, hx₁y₁, _, hx₁u, hy₁m⟩ := (G.contractEdges_isLink C d _ _).mp hd.2
        have hlink : (G.restrict (C ∪ A)).IsLink d x₁ y₁ := ⟨Set.mem_union_right C hd.1, hx₁y₁⟩
        exact (((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hx₁u.symm)).mono
          hsub).trans (hlink.reachable.trans (ih hx₁y₁.right_mem hy₁m hbv))
    exact hlift q hx rfl rfl
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Graph.Reachable.refl (by simp [Set.mem_image_of_mem _ hx])
    | @cons a b _ d hd _ ih =>
      by_cases hdC : d ∈ C
      · have hlink : (G.restrict C).IsLink d a b := ⟨hdC, hd.2⟩
        rw [(G.contractProj_eq_iff_reachable_restrict hd.2.left_mem).mpr hlink.reachable]
        exact ih hd.2.right_mem
      · have hlink : ((G.contractEdges C).restrict A).IsLink d
            (G.contractProj C a) (G.contractProj C b) :=
          ⟨hd.1.resolve_left hdC, (G.contractEdges_isLink C d _ _).mpr ⟨a, b, hd.2, hdC, rfl, rfl⟩⟩
        exact hlink.reachable.trans (ih hd.2.right_mem)

private theorem componentCount_restrict_contractEdges (G : Graph α β) (C A : Set β) :
    ((G.contractEdges C).restrict A).componentCount = (G.restrict (C ∪ A)).componentCount := by
  let H₁ := (G.contractEdges C).restrict A; let H₂ := G.restrict (C ∪ A)
  let f : H₂.toSimpleGraph.ConnectedComponent → H₁.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun z : V(H₂) ↦ H₁.toSimpleGraph.connectedComponentMk ⟨G.contractProj C z.1, by
        simp [H₁, Set.mem_image_of_mem _ ((G.vertexSet_restrict _).subset z.2)]⟩)
      (fun z w p _ ↦ Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((restrict_contractEdges_reachable_iff G C A ((G.vertexSet_restrict _).subset z.2)).mpr
          (Graph.toSimpleGraph_reachable_iff.mp p.reachable)))
  have hbij : Function.Bijective f :=
    ⟨fun c₁ c₂ ↦ SimpleGraph.ConnectedComponent.ind₂ (fun z w h ↦
        Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
          ((restrict_contractEdges_reachable_iff G C A ((G.vertexSet_restrict _).subset z.2)).mp
            (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp h))) c₁ c₂,
      fun d ↦ d.ind fun u ↦ by
        obtain ⟨x, hx, hxu⟩ : ∃ x ∈ V(G), G.contractProj C x = u.1 := by simpa [H₁] using u.2
        have hsub : (⟨G.contractProj C x, by simp [H₁, Set.mem_image_of_mem _ hx]⟩ : V(H₁)) = u :=
          Subtype.ext hxu
        exact ⟨H₂.toSimpleGraph.connectedComponentMk ⟨x, (G.vertexSet_restrict _).symm.subset hx⟩,
          by simpa [f] using congrArg H₁.toSimpleGraph.connectedComponentMk hsub⟩⟩
  rw [Graph.componentCount_eq_natCard_toSimpleGraph, Graph.componentCount_eq_natCard_toSimpleGraph]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private noncomputable def subsetSplitEquiv {S : Set β} {e : β} (he : e ∈ S) :
    {A : Set β // A ⊆ S \ {e}} ⊕ {A : Set β // A ⊆ S \ {e}} ≃ {A : Set β // A ⊆ S} where
  toFun := Sum.elim (fun A ↦ ⟨A.1, A.2.trans Set.sdiff_subset⟩)
    (fun A ↦ ⟨insert e A.1, Set.insert_subset he (A.2.trans Set.sdiff_subset)⟩)
  invFun A := by
    classical
    exact if heA : e ∈ A.1 then Sum.inr ⟨A.1 \ {e}, Set.sdiff_subset_sdiff A.2 Set.Subset.rfl⟩
      else Sum.inl ⟨A.1, fun x hx ↦ ⟨A.2 hx, fun hxe ↦ heA ((Set.mem_singleton_iff.mp hxe) ▸ hx)⟩⟩
  left_inv x := by classical rcases x with A | A <;> simp [show e ∉ A.1 from fun h ↦ (A.2 h).2 rfl]
  right_inv A := by
    classical dsimp only; split_ifs with heA
    · exact Subtype.ext (by
        simp only [Sum.elim_inr]; rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heA])
    · rfl

/-- Universal formal subset-union deletion-contraction recurrence: for any edge `e ∈ E(G)`
(including loops and bridges) and any edge labeling `s : ↥E(G) → Ω`,
`univChromaticPoly G s = C [s(e)] * univChromaticPoly (G \ {e}) s - univChromaticPoly (G / {e}) s`.
-/
theorem univChromaticPoly_delete_sub_contract [DecidableEq Ω] {G : Graph α β} [Finite E(G)]
    {e : β} (he : e ∈ E(G)) (s : ↥E(G) → Ω) :
    univChromaticPoly G s = Polynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
        univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
      univChromaticPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) := by
  have hfinE : E(G).Finite := Set.toFinite E(G)
  let _ := fintypePowerset E(G) hfinE; let _ := fintypePowerset (E(G) \ {e}) hfinE.sdiff
  let _ := fintypePowerset E(G.deleteEdges {e}) (Set.toFinite _)
  let _ := fintypePowerset E(G.contractEdges {e}) (Set.toFinite _)
  let eDel : {A : Set β // A ⊆ E(G) \ {e}} ≃ {A : Set β // A ⊆ E(G.deleteEdges {e})} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [G.edgeSet_deleteEdges]
  let eCon : {A : Set β // A ⊆ E(G) \ {e}} ≃ {A : Set β // A ⊆ E(G.contractEdges {e})} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [G.edgeSet_contractEdges]
  rw [univChromaticPoly_def, univChromaticPoly_def, univChromaticPoly_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (subsetSplitEquiv he), Fintype.sum_sum_type,
    ← Equiv.sum_comp eDel, ← Equiv.sum_comp eCon, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun A _ ↦ ?_
    have heA : e ∉ A.1 := fun h ↦ (A.2 h).2 rfl
    have hsdiff : E(G) \ A.1 = {e} ∪ ((E(G) \ {e}) \ A.1) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxE, hxA⟩ ↦ by
          by_cases hxe : x = e; exacts [Or.inl hxe, Or.inr ⟨⟨hxE, hxe⟩, hxA⟩],
        by rintro (rfl | ⟨⟨hxE, _⟩, hxA⟩); exacts [⟨he, heA⟩, ⟨hxE, hxA⟩]⟩
    simp only [subsetSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, eDel, Equiv.subtypeEquivRight_apply]
    rw [labelImage_deleteEdgesLabel s (by rw [G.edgeSet_deleteEdges]; exact Set.sdiff_subset),
      G.edgeSet_deleteEdges, hsdiff, labelImage_union, ← SubsetUnionAlgebra.elem_mul, map_mul,
      restrict_deleteEdges_of_disjoint G (Set.disjoint_singleton_right.mpr heA)]; ring
  · refine sum_congr rfl fun A _ ↦ ?_
    have heA : e ∉ A.1 := fun h ↦ (A.2 h).2 rfl
    have hfinA : A.1.Finite := hfinE.subset (A.2.trans Set.sdiff_subset)
    have hsdiff : E(G) \ insert e A.1 = (E(G) \ {e}) \ A.1 := by
      ext x; simp [Set.mem_insert_iff, not_or, and_assoc]
    have hcomp : (G.restrict (insert e A.1)).componentCount =
        ((G.contractEdges {e}).restrict A.1).componentCount := by
      rw [componentCount_restrict_contractEdges, Set.singleton_union]
    simp only [subsetSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inr, eCon, Equiv.subtypeEquivRight_apply]
    rw [labelImage_contractEdgesLabel s (by rw [G.edgeSet_contractEdges]; exact Set.sdiff_subset),
      G.edgeSet_contractEdges, hsdiff, Set.ncard_insert_of_notMem heA hfinA, pow_succ, hcomp]; ring

/-- Shifted-weight deletion-contraction recurrence for `weightedChromaticPolyWith` along any edge
`e ∈ E(G)`. -/
theorem weightedChromaticPolyWith_delete_sub_contract [DecidableEq Ω] (w : Finset Ω → ℝ)
    {G : Graph α β} [Finite E(G)] {e : β} (he : e ∈ E(G)) (s : ↥E(G) → Ω) :
    weightedChromaticPolyWith w G s =
      weightedChromaticPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w)
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        weightedChromaticPolyWith w (G.contractEdges {e}) (contractEdgesLabel s {e}) := by
  rw [weightedChromaticPolyWith_def, univChromaticPoly_delete_sub_contract he s, map_sub,
    SubsetUnionAlgebra.mapPoly_C_elem_mul, ← weightedChromaticPolyWith_def,
    ← weightedChromaticPolyWith_def]

/-- Shifted-weight deletion-contraction recurrence for `weightedChromaticPoly` along any edge
`e ∈ E(G)`. -/
theorem weightedChromaticPoly_delete_sub_contract [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} [Finite E(G)] {e : β} (he : e ∈ E(G)) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s =
      weightedChromaticPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        weightedChromaticPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) := by
  rw [weightedChromaticPoly_def, weightedChromaticPoly_def,
    weightedChromaticPolyWith_delete_sub_contract (upwardExt f) he s]

/-- `SubsetUnionAlgebra.mapPoly` form of the deletion-contraction recurrence for
`weightedChromaticPoly`, realizing $\widetilde{f}(s(e)) \circ \chi_f(G(s) \setminus e; \lambda)$
explicitly via multiplication by `Polynomial.C (SubsetUnionAlgebra.elem {s ⟨e, he⟩})`. -/
theorem weightedChromaticPoly_delete_sub_contract_mapPoly [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} [Finite E(G)] {e : β} (he : e ∈ E(G)) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s =
      SubsetUnionAlgebra.mapPoly (upwardExt f)
          (Polynomial.C (SubsetUnionAlgebra.elem {s ⟨e, he⟩}) *
            univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e})) -
        weightedChromaticPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) := by
  rw [weightedChromaticPoly_def, weightedChromaticPolyWith_def,
    univChromaticPoly_delete_sub_contract he s, map_sub, labelImage_singleton s he,
    ← weightedChromaticPolyWith_def, ← weightedChromaticPoly_def]

end DeletionContraction

/-! ### Loop, non-loop, and bridge specializations (Proposition 3.2) -/

section LoopNonLoopBridge
variable {α β Ω : Type*} [Fintype Ω]

private theorem contractProj_singleton_loop_inj {G : Graph α β} {e : β} {x : α}
    (h : G.IsLoopAt e x) {a b : α} (ha : a ∈ V(G)) :
    G.contractProj {e} a = G.contractProj {e} b ↔ a = b := by
  rw [G.contractProj_eq_iff_reachable_restrict ha]
  refine ⟨fun hr ↦ ?_, fun hab ↦ hab ▸ Graph.Reachable.refl (by simpa using ha)⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr ha
  induction p with
  | nil => rfl
  | @cons u v _ d hd _ ih =>
    have hde : d = e := Set.mem_singleton_iff.mp hd.1
    have hxx : G.IsLink e x x := Graph.isLink_self_iff.mpr h
    exact ((G.eq_or_eq_of_isLink_of_isLink (hde ▸ hd.2) hxx).elim id id).trans
      (((G.eq_or_eq_of_isLink_of_isLink (hde ▸ hd.2).symm hxx).elim id id).symm.trans ih)

/-- When `e` is a loop at `x` in `G`, contracting `{e}` is canonically isomorphic to deleting
`{e}`, acting as the identity on all remaining edges `E(G) \ {e}`. -/
noncomputable def loopContractIsoDelete {G : Graph α β} {e : β} {x : α}
    (h : G.IsLoopAt e x) : (G.contractEdges {e}).Iso (G.deleteEdges {e}) := by
  let vFun : V(G.deleteEdges {e}) → V(G.contractEdges {e}) := fun y ↦
    ⟨G.contractProj {e} y.1, (G.vertexSet_contractEdges {e}).symm.subset
      (Set.mem_image_of_mem _ ((G.vertexSet_deleteEdges {e}).subset y.2))⟩
  have hvBij : Function.Bijective vFun :=
    ⟨fun y₁ y₂ hy ↦ Subtype.ext <| (contractProj_singleton_loop_inj h
        ((G.vertexSet_deleteEdges {e}).subset y₁.2)).mp (congrArg Subtype.val hy),
      fun u ↦ by
        obtain ⟨y, hy, hyu⟩ : ∃ y ∈ V(G), G.contractProj {e} y = u.1 := by
          simpa [G.vertexSet_contractEdges] using u.2
        exact ⟨⟨y, (G.vertexSet_deleteEdges {e}).symm.subset hy⟩, Subtype.ext hyu⟩⟩
  let eEquiv : E(G.contractEdges {e}) ≃ E(G.deleteEdges {e}) :=
    { toFun := fun e' ↦ ⟨e'.1, by
        rw [G.edgeSet_deleteEdges]; exact (G.edgeSet_contractEdges {e}).subset e'.2⟩
      invFun := fun e' ↦ ⟨e'.1, by
        rw [G.edgeSet_contractEdges]; exact (G.edgeSet_deleteEdges {e}).subset e'.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine { vertexEquiv := (Equiv.ofBijective vFun hvBij).symm, edgeEquiv := eEquiv,
           map_isLink_iff := fun e' u v ↦ ?_ }
  obtain ⟨y₁, hy₁⟩ := hvBij.2 u; obtain ⟨y₂, hy₂⟩ := hvBij.2 v
  rw [(Equiv.ofBijective vFun hvBij).symm_apply_eq.mpr hy₁.symm,
    (Equiv.ofBijective vFun hvBij).symm_apply_eq.mpr hy₂.symm, ← hy₁, ← hy₂]
  simp only [vFun, eEquiv, Equiv.coe_fn_mk, Graph.contractEdges_isLink, Graph.deleteEdges_isLink]
  exact ⟨fun ⟨hy₁y₂, he'⟩ ↦ ⟨y₁.1, y₂.1, hy₁y₂, he', rfl, rfl⟩,
    fun ⟨a, b, hab, he', ha, hb⟩ ↦
      ⟨(contractProj_singleton_loop_inj h hab.left_mem).mp ha ▸
        (contractProj_singleton_loop_inj h hab.right_mem).mp hb ▸ hab, he'⟩⟩

@[simp] theorem coe_loopContractIsoDelete_edgeEquiv_apply {G : Graph α β} {e : β} {x : α}
    (h : G.IsLoopAt e x) (e' : ↥E(G.contractEdges {e})) :
    ((loopContractIsoDelete h).edgeEquiv e' : β) = e'.1 := by rw [loopContractIsoDelete]; rfl
@[simp] theorem coe_loopContractIsoDelete_vertexEquiv_symm_apply {G : Graph α β} {e : β} {x : α}
    (h : G.IsLoopAt e x) (y : ↥V(G.deleteEdges {e})) :
    ((loopContractIsoDelete h).vertexEquiv.symm y : Quotient (G.contractSetoid {e})) =
      G.contractProj {e} y.1 := by rw [loopContractIsoDelete]; rfl

/-- When `G.IsLoopAt e x`, contracting `{e}` and deleting `{e}` have identical
`univChromaticPoly`. -/
theorem univChromaticPoly_contractEdges_of_isLoopAt [DecidableEq Ω] {G : Graph α β}
    {e : β} {x : α} (h : G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    univChromaticPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) =
      univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  have hlab : deleteEdgesLabel s {e} ∘ ⇑(loopContractIsoDelete h).edgeEquiv =
      contractEdgesLabel s {e} := by ext e'; simp
  rw [← hlab, univChromaticPoly_congr_iso (loopContractIsoDelete h)]

/-- When `G.IsLoopAt e x`, contracting `{e}` and deleting `{e}` have identical
`weightedChromaticPolyWith`. -/
theorem weightedChromaticPolyWith_contractEdges_of_isLoopAt (w : Finset Ω → ℝ) {G : Graph α β}
    {e : β} {x : α} (h : G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    weightedChromaticPolyWith w (G.contractEdges {e}) (contractEdgesLabel s {e}) =
      weightedChromaticPolyWith w (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  classical
  rw [weightedChromaticPolyWith_def, weightedChromaticPolyWith_def,
    univChromaticPoly_contractEdges_of_isLoopAt h s]

/-- When `G.IsLoopAt e x`, contracting `{e}` and deleting `{e}` have identical
`weightedChromaticPoly`. -/
theorem weightedChromaticPoly_contractEdges_of_isLoopAt {d : ℕ} (f : Space Ω d) {G : Graph α β}
    {e : β} {x : α} (h : G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) =
      weightedChromaticPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  rw [weightedChromaticPoly_def, weightedChromaticPoly_def,
    weightedChromaticPolyWith_contractEdges_of_isLoopAt (upwardExt f) h s]

/-- Loop recurrence for `univChromaticPoly`: if `G.IsLoopAt e x`, then
`univChromaticPoly G s = C [s(e)] * univChromaticPoly (G \ {e}) s - univChromaticPoly (G \ {e}) s`.
-/
theorem univChromaticPoly_of_isLoopAt [DecidableEq Ω] {G : Graph α β} [Finite E(G)]
    {e : β} {x : α} (h : G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    univChromaticPoly G s = Polynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
        univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
      univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  rw [univChromaticPoly_delete_sub_contract (Graph.isLink_self_iff.mpr h).edge_mem s,
    univChromaticPoly_contractEdges_of_isLoopAt h s]

/-- Loop recurrence for `weightedChromaticPolyWith` when `G.IsLoopAt e x`. -/
theorem weightedChromaticPolyWith_of_isLoopAt [DecidableEq Ω] (w : Finset Ω → ℝ)
    {G : Graph α β} [Finite E(G)] {e : β} {x : α} (h : G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    weightedChromaticPolyWith w G s =
      weightedChromaticPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w)
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        weightedChromaticPolyWith w (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  rw [weightedChromaticPolyWith_def, univChromaticPoly_of_isLoopAt h s, map_sub,
    SubsetUnionAlgebra.mapPoly_C_elem_mul, ← weightedChromaticPolyWith_def,
    ← weightedChromaticPolyWith_def]

/-- Loop recurrence for `weightedChromaticPoly` when `G.IsLoopAt e x`. -/
theorem weightedChromaticPoly_of_isLoopAt [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} [Finite E(G)] {e : β} {x : α} (h : G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s =
      weightedChromaticPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        weightedChromaticPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  rw [weightedChromaticPoly_def, weightedChromaticPoly_def,
    weightedChromaticPolyWith_of_isLoopAt (upwardExt f) h s]

/-- Existential-vertex loop recurrence for `weightedChromaticPoly` (`∃ x ∈ V(G), G.IsLoopAt e x`).
-/
theorem weightedChromaticPoly_of_exists_isLoopAt [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} [Finite E(G)] {e : β} (hl : ∃ x ∈ V(G), G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s =
      weightedChromaticPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        weightedChromaticPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  rcases hl with ⟨x, _, hx⟩; exact weightedChromaticPoly_of_isLoopAt f hx s

private theorem reachable_restrict_singleton_nonloop {G : Graph α β} {e : β} {u v : α}
    (huv : G.IsLink e u v) {a b : α} (ha : a ∈ V(G)) :
    (G.restrict {e}).Reachable a b ↔ a = b ∨ ((a = u ∨ a = v) ∧ (b = u ∨ b = v)) := by
  refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr ha
    induction p with
    | nil => exact Or.inl rfl
    | @cons w₁ w₂ _ d hd _ ih =>
      have hde : d = e := Set.mem_singleton_iff.mp hd.1
      have hw₁ := G.eq_or_eq_of_isLink_of_isLink (hde ▸ hd.2) huv
      have hw₂ := G.eq_or_eq_of_isLink_of_isLink (hde ▸ hd.2).symm huv
      rcases ih with rfl | ⟨_, hb⟩; exacts [Or.inr ⟨hw₁, hw₂⟩, Or.inr ⟨hw₁, hb⟩]
  · rcases h with rfl | ⟨ha', hb'⟩
    · exact Graph.Reachable.refl (by simpa using ha)
    · have hlink : (G.restrict {e}).IsLink e u v := ⟨Set.mem_singleton e, huv⟩
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      exacts [Graph.Reachable.refl (by simpa using huv.left_mem), hlink.reachable,
        hlink.symm.reachable, Graph.Reachable.refl (by simpa using huv.right_mem)]

/-- Contracting a non-loop edge `e ∈ E(G)` strictly decreases `V(G).ncard` by `1`. -/
theorem ncard_vertexSet_contractEdges_add_one_of_not_isLoopAt {G : Graph α β} [Finite V(G)]
    {e : β} (he : e ∈ E(G)) (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x) :
    V(G.contractEdges {e}).ncard + 1 = V(G).ncard := by
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
  have hne : u ≠ v := fun h ↦ hl ⟨u, huv.left_mem, Graph.isLink_self_iff.mp (h ▸ huv)⟩
  have himg : V(G.contractEdges {e}) = G.contractProj {e} '' (V(G) \ {v}) := by
    rw [G.vertexSet_contractEdges]
    refine Set.Subset.antisymm ?_ (Set.image_mono Set.sdiff_subset)
    rintro _ ⟨x, hx, rfl⟩; by_cases hxv : x = v
    · subst hxv; have hlink : (G.restrict {e}).IsLink e u x := ⟨Set.mem_singleton e, huv⟩
      exact ⟨u, ⟨huv.left_mem, hne⟩,
        (G.contractProj_eq_iff_reachable_restrict huv.left_mem).mpr hlink.reachable⟩
    · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
  have hinj : Set.InjOn (G.contractProj {e}) (V(G) \ {v}) := fun a ha b hb hab ↦ by
    rcases (reachable_restrict_singleton_nonloop huv ha.1).mp
      ((G.contractProj_eq_iff_reachable_restrict ha.1).mp hab) with rfl | ⟨ha', hb'⟩
    · rfl
    · exact (ha'.resolve_right ha.2).trans (hb'.resolve_right hb.2).symm
  have hcard : (G.contractProj {e} '' (V(G) \ {v})).ncard = (V(G) \ {v}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.Set.imageOfInjOn _ _ hinj).symm
  rw [himg, hcard, Set.ncard_sdiff_singleton_add_one huv.right_mem (Set.toFinite V(G))]

/-- Non-loop deletion-contraction clause for `univChromaticPoly`: when `e ∈ E(G)` is not a loop,
contracting `{e}` drops `V(G).ncard` by `1` and `univChromaticPoly G s` satisfies
deletion-contraction. -/
theorem univChromaticPoly_of_not_isLoopAt [DecidableEq Ω] {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {e : β} (he : e ∈ E(G)) (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    V(G.contractEdges {e}).ncard + 1 = V(G).ncard ∧
      univChromaticPoly G s = Polynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
          univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        univChromaticPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) :=
  ⟨ncard_vertexSet_contractEdges_add_one_of_not_isLoopAt he hl,
    univChromaticPoly_delete_sub_contract he s⟩

/-- Non-loop deletion-contraction clause for `weightedChromaticPoly`: when `e ∈ E(G)` is not a
loop, contracting `{e}` drops `V(G).ncard` by `1` and `weightedChromaticPoly f G s` satisfies
deletion-contraction. -/
theorem weightedChromaticPoly_of_not_isLoopAt [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x) (s : ↥E(G) → Ω) :
    V(G.contractEdges {e}).ncard + 1 = V(G).ncard ∧
      weightedChromaticPoly f G s =
        weightedChromaticPolyWith
            (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
            (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
          weightedChromaticPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) :=
  ⟨ncard_vertexSet_contractEdges_add_one_of_not_isLoopAt he hl,
    weightedChromaticPoly_delete_sub_contract f he s⟩

/-- Complete one-step inductive formula for `univChromaticPoly` along `e ∈ E(G)`. -/
theorem univChromaticPoly_step [DecidableEq Ω] {G : Graph α β} [Finite E(G)] {e : β}
    (he : e ∈ E(G)) (s : ↥E(G) → Ω) [Decidable (∃ x ∈ V(G), G.IsLoopAt e x)] :
    univChromaticPoly G s =
      if ∃ x ∈ V(G), G.IsLoopAt e x then
        Polynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
            univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
          univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e})
      else
        Polynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
            univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
          univChromaticPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) := by
  split_ifs with hl
  · rcases hl with ⟨_, _, hx⟩; exact univChromaticPoly_of_isLoopAt hx s
  · exact univChromaticPoly_delete_sub_contract he s

/-- Complete one-step inductive formula for `weightedChromaticPoly` along `e ∈ E(G)` splitting into
the loop deletion-only branch and the non-loop deletion-contraction branch. -/
theorem weightedChromaticPoly_step [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite E(G)] {e : β} (he : e ∈ E(G)) (s : ↥E(G) → Ω)
    [Decidable (∃ x ∈ V(G), G.IsLoopAt e x)] :
    weightedChromaticPoly f G s =
      if ∃ x ∈ V(G), G.IsLoopAt e x then
        weightedChromaticPolyWith
            (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
            (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
          weightedChromaticPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e})
      else
        weightedChromaticPolyWith
            (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
            (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
          weightedChromaticPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) := by
  split_ifs with hl
  · exact weightedChromaticPoly_of_exists_isLoopAt f hl s
  · exact weightedChromaticPoly_delete_sub_contract f he s

private theorem componentCount_restrict_of_isBridge {G : Graph α β} [Finite V(G)] {e : β}
    (hb : G.IsBridge e) {A : Set β} (hA : A ⊆ E(G) \ {e}) :
    (G.restrict A).componentCount = (G.restrict (insert e A)).componentCount + 1 := by
  have heA : e ∉ A := fun h ↦ (hA h).2 rfl
  have hdel : (G.restrict (insert e A)).deleteEdges {e} = G.restrict A :=
    Graph.ext (by simp) fun _ _ _ ↦ by
      simp only [Graph.deleteEdges_isLink, Graph.restrict_isLink, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hd, hxy⟩, hne⟩ ↦ ⟨hd.resolve_left hne, hxy⟩,
        fun ⟨hdA, hxy⟩ ↦ ⟨⟨Or.inr hdA, hxy⟩, fun hde ↦ heA (hde ▸ hdA)⟩⟩
  have hle : G.restrict A ≤ G.deleteEdges {e} :=
    ⟨by simp, fun {_ _ _} h ↦ ⟨h.2, fun hde ↦ heA ((Set.mem_singleton_iff.mp hde) ▸ h.1)⟩⟩
  have hbK : (G.restrict (insert e A)).IsBridge e := by
    obtain ⟨x, y, hxy, hnr⟩ := Graph.isBridge_iff_exists_not_reachable_deleteEdges.mp hb
    exact Graph.isBridge_iff_exists_not_reachable_deleteEdges.mpr
      ⟨x, y, ⟨Set.mem_insert e A, hxy⟩, fun hr ↦ hnr ((hdel ▸ hr).mono hle)⟩
  have : Finite V(G.restrict (insert e A)) := by rw [Graph.vertexSet_restrict]; infer_instance
  rw [← hdel, hbK.componentCount_deleteEdges]

/-- Bridge specialization for `univChromaticPoly`: if `G.IsBridge e`, then
`X * univChromaticPoly (G / {e}) s = univChromaticPoly (G \ {e}) s`. -/
theorem univChromaticPoly_deleteEdges_of_isBridge [DecidableEq Ω] {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) :
    Polynomial.X * univChromaticPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) =
      univChromaticPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  let _ := fintypePowerset (E(G) \ {e}) (Set.toFinite E(G)).sdiff
  let _ := fintypePowerset E(G.deleteEdges {e}) (Set.toFinite _)
  let _ := fintypePowerset E(G.contractEdges {e}) (Set.toFinite _)
  let eDel : {A : Set β // A ⊆ E(G) \ {e}} ≃ {A : Set β // A ⊆ E(G.deleteEdges {e})} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [G.edgeSet_deleteEdges]
  let eCon : {A : Set β // A ⊆ E(G) \ {e}} ≃ {A : Set β // A ⊆ E(G.contractEdges {e})} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [G.edgeSet_contractEdges]
  rw [univChromaticPoly_def, univChromaticPoly_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Equiv.sum_comp eCon, ← Equiv.sum_comp eDel, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have heA : e ∉ A.1 := fun h ↦ (A.2 h).2 rfl
  simp only [eCon, eDel, Equiv.subtypeEquivRight_apply]
  rw [labelImage_contractEdgesLabel s (by rw [G.edgeSet_contractEdges]; exact Set.sdiff_subset),
    labelImage_deleteEdgesLabel s (by rw [G.edgeSet_deleteEdges]; exact Set.sdiff_subset),
    G.edgeSet_contractEdges, G.edgeSet_deleteEdges, componentCount_restrict_contractEdges,
    Set.singleton_union, restrict_deleteEdges_of_disjoint G (Set.disjoint_singleton_right.mpr heA),
    componentCount_restrict_of_isBridge hb A.2, pow_succ]; ring

/-- Bridge specialization for `weightedChromaticPolyWith`: if `G.IsBridge e`, then
`X * weightedChromaticPolyWith w (G / {e}) s = weightedChromaticPolyWith w (G \ {e}) s`. -/
theorem weightedChromaticPolyWith_deleteEdges_of_isBridge (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) :
    Polynomial.X * weightedChromaticPolyWith w (G.contractEdges {e}) (contractEdgesLabel s {e}) =
      weightedChromaticPolyWith w (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  classical
  rw [weightedChromaticPolyWith_def, weightedChromaticPolyWith_def,
    ← univChromaticPoly_deleteEdges_of_isBridge hb s,
    ← SubsetUnionAlgebra.mapPoly_mul_real_poly w Polynomial.X]; simp

/-- Bridge specialization for `weightedChromaticPoly`: if `G.IsBridge e`, then
`X * weightedChromaticPoly f (G / {e}) s = weightedChromaticPoly f (G \ {e}) s`. -/
theorem weightedChromaticPoly_deleteEdges_of_isBridge {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) :
    Polynomial.X * weightedChromaticPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) =
      weightedChromaticPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  rw [weightedChromaticPoly_def, weightedChromaticPoly_def,
    weightedChromaticPolyWith_deleteEdges_of_isBridge (upwardExt f) hb s]

/-- Bridge deletion-only identity for `X * weightedChromaticPoly f G s`: when `G.IsBridge e`,
multiplying by `X` expresses `weightedChromaticPoly f G s` purely in terms of `G.deleteEdges {e}`.
-/
theorem X_mul_weightedChromaticPoly_of_isBridge [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) :
    Polynomial.X * weightedChromaticPoly f G s =
      Polynomial.X * weightedChromaticPolyWith
          (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) -
        weightedChromaticPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) := by
  obtain ⟨_, _, hxy, _⟩ := Graph.isBridge_iff_exists_not_reachable_deleteEdges.mp hb
  rw [weightedChromaticPoly_delete_sub_contract f hxy.edge_mem s, mul_sub,
    weightedChromaticPoly_deleteEdges_of_isBridge f hb s]

end LoopNonLoopBridge

/-! ### Worked degree-1 example on the 4-vertex, 4-edge graph (Example 3.1) -/

section Example31

/-- General degree-1 slice function $a_1 \{0\} + a_2 \{1\} + a_3 \{2\} + a_4 \{3\}$ in
`Johnson.Space (Fin 4) 1` corresponding to $f \in \mathrm{Hom}_1(4)$ in `arXiv:2203.14366`. -/
noncomputable def linWeightFin4 (a₁ a₂ a₃ a₄ : ℝ) : Space (Fin 4) 1 :=
  WithLp.toLp 2 fun Z ↦ ∑ i ∈ Z.1, ![a₁, a₂, a₃, a₄] i
/-- Definitional expansion of `linWeightFin4`. -/
theorem linWeightFin4_def (a₁ a₂ a₃ a₄ : ℝ) :
    linWeightFin4 a₁ a₂ a₃ a₄ = WithLp.toLp 2 fun Z ↦ ∑ i ∈ Z.1, ![a₁, a₂, a₃, a₄] i := by rfl
@[simp] theorem linWeightFin4_apply (a₁ a₂ a₃ a₄ : ℝ) (Z : Slice (Fin 4) 1) :
    linWeightFin4 a₁ a₂ a₃ a₄ Z = ∑ i ∈ Z.1, ![a₁, a₂, a₃, a₄] i := by rfl
/-- Evaluating `linWeightFin4 a₁ a₂ a₃ a₄` on `{i}` gives `![a₁, a₂, a₃, a₄] i`. -/
theorem linWeightFin4_singleton (a₁ a₂ a₃ a₄ : ℝ) (i : Fin 4) :
    linWeightFin4 a₁ a₂ a₃ a₄ ⟨{i}, card_singleton i⟩ = ![a₁, a₂, a₃, a₄] i := by simp

/-- Every `f : Space (Fin 4) 1` decomposes as `linWeightFin4` of its four singleton values. -/
theorem eq_linWeightFin4 (f : Space (Fin 4) 1) :
    f = linWeightFin4 (f ⟨{0}, card_singleton 0⟩) (f ⟨{1}, card_singleton 1⟩)
      (f ⟨{2}, card_singleton 2⟩) (f ⟨{3}, card_singleton 3⟩) := by
  ext Z; rcases card_eq_one.mp Z.2 with ⟨i, hi⟩
  rw [show Z = ⟨{i}, card_singleton i⟩ from Subtype.ext hi, linWeightFin4_singleton]
  fin_cases i <;> rfl

private noncomputable def fin4SliceOneEquiv : Fin 4 ≃ Slice (Fin 4) 1 where
  toFun i := ⟨{i}, card_singleton i⟩
  invFun Z := (card_eq_one.mp Z.2).choose
  left_inv i := singleton_injective (card_eq_one.mp (card_singleton i)).choose_spec.symm
  right_inv Z := Subtype.ext (card_eq_one.mp Z.2).choose_spec.symm

@[simp] theorem upwardExt_linWeightFin4 (a₁ a₂ a₃ a₄ : ℝ) (X : Finset (Fin 4)) :
    upwardExt (linWeightFin4 a₁ a₂ a₃ a₄) X = ∑ i ∈ X, ![a₁, a₂, a₃, a₄] i := by
  classical
  rw [upwardExt_def, ← Equiv.sum_comp fin4SliceOneEquiv, ← sum_filter,
    show (univ.filter fun i : Fin 4 ↦ (fin4SliceOneEquiv i).1 ⊆ X) = X by
      ext i; simp [fin4SliceOneEquiv]]
  exact sum_congr rfl fun i _ ↦ by simp [fin4SliceOneEquiv]

/-- Harmonicity criterion on `Space (Fin 4) 1`: `linWeightFin4 a₁ a₂ a₃ a₄` belongs to
`harmonicSpace (Fin 4) 1` if and only if `a₁ + a₂ + a₃ + a₄ = 0`. -/
theorem linWeightFin4_mem_harmonicSpace_iff (a₁ a₂ a₃ a₄ : ℝ) :
    linWeightFin4 a₁ a₂ a₃ a₄ ∈ harmonicSpace (Fin 4) 1 ↔ a₁ + a₂ + a₃ + a₄ = 0 := by
  have hval : ∀ i : Fin 4,
      (linWeightFin4 a₁ a₂ a₃ a₄).ofLp (fin4SliceOneEquiv i) = ![a₁, a₂, a₃, a₄] i := fun i ↦ by
    simp [fin4SliceOneEquiv, linWeightFin4_def]
  rw [mem_harmonicSpace_succ_iff]; refine ⟨fun h ↦ ?_, fun hsum ↦ ?_⟩
  · have h0 := congrArg (fun g : Space (Fin 4) 0 ↦ g ⟨∅, card_empty⟩) h
    simp only [diffOp_apply, empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at h0
    rw [← Equiv.sum_comp fin4SliceOneEquiv, Fin.sum_univ_four, hval 0, hval 1, hval 2, hval 3] at h0
    simpa [add_assoc] using h0
  · ext Y; rw [diffOp_apply]
    simp only [card_eq_zero.mp Y.2, empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [← Equiv.sum_comp fin4SliceOneEquiv, Fin.sum_univ_four, hval 0, hval 1, hval 2, hval 3]
    simpa [add_assoc] using hsum

private theorem indep_spanning_trees_exampleGraphG44 :
    exampleGraphG44.cycleMatroid.Indep (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      exampleGraphG44.cycleMatroid.Indep (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      exampleGraphG44.cycleMatroid.Indep (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  have hncardV : V(exampleGraphG44).ncard = 4 := by simp
  have mkIndep : ∀ T : Finset (Fin 4), #T = 3 →
      (∀ v : Fin 4, (exampleGraphG44.restrict (T : Set (Fin 4))).Reachable 1 v) →
      exampleGraphG44.cycleMatroid.Indep (T : Set (Fin 4)) := fun T hcard hreach ↦ by
    let K := exampleGraphG44.restrict (T : Set (Fin 4))
    have : Unique K.toSimpleGraph.ConnectedComponent :=
      { default := K.toSimpleGraph.connectedComponentMk ⟨1, by simp [K]⟩
        uniq := fun c ↦ c.ind fun v ↦
          (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr (hreach v.1)).symm }
    have hcomp : K.componentCount = 1 := by
      rw [Graph.componentCount_eq_natCard_toSimpleGraph, Nat.card_unique]
    have hsub : (T : Set (Fin 4)) ⊆ E(exampleGraphG44) := by simp
    have hrk := exampleGraphG44.cycleMatroid_rk_add_componentCount_restrict hsub
    have hnul :=
      exampleGraphG44.cycleMatroid.rk_add_nullity (X := (T : Set (Fin 4))) (Set.toFinite _)
    rw [exampleGraphG44.cycleMatroid_ground, Set.inter_eq_self_of_subset_left hsub,
      Set.ncard_coe_finset, hcard] at hnul
    rw [show (exampleGraphG44.restrict (T : Set (Fin 4))).componentCount = 1 from hcomp,
      hncardV] at hrk
    exact (exampleGraphG44.cycleMatroid.nullity_eq_zero_iff_indep
      (by rw [exampleGraphG44.cycleMatroid_ground]; exact hsub) T.finite_toSet).mp (by omega)
  have hl01 : ∀ T : Finset (Fin 4), (0 : Fin 4) ∈ T →
      (exampleGraphG44.restrict (T : Set (Fin 4))).IsLink 0 1 2 := fun _ h0 ↦ ⟨h0, by simp⟩
  have hl11 : ∀ T : Finset (Fin 4), (1 : Fin 4) ∈ T →
      (exampleGraphG44.restrict (T : Set (Fin 4))).IsLink 1 1 3 := fun _ h1 ↦ ⟨h1, by simp⟩
  have hl23 : ∀ T : Finset (Fin 4), (2 : Fin 4) ∈ T →
      (exampleGraphG44.restrict (T : Set (Fin 4))).IsLink 2 3 0 := fun _ h2 ↦ ⟨h2, by simp⟩
  have hl31 : ∀ T : Finset (Fin 4), (3 : Fin 4) ∈ T →
      (exampleGraphG44.restrict (T : Set (Fin 4))).IsLink 3 1 0 := fun _ h3 ↦ ⟨h3, by simp⟩
  refine ⟨mkIndep {0, 1, 2} (by decide) fun v ↦ ?_, mkIndep {0, 1, 3} (by decide) fun v ↦ ?_,
    mkIndep {0, 2, 3} (by decide) fun v ↦ ?_⟩
  · fin_cases v; exacts [(hl11 _ (by decide)).reachable.trans (hl23 _ (by decide)).reachable,
      Graph.Reachable.refl (by simp), (hl01 _ (by decide)).reachable,
      (hl11 _ (by decide)).reachable]
  · fin_cases v; exacts [(hl31 _ (by decide)).reachable, Graph.Reachable.refl (by simp),
      (hl01 _ (by decide)).reachable, (hl11 _ (by decide)).reachable]
  · fin_cases v; exacts [(hl31 _ (by decide)).reachable, Graph.Reachable.refl (by simp),
      (hl01 _ (by decide)).reachable,
      (hl31 _ (by decide)).reachable.trans (hl23 _ (by decide)).symm.reachable]

private theorem componentCount_restrict_exampleGraphG44 (S : Finset (Fin 4)) (hne : S ≠ univ) :
    (exampleGraphG44.restrict (S : Set (Fin 4))).componentCount =
      if S = {1, 2, 3} then 2 else 4 - #S := by
  obtain ⟨hT₁, hT₂, hT₃⟩ := indep_spanning_trees_exampleGraphG44
  have hncardV : V(exampleGraphG44).ncard = 4 := by simp
  split_ifs with htri
  · subst htri; let H := exampleGraphG44.restrict (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))
    have hnr : ¬ H.Reachable 0 2 := fun hr ↦ by
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
      have hno2 : ∀ {u v : Fin 4} (w : H.Walk u v), v = 2 → u = 2 := by
        intro u v w; induction w with
        | nil => exact id
        | @cons a _ _ e he _ ih =>
          intro hv; rcases ih hv with rfl
          have heS : e ∈ ({1, 2, 3} : Finset (Fin 4)) := he.1
          have hlink : exampleGraphG44.IsLink e a 2 := he.2; fin_cases e <;> simp_all
      exact absurd (hno2 p rfl) (by decide)
    have hneComp : H.toSimpleGraph.connectedComponentMk ⟨0, by simp [H]⟩ ≠
        H.toSimpleGraph.connectedComponentMk ⟨2, by simp [H]⟩ := fun h ↦
      hnr (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp h)
    have : Finite V(H) := by rw [Graph.vertexSet_restrict]; infer_instance
    let _ : Fintype H.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
    have hge2 :
        2 ≤ (exampleGraphG44.restrict (({1, 2, 3} : Finset (Fin 4)) : Set _)).componentCount := by
      change 2 ≤ H.componentCount
      rw [Graph.componentCount_eq_natCard_toSimpleGraph, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨_, _, hneComp⟩
    have hind13 : exampleGraphG44.cycleMatroid.Indep (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
      hT₂.subset (by intro x hx; simp only [mem_coe] at hx ⊢; fin_cases x <;> simp_all)
    have hrkle : 2 ≤ exampleGraphG44.cycleMatroid.rk (({1, 2, 3} : Finset (Fin 4)) : Set _) := by
      rw [← show exampleGraphG44.cycleMatroid.rk (({1, 3} : Finset (Fin 4)) : Set _) = 2 by
        rw [hind13.rk_eq_ncard, Set.ncard_coe_finset]; decide]
      exact exampleGraphG44.cycleMatroid.rk_mono
        (by intro x hx; simp only [mem_coe] at hx ⊢; fin_cases x <;> simp_all)
    have hsum := exampleGraphG44.cycleMatroid_rk_add_componentCount_restrict
      (A := (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))) (by simp)
    rw [hncardV] at hsum; omega
  · have hindS : exampleGraphG44.cycleMatroid.Indep (S : Set (Fin 4)) := by
      by_cases h1 : (1 : Fin 4) ∈ S
      · by_cases h2 : (2 : Fin 4) ∈ S
        · by_cases h3 : (3 : Fin 4) ∈ S
          · have h0 : (0 : Fin 4) ∉ S := fun h0 ↦ hne <| eq_univ_iff_forall.mpr fun x ↦ by
              fin_cases x <;> assumption
            exact absurd (ext fun x ↦ by fin_cases x <;> simp [*]) htri
          · exact hT₁.subset (fun x hx ↦ by simp only [mem_coe] at hx ⊢; fin_cases x <;> simp_all)
        · exact hT₂.subset (fun x hx ↦ by simp only [mem_coe] at hx ⊢; fin_cases x <;> simp_all)
      · exact hT₃.subset (fun x hx ↦ by simp only [mem_coe] at hx ⊢; fin_cases x <;> simp_all)
    have hsum := exampleGraphG44.cycleMatroid_rk_add_componentCount_restrict
      (A := (S : Set (Fin 4))) (by simp)
    rw [hindS.rk_eq_ncard, Set.ncard_coe_finset, hncardV] at hsum; omega

/-- Exact weighted chromatic polynomial of the 4-vertex, 4-edge graph `exampleGraphG44` for
$f = a_1 \{0\} + a_2 \{1\} + a_3 \{2\} + a_4 \{3\} \in \mathrm{Hom}_1(4)$:
$\chi_f(G(s); \lambda) = (a_1 + a_2 + a_3 + a_4)(\lambda^4 - 3\lambda^3 + 3\lambda^2)
  - (a_1 \lambda + a_2 + a_3 + a_4)\lambda$. -/
theorem weightedChromaticPoly_exampleGraphG44 (a₁ a₂ a₃ a₄ : ℝ) :
    weightedChromaticPoly (linWeightFin4 a₁ a₂ a₃ a₄) exampleGraphG44 (⇑exampleLabelG44) =
      Polynomial.C (a₁ + a₂ + a₃ + a₄) *
          (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2) -
        (Polynomial.C a₁ * Polynomial.X + Polynomial.C (a₂ + a₃ + a₄)) * Polynomial.X := by
  classical
  let _ := fintypePowerset E(exampleGraphG44) (Set.toFinite _)
  let eFin : Finset (Fin 4) ≃ {A : Set (Fin 4) // A ⊆ E(exampleGraphG44)} :=
    { toFun S := ⟨(S : Set (Fin 4)), by simp⟩, invFun A := A.1.toFinset,
      left_inv S := by ext x; simp, right_inv A := Subtype.ext (Set.coe_toFinset A.1) }
  rw [weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype, ← Equiv.sum_comp eFin]
  have hterm : ∀ S : Finset (Fin 4),
      Polynomial.C (upwardExt (linWeightFin4 a₁ a₂ a₃ a₄)
          (labelImage (⇑exampleLabelG44) (E(exampleGraphG44) \ (S : Set (Fin 4))))) *
        (-1 : Polynomial ℝ) ^ (S : Set (Fin 4)).ncard *
        Polynomial.X ^ (exampleGraphG44.restrict (S : Set (Fin 4))).componentCount =
      if S = univ then 0
      else Polynomial.C ((if (0 : Fin 4) ∈ S then 0 else a₁) + (if (1 : Fin 4) ∈ S then 0 else a₂) +
          (if (2 : Fin 4) ∈ S then 0 else a₃) + (if (3 : Fin 4) ∈ S then 0 else a₄)) *
        (-1 : Polynomial ℝ) ^ #S * Polynomial.X ^ (if S = {1, 2, 3} then 2 else 4 - #S) :=
    fun S ↦ by
      have hsdiff : E(exampleGraphG44) \ (S : Set _) = ((univ \ S : Finset (Fin 4)) : Set _) := by
        ext x; simp
      have hw : (∑ i ∈ univ \ S, ![a₁, a₂, a₃, a₄] i) =
          (if (0 : Fin 4) ∈ S then 0 else a₁) + (if (1 : Fin 4) ∈ S then 0 else a₂) +
            (if (2 : Fin 4) ∈ S then 0 else a₃) + (if (3 : Fin 4) ∈ S then 0 else a₄) := by
        rw [show univ \ S = univ.filter (fun i : Fin 4 ↦ i ∉ S) by ext i; simp, sum_filter,
          Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_not, add_assoc]; rfl
      rw [hsdiff, labelImage_exampleLabelG44_coe, upwardExt_linWeightFin4, hw, Set.ncard_coe_finset]
      by_cases hS : S = univ <;> simp [hS, componentCount_restrict_exampleGraphG44]
  simp only [eFin, Equiv.coe_fn_mk]
  rw [sum_congr rfl fun S _ ↦ hterm S, show (univ : Finset (Finset (Fin 4))) =
    ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) by
    decide]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, show ({0, 1, 2, 3} : Finset (Fin 4)) = univ by decide]
  simp only [↓reduceIte]
  simp (config := { decide := true }) only [mem_insert, mem_singleton, ↓reduceIte, card_empty,
    card_singleton, card_insert_of_notMem, not_false_eq_true, map_add, map_zero]
  ring

/-- Harmonic specialization of Example 3.1: when `linWeightFin4 a₁ a₂ a₃ a₄ ∈ harmonicSpace
(Fin 4) 1` (`a₁ + a₂ + a₃ + a₄ = 0`), the weighted chromatic polynomial simplifies to
`-C a₁ * X ^ 2 + C a₁ * X`. -/
theorem weightedChromaticPoly_exampleGraphG44_of_mem_harmonicSpace {a₁ a₂ a₃ a₄ : ℝ}
    (hf : linWeightFin4 a₁ a₂ a₃ a₄ ∈ harmonicSpace (Fin 4) 1) :
    weightedChromaticPoly (linWeightFin4 a₁ a₂ a₃ a₄) exampleGraphG44 (⇑exampleLabelG44) =
      -Polynomial.C a₁ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X := by
  have hsum : a₁ + a₂ + a₃ + a₄ = 0 := (linWeightFin4_mem_harmonicSpace_iff a₁ a₂ a₃ a₄).mp hf
  rw [weightedChromaticPoly_exampleGraphG44, hsum, show a₂ + a₃ + a₄ = -a₁ by linarith]
  simp only [map_zero, map_neg, zero_mul, zero_sub]; ring

end Example31

end Papers.arxiv_2203_14366
