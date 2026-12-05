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

public import PaperLib.Combinatorics.SimpleGraph.DeletionChromaticSum
public import Papers.arxiv_2203_14366.SubsetUnionAlgebra
import Mathlib.Tactic.FinCases

/-!
# Core Weighted Graph and Matroid Polynomial and Invariant Definitions

Ground-set labeling transports, formal subset-union and real-valued weighted chromatic, Tutte,
and Tutte-Grothendieck polynomials, symmetric-sum invariants, and the four-vertex, four-edge
reference graph under standard Lean axioms (`arXiv:2203.14366`).

## Main declarations
- `cycleMatroidEquiv`, `cycleMatroidLabel`, `cycleMatroidLabelEquiv`,
  `cycleMatroidLabelEquivOfGraph`, `deleteEdgesLabel`, `contractEdgesLabel`,
  `matroidDeleteLabel`, `matroidContractLabel`: cycle-matroid and minor labeling transports.
- `univChromaticPoly`, `weightedChromaticPolyWith`, `weightedChromaticPoly`,
  `eval_natCard_weightedChromaticPoly`, `weightedChromaticPoly_constOne`: weighted chromatic API.
- `univTuttePoly`, `weightedTuttePolyWith`, `weightedTuttePoly`, `weightedTuttePoly_eq_finsum`,
  `weightedTuttePoly_eq_finsum_rk`, `weightedTuttePoly_constOne`: weighted Tutte API.
- `univTGPoly`, `univTGPoly_of_edgeSet_eq_empty`, `univTGPoly_of_isLoopAt_some`,
  `univTGPoly_of_isBridge_some`, `univTGPoly_of_not_isLoopAt_of_not_isBridge_some`,
  `weightedTGPolyWith`, `weightedTGPoly`, `weightedTGInv`, `weightedTutteInv`,
  `weightedChromaticInv`, `exampleGraphG44`, `exampleLabelG44`: T-G recursion, invariants, graph.

## Source correspondence (`main.tex`)
- `\label{Sec:WeightedChrom}`, `\label{Fig:G44}`, `\label{Ex:WeightedChrom}`:
  `univChromaticPoly`, `weightedChromaticPolyWith`, `weightedChromaticPoly`,
  `eval_natCard_weightedChromaticPoly`, `weightedChromaticPoly_constOne`, `exampleGraphG44`,
  `exampleLabelG44`.
- `\label{Sec:WeightedTutte}`: `cycleMatroidEquiv`, `cycleMatroidLabel`, `cycleMatroidLabelEquiv`,
  `cycleMatroidLabelEquivOfGraph`, `univTuttePoly`, `weightedTuttePolyWith`, `weightedTuttePoly`,
  `weightedTuttePoly_eq_finsum`, `weightedTuttePoly_eq_finsum_rk`, `weightedTuttePoly_constOne`.
- `\label{Def:TGpoly}`, `\label{Sec:WeightedInv}`, `\label{Equ:PhiHat}`, `\label{Thm:PhiInv}`,
  `\label{Thm:WeightedTutteInv}`, `\label{Thm:GenHarmRecipe}`: `deleteEdgesLabel`,
  `contractEdgesLabel`, `matroidDeleteLabel`, `matroidContractLabel`, `univTGPoly`,
  `weightedTGPolyWith`, `weightedTGPoly`, `weightedTGInv`, `weightedTutteInv`,
  `weightedChromaticInv`.

## Formalization notes
- In `\label{Def:TGpoly}` item (c), `arXiv:2203.14366` writes an extraneous factor
  $Y' = (Y - \alpha) / \alpha$ on both terms of the bridge clause; the repaired bridge recurrence
  omits $Y'$ and uses coefficients $X - \beta$ and $\beta$ (matching `\label{Thm:HarmRecipe}` and
  `\label{Ex:WCP}`).
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid
universe u

namespace SubsetUnionAlgebra
/-- Multiplying on the left by `algebraMap ℝ (SubsetUnionAlgebra Ω) r` coincides with `r • z`. -/
theorem algebraMap_mul_eq_smul {Ω : Type*} [DecidableEq Ω] (r : ℝ) (z : SubsetUnionAlgebra Ω) :
    algebraMap ℝ (SubsetUnionAlgebra Ω) r * z = r • z := (Algebra.smul_def r z).symm
/-- Evaluating `algebraMap ℝ (SubsetUnionAlgebra Ω) r * z` at weight `w` pulls out `r`. -/
theorem evalWeight_algebraMap_mul {Ω : Type*} [DecidableEq Ω] (w : Finset Ω → ℝ) (r : ℝ)
    (z : SubsetUnionAlgebra Ω) :
    evalWeight w (algebraMap ℝ (SubsetUnionAlgebra Ω) r * z) = r * evalWeight w z := by
  rw [algebraMap_mul_eq_smul, map_smul, smul_eq_mul]
/-- Evaluating `algebraMap ℝ (SubsetUnionAlgebra Ω) r * elem S * z` shifts `w` by `S` and scales
by `r`. -/
theorem evalWeight_algebraMap_mul_elem_mul {Ω : Type*} [DecidableEq Ω] (w : Finset Ω → ℝ)
    (r : ℝ) (S : Finset Ω) (z : SubsetUnionAlgebra Ω) :
    evalWeight w (algebraMap ℝ (SubsetUnionAlgebra Ω) r * elem S * z) =
      r * evalWeight (shiftWeight S w) z := by
  rw [mul_assoc, evalWeight_algebraMap_mul, evalWeight_elem_mul]
end SubsetUnionAlgebra

/-! ### Restricted / minor labelings and `cycleMatroid` label equivalence -/

section LabelTransports
variable {α β Ω : Type*}

/-- Canonical ground-set equivalence between `G.cycleMatroid.E` and `E(G)`. -/
def cycleMatroidEquiv (G : Graph α β) : ↥G.cycleMatroid.E ≃ ↥E(G) where
  toFun e := ⟨e.1, G.cycleMatroid_ground ▸ e.2⟩
  invFun e := ⟨e.1, G.cycleMatroid_ground.symm ▸ e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem cycleMatroidEquiv_coe (G : Graph α β) (e : ↥G.cycleMatroid.E) :
    (cycleMatroidEquiv G e : β) = (e : β) := by rfl
@[simp] theorem cycleMatroidEquiv_symm_coe (G : Graph α β) (e : ↥E(G)) :
    ((cycleMatroidEquiv G).symm e : β) = (e : β) := by rfl
/-- Transport of an edge labeling `s : ↥E(G) → Ω` of `G` to `↥G.cycleMatroid.E`. -/
def cycleMatroidLabel {G : Graph α β} (s : ↥E(G) → Ω) : ↥G.cycleMatroid.E → Ω :=
  s ∘ cycleMatroidEquiv G
/-- Definitional expansion of `cycleMatroidLabel`. -/
theorem cycleMatroidLabel_def {G : Graph α β} (s : ↥E(G) → Ω) :
    cycleMatroidLabel s = s ∘ cycleMatroidEquiv G := by rfl
@[simp] theorem cycleMatroidLabel_apply {G : Graph α β} (s : ↥E(G) → Ω)
    (e : ↥G.cycleMatroid.E) : cycleMatroidLabel s e = s (cycleMatroidEquiv G e) := by rfl
/-- Transport of a bijective edge labeling `s : ↥E(G) ≃ Ω` to `↥G.cycleMatroid.E ≃ Ω`. -/
def cycleMatroidLabelEquiv {G : Graph α β} (s : ↥E(G) ≃ Ω) : ↥G.cycleMatroid.E ≃ Ω :=
  (cycleMatroidEquiv G).trans s
/-- Definitional expansion of `cycleMatroidLabelEquiv`. -/
theorem cycleMatroidLabelEquiv_def {G : Graph α β} (s : ↥E(G) ≃ Ω) :
    cycleMatroidLabelEquiv s = (cycleMatroidEquiv G).trans s := by rfl
@[simp] theorem coe_cycleMatroidLabelEquiv {G : Graph α β} (s : ↥E(G) ≃ Ω) :
    (⇑(cycleMatroidLabelEquiv s) : ↥G.cycleMatroid.E → Ω) = cycleMatroidLabel (⇑s) := by rfl
/-- Equivalence between bijective edge labelings of `G` and of `G.cycleMatroid`. -/
def cycleMatroidLabelEquivOfGraph (G : Graph α β) : (↥E(G) ≃ Ω) ≃ (↥G.cycleMatroid.E ≃ Ω) where
  toFun := cycleMatroidLabelEquiv
  invFun s := (cycleMatroidEquiv G).symm.trans s
  left_inv s := by ext e; simp [cycleMatroidLabelEquiv_def]
  right_inv s := by ext e; simp [cycleMatroidLabelEquiv_def]
@[simp] theorem cycleMatroidLabelEquivOfGraph_apply (G : Graph α β) (s : ↥E(G) ≃ Ω) :
    cycleMatroidLabelEquivOfGraph G s = cycleMatroidLabelEquiv s := by rfl
@[simp] theorem cycleMatroidLabelEquivOfGraph_symm_apply (G : Graph α β)
    (s : ↥G.cycleMatroid.E ≃ Ω) :
    (cycleMatroidLabelEquivOfGraph G).symm s = (cycleMatroidEquiv G).symm.trans s := by rfl
@[simp] theorem labelImage_cycleMatroidLabel [Fintype Ω] {G : Graph α β} (s : ↥E(G) → Ω)
    (A : Set β) : labelImage (cycleMatroidLabel s) A = labelImage s A :=
  (labelImage_congr_equiv (cycleMatroidEquiv G) s (fun _ ↦ Iff.rfl)).symm

/-- Edge labeling on `G.deleteEdges D` restricted from `s : ↥E(G) → Ω`. -/
def deleteEdgesLabel {G : Graph α β} (s : ↥E(G) → Ω) (D : Set β) : ↥E(G.deleteEdges D) → Ω :=
  s ∘ Set.inclusion (by rw [G.edgeSet_deleteEdges]; exact Set.sdiff_subset)
/-- Definitional expansion of `deleteEdgesLabel`. -/
theorem deleteEdgesLabel_def {G : Graph α β} (s : ↥E(G) → Ω) (D : Set β) : deleteEdgesLabel s D =
    s ∘ Set.inclusion (by rw [G.edgeSet_deleteEdges]; exact Set.sdiff_subset) := by rfl
@[simp] theorem deleteEdgesLabel_apply {G : Graph α β} (s : ↥E(G) → Ω) (D : Set β)
    (e : ↥E(G.deleteEdges D)) :
    deleteEdgesLabel s D e = s ⟨e.1, ((G.edgeSet_deleteEdges D ▸ e.2 : e.1 ∈ E(G) \ D)).1⟩ := by
  rfl
/-- Edge labeling on `G.contractEdges C` restricted from `s : ↥E(G) → Ω`. -/
def contractEdgesLabel {G : Graph α β} (s : ↥E(G) → Ω) (C : Set β) : ↥E(G.contractEdges C) → Ω :=
  s ∘ Set.inclusion (by rw [G.edgeSet_contractEdges]; exact Set.sdiff_subset)
/-- Definitional expansion of `contractEdgesLabel`. -/
theorem contractEdgesLabel_def {G : Graph α β} (s : ↥E(G) → Ω) (C : Set β) :
    contractEdgesLabel s C =
      s ∘ Set.inclusion (by rw [G.edgeSet_contractEdges]; exact Set.sdiff_subset) := by rfl
@[simp] theorem contractEdgesLabel_apply {G : Graph α β} (s : ↥E(G) → Ω) (C : Set β)
    (e : ↥E(G.contractEdges C)) :
    contractEdgesLabel s C e =
      s ⟨e.1, ((G.edgeSet_contractEdges C ▸ e.2 : e.1 ∈ E(G) \ C)).1⟩ := by rfl
/-- Ground-set labeling on `M ＼ D` restricted from `s : ↥M.E → Ω`. -/
def matroidDeleteLabel {M : Matroid β} (s : ↥M.E → Ω) (D : Set β) : ↥(M ＼ D).E → Ω :=
  s ∘ Set.inclusion (by rw [Matroid.delete_ground]; exact Set.sdiff_subset)
/-- Definitional expansion of `matroidDeleteLabel`. -/
theorem matroidDeleteLabel_def {M : Matroid β} (s : ↥M.E → Ω) (D : Set β) : matroidDeleteLabel s D =
    s ∘ Set.inclusion (by rw [Matroid.delete_ground]; exact Set.sdiff_subset) := by rfl
@[simp] theorem matroidDeleteLabel_apply {M : Matroid β} (s : ↥M.E → Ω) (D : Set β)
    (e : ↥(M ＼ D).E) :
    matroidDeleteLabel s D e = s ⟨e.1, ((Matroid.delete_ground M D ▸ e.2 : e.1 ∈ M.E \ D)).1⟩ := by
  rfl
/-- Ground-set labeling on `M ／ C` restricted from `s : ↥M.E → Ω`. -/
def matroidContractLabel {M : Matroid β} (s : ↥M.E → Ω) (C : Set β) : ↥(M ／ C).E → Ω :=
  s ∘ Set.inclusion (by rw [Matroid.contract_ground]; exact Set.sdiff_subset)
/-- Definitional expansion of `matroidContractLabel`. -/
theorem matroidContractLabel_def {M : Matroid β} (s : ↥M.E → Ω) (C : Set β) :
    matroidContractLabel s C =
      s ∘ Set.inclusion (by rw [Matroid.contract_ground]; exact Set.sdiff_subset) := by rfl
@[simp] theorem matroidContractLabel_apply {M : Matroid β} (s : ↥M.E → Ω) (C : Set β)
    (e : ↥(M ／ C).E) :
    matroidContractLabel s C e =
      s ⟨e.1, ((Matroid.contract_ground M C ▸ e.2 : e.1 ∈ M.E \ C)).1⟩ := by rfl

@[simp] theorem labelImage_deleteEdgesLabel [Fintype Ω] {G : Graph α β} (s : ↥E(G) → Ω)
    {D A : Set β} (hA : A ⊆ E(G) \ D) : labelImage (deleteEdgesLabel s D) A = labelImage s A :=
  labelImage_comp_inclusion s _ (by rwa [G.edgeSet_deleteEdges])
@[simp] theorem labelImage_contractEdgesLabel [Fintype Ω] {G : Graph α β} (s : ↥E(G) → Ω)
    {C A : Set β} (hA : A ⊆ E(G) \ C) : labelImage (contractEdgesLabel s C) A = labelImage s A :=
  labelImage_comp_inclusion s _ (by rwa [G.edgeSet_contractEdges])
@[simp] theorem labelImage_matroidDeleteLabel [Fintype Ω] {M : Matroid β} (s : ↥M.E → Ω)
    {D A : Set β} (hA : A ⊆ M.E \ D) : labelImage (matroidDeleteLabel s D) A = labelImage s A :=
  labelImage_comp_inclusion s _ (by rwa [Matroid.delete_ground])
@[simp] theorem labelImage_matroidContractLabel [Fintype Ω] {M : Matroid β} (s : ↥M.E → Ω)
    {C A : Set β} (hA : A ⊆ M.E \ C) : labelImage (matroidContractLabel s C) A = labelImage s A :=
  labelImage_comp_inclusion s _ (by rwa [Matroid.contract_ground])
end LabelTransports

/-! ### Weighted chromatic polynomials -/

section WeightedChromatic
variable {α β Ω : Type*} [Fintype Ω]

/-- Formal subset-union chromatic polynomial of a graph `G` with edge labeling `s`. -/
noncomputable def univChromaticPoly [DecidableEq Ω] (G : Graph α β) (s : ↥E(G) → Ω) :
    Polynomial (SubsetUnionAlgebra Ω) :=
  ∑ᶠ A : {A : Set β // A ⊆ E(G)},
    Polynomial.C (SubsetUnionAlgebra.elem (labelImage s (E(G) \ (A : Set β)))) *
      (-1 : Polynomial (SubsetUnionAlgebra Ω)) ^ (A : Set β).ncard *
      Polynomial.X ^ (G.restrict (A : Set β)).componentCount
/-- Definitional expansion of `univChromaticPoly`. -/
theorem univChromaticPoly_def [DecidableEq Ω] (G : Graph α β) (s : ↥E(G) → Ω) :
    univChromaticPoly G s = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      Polynomial.C (SubsetUnionAlgebra.elem (labelImage s (E(G) \ (A : Set β)))) *
        (-1 : Polynomial (SubsetUnionAlgebra Ω)) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount := by rfl
/-- Weighted chromatic polynomial of `G` specialized along `w : Finset Ω → ℝ`. -/
noncomputable def weightedChromaticPolyWith (w : Finset Ω → ℝ) (G : Graph α β) (s : ↥E(G) → Ω) :
    Polynomial ℝ := by classical exact SubsetUnionAlgebra.mapPoly w (univChromaticPoly G s)
/-- Expansion of `weightedChromaticPolyWith` via `SubsetUnionAlgebra.mapPoly`. -/
theorem weightedChromaticPolyWith_def [DecidableEq Ω] (w : Finset Ω → ℝ) (G : Graph α β)
    (s : ↥E(G) → Ω) :
    weightedChromaticPolyWith w G s = SubsetUnionAlgebra.mapPoly w (univChromaticPoly G s) := by
  unfold weightedChromaticPolyWith; convert rfl
/-- Subset-sum expansion of `weightedChromaticPolyWith` on a graph with finite edge set. -/
theorem weightedChromaticPolyWith_eq_finsum (w : Finset Ω → ℝ) (G : Graph α β) [Finite E(G)]
    (s : ↥E(G) → Ω) :
    weightedChromaticPolyWith w G s = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      Polynomial.C (w (labelImage s (E(G) \ (A : Set β)))) *
        (-1 : Polynomial ℝ) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount := by
  classical
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedChromaticPolyWith_def, univChromaticPoly_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hrew : Polynomial.C (SubsetUnionAlgebra.elem (labelImage s (E(G) \ (A : Set β)))) *
        (-1 : Polynomial (SubsetUnionAlgebra Ω)) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount =
      ((-1 : Polynomial ℝ) ^ (A : Set β).ncard).map (algebraMap ℝ (SubsetUnionAlgebra Ω)) *
        (Polynomial.C (SubsetUnionAlgebra.elem (labelImage s (E(G) \ (A : Set β)))) *
          Polynomial.X ^ (G.restrict (A : Set β)).componentCount) := by
    simp only [Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one]; ring
  rw [hrew, SubsetUnionAlgebra.mapPoly_mul_real_poly,
    SubsetUnionAlgebra.mapPoly_C_elem_mul_X_pow]; ring
/-- Weighted chromatic polynomial $\chi_f(G(s); \lambda)$ for `f : Johnson.Space Ω d`. -/
noncomputable def weightedChromaticPoly {d : ℕ} (f : Johnson.Space Ω d) (G : Graph α β)
    (s : ↥E(G) → Ω) : Polynomial ℝ := weightedChromaticPolyWith (upwardExt f) G s
/-- Definitional expansion of `weightedChromaticPoly`. -/
theorem weightedChromaticPoly_def {d : ℕ} (f : Johnson.Space Ω d) (G : Graph α β) (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s = weightedChromaticPolyWith (upwardExt f) G s := by rfl
/-- Subset-sum expansion of `weightedChromaticPoly` on a graph with finite edge set. -/
theorem weightedChromaticPoly_eq_finsum {d : ℕ} (f : Johnson.Space Ω d) (G : Graph α β)
    [Finite E(G)] (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      Polynomial.C (upwardExt f (labelImage s (E(G) \ (A : Set β)))) *
        (-1 : Polynomial ℝ) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount :=
  weightedChromaticPolyWith_eq_finsum (upwardExt f) G s
/-- Evaluating `weightedChromaticPoly f G s` at `(Nat.card C : ℝ)` recovers the defining sum over
`A`-monochromatic vertex colorings `V(G) → C`. -/
theorem eval_natCard_weightedChromaticPoly {d : ℕ} (f : Johnson.Space Ω d) (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (C : Type*) [Finite C] :
    (weightedChromaticPoly f G s).eval (Nat.card C : ℝ) = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      upwardExt f (labelImage s (E(G) \ (A : Set β))) * (-1 : ℝ) ^ (A : Set β).ncard *
        (Nat.card {c : V(G) → C // G.IsMonochromaticOn (A : Set β) c} : ℝ) := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Polynomial.coe_evalRingHom, map_sum]
  exact sum_congr rfl fun A _ ↦ by rw [G.natCard_isMonochromaticOn (A : Set β) C]; simp
@[simp] theorem weightedChromaticPoly_constOne (G : Graph α β) [Finite E(G)] (s : ↥E(G) → Ω) :
    weightedChromaticPoly (constOne Ω) G s = G.chromaticPolynomial.map (Int.castRingHom ℝ) := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedChromaticPoly_eq_finsum, G.chromaticPolynomial_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Polynomial.map_sum]
  exact sum_congr rfl fun A _ ↦ by simp
end WeightedChromatic

/-! ### Weighted Tutte polynomials -/

section WeightedTutte
variable {β Ω : Type*} [Fintype Ω]

/-- Formal subset-union Tutte polynomial of a matroid `M` with ground-set labeling `s`. -/
noncomputable def univTuttePoly [DecidableEq Ω] (M : Matroid β) (s : ↥M.E → Ω) :
    MvPolynomial (Fin 2) (SubsetUnionAlgebra Ω) :=
  ∑ᶠ A : {A : Set β // A ⊆ M.E},
    MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s (A : Set β))) *
      (MvPolynomial.X 0 - 1) ^ M.corank (A : Set β) * (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set β)
/-- Definitional expansion of `univTuttePoly`. -/
theorem univTuttePoly_def [DecidableEq Ω] (M : Matroid β) (s : ↥M.E → Ω) :
    univTuttePoly M s = ∑ᶠ A : {A : Set β // A ⊆ M.E},
      MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s (A : Set β))) *
        (MvPolynomial.X 0 - 1) ^ M.corank (A : Set β) *
        (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set β) := by rfl
/-- Weighted Tutte polynomial of `M` specialized along `w : Finset Ω → ℝ`. -/
noncomputable def weightedTuttePolyWith (w : Finset Ω → ℝ) (M : Matroid β) (s : ↥M.E → Ω) :
    MvPolynomial (Fin 2) ℝ := by classical exact SubsetUnionAlgebra.mapMvPoly w (univTuttePoly M s)
/-- Expansion of `weightedTuttePolyWith` via `SubsetUnionAlgebra.mapMvPoly`. -/
theorem weightedTuttePolyWith_def [DecidableEq Ω] (w : Finset Ω → ℝ) (M : Matroid β)
    (s : ↥M.E → Ω) :
    weightedTuttePolyWith w M s = SubsetUnionAlgebra.mapMvPoly w (univTuttePoly M s) := by
  unfold weightedTuttePolyWith; convert rfl
/-- Subset-sum expansion of `weightedTuttePolyWith` on a finite matroid. -/
theorem weightedTuttePolyWith_eq_finsum (w : Finset Ω → ℝ) (M : Matroid β) [M.Finite]
    (s : ↥M.E → Ω) :
    weightedTuttePolyWith w M s = ∑ᶠ A : {A : Set β // A ⊆ M.E},
      MvPolynomial.C (w (labelImage s (A : Set β))) *
        (MvPolynomial.X 0 - 1) ^ M.corank (A : Set β) *
        (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set β) := by
  classical
  have : Finite {A : Set β // A ⊆ M.E} := M.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ M.E} := Fintype.ofFinite _
  rw [weightedTuttePolyWith_def, univTuttePoly_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  have hrew : MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s (A : Set β))) *
        (MvPolynomial.X (0 : Fin 2) - 1) ^ M.corank (A : Set β) *
        (MvPolynomial.X (1 : Fin 2) - 1) ^ M.nullity (A : Set β) =
      (((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) ℝ) ^ M.corank (A : Set β) *
        (MvPolynomial.X (1 : Fin 2) - 1 : MvPolynomial (Fin 2) ℝ) ^ M.nullity (A : Set β))).map
          (algebraMap ℝ (SubsetUnionAlgebra Ω)) *
        MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s (A : Set β))) := by
    simp only [map_mul, map_pow, map_sub, MvPolynomial.map_X, map_one]; ring
  rw [hrew, SubsetUnionAlgebra.mapMvPoly_mul_real_poly, SubsetUnionAlgebra.mapMvPoly_C,
    SubsetUnionAlgebra.evalWeight_elem]; ring
/-- Weighted Tutte polynomial $T_f(M(s); x, y)$ for `f : Johnson.Space Ω d`. -/
noncomputable def weightedTuttePoly {d : ℕ} (f : Johnson.Space Ω d) (M : Matroid β)
    (s : ↥M.E → Ω) : MvPolynomial (Fin 2) ℝ := weightedTuttePolyWith (upwardExt f) M s
/-- Definitional expansion of `weightedTuttePoly`. -/
theorem weightedTuttePoly_def {d : ℕ} (f : Johnson.Space Ω d) (M : Matroid β) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = weightedTuttePolyWith (upwardExt f) M s := by rfl
/-- Corank-nullity subset-sum expansion of `weightedTuttePoly` on a finite matroid. -/
theorem weightedTuttePoly_eq_finsum {d : ℕ} (f : Johnson.Space Ω d) (M : Matroid β) [M.Finite]
    (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = ∑ᶠ A : {A : Set β // A ⊆ M.E},
      MvPolynomial.C (upwardExt f (labelImage s (A : Set β))) *
        (MvPolynomial.X 0 - 1) ^ M.corank (A : Set β) *
        (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set β) :=
  weightedTuttePolyWith_eq_finsum (upwardExt f) M s
/-- Rank-function subset-sum expansion of `weightedTuttePoly` via `M.rank - M.rk A` and
`A.ncard - M.rk A`. -/
theorem weightedTuttePoly_eq_finsum_rk {d : ℕ} (f : Johnson.Space Ω d) (M : Matroid β) [M.Finite]
    (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = ∑ᶠ A : {A : Set β // A ⊆ M.E},
      MvPolynomial.C (upwardExt f (labelImage s (A : Set β))) *
        (MvPolynomial.X 0 - 1) ^ (M.rank - M.rk (A : Set β)) *
        (MvPolynomial.X 1 - 1) ^ ((A : Set β).ncard - M.rk (A : Set β)) := by
  rw [weightedTuttePoly_eq_finsum]
  exact finsum_congr fun A ↦ by rw [M.corank_def, M.nullity_def, Set.inter_eq_left.mpr A.2]
@[simp] theorem weightedTuttePoly_constOne (M : Matroid β) [M.Finite] (s : ↥M.E → Ω) :
    weightedTuttePoly (constOne Ω) M s = MvPolynomial.map (Int.castRingHom ℝ) M.tuttePoly := by
  have : Finite {A : Set β // A ⊆ M.E} := M.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ M.E} := Fintype.ofFinite _
  rw [weightedTuttePoly_eq_finsum, M.tuttePoly_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  exact sum_congr rfl fun A _ ↦ by simp
end WeightedTutte

/-! ### Recursive weighted Tutte-Grothendieck polynomial -/

section WeightedTG
/-- Scoped finiteness of `V(G.deleteEdges D)` when `V(G)` is finite. -/
scoped instance instFiniteDeleteEdgesVerts {α : Type u} {β : Type*} (G : Graph α β) [Finite V(G)]
    (D : Set β) : Finite V(G.deleteEdges D) := by rw [G.vertexSet_deleteEdges]; infer_instance
/-- Scoped finiteness of `E(G.deleteEdges D)` when `E(G)` is finite. -/
scoped instance instFiniteDeleteEdgesEdges {α : Type u} {β : Type*} (G : Graph α β) [Finite E(G)]
    (D : Set β) : Finite E(G.deleteEdges D) :=
  ((Set.toFinite E(G)).subset (by rw [G.edgeSet_deleteEdges]; exact Set.sdiff_subset)).to_subtype
/-- Scoped finiteness of `V(G.contractEdges C)` when `V(G)` is finite. -/
scoped instance instFiniteContractEdgesVerts {α : Type u} {β : Type*} (G : Graph α β) [Finite V(G)]
    (C : Set β) : Finite V(G.contractEdges C) :=
  ((Set.toFinite V(G)).image (G.contractProj C)
    |>.subset (by rw [G.vertexSet_contractEdges])).to_subtype
/-- Scoped finiteness of `E(G.contractEdges C)` when `E(G)` is finite. -/
scoped instance instFiniteContractEdgesEdges {α : Type u} {β : Type*} (G : Graph α β) [Finite E(G)]
    (C : Set β) : Finite E(G.contractEdges C) :=
  ((Set.toFinite E(G)).subset (by rw [G.edgeSet_contractEdges]; exact Set.sdiff_subset)).to_subtype

private theorem ncard_deleteEdges_singleton_le {α : Type u} {β : Type*} {G : Graph α β}
    [Finite E(G)] {n : ℕ} (hn : E(G).ncard ≤ n + 1) {e : β} (he : e ∈ E(G)) :
    E(G.deleteEdges {e}).ncard ≤ n := by
  have := Set.ncard_sdiff_singleton_add_one he (Set.toFinite E(G))
  rw [G.edgeSet_deleteEdges]; omega
private theorem ncard_contractEdges_singleton_le {α : Type u} {β : Type*} {G : Graph α β}
    [Finite E(G)] {n : ℕ} (hn : E(G).ncard ≤ n + 1) {e : β} (he : e ∈ E(G)) :
    E(G.contractEdges {e}).ncard ≤ n := by
  have := Set.ncard_sdiff_singleton_add_one he (Set.toFinite E(G))
  rw [G.edgeSet_contractEdges]; omega

private noncomputable def univTGPolyAux {β Ω : Type*} [Fintype Ω] (X Y a b : ℝ) :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard ≤ n → (↥E(G) → Ω) → SubsetUnionAlgebra Ω
  | 0, _, _, _, _, _, _ => 1
  | n + 1, _, G, _, _, hn, s => by
    classical
    exact if hE : E(G) = ∅ then 1 else
      let e : β := (Set.nonempty_iff_ne_empty.mpr hE).some
      let he : e ∈ E(G) := (Set.nonempty_iff_ne_empty.mpr hE).some_mem
      let hdel := ncard_deleteEdges_singleton_le hn he
      let hcon := ncard_contractEdges_singleton_le hn he
      if ∃ x ∈ V(G), G.IsLoopAt e x then
        algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {e}) *
            univTGPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e}) +
          algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) *
            univTGPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e})
      else if G.IsBridge e then
        algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) * SubsetUnionAlgebra.elem (labelImage s {e}) *
            univTGPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e}) +
          algebraMap ℝ (SubsetUnionAlgebra Ω) b *
            univTGPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e})
      else
        algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {e}) *
            univTGPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e}) +
          algebraMap ℝ (SubsetUnionAlgebra Ω) b *
            univTGPolyAux X Y a b n (G.contractEdges {e}) hcon (contractEdgesLabel s {e})

private theorem univTGPolyAux_of_edgeSet_eq_empty {β Ω : Type*} [Fintype Ω] (X Y a b : ℝ) :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)]
      (hn : E(G).ncard ≤ n) (s : ↥E(G) → Ω), E(G) = ∅ → univTGPolyAux X Y a b n G hn s = 1
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, _, _, hE => by simp [univTGPolyAux, hE]

private theorem univTGPolyAux_congr_bound {β Ω : Type*} [Fintype Ω] (X Y a b : ℝ) :
    ∀ (n m : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)]
      (hn : E(G).ncard ≤ n) (hm : E(G).ncard ≤ m) (s : ↥E(G) → Ω),
      univTGPolyAux X Y a b n G hn s = univTGPolyAux X Y a b m G hm s
  | 0, m, _, G, _, _, hn, hm, s => (univTGPolyAux_of_edgeSet_eq_empty X Y a b m G hm s
      ((Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hn))).symm
  | n + 1, 0, _, G, _, _, hn, hm, s => univTGPolyAux_of_edgeSet_eq_empty X Y a b (n + 1) G hn s
      ((Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hm))
  | n + 1, m + 1, _, G, _, _, hn, hm, s => by
    by_cases hE : E(G) = ∅
    · rw [univTGPolyAux_of_edgeSet_eq_empty X Y a b (n + 1) G hn s hE,
        univTGPolyAux_of_edgeSet_eq_empty X Y a b (m + 1) G hm s hE]
    · classical
      simp only [univTGPolyAux, hE, ↓reduceDIte]
      have hdel_eq := univTGPolyAux_congr_bound X Y a b n m
        (G.deleteEdges {(Set.nonempty_iff_ne_empty.mpr hE).some})
        (ncard_deleteEdges_singleton_le hn (Set.nonempty_iff_ne_empty.mpr hE).some_mem)
        (ncard_deleteEdges_singleton_le hm (Set.nonempty_iff_ne_empty.mpr hE).some_mem)
        (deleteEdgesLabel s {(Set.nonempty_iff_ne_empty.mpr hE).some})
      have hcon_eq := univTGPolyAux_congr_bound X Y a b n m
        (G.contractEdges {(Set.nonempty_iff_ne_empty.mpr hE).some})
        (ncard_contractEdges_singleton_le hn (Set.nonempty_iff_ne_empty.mpr hE).some_mem)
        (ncard_contractEdges_singleton_le hm (Set.nonempty_iff_ne_empty.mpr hE).some_mem)
        (contractEdgesLabel s {(Set.nonempty_iff_ne_empty.mpr hE).some})
      split_ifs <;> rw [hdel_eq]; rw [hcon_eq]

variable {α : Type u} {β Ω : Type*} [Fintype Ω]

/-- Recursive formal subset-union Tutte-Grothendieck polynomial of `G` with edge labeling `s` and
parameters `X, Y, a, b : ℝ` (using the bridge coefficients `X - b` and `b`). -/
noncomputable def univTGPoly (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω)
    (X Y a b : ℝ) : SubsetUnionAlgebra Ω := univTGPolyAux X Y a b E(G).ncard G le_rfl s
private theorem univTGPolyAux_eq_univTGPoly (G : Graph α β) [Finite V(G)] [Finite E(G)] {n : ℕ}
    (hn : E(G).ncard ≤ n) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPolyAux X Y a b n G hn s = univTGPoly G s X Y a b :=
  univTGPolyAux_congr_bound X Y a b n E(G).ncard G hn le_rfl s
/-- On an edgeless graph (`E(G) = ∅`), `univTGPoly` evaluates to `1`. -/
@[simp] theorem univTGPoly_of_edgeSet_eq_empty {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G) = ∅) (s : ↥E(G) → Ω) (X Y a b : ℝ) : univTGPoly G s X Y a b = 1 :=
  univTGPolyAux_of_edgeSet_eq_empty X Y a b E(G).ncard G le_rfl s hE
/-- Loop branch of `univTGPoly` along `hne.some` when `hne : E(G).Nonempty`. -/
theorem univTGPoly_of_isLoopAt_some [DecidableEq Ω] {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hne : E(G).Nonempty) (hl : ∃ x ∈ V(G), G.IsLoopAt hne.some x) (s : ↥E(G) → Ω)
    (X Y a b : ℝ) :
    univTGPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {hne.some}) *
          univTGPoly (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) *
          univTGPoly (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b := by
  have hl' : ∃ x ∈ V(G), G.IsLoopAt (Set.nonempty_iff_ne_empty.mpr hne.ne_empty).some x := hl
  rw [← univTGPolyAux_eq_univTGPoly G (Nat.le_succ E(G).ncard) s X Y a b]
  simp only [univTGPolyAux, hne.ne_empty, ↓reduceDIte, hl', ↓reduceIte,
    univTGPolyAux_eq_univTGPoly]; convert rfl
/-- Bridge branch of `univTGPoly` along `hne.some` when `hne : E(G).Nonempty`. -/
theorem univTGPoly_of_isBridge_some [DecidableEq Ω] {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hne : E(G).Nonempty) (hb : G.IsBridge hne.some) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) *
          SubsetUnionAlgebra.elem (labelImage s {hne.some}) *
          univTGPoly (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b *
          univTGPoly (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b := by
  have hl' : ¬ ∃ x ∈ V(G), G.IsLoopAt (Set.nonempty_iff_ne_empty.mpr hne.ne_empty).some x :=
    fun ⟨_, _, hx⟩ ↦ hx.not_isBridge hb
  have hb' : G.IsBridge (Set.nonempty_iff_ne_empty.mpr hne.ne_empty).some := hb
  rw [← univTGPolyAux_eq_univTGPoly G (Nat.le_succ E(G).ncard) s X Y a b]
  simp only [univTGPolyAux, hne.ne_empty, ↓reduceDIte, hl', hb', ↓reduceIte,
    univTGPolyAux_eq_univTGPoly]; convert rfl
/-- Ordinary (non-loop, non-bridge) deletion-contraction branch of `univTGPoly` along
`hne.some` when `hne : E(G).Nonempty`. -/
theorem univTGPoly_of_not_isLoopAt_of_not_isBridge_some [DecidableEq Ω] {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hne : E(G).Nonempty)
    (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt hne.some x) (hb : ¬ G.IsBridge hne.some)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {hne.some}) *
          univTGPoly (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b *
          univTGPoly (G.contractEdges {hne.some}) (contractEdgesLabel s {hne.some}) X Y a b := by
  have hl' : ¬ ∃ x ∈ V(G), G.IsLoopAt (Set.nonempty_iff_ne_empty.mpr hne.ne_empty).some x := hl
  have hb' : ¬ G.IsBridge (Set.nonempty_iff_ne_empty.mpr hne.ne_empty).some := hb
  rw [← univTGPolyAux_eq_univTGPoly G (Nat.le_succ E(G).ncard) s X Y a b]
  simp only [univTGPolyAux, hne.ne_empty, ↓reduceDIte, hl', hb', ↓reduceIte,
    univTGPolyAux_eq_univTGPoly]; convert rfl

/-- Weighted Tutte-Grothendieck polynomial specialized along `w : Finset Ω → ℝ`. -/
noncomputable def weightedTGPolyWith (w : Finset Ω → ℝ) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) : ℝ :=
  SubsetUnionAlgebra.evalWeight w (univTGPoly G s X Y a b)
/-- Definitional expansion of `weightedTGPolyWith`. -/
theorem weightedTGPolyWith_def (w : Finset Ω → ℝ) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b = SubsetUnionAlgebra.evalWeight w (univTGPoly G s X Y a b) :=
  by rfl
@[simp] theorem weightedTGPolyWith_of_edgeSet_eq_empty (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hE : E(G) = ∅) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b = w ∅ := by
  rw [weightedTGPolyWith_def, univTGPoly_of_edgeSet_eq_empty hE, SubsetUnionAlgebra.evalWeight_one]
/-- Loop branch of `weightedTGPolyWith` along `hne.some`. -/
theorem weightedTGPolyWith_of_isLoopAt_some [DecidableEq Ω] (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hne : E(G).Nonempty) (hl : ∃ x ∈ V(G), G.IsLoopAt hne.some x)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b =
      a * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {hne.some}) w)
          (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b +
        (Y - a) * weightedTGPolyWith w (G.deleteEdges {hne.some})
          (deleteEdgesLabel s {hne.some}) X Y a b := by
  rw [weightedTGPolyWith_def, univTGPoly_of_isLoopAt_some hne hl, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul]; rfl
/-- Bridge branch of `weightedTGPolyWith` along `hne.some`. -/
theorem weightedTGPolyWith_of_isBridge_some [DecidableEq Ω] (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hne : E(G).Nonempty) (hb : G.IsBridge hne.some)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b =
      (X - b) * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {hne.some}) w)
          (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b +
        b * weightedTGPolyWith w (G.deleteEdges {hne.some})
          (deleteEdgesLabel s {hne.some}) X Y a b := by
  rw [weightedTGPolyWith_def, univTGPoly_of_isBridge_some hne hb, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul]; rfl
/-- Ordinary deletion-contraction branch of `weightedTGPolyWith` along `hne.some`. -/
theorem weightedTGPolyWith_of_not_isLoopAt_of_not_isBridge_some [DecidableEq Ω]
    (w : Finset Ω → ℝ) {G : Graph α β} [Finite V(G)] [Finite E(G)] (hne : E(G).Nonempty)
    (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt hne.some x) (hb : ¬ G.IsBridge hne.some)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b =
      a * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {hne.some}) w)
          (G.deleteEdges {hne.some}) (deleteEdgesLabel s {hne.some}) X Y a b +
        b * weightedTGPolyWith w (G.contractEdges {hne.some})
          (contractEdgesLabel s {hne.some}) X Y a b := by
  rw [weightedTGPolyWith_def, univTGPoly_of_not_isLoopAt_of_not_isBridge_some hne hl hb, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul]; rfl
/-- Weighted Tutte-Grothendieck polynomial $\Phi_f(G(s); X, Y, a, b)$ for
`f : Johnson.Space Ω d`. -/
noncomputable def weightedTGPoly {d : ℕ} (f : Johnson.Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) : ℝ := weightedTGPolyWith (upwardExt f) G s X Y a b
/-- Definitional expansion of `weightedTGPoly`. -/
theorem weightedTGPoly_def {d : ℕ} (f : Johnson.Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPoly f G s X Y a b = weightedTGPolyWith (upwardExt f) G s X Y a b := by rfl
@[simp] theorem weightedTGPoly_of_edgeSet_eq_empty {d : ℕ} (f : Johnson.Space Ω d)
    {G : Graph α β} [Finite V(G)] [Finite E(G)] (hE : E(G) = ∅) (s : ↥E(G) → Ω)
    (X Y a b : ℝ) : weightedTGPoly f G s X Y a b = upwardExt f ∅ :=
  weightedTGPolyWith_of_edgeSet_eq_empty (upwardExt f) hE s X Y a b
end WeightedTG

/-! ### Four-vertex, four-edge reference graph and canonical edge labeling -/

section ExampleGraphG44
/-- Concrete 4-vertex, 4-edge graph on `Fin 4` with vertices `0, 1, 2, 3` (`v₁, v₂, v₃, v₄`) and
edges `0 : {1, 2}`, `1 : {1, 3}`, `2 : {0, 3}`, `3 : {0, 1}`. -/
def exampleGraphG44 : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 1 => (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)
    | 2 => (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
    | 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  isLink_symm e _ := ⟨fun {x y} h ↦ by fin_cases e <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink {e x y v w} h₁ h₂ := by
    fin_cases e <;> rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; fin_cases e
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ x _ _ := Set.mem_univ x
@[simp] theorem vertexSet_exampleGraphG44 : V(exampleGraphG44) = Set.univ := by rfl
@[simp] theorem edgeSet_exampleGraphG44 : E(exampleGraphG44) = Set.univ := by rfl
@[simp] theorem exampleGraphG44_isLink (e x y : Fin 4) :
    exampleGraphG44.IsLink e x y ↔ match e with
      | 0 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      | 1 => (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)
      | 2 => (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
      | 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by rfl
/-- Scoped decidability of `exampleGraphG44.IsLink` on `Fin 4`. -/
scoped instance instDecidableIsLinkExampleGraphG44 (e : Fin 4) :
    DecidableRel (exampleGraphG44.IsLink e) := fun x y ↦
  @decidable_of_iff' _ _ (exampleGraphG44_isLink e x y)
    (match e with
      | 0 => inferInstance
      | 1 => inferInstance
      | 2 => inferInstance
      | 3 => inferInstance)
/-- Canonical bijective edge labeling `e ↦ e.1` on `exampleGraphG44`. -/
def exampleLabelG44 : ↥E(exampleGraphG44) ≃ Fin 4 where
  toFun e := e.1
  invFun i := ⟨i, Set.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem exampleLabelG44_apply (e : ↥E(exampleGraphG44)) : exampleLabelG44 e = e.1 := by rfl
@[simp] theorem exampleLabelG44_symm_coe (i : Fin 4) : ((exampleLabelG44.symm i) : Fin 4) = i := by
  rfl
@[simp] theorem labelImage_exampleLabelG44_coe (S : Finset (Fin 4)) :
    labelImage (⇑exampleLabelG44) (S : Set (Fin 4)) = S := by
  ext i; simp only [mem_labelImage_iff, Finset.mem_coe, exampleLabelG44_apply]
  exact ⟨by rintro ⟨⟨_, _⟩, hi, rfl⟩; exact hi, fun hi ↦ ⟨⟨i, Set.mem_univ i⟩, hi, rfl⟩⟩
end ExampleGraphG44

/-! ### Symmetric-sum weighted invariants -/

section WeightedInvariants
variable {α : Type u} {β Ω : Type*} [Fintype Ω] {d : ℕ}
/-- Weighted Tutte-Grothendieck invariant $\widehat{\Phi}_f(G; X, Y, a, b)$ obtained by summing
`weightedTGPoly f G (⇑s) X Y a b` over all bijective edge labelings `s : ↥E(G) ≃ Ω`. -/
noncomputable def weightedTGInv (f : Johnson.Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (X Y a b : ℝ) : ℝ := ∑ᶠ s : ↥E(G) ≃ Ω, weightedTGPoly f G (⇑s) X Y a b
/-- Definitional expansion of `weightedTGInv`. -/
theorem weightedTGInv_def (f : Johnson.Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (X Y a b : ℝ) :
    weightedTGInv f G X Y a b = ∑ᶠ s : ↥E(G) ≃ Ω, weightedTGPoly f G (⇑s) X Y a b := by rfl
/-- Weighted Tutte invariant $\widehat{T}_f(M; x, y)$ obtained by summing
`weightedTuttePoly f M (⇑s)` over all bijective ground-set labelings `s : ↥M.E ≃ Ω`. -/
noncomputable def weightedTutteInv (f : Johnson.Space Ω d) (M : Matroid β) :
    MvPolynomial (Fin 2) ℝ := ∑ᶠ s : ↥M.E ≃ Ω, weightedTuttePoly f M (⇑s)
/-- Definitional expansion of `weightedTutteInv`. -/
theorem weightedTutteInv_def (f : Johnson.Space Ω d) (M : Matroid β) :
    weightedTutteInv f M = ∑ᶠ s : ↥M.E ≃ Ω, weightedTuttePoly f M (⇑s) := by rfl
/-- Weighted chromatic invariant $\widehat{\chi}_f(G; \lambda)$ obtained by summing
`weightedChromaticPoly f G (⇑s)` over all bijective edge labelings `s : ↥E(G) ≃ Ω`. -/
noncomputable def weightedChromaticInv {α : Type*} (f : Johnson.Space Ω d) (G : Graph α β) :
    Polynomial ℝ := ∑ᶠ s : ↥E(G) ≃ Ω, weightedChromaticPoly f G (⇑s)
/-- Definitional expansion of `weightedChromaticInv`. -/
theorem weightedChromaticInv_def {α : Type*} (f : Johnson.Space Ω d) (G : Graph α β) :
    weightedChromaticInv f G = ∑ᶠ s : ↥E(G) ≃ Ω, weightedChromaticPoly f G (⇑s) := by rfl
end WeightedInvariants

end Papers.arxiv_2203_14366
