module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.OrderSemismooth
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2204_00406.AuxiliaryVariance

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Strong

/-!
# Dual Subproblem Objective, Equation Operator, and Semismoothness

Formalizes Section 4 up through Proposition 4.2 (`prop:derive_U`) of `arXiv:2204.00406` (`v1`):

* Product dual domains `effDomainE` and `domainD`, primal shift `subprobZ`, dual nonlinear
  equation map `subprobV` (`eqn:definition_V`), surrogate generalized differential
  `hatSurrogateJac`, and dual merit objective `subprobUEreal` / `subprobU` (`prop:derive_U`).
* Positive definiteness (`hatSurrogateJac_coercive`, `muStar MA`) of every element
  `W ∈ ∂̂ 𝒱(ξ)` on `domainD` via `unifPosDef_of_main` and `prop:prox_phi_semidef`.
* Unlabeled Section 4 proposition: semismoothness (`subprobV_isSemismoothWrtAt`) and `ν`-order
  semismoothness (`subprobV_isOrderSemismoothWrtAt`) of `subprobV` wrt `hatSurrogateJac` on
  `domainD`.
* Proposition 4.2 (`prop:derive_U`): `subprobUEreal` belongs to `Γ₀`, is `muStar`-strongly
  convex on `effDomainE`, is coercive, has exact gradient `subprobV` on `domainD`, and admits a
  unique global minimizer `hatXi ∈ domainD` uniquely solving `subprobV = 0`.

## Main declarations

* `Papers.arxiv_2204_00406.effDomainE`, `Papers.arxiv_2204_00406.domainD`,
  `Papers.arxiv_2204_00406.subprobZ`, `Papers.arxiv_2204_00406.subprobV`,
  `Papers.arxiv_2204_00406.hatSurrogateJac`, `Papers.arxiv_2204_00406.subprobUEreal`,
  `Papers.arxiv_2204_00406.subprobU`
* `Papers.arxiv_2204_00406.hatSurrogateJac_coercive`
* `Papers.arxiv_2204_00406.subprobV_isSemismoothWrtAt`,
  `Papers.arxiv_2204_00406.subprobV_isOrderSemismoothWrtAt`
* `Papers.arxiv_2204_00406.subprobUEreal_inGamma0`,
  `Papers.arxiv_2204_00406.subprobUEreal_isStrongConvexEReal`,
  `Papers.arxiv_2204_00406.subprobUEreal_isCoercive`,
  `Papers.arxiv_2204_00406.hasGradientAt_subprobU`,
  `Papers.arxiv_2204_00406.existsUnique_minimizer_subprobUEreal`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

* Equations (4.1)–(4.4), lines 362–393: `effDomainE`, `domainD`, `subprobZ`, `subprobV`,
  `hatSurrogateJac`, `hatSurrogateJac_coercive`.
* Unlabeled Proposition (lines 402–407): `subprobV_isSemismoothWrtAt`,
  `subprobV_isOrderSemismoothWrtAt`.
* Proposition 4.2 (, lines 409–433): `subprobUEreal`, `subprobU`,
  `subprobUEreal_inGamma0`, `subprobUEreal_isStrongConvexEReal`, `subprobUEreal_isCoercive`,
  `hasGradientAt_subprobU`, `existsUnique_minimizer_subprobUEreal`.

## Formalization Notes

* In `prop:derive_U` (`spp_article.tex:411`), the statement writes `x, d ∈ ℝ^n` while the
  formula uses `x, v ∈ ℝ^n` (as in line 364), and assumes implicitly `b > 0` (`b ∈ [N]`, line
  362), required in `hasGradientAt_subprobU` and `existsUnique_minimizer_subprobUEreal`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Pointwise ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Private Algebraic, Convexity, and Block-Substitution Helpers -/

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

private lemma convex_epigraph_coe_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  have hle := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hle
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

private lemma strongConvexOn_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f) (hst : t ⊆ s)
    (ht : Convex ℝ t) : StrongConvexOn t m f :=
  ⟨ht, fun _x hx _y hy _a _b ha hb hab ↦ hf.2 (hst hx) (hst hy) ha hb hab⟩

private lemma strongConvexOn_add_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f g : E → ℝ} (hf : StrongConvexOn s m f) (hg : ConvexOn ℝ s g) :
    StrongConvexOn s m (f + g) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma strongConvexOn_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f g : E → ℝ} (hf : StrongConvexOn s m f) (h : ∀ x ∈ s, f x = g x) :
    StrongConvexOn s m g := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  rwa [h x hx, h y hy, h _ (hf.1 hx hy ha hb hab)] at h1

private def replaceBlock {N b : ℕ} {m : Fin N → ℕ} {κ : Fin b → Fin N}
    (ξ : PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))))
    (j : Fin b) (y : EuclideanSpace ℝ (Fin (m (κ j)))) :
    PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))) :=
  WithLp.toLp 2 fun i : Fin b ↦ if h : i = j then h ▸ y else ξ i

private lemma replaceBlock_self {N b : ℕ} {m : Fin N → ℕ} {κ : Fin b → Fin N}
    (ξ : PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i))))) (j : Fin b) :
    replaceBlock ξ j (ξ j) = ξ := by
  ext i k
  by_cases hij : i = j
  · subst hij; simp [replaceBlock]
  · simp [replaceBlock, hij]

private lemma replaceBlock_apply_self {N b : ℕ} {m : Fin N → ℕ} {κ : Fin b → Fin N}
    (ξ : PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i))))) (j : Fin b)
    (y : EuclideanSpace ℝ (Fin (m (κ j)))) :
    replaceBlock ξ j y j = y := by
  simp [replaceBlock]

private lemma replaceBlock_apply_ne {N b : ℕ} {m : Fin N → ℕ} {κ : Fin b → Fin N}
    (ξ : PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i))))) {i j : Fin b}
    (hne : i ≠ j) (y : EuclideanSpace ℝ (Fin (m (κ j)))) :
    replaceBlock ξ j y i = ξ i := by
  simp [replaceBlock, hne]

/-! ### Domains, Subproblem Objective, Dual Equation, and Surrogate Differential -/

section SubproblemDefs

/-- Product effective domain `ℰ = ∏_j dom(f̂_{κ j}*)` (`prop:derive_U`, `spp_article.tex:415`). -/
def effDomainE {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) :
    Set (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :=
  {ξ | ∀ j : Fin b, ξ j ∈ effDomConj P γ (κ j)}

/-- Unfolded definition of `effDomainE`. -/
theorem effDomainE_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) :
    effDomainE P γ κ = {ξ | ∀ j : Fin b, ξ j ∈ effDomConj P γ (κ j)} := by rfl

@[simp, grind =]
theorem mem_effDomainE_iff {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (κ : Fin b → Fin N)
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    ξ ∈ effDomainE P γ κ ↔ ∀ j : Fin b, ξ j ∈ effDomConj P γ (κ j) := Iff.rfl

/-- Product open interior domain `𝒟 = ∏_j 𝒟_{κ j}` (`spp_article.tex:364`). -/
def domainD {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) :
    Set (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :=
  {ξ | ∀ j : Fin b, ξ j ∈ intDomConj P γ (κ j)}

/-- Unfolded definition of `domainD`. -/
theorem domainD_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) :
    domainD P γ κ = {ξ | ∀ j : Fin b, ξ j ∈ intDomConj P γ (κ j)} := by rfl

@[simp, grind =]
theorem mem_domainD_iff {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (κ : Fin b → Fin N)
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    ξ ∈ domainD P γ κ ↔ ∀ j : Fin b, ξ j ∈ intDomConj P γ (κ j) := Iff.rfl

/-- `domainD P γ κ` is open. -/
theorem isOpen_domainD {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (κ : Fin b → Fin N) : IsOpen (domainD P γ κ) := by
  have heq : domainD P γ κ = ⋂ j : Fin b, (fun ξ : PiLp 2 (fun i : Fin b ↦
      EuclideanSpace ℝ (Fin (m (κ i)))) ↦ ξ j) ⁻¹' interior (effDomConj P γ (κ j)) := by
    ext ξ; simp [mem_domainD_iff, intDomConj_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_interior.preimage (PiLp.continuous_apply 2 _ j)

/-- `domainD P γ κ` is a subset of `effDomainE P γ κ`. -/
theorem domainD_subset_effDomainE {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (κ : Fin b → Fin N) :
    domainD P γ κ ⊆ effDomainE P γ κ := fun _ hξ j ↦ by
  have h := hξ j
  rw [intDomConj_def] at h
  exact interior_subset h

/-- `domainD P γ κ` equals `interior (effDomainE P γ κ)`. -/
theorem domainD_eq_interior_effDomainE {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (κ : Fin b → Fin N) :
    domainD P γ κ = interior (effDomainE P γ κ) := by
  refine subset_antisymm
    (interior_maximal (domainD_subset_effDomainE P γ κ) (isOpen_domainD P γ κ)) fun ξ hξ j ↦ ?_
  rw [intDomConj_def]
  let ins : EuclideanSpace ℝ (Fin (m (κ j))) →
      PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))) :=
    replaceBlock ξ j
  have hcont : Continuous ins :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      by_cases hij : i = j
      · subst hij
        have heq : (fun y : EuclideanSpace ℝ (Fin (m (κ i))) ↦ (replaceBlock ξ i y) i) = id :=
          funext fun y ↦ by simp [replaceBlock]
        change Continuous fun y ↦ (replaceBlock ξ i y) i
        rw [heq]
        exact continuous_id
      · have heq : (fun y : EuclideanSpace ℝ (Fin (m (κ j))) ↦ (replaceBlock ξ j y) i) =
            fun _ ↦ ξ i :=
          funext fun y ↦ by simp [replaceBlock, hij]
        change Continuous fun y ↦ (replaceBlock ξ j y) i
        rw [heq]
        exact continuous_const)
  have hmem0 : ins (ξ j) = ξ := replaceBlock_self ξ j
  have hsub : ins ⁻¹' interior (effDomainE P γ κ) ⊆ effDomConj P γ (κ j) := fun y hy ↦ by
    have hmem := (mem_effDomainE_iff P γ κ _).mp (interior_subset hy) j
    simpa [ins, replaceBlock_apply_self] using hmem
  exact mem_interior.mpr ⟨_, hsub, hcont.isOpen_preimage _ isOpen_interior, by
    simpa [Set.mem_preimage, hmem0] using hξ⟩

/-- Under `(A4)`, `domainD P MA.gamma κ` is nonempty. -/
theorem domainD_nonempty {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} (CA : ConjugateAssumptions P MA) (κ : Fin b → Fin N) :
    (domainD P MA.gamma κ).Nonempty := by
  choose ξ₀ hξ₀ using fun j : Fin b ↦ CA.intDom_nonempty (κ j)
  exact ⟨WithLp.toLp 2 ξ₀, fun j ↦ hξ₀ j⟩

/-- `effDomainE P MA.gamma κ` is convex under `(A1)`. -/
theorem convex_effDomainE {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (κ : Fin b → Fin N) :
    Convex ℝ (effDomainE P MA.gamma κ) := by
  intro ξ hξ η hη a b ha hb hab j
  have hconv : Convex ℝ (effDomConj P MA.gamma (κ j)) := by
    have hconj_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin (m (κ j))) × ℝ |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) p.1 ≤ p.2} :=
      TauCeti.convex_epigraph_fenchelConjugate _ _
    simpa [effDomConj_def] using TauCeti.convex_setOf_ne_top hconj_conv
  exact hconv (hξ j) (hη j) ha hb hab

/-- `domainD P MA.gamma κ` is convex under `(A1)`. -/
theorem convex_domainD {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (κ : Fin b → Fin N) :
    Convex ℝ (domainD P MA.gamma κ) := by
  rw [domainD_eq_interior_effDomainE]
  exact (convex_effDomainE MA κ).interior

/-- Affine primal argument `z(ξ) = x - α • 𝒜_S^⊤ ξ + v` (`spp_article.tex:376, 413`). -/
def subprobZ {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (α : ℝ≥0)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    EuclideanSpace ℝ (Fin n) :=
  x - (α : ℝ) • batchAdjointCLM P κ ξ + v

/-- Unfolded definition of `subprobZ`. -/
theorem subprobZ_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (α : ℝ≥0)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobZ P α κ x v ξ = x - (α : ℝ) • batchAdjointCLM P κ ξ + v := by rfl

@[simp, grind =]
theorem subprobZ_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (α : ℝ≥0)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobZ P α κ x v ξ = x - (α : ℝ) • batchAdjointCLM P κ ξ + v := by rfl

/-- Nonlinear dual equation operator `𝒱(ξ)` (`eqn:definition_V`, `spp_article.tex:375-376`),
whose `j`-th block is `∇ f̂_{κ j}*(ξ j) - A_{κ j} prox_{α φ}(z(ξ))`. -/
def subprobV {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) :=
  WithLp.toLp 2 fun j : Fin b ↦
    gradient (fun y ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j) -
    (P.A (κ j)).toEuclideanLin (TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ))

/-- Unfolded definition of `subprobV`. -/
theorem subprobV_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobV P γ α κ x v ξ = WithLp.toLp 2 fun j : Fin b ↦
      gradient (fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j) -
      (P.A (κ j)).toEuclideanLin (TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ)) := by rfl

@[simp, grind =]
theorem subprobV_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) (j : Fin b) :
    subprobV P γ α κ x v ξ j =
      gradient (fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j) -
      (P.A (κ j)).toEuclideanLin (TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ)) := by rfl

/-- Surrogate generalized differential `∂̂ 𝒱(ξ)` (`spp_article.tex:387-392`). -/
def hatSurrogateJac {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    Set (PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :=
  {W | ∃ (H : ∀ j : Fin b, EuclideanSpace ℝ (Fin (m (κ j))) →L[ℝ]
        EuclideanSpace ℝ (Fin (m (κ j))))
      (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin b, H j ∈ VariationalAnalysis.clarkeJacobian
        (gradient fun y ↦ (TauCeti.fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j)) ∧
      U ∈ VariationalAnalysis.clarkeJacobian
        (TauCeti.proximalMap P.phi α) (subprobZ P α κ x v ξ) ∧
      W = Optimization.depBlockDiagCLM H +
        ((α : ℝ) * b) • ((batchForwardCLM P κ).comp (U.comp (batchAdjointCLM P κ)))}

/-- Unfolded definition of `hatSurrogateJac`. -/
theorem hatSurrogateJac_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    hatSurrogateJac P γ α κ x v ξ =
      {W | ∃ (H : ∀ j : Fin b, EuclideanSpace ℝ (Fin (m (κ j))) →L[ℝ]
            EuclideanSpace ℝ (Fin (m (κ j))))
          (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
          (∀ j : Fin b, H j ∈ VariationalAnalysis.clarkeJacobian
            (gradient fun y ↦ (TauCeti.fenchelConjugate
              (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
              (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j)) ∧
          U ∈ VariationalAnalysis.clarkeJacobian
            (TauCeti.proximalMap P.phi α) (subprobZ P α κ x v ξ) ∧
          W = Optimization.depBlockDiagCLM H +
            ((α : ℝ) * b) • ((batchForwardCLM P κ).comp (U.comp (batchAdjointCLM P κ)))} := by
  rfl

@[simp, grind =]
theorem mem_hatSurrogateJac_iff {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))
    (W : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    W ∈ hatSurrogateJac P γ α κ x v ξ ↔
      ∃ (H : ∀ j : Fin b, EuclideanSpace ℝ (Fin (m (κ j))) →L[ℝ]
            EuclideanSpace ℝ (Fin (m (κ j))))
          (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
          (∀ j : Fin b, H j ∈ VariationalAnalysis.clarkeJacobian
            (gradient fun y ↦ (TauCeti.fenchelConjugate
              (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
              (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j)) ∧
          U ∈ VariationalAnalysis.clarkeJacobian
            (TauCeti.proximalMap P.phi α) (subprobZ P α κ x v ξ) ∧
          W = Optimization.depBlockDiagCLM H +
            ((α : ℝ) * b) • ((batchForwardCLM P κ).comp (U.comp (batchAdjointCLM P κ))) :=
  Iff.rfl

/-- Extended-real dual merit objective `𝒰(ξ)` (`prop:derive_U`, `spp_article.tex:413`). -/
def subprobUEreal {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) : EReal :=
  (∑ j : Fin b, TauCeti.fenchelConjugate
    (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
    (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j)) +
  (((b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
    (b : ℝ) / (α : ℝ) *
      moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ) : ℝ) : EReal)

/-- Unfolded definition of `subprobUEreal`. -/
theorem subprobUEreal_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobUEreal P γ α κ x v ξ =
      (∑ j : Fin b, TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j)) +
      (((b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ) : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem subprobUEreal_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobUEreal P γ α κ x v ξ =
      (∑ j : Fin b, TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j)) +
      (((b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ) : ℝ) : EReal) := by
  rfl

/-- Real-valued dual merit objective `𝒰(ξ).toReal`. -/
def subprobU {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) : ℝ :=
  (subprobUEreal P γ α κ x v ξ).toReal

/-- Unfolded definition of `subprobU`. -/
theorem subprobU_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobU P γ α κ x v ξ = (subprobUEreal P γ α κ x v ξ).toReal := by rfl

private lemma hatFI_conj_ne_bot {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
      (fun w ↦ (hatFI P γ i w : EReal)) z ≠ ⊥ :=
  TauCeti.fenchelConjugate_coe_ne_bot _ z

private lemma ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.mp h).elim hx hy

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ereal_add_ne_bot (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ereal_add_ne_top_iff {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    x + y ≠ ⊤ ↔ x ≠ ⊤ ∧ y ≠ ⊤ := by
  simp only [ne_eq, EReal.add_eq_top_iff, not_or, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun ht ↦ h1 ht hy, fun ht ↦ h2 hx ht⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun ht _ ↦ h1 ht, fun _ ht ↦ h2 ht⟩⟩

private lemma sum_ereal_ne_top_iff {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    constructor
    · intro h j hj
      have hne := (ereal_add_ne_top_iff (hf i (Finset.mem_insert_self i s))
        (sum_ereal_ne_bot s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).mp h
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hne.1
      · exact (ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).mp hne.2 j hj'
    · intro hall
      exact EReal.add_ne_top (hall i (Finset.mem_insert_self i s))
        ((ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).mpr
          fun k hk ↦ hall k (Finset.mem_insert_of_mem hk))

/-- `subprobUEreal` is never `⊥` and is finite iff `ξ ∈ effDomainE P γ κ`. -/
theorem subprobUEreal_ne_top_iff {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    subprobUEreal P γ α κ x v ξ ≠ ⊥ ∧
      (subprobUEreal P γ α κ x v ξ ≠ ⊤ ↔ ξ ∈ effDomainE P γ κ) := by
  have hbot : ∀ j ∈ Finset.univ, TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j) ≠ ⊥ :=
    fun j _ ↦ hatFI_conj_ne_bot P γ (κ j) (ξ j)
  have hsbot := sum_ereal_ne_bot Finset.univ _ hbot
  refine ⟨?_, ?_⟩
  · rw [subprobUEreal_apply]
    exact ereal_add_ne_bot hsbot (EReal.coe_ne_bot _)
  · rw [subprobUEreal_apply, ereal_add_ne_top_iff hsbot (EReal.coe_ne_bot _),
      sum_ereal_ne_top_iff Finset.univ _ hbot]
    simp only [Finset.mem_univ, forall_true_left, mem_effDomainE_iff, mem_effDomConj_iff]
    exact and_iff_left (EReal.coe_ne_top _)

/-- Explicit real-sum formula for `subprobU` on `effDomainE`. -/
theorem subprobU_apply_of_mem {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ effDomainE P γ κ) :
    subprobU P γ α κ x v ξ =
      (∑ j : Fin b, (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j)).toReal) +
      ((b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ)) := by
  have hfin (j : Fin b) : TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j) ≠ ⊤ :=
    (mem_effDomConj_iff P γ (κ j) (ξ j)).mp (hξ j)
  have hbot (j : Fin b) : TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j) ≠ ⊥ := hatFI_conj_ne_bot P γ (κ j) (ξ j)
  have hsum : (∑ j : Fin b, TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j)) =
      ((∑ j : Fin b, (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P γ (κ j) w : EReal)) (ξ j)).toReal : ℝ) : EReal) := by
    rw [ereal_coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (EReal.coe_toReal (hfin j) (hbot j)).symm
  rw [subprobU_def, subprobUEreal_apply, hsum, ← EReal.coe_add, EReal.toReal_coe]

/-- Coercivity of every surrogate differential element `W ∈ ∂̂ 𝒱(ξ)` for `ξ ∈ 𝒟` with modulus
`muStar MA` (`eqn:unif_pos_def` + `prop:prox_phi_semidef`, `spp_article.tex:387-400`). -/
theorem hatSurrogateJac_coercive {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ)
    {W : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ]
      PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hW : W ∈ hatSurrogateJac P MA.gamma α κ x v ξ)
    (w : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    muStar MA * ‖w‖ ^ 2 ≤ ⟪W w, w⟫_ℝ := by
  rw [mem_hatSurrogateJac_iff] at hW
  obtain ⟨H, U, hH, hU, rfl⟩ := hW
  have h1 : muStar MA * ‖w‖ ^ 2 ≤ ⟪Optimization.depBlockDiagCLM H w, w⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change muStar MA * ‖w j‖ ^ 2 ≤ ⟪H j (w j), w j⟫_ℝ
    exact unifPosDef_of_main MA CA (κ j) (hξ j) (hH j) (w j)
  have h2 : 0 ≤ ⟪(((α : ℝ) * b) • ((batchForwardCLM P κ).comp
      (U.comp (batchAdjointCLM P κ)))) w, w⟫_ℝ := by
    rw [smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hadj := inner_batchAdjointCLM P κ w (U (batchAdjointCLM P κ w))
    have hadj' : ⟪(batchForwardCLM P κ) (U ((batchAdjointCLM P κ) w)), w⟫_ℝ =
        ⟪(batchAdjointCLM P κ) w, U ((batchAdjointCLM P κ) w)⟫_ℝ :=
      (real_inner_comm _ _).trans hadj.symm
    rw [hadj']
    have hpsd := (clarkeJacobian_proximalMap_isSymm_and_posSemidef P.phi_proper P.phi_convex
      P.phi_lsc hα _ hU).2.1 (batchAdjointCLM P κ w)
    exact mul_nonneg (mul_nonneg α.coe_nonneg (Nat.cast_nonneg b)) hpsd
  simp only [add_apply, inner_add_left]
  linarith

end SubproblemDefs

/-! ### Semismoothness of `𝒱` and Proposition 4.2 (`prop:derive_U`) -/

section SemismoothAndProp42

private lemma subprobV_eq_sub_batchForward {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (γ : Fin N → ℝ) (α : ℝ≥0) (hb : 0 < b)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n)) :
    subprobV P γ α κ x v = fun ξ ↦
      (WithLp.toLp 2 fun j : Fin b ↦
        gradient (fun y ↦ (TauCeti.fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal) (ξ j)) -
      ((b : ℝ) • batchForwardCLM P κ)
        (TauCeti.proximalMap P.phi α (((-(α : ℝ)) • batchAdjointCLM P κ) ξ + (x + v))) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  funext ξ
  have hz : subprobZ P α κ x v ξ = ((-(α : ℝ)) • batchAdjointCLM P κ) ξ + (x + v) := by
    simp only [subprobZ_apply, neg_smul, smul_apply, neg_apply]; abel
  refine PiLp.ext fun j ↦ PiLp.ext fun i ↦ ?_
  simp only [subprobV_apply, PiLp.sub_apply, PiLp.smul_apply, smul_apply,
    batchForwardCLM_apply, smul_smul, mul_inv_cancel₀ hb0, one_smul, hz]

private lemma hatSurrogateJac_eq_sub_image {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n)) :
    hatSurrogateJac P γ α κ x v = fun ξ ↦
      Optimization.depBlockDiagSet (fun j : Fin b ↦ VariationalAnalysis.clarkeJacobian
        (gradient fun y ↦ (TauCeti.fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P γ (κ j) w : EReal)) y).toReal)) ξ +
      ((-1 : ℝ) • ·) '' ((fun M ↦ ((b : ℝ) • batchForwardCLM P κ).comp
          (M.comp ((-(α : ℝ)) • batchAdjointCLM P κ))) ''
        VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap P.phi α)
          (((-(α : ℝ)) • batchAdjointCLM P κ) ξ + (x + v))) := by
  ext ξ W
  have hcomp_eq (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      (-1 : ℝ) • (((b : ℝ) • batchForwardCLM P κ).comp
          (U.comp ((-(α : ℝ)) • batchAdjointCLM P κ))) =
        ((α : ℝ) * b) • ((batchForwardCLM P κ).comp (U.comp (batchAdjointCLM P κ))) := by
    ext w j i; simp [mul_assoc]
  have hz_eq : subprobZ P α κ x v ξ = ((-(α : ℝ)) • batchAdjointCLM P κ) ξ + (x + v) := by
    simp only [subprobZ_apply, neg_apply, smul_apply, neg_smul]; abel
  constructor
  · intro hW
    rw [mem_hatSurrogateJac_iff] at hW
    obtain ⟨H, U, hH, hU, rfl⟩ := hW
    refine ⟨Optimization.depBlockDiagCLM H, Optimization.mem_depBlockDiagSet_iff.mpr ⟨H, hH, rfl⟩,
      _, ⟨_, ⟨U, by rwa [← hz_eq], rfl⟩, rfl⟩, ?_⟩
    dsimp only
    rw [hcomp_eq]
  · rintro ⟨T₁, hT₁, T₂, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨H, hH, rfl⟩ := Optimization.mem_depBlockDiagSet_iff.mp hT₁
    rw [mem_hatSurrogateJac_iff]
    refine ⟨H, U, hH, by rwa [hz_eq], ?_⟩
    dsimp only
    rw [hcomp_eq]

/-- Unlabeled Proposition (`spp_article.tex:402-404`): under `(A3)`, `(A4)`, `(A5)`, `subprobV` is
semismooth at every `ξ ∈ domainD P MA.gamma κ` with respect to `hatSurrogateJac`. -/
theorem subprobV_isSemismoothWrtAt {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) :
    Optimization.IsSemismoothWrtAt (subprobV P MA.gamma α κ x v)
      (hatSurrogateJac P MA.gamma α κ x v) ξ := by
  rw [subprobV_eq_sub_batchForward P MA.gamma α hb κ x v,
    hatSurrogateJac_eq_sub_image P MA.gamma α κ x v]
  have h1 := Optimization.isSemismoothWrtAt_depBlockDiag fun j : Fin b ↦
    CA.gradConj_semismooth (κ j) (ξ j) (hξ j)
  have h2 := (MA.prox_semismooth α hα
    (((-(α : ℝ)) • batchAdjointCLM P κ) ξ + (x + v))).comp_affine
    ((b : ℝ) • batchForwardCLM P κ) ((-(α : ℝ)) • batchAdjointCLM P κ) (x + v)
  exact h1.sub h2

/-- Unlabeled Proposition (`spp_article.tex:403-404`): under `(Ã3)`, `(A4)`, `(Ã5)`, `subprobV` is
`OCA.nu`-order semismooth at every `ξ ∈ domainD P MA.gamma κ` with respect to `hatSurrogateJac`. -/
theorem subprobV_isOrderSemismoothWrtAt {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (OCA : OrderConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) :
    Optimization.IsOrderSemismoothWrtAt OCA.nu (subprobV P MA.gamma α κ x v)
      (hatSurrogateJac P MA.gamma α κ x v) ξ := by
  rw [subprobV_eq_sub_batchForward P MA.gamma α hb κ x v,
    hatSurrogateJac_eq_sub_image P MA.gamma α κ x v]
  have h1 := Optimization.isOrderSemismoothWrtAt_depBlockDiag OCA.nu_pos fun j : Fin b ↦
    OCA.gradConj_orderSemismooth (κ j) (ξ j) (hξ j)
  have h2 := (OCA.prox_orderSemismooth α hα
    (((-(α : ℝ)) • batchAdjointCLM P κ) ξ + (x + v))).comp_affine
    ((b : ℝ) • batchForwardCLM P κ) ((-(α : ℝ)) • batchAdjointCLM P κ) (x + v)
  exact h1.sub h2

private lemma convexOn_halfNormSq_sub_moreauEnvMetric {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖z‖ ^ 2 - moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1 z) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖z‖ ^ 2 - moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1 z) =
      fun z ↦ (α : ℝ) * TauCeti.moreauEnvelope
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ) α⁻¹ ((α : ℝ)⁻¹ • z) := by
    ext z
    rw [half_norm_sq_sub_moreauEnvMetric_scaleEReal hφ hconv hlsc hα z,
      ← NNReal.coe_inv α,
      moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope
        (TauCeti.isProper_fenchelConjugate_innerₗ hφ hconv hlsc)
        (TauCeti.convex_epigraph_fenchelConjugate _ _)
        (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ) (inv_pos.mpr hα),
      NNReal.coe_inv]
    field_simp [(NNReal.coe_pos.mpr hα).ne']
  rw [heq]
  have hconv_env : ConvexOn ℝ Set.univ (TauCeti.moreauEnvelope
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ) α⁻¹) :=
    TauCeti.convexOn_moreauEnvelope (TauCeti.isProper_fenchelConjugate_innerₗ hφ hconv hlsc)
      (TauCeti.convex_epigraph_fenchelConjugate _ _)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ) (inv_pos.mpr hα)
  have hcomp : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.moreauEnvelope
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ) α⁻¹
        ((α : ℝ)⁻¹ • z)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hconv_env.2 (Set.mem_univ ((α : ℝ)⁻¹ • x)) (Set.mem_univ ((α : ℝ)⁻¹ • y)) ha hb hab
    have hid : (α : ℝ)⁻¹ • (a • x + b • y) = a • ((α : ℝ)⁻¹ • x) + b • ((α : ℝ)⁻¹ • y) := by
      module
    simpa only [hid] using h
  exact hcomp.smul α.coe_nonneg

private lemma subprobMoreauTerm_eq {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) {α : ℝ≥0} (hα : 0 < α) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ) =
      ((b : ℝ) / (α : ℝ)) * ((1 / 2 : ℝ) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ)) := by
  have hα0 : (α : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hα).ne'
  field_simp [hα0]

private lemma convexOn_subprobMoreauTerm {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) {α : ℝ≥0} (hα : 0 < α) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) ↦
      (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ)) := by
  have heq : (fun ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) ↦
      (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ)) =
      fun ξ ↦ ((b : ℝ) / (α : ℝ)) * ((1 / 2 : ℝ) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ)) :=
    funext (subprobMoreauTerm_eq P hα κ x v)
  rw [heq]
  let A : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun ξ ↦ subprobZ P α κ x v ξ
      linear := ((-(α : ℝ)) • batchAdjointCLM P κ).toLinearMap
      map_vadd' := fun p q ↦ by
        simp only [vadd_eq_add, subprobZ_apply, ContinuousLinearMap.coe_coe, smul_apply, map_add]
        module }
  have hcomp := (convexOn_halfNormSq_sub_moreauEnvMetric P.phi_proper P.phi_convex P.phi_lsc hα)
    |>.comp_affineMap A
  exact hcomp.smul (div_nonneg (Nat.cast_nonneg b) α.coe_nonneg)

private lemma hasGradientAt_halfNormSq_sub_moreauEnvMetric {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1 w)
      (TauCeti.proximalMap φ α z) z := by
  have hq : HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z z := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 1 0 z
    simpa only [one_div, add_zero, one_smul] using h
  have hm := hasGradientAt_moreauEnvMetric_scaleEReal hφ hconv hlsc hα z
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hq.hasFDerivAt.sub hm.hasFDerivAt).congr_fderiv
    (by rw [← map_sub (InnerProductSpace.toDual ℝ _), sub_sub_cancel])

private lemma hasGradientAt_subprobMoreauTerm {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) {α : ℝ≥0} (hα : 0 < α) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    HasGradientAt (fun η : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) ↦
      (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v η‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v η))
      (-((b : ℝ) • batchForwardCLM P κ (TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ))))
      ξ := by
  have hα0 : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hlin : HasFDerivAt (subprobZ P α κ x v) (-(α : ℝ) • batchAdjointCLM P κ) ξ := by
    have h0 := ((-(α : ℝ)) • batchAdjointCLM P κ).hasFDerivAt (x := ξ)
    have heq : (fun η ↦ ((-(α : ℝ)) • batchAdjointCLM P κ) η + (x + v)) = subprobZ P α κ x v := by
      ext η i; simp [subprobZ_apply, neg_smul]; ring
    simpa only [heq] using h0.add_const (x + v)
  have hg := (hasGradientAt_halfNormSq_sub_moreauEnvMetric P.phi_proper P.phi_convex P.phi_lsc
    hα (subprobZ P α κ x v ξ)).hasFDerivAt.comp ξ hlin
  have hmul := (hg.const_mul ((b : ℝ) / (α : ℝ))).congr_of_eventuallyEq
    (.of_forall fun η ↦ subprobMoreauTerm_eq P hα κ x v η)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hmul.congr_fderiv ?_
  ext u
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_smul_left, inner_neg_left, inner_neg_right,
    real_inner_smul_right, neg_smul]
  have hadj := inner_batchAdjointCLM P κ u (TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ))
  rw [real_inner_comm] at hadj
  rw [hadj, real_inner_comm u]
  field_simp [hα0.ne']

private lemma inGamma0_hatFI_conj {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    VariationalAnalysis.InGamma0 (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin (m i)))) (fun w ↦ (hatFI P MA.gamma i w : EReal))) := by
  have hp := TauCeti.isProper_coe (hatFI P MA.gamma i)
  have hl : LowerSemicontinuous (fun w ↦ (hatFI P MA.gamma i w : EReal)) :=
    (EReal.continuous_coe_iff.mpr (hasLipschitzGrad_hatFI MA i).continuous).lowerSemicontinuous
  have hs := VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr
    (strongConvexOn_zero.mpr (convexOn_hatFI MA i))
  exact VariationalAnalysis.InGamma0.fenchelConjugate
    ⟨⟨hp.ne_bot, hp.exists_ne_top⟩, hl, hs.convex_epigraph le_rfl⟩

/-- `subprobUEreal P MA.gamma α κ x v` belongs to `Γ₀` (`VariationalAnalysis.InGamma0`). -/
theorem subprobUEreal_inGamma0 {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.InGamma0 (subprobUEreal P MA.gamma α κ x v) := by
  have hsum_ig0 : VariationalAnalysis.InGamma0 (fun ξ : PiLp 2 (fun j : Fin b ↦
      EuclideanSpace ℝ (Fin (m (κ j)))) ↦
      ∑ j : Fin b, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j)) := by
    have hin : ∀ j : Fin b, VariationalAnalysis.InGamma0 (fun ξ : PiLp 2 (fun i : Fin b ↦
        EuclideanSpace ℝ (Fin (m (κ i)))) ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j)) := fun j ↦ by
      have hg := inGamma0_hatFI_conj MA (κ j)
      have hproj : Continuous (fun ξ : PiLp 2 (fun i : Fin b ↦
          EuclideanSpace ℝ (Fin (m (κ i)))) ↦ ξ j) := PiLp.continuous_apply 2 _ j
      obtain ⟨y₀, hy₀⟩ := CA.intDom_nonempty (κ j)
      rw [intDomConj_def, effDomConj_def] at hy₀
      refine ⟨⟨fun ξ ↦ hg.ne_bot (ξ j),
          ⟨replaceBlock (WithLp.toLp 2 fun _ ↦ 0) j y₀,
            by simpa [replaceBlock_apply_self] using interior_subset hy₀⟩⟩,
        hg.lowerSemicontinuous.comp hproj, ?_⟩
      intro p hp q hq a b ha hb hab
      have hp' : TauCeti.fenchelConjugate (innerₗ _) _ (p.1 j) ≤ (p.2 : EReal) := hp
      have hq' : TauCeti.fenchelConjugate (innerₗ _) _ (q.1 j) ≤ (q.2 : EReal) := hq
      have hconv := hg.convex_epigraph (x := (p.1 j, p.2)) hp' (y := (q.1 j, q.2)) hq' ha hb hab
      simpa using hconv
    choose ξ₀ hξ₀ using fun j : Fin b ↦ CA.intDom_nonempty (κ j)
    let ξBar : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) := WithLp.toLp 2 ξ₀
    have hξ₀' (k : Fin b) : ξBar k ∈ interior {z | TauCeti.fenchelConjugate (innerₗ _)
        (fun w ↦ (hatFI P MA.gamma (κ k) w : EReal)) z ≠ ⊤} := by
      have hk := hξ₀ k
      rw [intDomConj_def, effDomConj_def] at hk
      simpa [ξBar] using hk
    have haux : ∀ s : Finset (Fin b), VariationalAnalysis.InGamma0 (fun ξ : PiLp 2 (fun j : Fin b ↦
        EuclideanSpace ℝ (Fin (m (κ j)))) ↦
        ∑ j ∈ s, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using VariationalAnalysis.inGamma0_const_zero
      | insert j s hj ih =>
        have hsum_ne : (∑ k ∈ s, TauCeti.fenchelConjugate (innerₗ _)
            (fun w ↦ (hatFI P MA.gamma (κ k) w : EReal)) (ξBar k)) ≠ ⊤ :=
          (sum_ereal_ne_top_iff s _ fun k _ ↦ hatFI_conj_ne_bot P MA.gamma (κ k) (ξBar k)).mpr
            fun k _ ↦ interior_subset (hξ₀' k)
        have hadd := (hin j).add_of_exists_ne_top ih ⟨ξBar,
          interior_subset (hξ₀' j), hsum_ne⟩
        simpa [Finset.sum_insert hj] using hadd
    exact haux Finset.univ
  have hmoreau_conv := convexOn_subprobMoreauTerm P hα κ x v
  have hmoreau_cont : Continuous (fun ξ : PiLp 2 (fun j : Fin b ↦
      EuclideanSpace ℝ (Fin (m (κ j)))) ↦
      (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ)) :=
    continuousOn_univ.mp (hmoreau_conv.continuousOn isOpen_univ)
  have hmoreau_ig0 : VariationalAnalysis.InGamma0 (fun ξ : PiLp 2 (fun j : Fin b ↦
      EuclideanSpace ℝ (Fin (m (κ j)))) ↦
      (((b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
        (b : ℝ) / (α : ℝ) *
          moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ) : ℝ) : EReal)) :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      (EReal.continuous_coe_iff.mpr hmoreau_cont).lowerSemicontinuous,
      convex_epigraph_coe_of_convexOn_univ hmoreau_conv⟩
  obtain ⟨ξd, hξd⟩ := domainD_nonempty CA κ
  have hfin1 : (∑ j : Fin b, TauCeti.fenchelConjugate (innerₗ _)
      (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξd j)) ≠ ⊤ :=
    (sum_ereal_ne_top_iff Finset.univ _ fun j _ ↦ hatFI_conj_ne_bot P MA.gamma (κ j) (ξd j)).mpr
      fun j _ ↦ by
        have hj := hξd j
        rw [intDomConj_def, effDomConj_def] at hj
        exact interior_subset hj
  exact hsum_ig0.add_of_exists_ne_top hmoreau_ig0 ⟨ξd, hfin1, EReal.coe_ne_top _⟩

/-- Proposition 4.2(i) (`prop:derive_U`, `spp_article.tex:415`): `subprobUEreal` is
`muStar MA`-strongly convex on `effDomainE`. -/
theorem subprobUEreal_isStrongConvexEReal {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsStrongConvexEReal (muStar MA) (subprobUEreal P MA.gamma α κ x v) := by
  refine ⟨fun ξ ↦ (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).1, ?_⟩
  have hdom : {ξ | subprobUEreal P MA.gamma α κ x v ξ ≠ ⊤} = effDomainE P MA.gamma κ := by
    ext ξ; exact (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).2
  rw [hdom]
  have hsum_sc : StrongConvexOn (effDomainE P MA.gamma κ) (muStar MA) (fun ξ ↦
      ∑ j : Fin b, (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j)).toReal) := by
    refine ⟨convex_effDomainE MA κ, fun ξ hξ η hη r s hr hs hrs ↦ ?_⟩
    have hpt (j : Fin b) :=
      (hatFI_fenchelConjugate_stronglyConvex MA (κ j)).2.2 (hξ j) (hη j) hr hs hrs
    simp only [smul_eq_mul] at hpt ⊢
    calc ∑ j : Fin b, (TauCeti.fenchelConjugate (innerₗ _)
            (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) ((r • ξ + s • η) j)).toReal
        ≤ ∑ j : Fin b, (r * (TauCeti.fenchelConjugate (innerₗ _)
              (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j)).toReal +
            s * (TauCeti.fenchelConjugate (innerₗ _)
              (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (η j)).toReal -
            r * s * (muStar MA / 2 * ‖ξ j - η j‖ ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa only [PiLp.add_apply, PiLp.smul_apply] using hpt j
      _ = r * (∑ j : Fin b, (TauCeti.fenchelConjugate (innerₗ _)
              (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j)).toReal) +
            s * (∑ j : Fin b, (TauCeti.fenchelConjugate (innerₗ _)
              (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (η j)).toReal) -
            r * s * (muStar MA / 2 * ‖ξ - η‖ ^ 2) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
  have hmoreau_conv := (convexOn_subprobMoreauTerm P hα κ x v).subset (subset_univ _)
    (convex_effDomainE MA κ)
  exact strongConvexOn_congr (strongConvexOn_add_convexOn hsum_sc hmoreau_conv)
    fun ξ hξ ↦ (subprobU_apply_of_mem P MA.gamma α κ x v hξ).symm

/-- `subprobUEreal P MA.gamma α κ x v` is coercive (`VariationalAnalysis.IsCoercive`). -/
theorem subprobUEreal_isCoercive {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsCoercive (subprobUEreal P MA.gamma α κ x v) := by
  have hsuper_conj (j : Fin b) : VariationalAnalysis.IsSupercoercive
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal))) :=
    (inGamma0_hatFI_conj MA (κ j)).isSupercoercive_iff_fenchelConjugate_ne_top.mpr fun y ↦ by
      have hbi0 := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        (convex_epigraph_coe_of_convexOn_univ (convexOn_hatFI MA (κ j)))
        (EReal.continuous_coe_iff.mpr
          (hasLipschitzGrad_hatFI MA (κ j)).continuous).lowerSemicontinuous
        (fun _ ↦ EReal.coe_ne_bot _)) y
      simpa only [flip_innerₗ] using (hbi0 ▸ EReal.coe_ne_top _)
  obtain ⟨x₀, hx₀⟩ := P.phi_proper.exists_ne_top
  have hα0 : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have h_env_le (z : EuclideanSpace ℝ (Fin n)) :
      moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 z ≤
        (α : ℝ) * (P.phi x₀).toReal + (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2 := by
    rw [moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope P.phi_proper P.phi_convex
      P.phi_lsc hα]
    have hm := TauCeti.moreauEnvelope_le_toReal_add_div P.phi_proper P.phi_convex P.phi_lsc hα z
      hx₀
    have hmul := mul_le_mul_of_nonneg_left hm α.coe_nonneg
    calc (α : ℝ) * TauCeti.moreauEnvelope P.phi α z
        ≤ (α : ℝ) * ((P.phi x₀).toReal + ‖z - x₀‖ ^ 2 / (2 * (α : ℝ))) := hmul
      _ = (α : ℝ) * (P.phi x₀).toReal + (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2 := by
          field_simp [hα0.ne']
  let C_lin : ℝ := ((b : ℝ) / (α : ℝ)) * (‖x₀‖ * ((α : ℝ) * ‖batchAdjointCLM P κ‖))
  let C_const : ℝ := ((b : ℝ) / (α : ℝ)) *
    (‖x₀‖ * ‖x + v‖ + (1 / 2 : ℝ) * ‖x₀‖ ^ 2 + (α : ℝ) * |(P.phi x₀).toReal|)
  have hmoreau_low (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
      -C_lin * ‖ξ‖ - C_const ≤
        (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v ξ‖ ^ 2 -
          (b : ℝ) / (α : ℝ) *
            moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v ξ) := by
    rw [subprobMoreauTerm_eq P hα κ x v ξ]
    set z := subprobZ P α κ x v ξ
    have h1 : ⟪z, x₀⟫_ℝ - (1 / 2 : ℝ) * ‖x₀‖ ^ 2 - (α : ℝ) * (P.phi x₀).toReal ≤
        (1 / 2 : ℝ) * ‖z‖ ^ 2 - moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 z := by
      have hsq : ‖z - x₀‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, x₀⟫_ℝ + ‖x₀‖ ^ 2 := norm_sub_sq_real z x₀
      linarith [h_env_le z]
    have hz_norm : ‖z‖ ≤ (α : ℝ) * ‖batchAdjointCLM P κ‖ * ‖ξ‖ + ‖x + v‖ := by
      have hz_eq : z = (x + v) - (α : ℝ) • batchAdjointCLM P κ ξ := by
        simp only [z, subprobZ_apply]; abel
      rw [hz_eq]
      calc ‖(x + v) - (α : ℝ) • batchAdjointCLM P κ ξ‖
          ≤ ‖x + v‖ + ‖(α : ℝ) • batchAdjointCLM P κ ξ‖ := norm_sub_le _ _
        _ = ‖x + v‖ + (α : ℝ) * ‖batchAdjointCLM P κ ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
        _ ≤ ‖x + v‖ + (α : ℝ) * (‖batchAdjointCLM P κ‖ * ‖ξ‖) := by
            gcongr; exact (batchAdjointCLM P κ).le_opNorm ξ
        _ = (α : ℝ) * ‖batchAdjointCLM P κ‖ * ‖ξ‖ + ‖x + v‖ := by ring
    have hcs : -(‖x₀‖ * ‖z‖) ≤ ⟪z, x₀⟫_ℝ := by
      have h := abs_real_inner_le_norm z x₀; linarith [(abs_le.1 h).1]
    have hba : 0 ≤ (b : ℝ) / (α : ℝ) := div_nonneg (Nat.cast_nonneg b) α.coe_nonneg
    have h2 : -(‖x₀‖ * ((α : ℝ) * ‖batchAdjointCLM P κ‖ * ‖ξ‖ + ‖x + v‖)) -
        (1 / 2 : ℝ) * ‖x₀‖ ^ 2 - (α : ℝ) * |(P.phi x₀).toReal| ≤
        (1 / 2 : ℝ) * ‖z‖ ^ 2 - moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 z := by
      have hle_prod := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg x₀)
      have hphi_abs : (α : ℝ) * (P.phi x₀).toReal ≤ (α : ℝ) * |(P.phi x₀).toReal| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) α.coe_nonneg
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 hba
    refine le_trans (le_of_eq ?_) hmul
    simp only [C_lin, C_const]; ring
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  let M_Slope : ℝ := max (C_lin + 1) 1
  have hM_pos : 0 < M_Slope := by positivity
  choose R hR using fun j : Fin b ↦
    (VariationalAnalysis.isSupercoercive_iff.mp (hsuper_conj j)) M_Slope
  let Rmax : ℝ := ∑ j : Fin b, (M_Slope * max (R j) 0 + max 0 (hatFI P MA.gamma (κ j) 0))
  have hterm_low (j : Fin b) (w : EuclideanSpace ℝ (Fin (m (κ j)))) :
      ((M_Slope * ‖w‖ - (M_Slope * max (R j) 0 + max 0 (hatFI P MA.gamma (κ j) 0)) : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun u ↦ (hatFI P MA.gamma (κ j) u : EReal)) w := by
    by_cases hw : R j ≤ ‖w‖
    · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hR j w hw)
      have h0 : 0 ≤ M_Slope * max (R j) 0 + max 0 (hatFI P MA.gamma (κ j) 0) := by positivity
      linarith
    · have hwlt : ‖w‖ ≤ max (R j) 0 := (le_of_not_ge hw).trans (le_max_left _ _)
      have hsub := TauCeti.sub_le_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun u ↦ (hatFI P MA.gamma (κ j) u : EReal)) 0 w
      rw [innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub] at hsub
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsub
      have h1 : M_Slope * ‖w‖ ≤ M_Slope * max (R j) 0 :=
        mul_le_mul_of_nonneg_left hwlt hM_pos.le
      have h2 : hatFI P MA.gamma (κ j) 0 ≤ max 0 (hatFI P MA.gamma (κ j) 0) := le_max_right _ _
      linarith
  have hsum_low (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
      ((M_Slope * ‖ξ‖ - Rmax : ℝ) : EReal) ≤
        ∑ j : Fin b, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j) := by
    have hnorm_sum : ‖ξ‖ ≤ ∑ j : Fin b, ‖ξ j‖ := by
      have hsq : ‖ξ‖ ^ 2 ≤ (∑ j : Fin b, ‖ξ j‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
    have hle1 : M_Slope * ‖ξ‖ - Rmax ≤ ∑ j : Fin b,
        (M_Slope * ‖ξ j‖ - (M_Slope * max (R j) 0 + max 0 (hatFI P MA.gamma (κ j) 0))) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Rmax]
      linarith [mul_le_mul_of_nonneg_left hnorm_sum hM_pos.le]
    calc ((M_Slope * ‖ξ‖ - Rmax : ℝ) : EReal)
        ≤ ((∑ j : Fin b, (M_Slope * ‖ξ j‖ -
              (M_Slope * max (R j) 0 + max 0 (hatFI P MA.gamma (κ j) 0))) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hle1
      _ = ∑ j : Fin b, ((M_Slope * ‖ξ j‖ -
            (M_Slope * max (R j) 0 + max 0 (hatFI P MA.gamma (κ j) 0)) : ℝ) : EReal) := by
          rw [ereal_coe_sum]
      _ ≤ ∑ j : Fin b, TauCeti.fenchelConjugate (innerₗ _)
            (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (ξ j) :=
          Finset.sum_le_sum fun j _ ↦ hterm_low j (ξ j)
  refine ⟨max 0 (M + Rmax + C_const), fun ξ hξR ↦ ?_⟩
  have hadd := add_le_add (hsum_low ξ) (EReal.coe_le_coe_iff.mpr (hmoreau_low ξ))
  rw [← EReal.coe_add, ← subprobUEreal_apply] at hadd
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hadd
  have h1 : 1 ≤ M_Slope - C_lin := by simp only [M_Slope]; linarith [le_max_left (C_lin + 1) 1]
  have hξ_nn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hR_le : M + Rmax + C_const ≤ ‖ξ‖ := (le_max_right _ _).trans hξR
  nlinarith

/-- Proposition 4.2(ii) (`prop:derive_U`, `spp_article.tex:415-425`): on the open domain `𝒟`,
`subprobU` is Fréchet differentiable with gradient `subprobV`. -/
theorem hasGradientAt_subprobU {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ξ ∈ domainD P MA.gamma κ) :
    HasGradientAt (subprobU P MA.gamma α κ x v) (subprobV P MA.gamma α κ x v ξ) ξ := by
  let S : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) → ℝ := fun η ↦
    (∑ j : Fin b, (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (η j)).toReal) +
    ((b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v η‖ ^ 2 -
      (b : ℝ) / (α : ℝ) *
        moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1 (subprobZ P α κ x v η))
  have hterm (j : Fin b) : HasGradientAt (fun η : PiLp 2 (fun i : Fin b ↦
      EuclideanSpace ℝ (Fin (m (κ i)))) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (η j)).toReal)
      (WithLp.toLp 2 fun i : Fin b ↦ if h : i = j then
        h ▸ gradient (fun y ↦ (TauCeti.fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
          (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) y).toReal) (ξ j) else 0) ξ := by
    let pr : PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))) →L[ℝ]
        EuclideanSpace ℝ (Fin (m (κ j))) :=
      { toFun := fun η ↦ η j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := PiLp.continuous_apply 2 _ j }
    have hξj := hξ j
    rw [intDomConj_def, effDomConj_def] at hξj
    have hdiff := ((CA.conj_essSmooth (κ j)).differentiableAt_toReal hξj).hasGradientAt.hasFDerivAt
    have hcomp := hdiff.comp ξ pr.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      pr, ContinuousLinearMap.coe_mk', PiLp.inner_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceDIte, real_inner_comm]; rfl
    · intro i _ hij; simp [hij]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hsum_grad : HasGradientAt (fun η : PiLp 2 (fun i : Fin b ↦
      EuclideanSpace ℝ (Fin (m (κ i)))) ↦
      ∑ j : Fin b, (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
        (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal)) (η j)).toReal)
      (WithLp.toLp 2 fun i : Fin b ↦ gradient (fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ i)))))
        (fun w ↦ (hatFI P MA.gamma (κ i) w : EReal)) y).toReal) (ξ i)) ξ := by
    have hsum_fderiv := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b)))
      fun j _ ↦ (hterm j).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hsum_fderiv.congr_fderiv ?_
    ext u
    simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Ne.symm hij]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hm := hasGradientAt_subprobMoreauTerm P hα κ x v ξ
  have hS : HasGradientAt S (subprobV P MA.gamma α κ x v ξ) ξ := by
    have heq : (WithLp.toLp 2 fun i : Fin b ↦ gradient (fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ i)))))
        (fun w ↦ (hatFI P MA.gamma (κ i) w : EReal)) y).toReal) (ξ i)) +
        (-((b : ℝ) • batchForwardCLM P κ
          (TauCeti.proximalMap P.phi α (subprobZ P α κ x v ξ)))) =
        subprobV P MA.gamma α κ x v ξ := by
      ext j i
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, batchForwardCLM_apply,
        smul_smul, mul_inv_cancel₀ hb0, one_smul, subprobV_apply, PiLp.sub_apply]
      rw [sub_eq_add_neg]
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hsum_grad.hasFDerivAt.add hm.hasFDerivAt).congr_fderiv ?_
    rw [← map_add (InnerProductSpace.toDual ℝ _), heq]
  have hev : S =ᶠ[𝓝 ξ] subprobU P MA.gamma α κ x v := by
    filter_upwards [(isOpen_domainD P MA.gamma κ).mem_nhds hξ] with η hη
    exact (subprobU_apply_of_mem P MA.gamma α κ x v
      (domainD_subset_effDomainE P MA.gamma κ hη)).symm
  exact hS.congr_of_eventuallyEq hev.symm

private lemma hasFDerivAt_subprobMoreau_single {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) {α : ℝ≥0} (hα : 0 < α) (hb : 0 < b)
    (κ : Fin b → Fin N) (x v : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) (j : Fin b) :
    let q : EuclideanSpace ℝ (Fin (m (κ j))) → ℝ := fun y ↦
      (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v (replaceBlock ξ j y)‖ ^ 2 -
        (b : ℝ) / (α : ℝ) * moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1
          (subprobZ P α κ x v (replaceBlock ξ j y))
    ConvexOn ℝ Set.univ q ∧
      ∀ y, HasFDerivAt q (innerSL ℝ (-((P.A (κ j)).toEuclideanLin (TauCeti.proximalMap P.phi α
        (subprobZ P α κ x v (replaceBlock ξ j y)))))) y := by
  intro q
  let insAff : EuclideanSpace ℝ (Fin (m (κ j))) →ᵃ[ℝ]
      PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))) :=
    { toFun := replaceBlock ξ j
      linear :=
        { toFun := replaceBlock 0 j
          map_add' := fun u w ↦ by
            ext i k
            by_cases hij : i = j
            · subst hij; simp [replaceBlock]
            · simp [replaceBlock, hij]
          map_smul' := fun c u ↦ by
            ext i k
            by_cases hij : i = j
            · subst hij; simp [replaceBlock]
            · simp [replaceBlock, hij] }
      map_vadd' := fun u w ↦ by
        ext i k
        by_cases hij : i = j
        · subst hij; simp [replaceBlock]
        · simp [replaceBlock, hij] }
  refine ⟨(convexOn_subprobMoreauTerm P hα κ x v).comp_affineMap insAff, fun y ↦ ?_⟩
  let insCLM : EuclideanSpace ℝ (Fin (m (κ j))) →L[ℝ]
      PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))) :=
    LinearMap.mkContinuous insAff.linear 1 fun w ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [one_mul, PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
      · simp [insAff, replaceBlock]
      · intro i _ hij; simp [insAff, replaceBlock, hij]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hins : HasFDerivAt (replaceBlock ξ j) insCLM y := by
    have heq : replaceBlock ξ j = fun u ↦ insCLM u + replaceBlock ξ j 0 := by
      ext u i k
      by_cases hij : i = j
      · subst hij; simp [insCLM, insAff, replaceBlock]
      · simp [insCLM, insAff, replaceBlock, hij]
    rw [heq]
    exact insCLM.hasFDerivAt.add_const _
  have hm := (hasGradientAt_subprobMoreauTerm P hα κ x v (replaceBlock ξ j y)).hasFDerivAt.comp y
    hins
  refine hm.congr_fderiv ?_
  ext w
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_neg_left, innerSL_apply_apply, PiLp.inner_apply, PiLp.smul_apply, batchForwardCLM_apply,
    smul_smul, mul_inv_cancel₀ hb0, one_smul]
  rw [Finset.sum_eq_single j]
  · simp [insCLM, insAff, replaceBlock]
  · intro i _ hij; simp [insCLM, insAff, replaceBlock, hij]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- Existence and uniqueness of the dual subproblem minimizer `hatXi ∈ domainD` solving
`subprobV ... hatXi = 0` (`thm:ssn_convergence`, `spp_article.tex:482-483`). -/
theorem existsUnique_minimizer_subprobUEreal {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    {α : ℝ≥0} (hα : 0 < α) (hb : 0 < b) (κ : Fin b → Fin N)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ∃! hatXi : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))),
      hatXi ∈ domainD P MA.gamma κ ∧
      IsMinOn (subprobUEreal P MA.gamma α κ x v) Set.univ hatXi ∧
      subprobV P MA.gamma α κ x v hatXi = 0 ∧
      (∀ ξ ∈ domainD P MA.gamma κ, subprobV P MA.gamma α κ x v ξ = 0 ↔ ξ = hatXi) ∧
      ∀ ξ ∈ domainD P MA.gamma κ,
        subprobU P MA.gamma α κ x v hatXi ≤ subprobU P MA.gamma α κ x v ξ := by
  have hig0 := subprobUEreal_inGamma0 MA CA hα κ x v
  have hcoer := subprobUEreal_isCoercive MA hα κ x v
  have hstr := subprobUEreal_isStrongConvexEReal MA hα κ x v
  obtain ⟨hatXi, hmin⟩ := hig0.exists_isMinOn_of_isCoercive hcoer
  have hmin' : ∀ η, subprobUEreal P MA.gamma α κ x v hatXi ≤ subprobUEreal P MA.gamma α κ x v η :=
    isMinOn_univ_iff.mp hmin
  obtain ⟨ξd, hξd⟩ := domainD_nonempty CA κ
  have hhat_top : subprobUEreal P MA.gamma α κ x v hatXi ≠ ⊤ := by
    intro htop
    have hle := hmin' ξd
    rw [htop, top_le_iff] at hle
    exact (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξd).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ hξd) hle
  have hhat_eff : hatXi ∈ effDomainE P MA.gamma κ :=
    (subprobUEreal_ne_top_iff P MA.gamma α κ x v hatXi).2.mp hhat_top
  have hhat_dom : hatXi ∈ domainD P MA.gamma κ := by
    intro j
    by_contra hnot
    obtain ⟨hq_conv, hq_deriv⟩ := hasFDerivAt_subprobMoreau_single P hα hb κ x v hatXi j
    set q : EuclideanSpace ℝ (Fin (m (κ j))) → ℝ := fun y ↦
      (b : ℝ) / (2 * (α : ℝ)) * ‖subprobZ P α κ x v (replaceBlock hatXi j y)‖ ^ 2 -
        (b : ℝ) / (α : ℝ) * moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1
          (subprobZ P α κ x v (replaceBlock hatXi j y))
    set gConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
      (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal))
    have hcomp_min : ∀ y : EuclideanSpace ℝ (Fin (m (κ j))),
        TauCeti.erealCompositeObj q gConj (hatXi j) ≤ TauCeti.erealCompositeObj q gConj y := by
      intro y
      let η : PiLp 2 (fun i : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ i)))) :=
        replaceBlock hatXi j y
      have hle := hmin' η
      have hhat_eq : replaceBlock hatXi j (hatXi j) = hatXi := replaceBlock_self hatXi j
      let cRest : ℝ := ∑ i ∈ Finset.univ.erase j, (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin (m (κ i)))))
        (fun w ↦ (hatFI P MA.gamma (κ i) w : EReal)) (hatXi i)).toReal
      have hsum_split (z : EuclideanSpace ℝ (Fin (m (κ j)))) :
          (∑ i : Fin b, TauCeti.fenchelConjugate
            (innerₗ (EuclideanSpace ℝ (Fin (m (κ i)))))
            (fun w ↦ (hatFI P MA.gamma (κ i) w : EReal))
            (replaceBlock hatXi j z i)) =
          gConj z + (cRest : EReal) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1
        · simp [gConj, replaceBlock_apply_self]
        · rw [ereal_coe_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [replaceBlock_apply_ne hatXi hne z]
          have heff_i := (mem_effDomConj_iff P MA.gamma (κ i) (hatXi i)).mp (hhat_eff i)
          exact (EReal.coe_toReal heff_i (hatFI_conj_ne_bot P MA.gamma (κ i) (hatXi i))).symm
      have hz_val (z : EuclideanSpace ℝ (Fin (m (κ j)))) :
          subprobUEreal P MA.gamma α κ x v (replaceBlock hatXi j z) =
            TauCeti.erealCompositeObj q gConj z + (cRest : EReal) := by
        rw [subprobUEreal_apply, hsum_split z, TauCeti.erealCompositeObj_def]
        have hq0 : ((b : ℝ) / (2 * (α : ℝ)) *
            ‖subprobZ P α κ x v (replaceBlock hatXi j z)‖ ^ 2 -
            (b : ℝ) / (α : ℝ) * moreauEnvMetric (scaleEReal (α : ℝ) P.phi) 1 1
              (subprobZ P α κ x v (replaceBlock hatXi j z))) = q z := rfl
        rw [hq0, add_assoc, add_comm (cRest : EReal) (q z : EReal), ← add_assoc,
          add_comm (q z : EReal)]
      have hhat_val : subprobUEreal P MA.gamma α κ x v hatXi =
          TauCeti.erealCompositeObj q gConj (hatXi j) + (cRest : EReal) := by
        conv_lhs => rw [← hhat_eq]
        exact hz_val (hatXi j)
      have hy_val : subprobUEreal P MA.gamma α κ x v η =
          TauCeti.erealCompositeObj q gConj y + (cRest : EReal) := hz_val y
      rw [hhat_val, hy_val] at hle
      exact (EReal.add_le_add_iff_coe_right cRest).mp hle
    have hconj_ig0 := inGamma0_hatFI_conj MA (κ j)
    have hconj_prop : TauCeti.IsProper gConj :=
      TauCeti.isProper_iff.mpr ⟨hconj_ig0.ne_bot, hconj_ig0.exists_ne_top⟩
    have hsub_mem := (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      hconj_prop hconj_ig0.convex_epigraph hq_conv hq_deriv (hatXi j)).mpr hcomp_min
    have hnot' : hatXi j ∉ interior {z | gConj z ≠ ⊤} := by
      simpa [intDomConj_def, effDomConj_def, gConj] using hnot
    have hempty := (CA.conj_essSmooth (κ j)).subdifferential_eq_empty_of_notMem_interior
      hconj_ig0 hnot'
    rw [hempty] at hsub_mem
    exact hsub_mem
  have hgrad0 : subprobV P MA.gamma α κ x v hatXi = 0 := by
    have hloc : IsLocalMin (subprobU P MA.gamma α κ x v) hatXi :=
      Filter.Eventually.mono ((isOpen_domainD P MA.gamma κ).mem_nhds hhat_dom) fun ξ hξ ↦ by
        have hle := hmin' ξ
        have hξ_eff := domainD_subset_effDomainE P MA.gamma κ hξ
        have hξ_top := (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).2.mpr hξ_eff
        have hξ_bot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).1
        have hhat_bot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v hatXi).1
        rw [subprobU_def, subprobU_def]
        rwa [← EReal.coe_toReal hhat_top hhat_bot, ← EReal.coe_toReal hξ_top hξ_bot,
          EReal.coe_le_coe_iff] at hle
    have hfd := hloc.hasFDerivAt_eq_zero
      (hasGradientAt_subprobU MA CA hα hb κ x v hhat_dom).hasFDerivAt
    exact (InnerProductSpace.toDual ℝ _).injective (by simpa using hfd)
  have hdom_eff : {ξ | subprobUEreal P MA.gamma α κ x v ξ ≠ ⊤} = effDomainE P MA.gamma κ := by
    ext ξ; exact (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).2
  have hsc_dom : StrongConvexOn (domainD P MA.gamma κ) (muStar MA)
      (subprobU P MA.gamma α κ x v) :=
    strongConvexOn_subset hstr.2
      (by rw [hdom_eff]; exact domainD_subset_effDomainE P MA.gamma κ) (convex_domainD MA κ)
  have hmin_U : ∀ ξ ∈ domainD P MA.gamma κ,
      subprobU P MA.gamma α κ x v hatXi ≤ subprobU P MA.gamma α κ x v ξ := fun ξ hξ ↦ by
    have hle := hmin' ξ
    have hξ_eff := domainD_subset_effDomainE P MA.gamma κ hξ
    have hξ_top := (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).2.mpr hξ_eff
    have hξ_bot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v ξ).1
    have hhat_bot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v hatXi).1
    rw [subprobU_def, subprobU_def]
    rwa [← EReal.coe_toReal hhat_top hhat_bot, ← EReal.coe_toReal hξ_top hξ_bot,
      EReal.coe_le_coe_iff] at hle
  have hroot_iff : ∀ ξ ∈ domainD P MA.gamma κ,
      subprobV P MA.gamma α κ x v ξ = 0 ↔ ξ = hatXi := fun ξ hξ ↦ by
    refine ⟨fun hV0 ↦ ?_, fun h_eq ↦ h_eq ▸ hgrad0⟩
    have h1 := hsc_dom.add_add_le_of_hasFDerivWithinAt hξ hhat_dom
      (hasGradientAt_subprobU MA CA hα hb κ x v hξ).hasFDerivAt.hasFDerivWithinAt
    rw [hV0, map_zero, zero_apply, add_zero] at h1
    have hmin_ξ := hmin_U ξ hξ
    have hmu := muStar_pos MA
    have hnorm0 : ‖hatXi - ξ‖ ^ 2 ≤ 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnorm0 (sq_nonneg _))))).symm
  refine ⟨hatXi, ⟨hhat_dom, hmin, hgrad0, hroot_iff, hmin_U⟩, fun η hη ↦ ?_⟩
  have hη_dom : η ∈ domainD P MA.gamma κ := hη.1
  have hη_min := (isMinOn_univ_iff.mp hη.2.1) hatXi
  have hη_top : subprobUEreal P MA.gamma α κ x v η ≠ ⊤ :=
    (subprobUEreal_ne_top_iff P MA.gamma α κ x v η).2.mpr
      (domainD_subset_effDomainE P MA.gamma κ hη_dom)
  have hη_bot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v η).1
  have hhat_bot := (subprobUEreal_ne_top_iff P MA.gamma α κ x v hatXi).1
  have hmin_eq : subprobU P MA.gamma α κ x v η ≤ subprobU P MA.gamma α κ x v hatXi := by
    rw [subprobU_def, subprobU_def]
    rwa [← EReal.coe_toReal hη_top hη_bot, ← EReal.coe_toReal hhat_top hhat_bot,
      EReal.coe_le_coe_iff] at hη_min
  have htan := hsc_dom.add_add_le_of_hasFDerivWithinAt hhat_dom hη_dom
    (hasGradientAt_subprobU MA CA hα hb κ x v hhat_dom).hasFDerivAt.hasFDerivWithinAt
  rw [hgrad0, map_zero, zero_apply, add_zero] at htan
  have hmu := muStar_pos MA
  have hnorm0 : ‖η - hatXi‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

end SemismoothAndProp42

end Papers.arxiv_2204_00406
