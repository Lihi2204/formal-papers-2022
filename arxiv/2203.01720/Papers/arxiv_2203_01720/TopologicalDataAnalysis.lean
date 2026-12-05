module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klimm, "Topological data analysis
   of truncated contagion maps", arXiv:2203.01720 (v1), https://arxiv.org/abs/2203.01720, DOI:
   https://doi.org/10.1063/5.0090114. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.FieldEquiv
public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vietoris–Rips Filtrations, Persistent Homology, and Ring Stability

Formalizes the topological data analysis and ring-stability framework from Florian Klimm,
*Topological data analysis of truncated contagion maps*, `arXiv:2203.01720v1`, Sections II.E and IV
(Eqs. (2)–(3), persistent homology over $\mathbb{Z}_2$, unit-circle $b_1 = 1$, and ring stability
$\Delta = l_1 - l_2$), in Lean with standard Lean axioms.

## Main declarations

- **Closed Vietoris–Rips complexes and filtrations**:
  `closedVietorisRipsPrecomplex`, `closedVietorisRipsComplex`, `thresholdGraph`,
  `closedVietorisRipsComplex_eq_cliqueComplex`, `vietorisRipsComplex_le_closedVietorisRipsComplex`,
  `closedVietorisRipsComplex_le_vietorisRipsComplex_of_lt`, `closedVietorisRipsPrecomplex_mono`,
  `closedVietorisRipsComplex_mono`, `closedVietorisRipsFunctor`,
  `closedVietorisRipsChain_monotone`.
- **Persistent homology diagrams and Betti numbers**:
  `vietorisRipsPersistenceDiagram`, `finiteDimensional_vietorisRipsPersistenceDiagram`,
  `bettiNumber_unitSphere_two_one`, `bettiNumber_cliqueComplex_zero_eq_one`,
  `eulerChar_cliqueComplex_of_cliqueFree_three`, `bettiNumber_cliqueComplex_one_eq_one`,
  `bettiNumber_bot_fin_one`, `bettiNumber_top_fin_succ_one`.
- **1D persistence barcodes and ring stability**:
  `longestPersistence`, `secondLongestPersistence`, `ringStability`,
  `longestPersistence_nonneg`, `secondLongestPersistence_nonneg`,
  `secondLongestPersistence_le_longestPersistence_of_two_le`,
  `secondLongestPersistence_le_longestPersistence`, `ringStability_nonneg`,
  `ringStability_comp_equiv`, `ringStability_sumElim_diagonal_right`,
  `ringStability_single_loop`.
- **Unit-circle and multi-loop witnesses**:
  `unitCircleFour`, `unitCircleFour_mem_sphere`,
  `bettiNumber_closedVietorisRipsComplex_unitCircleFour_mid`,
  `bettiNumber_closedVietorisRipsComplex_unitCircleFour_small`,
  `bettiNumber_closedVietorisRipsComplex_unitCircleFour_large`,
  `ringStability_threeLoopWitness`.

## Source correspondence

- `topologicalAnalysisTruncated.tex`:
  - Section II.E (`Topological data analysis`, lines 232–241), Eq. (2):
    `closedVietorisRipsPrecomplex`, `closedVietorisRipsComplex`, `thresholdGraph`,
    `closedVietorisRipsComplex_eq_cliqueComplex`,
    `vietorisRipsComplex_le_closedVietorisRipsComplex`,
    `closedVietorisRipsComplex_le_vietorisRipsComplex_of_lt`.
  - Section II.E, Eq. (3) (embedded simplicial filtration):
    `closedVietorisRipsPrecomplex_mono`, `closedVietorisRipsComplex_mono`,
    `closedVietorisRipsFunctor`, `closedVietorisRipsChain_monotone`,
    `vietorisRipsPersistenceDiagram`, `finiteDimensional_vietorisRipsPersistenceDiagram`.
  - Section IV (line 327, unit circle $b_1 = 1$):
    `bettiNumber_unitSphere_two_one`, `bettiNumber_cliqueComplex_zero_eq_one`,
    `eulerChar_cliqueComplex_of_cliqueFree_three`, `bettiNumber_cliqueComplex_one_eq_one`,
    `bettiNumber_bot_fin_one`, `bettiNumber_top_fin_succ_one`,
    `bettiNumber_closedVietorisRipsComplex_unitCircleFour_mid`.
  - Section II.E (line 241, ring stability $\Delta = l_1 - l_2$):
    `longestPersistence`, `secondLongestPersistence`, `ringStability`,
    `ringStability_nonneg`, `ringStability_comp_equiv`,
    `ringStability_sumElim_diagonal_right`, `ringStability_single_loop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_01720

open CategoryTheory PaperLib.CategoryTheory

/-! ### 1. Closed Vietoris–Rips complexes, threshold graphs, and filtrations -/

section ClosedVietorisRips

/-- Closed Vietoris–Rips precomplex $\mathrm{VR}(X, d, \alpha)$ of Eq. (2): nonempty finite
subsets $\sigma \subseteq X$ with $d(p, q) \le \alpha$ for all $p, q \in \sigma$. -/
def closedVietorisRipsPrecomplex {X : Type*} (d : X → X → ℝ) (α : ℝ) :
    PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, d p q ≤ α}
  isRelLowerSet_faces := fun {_} ⟨hσ, hd⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun p hp q hq ↦ hd p (hτσ hp) q (hτσ hq)⟩⟩

/-- Definitional unfolding of `closedVietorisRipsPrecomplex`. -/
theorem closedVietorisRipsPrecomplex_def {X : Type*} (d : X → X → ℝ) (α : ℝ) :
    closedVietorisRipsPrecomplex d α =
      { faces := {σ : Finset X | σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, d p q ≤ α}
        isRelLowerSet_faces := (closedVietorisRipsPrecomplex d α).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `closedVietorisRipsPrecomplex`. -/
@[simp, grind =]
theorem mem_closedVietorisRipsPrecomplex_iff {X : Type*} {d : X → X → ℝ} {α : ℝ}
    {σ : Finset X} :
    σ ∈ closedVietorisRipsPrecomplex d α ↔ σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, d p q ≤ α :=
  Iff.rfl

/-- Below all diagonal values (`∀ x, α < d x x`, e.g. `α < 0` on a pseudometric space), the
closed Vietoris–Rips precomplex is empty (`⊥`), matching the `∅` initial term in Eq. (3). -/
theorem closedVietorisRipsPrecomplex_eq_bot_of_forall_lt {X : Type*} {d : X → X → ℝ} {α : ℝ}
    (hlt : ∀ x : X, α < d x x) :
    closedVietorisRipsPrecomplex d α = ⊥ := by
  refine le_bot_iff.mp fun σ hσ ↦ ?_
  obtain ⟨⟨x, hx⟩, hd⟩ := mem_closedVietorisRipsPrecomplex_iff.mp hσ
  exact not_lt_of_ge (hd x hx x hx) (hlt x)

/-- Empty precomplex `⊥` embeds into every `closedVietorisRipsPrecomplex d α` (Eq. (3)). -/
theorem bot_le_closedVietorisRipsPrecomplex {X : Type*} (d : X → X → ℝ) (α : ℝ) :
    ⊥ ≤ closedVietorisRipsPrecomplex d α := bot_le

/-- Closed Vietoris–Rips `AbstractSimplicialComplex` at threshold `α` when all diagonal values
satisfy `d x x ≤ α` (so every singleton `{x}` is a face). -/
def closedVietorisRipsComplex {X : Type*} (d : X → X → ℝ) (α : ℝ)
    (hdiag : ∀ x : X, d x x ≤ α) : AbstractSimplicialComplex X where
  toPreAbstractSimplicialComplex := closedVietorisRipsPrecomplex d α
  singleton_mem x := ⟨Finset.singleton_nonempty x, fun p hp q hq ↦ by
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
    exact hdiag x⟩

/-- Definitional unfolding of `closedVietorisRipsComplex`. -/
theorem closedVietorisRipsComplex_def {X : Type*} (d : X → X → ℝ) (α : ℝ)
    (hdiag : ∀ x : X, d x x ≤ α) :
    closedVietorisRipsComplex d α hdiag =
      { toPreAbstractSimplicialComplex := closedVietorisRipsPrecomplex d α
        singleton_mem := (closedVietorisRipsComplex d α hdiag).singleton_mem } := rfl

/-- Underlying precomplex of `closedVietorisRipsComplex d α hdiag`. -/
theorem closedVietorisRipsComplex_toPreAbstractSimplicialComplex {X : Type*} (d : X → X → ℝ)
    (α : ℝ) (hdiag : ∀ x : X, d x x ≤ α) :
    (closedVietorisRipsComplex d α hdiag).toPreAbstractSimplicialComplex =
      closedVietorisRipsPrecomplex d α := rfl

/-- Face membership characterization for `closedVietorisRipsComplex`. -/
@[simp, grind =]
theorem mem_closedVietorisRipsComplex_iff {X : Type*} {d : X → X → ℝ} {α : ℝ}
    {hdiag : ∀ x : X, d x x ≤ α} {σ : Finset X} :
    σ ∈ closedVietorisRipsComplex d α hdiag ↔ σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, d p q ≤ α :=
  Iff.rfl

/-- Symmetric threshold graph associated to a symmetric dissimilarity `d` at scale `α`: distinct
points `p ≠ q` are adjacent iff `d p q ≤ α`. -/
def thresholdGraph {X : Type*} (d : X → X → ℝ) (hsymm : ∀ x y, d x y = d y x) (α : ℝ) :
    SimpleGraph X where
  Adj p q := p ≠ q ∧ d p q ≤ α
  symm := ⟨fun p q h ↦ ⟨h.1.symm, by rw [hsymm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `thresholdGraph`. -/
theorem thresholdGraph_def {X : Type*} (d : X → X → ℝ) (hsymm : ∀ x y, d x y = d y x)
    (α : ℝ) :
    thresholdGraph d hsymm α =
      { Adj := fun p q ↦ p ≠ q ∧ d p q ≤ α
        symm := (thresholdGraph d hsymm α).symm
        loopless := (thresholdGraph d hsymm α).loopless } := rfl

/-- Adjacency characterization for `thresholdGraph`. -/
@[simp, grind =]
theorem thresholdGraph_adj {X : Type*} {d : X → X → ℝ} {hsymm : ∀ x y, d x y = d y x}
    {α : ℝ} {p q : X} :
    (thresholdGraph d hsymm α).Adj p q ↔ p ≠ q ∧ d p q ≤ α := Iff.rfl

/-- Monotonicity of `thresholdGraph` in the scale parameter `α`. -/
theorem thresholdGraph_mono {X : Type*} (d : X → X → ℝ) (hsymm : ∀ x y, d x y = d y x)
    {α₁ α₂ : ℝ} (h : α₁ ≤ α₂) :
    thresholdGraph d hsymm α₁ ≤ thresholdGraph d hsymm α₂ :=
  fun _ _ hadj ↦ ⟨hadj.1, hadj.2.trans h⟩

/-- **Whitney clique-complex bridge**: the closed Vietoris–Rips complex at threshold `α`
coincides with the Whitney clique complex of `thresholdGraph d hsymm α`. -/
theorem closedVietorisRipsComplex_eq_cliqueComplex {X : Type*} (d : X → X → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (α : ℝ) (hdiag : ∀ x : X, d x x ≤ α) :
    closedVietorisRipsComplex d α hdiag = (thresholdGraph d hsymm α).cliqueComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_closedVietorisRipsComplex_iff, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h p hp q hq hne ↦ ⟨hne, h p hp q hq⟩,
    fun h p hp q hq ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq; exact hdiag p
  · exact (h hp hq hpq).2

/-- Open-to-closed Vietoris–Rips comparison on any `PseudoMetricSpace`. -/
theorem vietorisRipsComplex_le_closedVietorisRipsComplex {X : Type*} [PseudoMetricSpace X]
    (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex.vietorisRipsComplex X r hr ≤
      closedVietorisRipsComplex dist r (fun x ↦ by simp [hr.le]) :=
  fun _ hσ ↦ ⟨hσ.1, fun p hp q hq ↦ (hσ.2 p hp q hq).le⟩

/-- Closed-to-open Vietoris–Rips comparison when `0 < r₁ < r₂`. -/
theorem closedVietorisRipsComplex_le_vietorisRipsComplex_of_lt {X : Type*} [PseudoMetricSpace X]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    closedVietorisRipsComplex dist r₁ (fun x ↦ by simp [hr₁.le]) ≤
      AbstractSimplicialComplex.vietorisRipsComplex X r₂ (hr₁.trans hr₁₂) :=
  fun _ hσ ↦ ⟨hσ.1, fun p hp q hq ↦ (hσ.2 p hp q hq).trans_lt hr₁₂⟩

/-- Monotonicity of `closedVietorisRipsPrecomplex` in the threshold parameter `α`. -/
theorem closedVietorisRipsPrecomplex_mono {X : Type*} (d : X → X → ℝ) {α₁ α₂ : ℝ}
    (h : α₁ ≤ α₂) :
    closedVietorisRipsPrecomplex d α₁ ≤ closedVietorisRipsPrecomplex d α₂ :=
  fun _ hσ ↦ ⟨hσ.1, fun p hp q hq ↦ (hσ.2 p hp q hq).trans h⟩

/-- Monotonicity of `closedVietorisRipsComplex` in the threshold parameter `α`. -/
theorem closedVietorisRipsComplex_mono {X : Type*} (d : X → X → ℝ) {α₁ α₂ : ℝ}
    (hdiag₁ : ∀ x : X, d x x ≤ α₁) (hdiag₂ : ∀ x : X, d x x ≤ α₂) (h : α₁ ≤ α₂) :
    closedVietorisRipsComplex d α₁ hdiag₁ ≤ closedVietorisRipsComplex d α₂ hdiag₂ :=
  fun _ hσ ↦ ⟨hσ.1, fun p hp q hq ↦ (hσ.2 p hp q hq).trans h⟩

/-- Real-parameterized closed Vietoris–Rips filtration functor into
`PreAbstractSimplicialComplex X`. -/
def closedVietorisRipsFunctor {X : Type*} (d : X → X → ℝ) :
    Preorder.Diagram ℝ (PreAbstractSimplicialComplex X) where
  obj α := closedVietorisRipsPrecomplex d α
  map h := homOfLE (closedVietorisRipsPrecomplex_mono d h.le)

/-- Definitional unfolding of `closedVietorisRipsFunctor`. -/
theorem closedVietorisRipsFunctor_def {X : Type*} (d : X → X → ℝ) :
    closedVietorisRipsFunctor d =
      { obj := fun α ↦ closedVietorisRipsPrecomplex d α
        map := fun h ↦ homOfLE (closedVietorisRipsPrecomplex_mono d h.le) } := rfl

/-- Object evaluation of `closedVietorisRipsFunctor` at scale `α`. -/
@[simp, grind =]
theorem closedVietorisRipsFunctor_obj {X : Type*} (d : X → X → ℝ) (α : ℝ) :
    (closedVietorisRipsFunctor d).obj α = closedVietorisRipsPrecomplex d α := rfl

/-- Morphism action of `closedVietorisRipsFunctor` on `h : α₁ ⟶ α₂`. -/
@[simp]
theorem closedVietorisRipsFunctor_map {X : Type*} (d : X → X → ℝ) {α₁ α₂ : ℝ}
    (h : α₁ ⟶ α₂) :
    (closedVietorisRipsFunctor d).map h = homOfLE (closedVietorisRipsPrecomplex_mono d h.le) :=
  rfl

/-- Finite Vietoris–Rips simplicial filtration chain (Eq. (3)): any monotone family
`α₁ ≤ ⋯ ≤ α_a` yields a monotone chain of embedded precomplexes. -/
theorem closedVietorisRipsChain_monotone {X : Type*} (d : X → X → ℝ) {a : ℕ}
    (α : Fin a → ℝ) (hα : Monotone α) :
    Monotone (fun i ↦ closedVietorisRipsPrecomplex d (α i)) :=
  fun _ _ hij ↦ closedVietorisRipsPrecomplex_mono d (hα hij)

end ClosedVietorisRips

/-! ### 2. Persistent homology over `ZMod 2`, unit-circle `b_1 = 1`, and cycle Betti numbers -/

section PersistentHomologyAndBetti

universe u

/-- Degree-`k` Vietoris–Rips persistent homology diagram over `ZMod 2` for dissimilarity `d`. -/
noncomputable def vietorisRipsPersistenceDiagram {X : Type u} (d : X → X → ℝ) (k : ℕ) :
    Preorder.Diagram ℝ (ModuleCat.{u} (ZMod 2)) :=
  closedVietorisRipsFunctor d ⋙ PreAbstractSimplicialComplex.zmodTwoHomologyFunctor X k

/-- Definitional unfolding of `vietorisRipsPersistenceDiagram`. -/
theorem vietorisRipsPersistenceDiagram_def {X : Type u} (d : X → X → ℝ) (k : ℕ) :
    vietorisRipsPersistenceDiagram d k =
      closedVietorisRipsFunctor d ⋙ PreAbstractSimplicialComplex.zmodTwoHomologyFunctor X k :=
  rfl

/-- Object evaluation of `vietorisRipsPersistenceDiagram` at scale `α`. -/
@[simp]
theorem vietorisRipsPersistenceDiagram_obj {X : Type u} (d : X → X → ℝ) (k : ℕ) (α : ℝ) :
    (vietorisRipsPersistenceDiagram d k).obj α =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor X k).obj
        (closedVietorisRipsPrecomplex d α) := rfl

/-- Morphism action of `vietorisRipsPersistenceDiagram` on `h : α₁ ⟶ α₂`. -/
@[simp]
theorem vietorisRipsPersistenceDiagram_map {X : Type u} (d : X → X → ℝ) (k : ℕ)
    {α₁ α₂ : ℝ} (h : α₁ ⟶ α₂) :
    (vietorisRipsPersistenceDiagram d k).map h =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor X k).map
        (homOfLE (closedVietorisRipsPrecomplex_mono d h.le)) := rfl

/-- For any finite dataset `X`, every fiber of `vietorisRipsPersistenceDiagram d k` is
finite-dimensional over `ZMod 2`. -/
theorem finiteDimensional_vietorisRipsPersistenceDiagram {X : Type u} [Finite X]
    (d : X → X → ℝ) (k : ℕ) (α : ℝ) :
    FiniteDimensional (ZMod 2) ((vietorisRipsPersistenceDiagram d k).obj α) := by
  classical
  exact PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite
    (K := closedVietorisRipsPrecomplex d α) (Set.toFinite _) k

/-- Below all diagonal entries (`∀ x, α < d x x`), the persistent homology module at scale `α`
vanishes (`Subsingleton`). -/
theorem subsingleton_vietorisRipsPersistenceDiagram_of_forall_lt {X : Type u} (d : X → X → ℝ)
    (k : ℕ) {α : ℝ} (hlt : ∀ x : X, α < d x x) :
    Subsingleton ((vietorisRipsPersistenceDiagram d k).obj α) := by
  rw [vietorisRipsPersistenceDiagram_obj, closedVietorisRipsPrecomplex_eq_bot_of_forall_lt hlt]
  exact PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_bot X k

/-- Unit circle $S^1 \subset \mathbb{R}^2$ has first $\mathbb{Z}_2$-Betti number
$b_1(S^1) = 1$ (Section IV, line 327). -/
theorem bettiNumber_unitSphere_two_one :
    TauCeti.bettiNumber (ZMod 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  simpa using TauCeti.bettiNumber_sphere (ZMod 2) zero_lt_one 1

/-- Any connected simple graph `G` on `Fin n` (`n > 0`) has clique-complex Betti number
`β₀(G.cliqueComplex; 𝔽) = 1`. -/
theorem bettiNumber_cliqueComplex_zero_eq_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (𝔽 : Type*) [DivisionRing 𝔽] :
    G.cliqueComplex.bettiNumber 𝔽 0 = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PaperLib.AbstractSimplicialComplex.bettiNumber_zero_eq_natCard_connectedComponent,
    SimpleGraph.oneSkeleton_cliqueComplex, SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]

private lemma card_le_two_of_cliqueFree_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : G.CliqueFree 3) {σ : Finset (Fin n)} (hσ : σ ∈ G.cliqueComplex) :
    σ.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ σ.card)
  exact hfree τ ⟨(SimpleGraph.mem_cliqueComplex_iff.mp hσ).2.subset (Finset.coe_subset.mpr hτσ),
    hτcard⟩

private lemma faceCount_cliqueComplex_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.cliqueComplex.faceCount 0 = n := by
  have hfin : G.cliqueComplex.faces.Finite := Set.toFinite _
  rw [AbstractSimplicialComplex.faceCount_eq_card_filter hfin 0]
  suffices (Finset.univ : Finset (Fin n)).card = {σ ∈ hfin.toFinset | σ.card = 0 + 1}.card by
    simpa using this.symm
  refine Finset.card_bij (fun (v : Fin n) _ ↦ ({v} : Finset (Fin n)))
    (fun v _ ↦ Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (G.cliqueComplex.singleton_mem v),
      Finset.card_singleton v⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) ?_
  intro σ hσ
  obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hσ
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ⟨v, Finset.mem_univ v, rfl⟩

private lemma faceCount_cliqueComplex_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.cliqueComplex.faceCount 1 = G.edgeFinset.card := by
  have hfin : G.cliqueComplex.faces.Finite := Set.toFinite _
  rw [AbstractSimplicialComplex.faceCount_eq_card_filter hfin 1]
  symm
  let toPair : Sym2 (Fin n) → Finset (Fin n) :=
    Sym2.lift ⟨fun u v ↦ ({u, v} : Finset (Fin n)), fun _ _ ↦ Finset.pair_comm _ _⟩
  refine Finset.card_bij (fun e _ ↦ toPair e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
      have hmem : ({u, v} : Finset (Fin n)) ∈ G.cliqueComplex :=
        SimpleGraph.mem_cliqueComplex_iff.mpr
          ⟨Finset.insert_nonempty u {v}, by simp [hadj]⟩
      exact Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr hmem, by simp [toPair, Finset.card_pair hadj.ne]⟩
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne₁ : u₁ ≠ v₁ := ((G.mem_edgeFinset).mp he₁).ne
        have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by
          have : u₁ ∈ toPair s(u₁, v₁) := Finset.mem_insert_self u₁ {v₁}
          rwa [heq] at this
        have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by
          have : v₁ ∈ toPair s(u₁, v₁) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          rwa [heq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact absurd rfl hne₁
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne₁
  · intro σ hσ
    obtain ⟨hσmem, hcard⟩ := Finset.mem_filter.mp hσ
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    have hcl := (SimpleGraph.mem_cliqueComplex_iff.mp (hfin.mem_toFinset.mp hσmem)).2
    have hadj : G.Adj u v := hcl (by simp) (by simp) huv
    exact ⟨s(u, v), G.mem_edgeFinset.mpr hadj, rfl⟩

/-- Combinatorial Euler characteristic of the clique complex of a triangle-free graph `G` on
`Fin n`: `χ(G.cliqueComplex) = n - |E(G)|`. -/
theorem eulerChar_cliqueComplex_of_cliqueFree_three {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) :
    G.cliqueComplex.eulerChar = (n : ℤ) - (G.edgeFinset.card : ℤ) := by
  have hfin : G.cliqueComplex.faces.Finite := Set.toFinite _
  have hd : ∀ σ ∈ G.cliqueComplex, σ.card ≤ 2 := fun _ hσ ↦ card_le_two_of_cliqueFree_three hfree hσ
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_eulerChar,
    PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount hfin hd, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [AbstractSimplicialComplex.toPreAbstractSimplicialComplex_faceCount,
    faceCount_cliqueComplex_zero, faceCount_cliqueComplex_one]
  ring

/-- Any connected, triangle-free unicyclic graph `G` on `Fin n` (`n > 0`, `|E(G)| = n`) has first
simplicial Betti number `β₁(G.cliqueComplex; 𝔽) = 1` over any division ring `𝔽`. -/
theorem bettiNumber_cliqueComplex_one_eq_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hfree : G.CliqueFree 3)
    (hedges : G.edgeFinset.card = n) (𝔽 : Type*) [DivisionRing 𝔽] :
    G.cliqueComplex.bettiNumber 𝔽 1 = 1 := by
  have hfin : Finite (TauCeti.SetLike.Face G.cliqueComplex) :=
    Set.Finite.to_subtype (Set.toFinite _)
  have hd : ∀ σ ∈ G.cliqueComplex, σ.card ≤ 2 := fun _ hσ ↦ card_le_two_of_cliqueFree_three hfree hσ
  have hep := G.cliqueComplex.eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [eulerChar_cliqueComplex_of_cliqueFree_three G hfree, hedges, sub_self, Finset.sum_range_succ,
    Finset.sum_range_one, bettiNumber_cliqueComplex_zero_eq_one hn G hconn 𝔽] at hep
  norm_num at hep
  omega

/-- The discrete complex `⊥` on `Fin n` has vanishing first Betti number over any division ring
`𝔽`. -/
theorem bettiNumber_bot_fin_one (n : ℕ) (𝔽 : Type*) [DivisionRing 𝔽] :
    (⊥ : AbstractSimplicialComplex (Fin n)).bettiNumber 𝔽 1 = 0 := by
  refine AbstractSimplicialComplex.bettiNumber_eq_zero_of_bound 𝔽 (d := 1) (fun σ hσ ↦ ?_) le_rfl
  obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
  simp

/-- The full simplex `⊤` on `Fin (n + 1)` has vanishing first Betti number over any division ring
`𝔽` (by cone acyclicity at apex `0 : Fin (n + 1)`). -/
theorem bettiNumber_top_fin_succ_one (n : ℕ) (𝔽 : Type*) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin (n + 1))).bettiNumber 𝔽 1 = 0 := by
  rw [← PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ]
  exact PaperLib.AbstractSimplicialComplex.reducedBettiNumber_eq_zero_of_cone
    (⊤ : AbstractSimplicialComplex (Fin (n + 1))) 𝔽 (v₀ := (0 : Fin (n + 1)))
    (fun _ _ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)) 1

end PersistentHomologyAndBetti

/-! ### 3. 1D persistence barcodes, ring stability $\Delta = l_1 - l_2$, and diagonal invariance -/

section RingStability

/-- Longest persistence lifespan $l_1$ in a finite barcode `B : ι → ℝ × ℝ`, returning `0` when
`ι` is empty. -/
noncomputable def longestPersistence {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) : ℝ :=
  if h : 0 < Fintype.card ι then
    Fintype.orderStatistic ⟨Fintype.card ι - 1, by omega⟩
      (fun i ↦ AlgebraicTopology.persistenceLifespan (B i))
  else 0

/-- Definitional unfolding of `longestPersistence`. -/
theorem longestPersistence_def {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) :
    longestPersistence B =
      if h : 0 < Fintype.card ι then
        Fintype.orderStatistic ⟨Fintype.card ι - 1, by omega⟩
          (fun i ↦ AlgebraicTopology.persistenceLifespan (B i))
      else 0 := rfl

/-- On an empty index type, `longestPersistence B = 0`. -/
@[simp, grind =]
theorem longestPersistence_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (B : ι → ℝ × ℝ) :
    longestPersistence B = 0 := by
  simp [longestPersistence_def]

/-- On a nonempty finite index type, `longestPersistence B` equals the maximum persistence
lifespan over `Finset.univ`. -/
theorem longestPersistence_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → ℝ × ℝ) :
    longestPersistence B =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ AlgebraicTopology.persistenceLifespan (B i)) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  rw [longestPersistence_def, dite_eq_left hpos, Fintype.orderStatistic_last]

/-- Second longest persistence lifespan $l_2$ in a finite barcode `B : ι → ℝ × ℝ`, returning `0`
when `Fintype.card ι ≤ 1`. -/
noncomputable def secondLongestPersistence {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) : ℝ :=
  if h : 1 < Fintype.card ι then
    Fintype.orderStatistic ⟨Fintype.card ι - 2, by omega⟩
      (fun i ↦ AlgebraicTopology.persistenceLifespan (B i))
  else 0

/-- Definitional unfolding of `secondLongestPersistence`. -/
theorem secondLongestPersistence_def {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) :
    secondLongestPersistence B =
      if h : 1 < Fintype.card ι then
        Fintype.orderStatistic ⟨Fintype.card ι - 2, by omega⟩
          (fun i ↦ AlgebraicTopology.persistenceLifespan (B i))
      else 0 := rfl

/-- When a barcode has at most one bar (`Fintype.card ι ≤ 1`), `secondLongestPersistence B = 0`.
-/
@[simp, grind =]
theorem secondLongestPersistence_of_card_le_one {ι : Type*} [Fintype ι]
    (B : ι → ℝ × ℝ) (hcard : Fintype.card ι ≤ 1) :
    secondLongestPersistence B = 0 := by
  rw [secondLongestPersistence_def, dite_eq_right (by omega)]

/-- **Ring stability** $\Delta = l_1 - l_2$ of a finite 1D persistence barcode `B : ι → ℝ × ℝ`
(Section II.E, line 241). -/
noncomputable def ringStability {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) : ℝ :=
  longestPersistence B - secondLongestPersistence B

/-- Definitional unfolding of `ringStability`. -/
theorem ringStability_def {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) :
    ringStability B = longestPersistence B - secondLongestPersistence B := rfl

/-- Nonnegativity of `longestPersistence B` for valid birth-death barcodes (`b ≤ d`). -/
theorem longestPersistence_nonneg {ι : Type*} [Fintype ι] {B : ι → ℝ × ℝ}
    (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i)) :
    0 ≤ longestPersistence B := by
  rw [longestPersistence_def]
  split_ifs with hpos
  · exact Fintype.le_orderStatistic_of_forall_le _ fun i ↦ (hB i).persistenceLifespan_nonneg
  · exact le_rfl

/-- Nonnegativity of `secondLongestPersistence B` for valid birth-death barcodes (`b ≤ d`). -/
theorem secondLongestPersistence_nonneg {ι : Type*} [Fintype ι] {B : ι → ℝ × ℝ}
    (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i)) :
    0 ≤ secondLongestPersistence B := by
  rw [secondLongestPersistence_def]
  split_ifs with hgt
  · exact Fintype.le_orderStatistic_of_forall_le _ fun i ↦ (hB i).persistenceLifespan_nonneg
  · exact le_rfl

/-- Whenever `2 ≤ Fintype.card ι`, `secondLongestPersistence B ≤ longestPersistence B` holds
unconditionally. -/
theorem secondLongestPersistence_le_longestPersistence_of_two_le {ι : Type*} [Fintype ι]
    (B : ι → ℝ × ℝ) (hcard : 2 ≤ Fintype.card ι) :
    secondLongestPersistence B ≤ longestPersistence B := by
  rw [secondLongestPersistence_def, longestPersistence_def,
    dite_eq_left (by omega : 1 < Fintype.card ι), dite_eq_left (by omega : 0 < Fintype.card ι)]
  exact Fintype.orderStatistic_mono _ (Fin.mk_le_mk.mpr (by omega))

/-- Across all finite birth-death barcodes, `secondLongestPersistence B ≤ longestPersistence B`. -/
theorem secondLongestPersistence_le_longestPersistence {ι : Type*} [Fintype ι] {B : ι → ℝ × ℝ}
    (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i)) :
    secondLongestPersistence B ≤ longestPersistence B := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · exact secondLongestPersistence_le_longestPersistence_of_two_le B hcard
  · rw [secondLongestPersistence_of_card_le_one B (by omega)]
    exact longestPersistence_nonneg hB

/-- Nonnegativity of ring stability: $\Delta = l_1 - l_2 \ge 0$ for every birth-death barcode. -/
theorem ringStability_nonneg {ι : Type*} [Fintype ι] {B : ι → ℝ × ℝ}
    (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i)) :
    0 ≤ ringStability B :=
  sub_nonneg.mpr (secondLongestPersistence_le_longestPersistence hB)

/-- Reindexing invariance of `longestPersistence` under any equivalence `e : ι' ≃ ι`. -/
theorem longestPersistence_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (B : ι → ℝ × ℝ) :
    longestPersistence (B ∘ e) = longestPersistence B := by
  have hcard : Fintype.card ι' = Fintype.card ι := Fintype.card_congr e
  rw [longestPersistence_def, longestPersistence_def]
  by_cases hpos : 0 < Fintype.card ι
  · have hpos' : 0 < Fintype.card ι' := hcard ▸ hpos
    rw [dite_eq_left hpos', dite_eq_left hpos]
    change Fintype.orderStatistic ⟨Fintype.card ι' - 1, _⟩
        ((fun i ↦ AlgebraicTopology.persistenceLifespan (B i)) ∘ e) =
      Fintype.orderStatistic ⟨Fintype.card ι - 1, _⟩
        (fun i ↦ AlgebraicTopology.persistenceLifespan (B i))
    rw [Fintype.orderStatistic_comp_equiv]
    congr 1
    exact Fin.ext (by simp [hcard])
  · have hpos' : ¬ 0 < Fintype.card ι' := hcard ▸ hpos
    rw [dite_eq_right hpos', dite_eq_right hpos]

/-- Reindexing invariance of `secondLongestPersistence` under any equivalence `e : ι' ≃ ι`. -/
theorem secondLongestPersistence_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (B : ι → ℝ × ℝ) :
    secondLongestPersistence (B ∘ e) = secondLongestPersistence B := by
  have hcard : Fintype.card ι' = Fintype.card ι := Fintype.card_congr e
  rw [secondLongestPersistence_def, secondLongestPersistence_def]
  by_cases hgt : 1 < Fintype.card ι
  · have hgt' : 1 < Fintype.card ι' := hcard ▸ hgt
    rw [dite_eq_left hgt', dite_eq_left hgt]
    change Fintype.orderStatistic ⟨Fintype.card ι' - 2, _⟩
        ((fun i ↦ AlgebraicTopology.persistenceLifespan (B i)) ∘ e) =
      Fintype.orderStatistic ⟨Fintype.card ι - 2, _⟩
        (fun i ↦ AlgebraicTopology.persistenceLifespan (B i))
    rw [Fintype.orderStatistic_comp_equiv]
    congr 1
    exact Fin.ext (by simp [hcard])
  · have hgt' : ¬ 1 < Fintype.card ι' := hcard ▸ hgt
    rw [dite_eq_right hgt', dite_eq_right hgt]

/-- Reindexing invariance of ring stability: $\Delta(B \circ e) = \Delta(B)$. -/
theorem ringStability_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (B : ι → ℝ × ℝ) :
    ringStability (B ∘ e) = ringStability B := by
  rw [ringStability_def, ringStability_def, longestPersistence_comp_equiv,
    secondLongestPersistence_comp_equiv]

private lemma card_filter_sumElim_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (g : κ → ℝ) (t : ℝ) [DecidablePred (fun x : ι ⊕ κ ↦ Sum.elim f g x ≤ t)]
    [DecidablePred (fun i : ι ↦ f i ≤ t)] [DecidablePred (fun k : κ ↦ g k ≤ t)] :
    (Finset.univ.filter fun x : ι ⊕ κ ↦ Sum.elim f g x ≤ t).card =
      (Finset.univ.filter fun i : ι ↦ f i ≤ t).card +
        (Finset.univ.filter fun k : κ ↦ g k ≤ t).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | Sum.inl i, hi => Sum.inl ⟨i, hi⟩
        | Sum.inr k, hk => Sum.inr ⟨k, hk⟩
      invFun := Sum.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩) (fun ⟨k, hk⟩ ↦ ⟨Sum.inr k, hk⟩)
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

private lemma sumElim_birthDeath {ι κ : Type*} (B : ι → ℝ × ℝ)
    (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i))
    (ΔK : κ → ℝ × ℝ) (hΔ : ∀ k, ΔK k ∈ Set.diagonal ℝ) :
    ∀ x, AlgebraicTopology.IsBirthDeathPair (Sum.elim B ΔK x) := by
  rintro (i | k)
  · exact hB i
  · exact AlgebraicTopology.isBirthDeathPair_of_mem_diagonal (hΔ k)

private lemma persistenceLifespan_sumElim {ι κ : Type*} (B : ι → ℝ × ℝ) (ΔK : κ → ℝ × ℝ)
    (hΔ : ∀ k, ΔK k ∈ Set.diagonal ℝ) :
    (fun x ↦ AlgebraicTopology.persistenceLifespan (Sum.elim B ΔK x)) =
      Sum.elim (fun i ↦ AlgebraicTopology.persistenceLifespan (B i)) (fun _ ↦ (0 : ℝ)) := by
  ext x
  rcases x with i | k
  · rfl
  · exact AlgebraicTopology.persistenceLifespan_eq_zero_iff.mpr (hΔ k)

/-- Diagonal-padding invariance of `longestPersistence`: appending zero-lifespan diagonal bars
does not change `l₁`. -/
theorem longestPersistence_sumElim_diagonal_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → ℝ × ℝ) (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i))
    (ΔK : κ → ℝ × ℝ) (hΔ : ∀ k, ΔK k ∈ Set.diagonal ℝ) :
    longestPersistence (Sum.elim B ΔK) = longestPersistence B := by
  classical
  have hBD : ∀ x, AlgebraicTopology.IsBirthDeathPair (Sum.elim B ΔK x) :=
    sumElim_birthDeath B hB ΔK hΔ
  have hL_nonneg : 0 ≤ longestPersistence (Sum.elim B ΔK) := longestPersistence_nonneg hBD
  have hB_nonneg : 0 ≤ longestPersistence B := longestPersistence_nonneg hB
  refine eq_of_forall_ge_iff fun t ↦ ?_
  by_cases ht : t < 0
  · exact iff_of_false (not_le_of_gt (lt_of_lt_of_le ht hL_nonneg))
      (not_le_of_gt (lt_of_lt_of_le ht hB_nonneg))
  · push Not at ht
    by_cases hι : 0 < Fintype.card ι
    · have hsum : 0 < Fintype.card (ι ⊕ κ) := by rw [Fintype.card_sum]; omega
      rw [longestPersistence_def, longestPersistence_def, dite_eq_left hsum, dite_eq_left hι,
        Fintype.orderStatistic_le_iff, Fintype.orderStatistic_le_iff]
      simp only [congrFun (persistenceLifespan_sumElim B ΔK hΔ) _]
      rw [card_filter_sumElim_le, Fintype.card_sum]
      have hκ : (Finset.univ.filter fun _ : κ ↦ (0 : ℝ) ≤ t).card = Fintype.card κ := by
        simp [ht]
      rw [hκ]
      omega
    · have hι0 : Fintype.card ι = 0 := by omega
      have hι_empty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι0
      have hB0 : longestPersistence B = 0 := longestPersistence_of_isEmpty B
      have hL0 : longestPersistence (Sum.elim B ΔK) = 0 := by
        refine le_antisymm ?_ hL_nonneg
        rw [longestPersistence_def]
        split_ifs with hpos
        · refine Fintype.orderStatistic_le_of_forall_le _ ?_
          rintro (i | k)
          · exact False.elim (hι_empty.false i)
          · exact (AlgebraicTopology.persistenceLifespan_eq_zero_iff.mpr (hΔ k)).le
        · exact le_rfl
      rw [hB0, hL0]

/-- Diagonal-padding invariance of `secondLongestPersistence`: appending zero-lifespan diagonal
bars does not change `l₂`. -/
theorem secondLongestPersistence_sumElim_diagonal_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → ℝ × ℝ) (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i))
    (ΔK : κ → ℝ × ℝ) (hΔ : ∀ k, ΔK k ∈ Set.diagonal ℝ) :
    secondLongestPersistence (Sum.elim B ΔK) = secondLongestPersistence B := by
  classical
  have hBD : ∀ x, AlgebraicTopology.IsBirthDeathPair (Sum.elim B ΔK x) :=
    sumElim_birthDeath B hB ΔK hΔ
  have hL_nonneg : 0 ≤ secondLongestPersistence (Sum.elim B ΔK) :=
    secondLongestPersistence_nonneg hBD
  have hB_nonneg : 0 ≤ secondLongestPersistence B := secondLongestPersistence_nonneg hB
  refine eq_of_forall_ge_iff fun t ↦ ?_
  by_cases ht : t < 0
  · exact iff_of_false (not_le_of_gt (lt_of_lt_of_le ht hL_nonneg))
      (not_le_of_gt (lt_of_lt_of_le ht hB_nonneg))
  · push Not at ht
    by_cases hι : 1 < Fintype.card ι
    · have hsum : 1 < Fintype.card (ι ⊕ κ) := by rw [Fintype.card_sum]; omega
      rw [secondLongestPersistence_def, secondLongestPersistence_def, dite_eq_left hsum,
        dite_eq_left hι, Fintype.orderStatistic_le_iff, Fintype.orderStatistic_le_iff]
      simp only [congrFun (persistenceLifespan_sumElim B ΔK hΔ) _]
      rw [card_filter_sumElim_le, Fintype.card_sum]
      have hκ : (Finset.univ.filter fun _ : κ ↦ (0 : ℝ) ≤ t).card = Fintype.card κ := by
        simp [ht]
      rw [hκ]
      omega
    · have hB0 : secondLongestPersistence B = 0 :=
        secondLongestPersistence_of_card_le_one B (by omega)
      have hL0 : secondLongestPersistence (Sum.elim B ΔK) = 0 := by
        refine le_antisymm ?_ hL_nonneg
        rw [secondLongestPersistence_def]
        split_ifs with hgt
        · rw [Fintype.orderStatistic_le_iff]
          simp only [congrFun (persistenceLifespan_sumElim B ΔK hΔ) _]
          rw [card_filter_sumElim_le, Fintype.card_sum]
          have hκ : (Finset.univ.filter fun _ : κ ↦ (0 : ℝ) ≤ 0).card = Fintype.card κ := by
            simp
          rw [hκ]
          rw [Fintype.card_sum] at hgt
          omega
        · exact le_rfl
      rw [hB0, hL0]

/-- Diagonal-padding invariance of ring stability: $\Delta(B \sqcup \Delta_K) = \Delta(B)$
whenever every added bar lies on the diagonal. -/
theorem ringStability_sumElim_diagonal_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → ℝ × ℝ) (hB : ∀ i, AlgebraicTopology.IsBirthDeathPair (B i))
    (ΔK : κ → ℝ × ℝ) (hΔ : ∀ k, ΔK k ∈ Set.diagonal ℝ) :
    ringStability (Sum.elim B ΔK) = ringStability B := by
  rw [ringStability_def, ringStability_def,
    longestPersistence_sumElim_diagonal_right B hB ΔK hΔ,
    secondLongestPersistence_sumElim_diagonal_right B hB ΔK hΔ]

/-- Single-loop barcode theorem: a barcode `B : Fin (m + 1) → ℝ × ℝ` with one topological loop
`(b₁, d₁)` (`b₁ ≤ d₁`) and all remaining bars on the diagonal satisfies `l₁ = d₁ - b₁`, `l₂ = 0`,
and `Δ = d₁ - b₁`. -/
theorem ringStability_single_loop {m : ℕ} (B : Fin (m + 1) → ℝ × ℝ) {b₁ d₁ : ℝ}
    (h0 : B 0 = (b₁, d₁)) (hbd : b₁ ≤ d₁)
    (hdiag : ∀ j : Fin m, B j.succ ∈ Set.diagonal ℝ) :
    longestPersistence B = d₁ - b₁ ∧
      secondLongestPersistence B = 0 ∧
      ringStability B = d₁ - b₁ := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) (fun j ↦ Sum.inr j)
      left_inv := by
        rintro (i | j)
        · simp [Fin.eq_zero i]
        · simp
      right_inv := fun i ↦ by
        induction i using Fin.cases with
        | zero => simp
        | succ j => simp }
  let B₀ : Fin 1 → ℝ × ℝ := fun _ ↦ (b₁, d₁)
  let Δ : Fin m → ℝ × ℝ := fun j ↦ B j.succ
  have hcomp : B ∘ e = Sum.elim B₀ Δ := by
    ext (i | j) : 1
    · simpa [e, B₀] using h0
    · rfl
  have hB₀ : ∀ i : Fin 1, AlgebraicTopology.IsBirthDeathPair (B₀ i) := fun _ ↦ hbd
  have hB₀_long : longestPersistence B₀ = d₁ - b₁ := by
    rw [longestPersistence_def, dite_eq_left (by simp : 0 < Fintype.card (Fin 1))]
    change Fintype.orderStatistic _ (fun _ : Fin 1 ↦ d₁ - b₁) = d₁ - b₁
    exact Fintype.orderStatistic_const _ _
  have hB₀_second : secondLongestPersistence B₀ = 0 :=
    secondLongestPersistence_of_card_le_one B₀ (by simp)
  have hl1 : longestPersistence B = d₁ - b₁ := by
    rw [← longestPersistence_comp_equiv e B, hcomp,
      longestPersistence_sumElim_diagonal_right B₀ hB₀ Δ hdiag, hB₀_long]
  have hl2 : secondLongestPersistence B = 0 := by
    rw [← secondLongestPersistence_comp_equiv e B, hcomp,
      secondLongestPersistence_sumElim_diagonal_right B₀ hB₀ Δ hdiag, hB₀_second]
  refine ⟨hl1, hl2, ?_⟩
  rw [ringStability_def, hl1, hl2, sub_zero]

end RingStability

/-! ### 4. Unit-circle 4-point Vietoris–Rips witness and multi-loop barcode witness -/

section Witnesses

/-- Four uniformly spaced nodes on the unit circle $S^1 \subset \mathbb{R}^2$. -/
noncomputable def unitCircleFour : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[-1, 0]
  | 3 => !₂[0, -1]

/-- Each node of `unitCircleFour` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem unitCircleFour_mem_sphere (i : Fin 4) :
    unitCircleFour i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖unitCircleFour i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> norm_num [unitCircleFour]
  nlinarith [norm_nonneg (unitCircleFour i)]

private lemma dist_sq_unitCircleFour (i j : Fin 4) :
    dist (unitCircleFour i) (unitCircleFour j) ^ 2 =
      if i = j then 0 else if (SimpleGraph.cycleGraph 4).Adj i j then 2 else 4 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  all_goals
    try rw [ite_eq_left (by decide)]
    try rw [ite_eq_right (by decide)]
    try rw [ite_eq_left (by decide)]
    try rw [ite_eq_right (by decide)]
  all_goals simp [unitCircleFour, Real.dist_eq]
  all_goals norm_num

private lemma dist_unitCircleFour_adj {i j : Fin 4}
    (hadj : (SimpleGraph.cycleGraph 4).Adj i j) :
    dist (unitCircleFour i) (unitCircleFour j) = Real.sqrt 2 := by
  have hsq := dist_sq_unitCircleFour i j
  rw [ite_eq_right hadj.ne, ite_eq_left hadj] at hsq
  exact ((Real.sqrt_eq_iff_eq_sq zero_le_two dist_nonneg).mpr hsq.symm).symm

private lemma dist_unitCircleFour_opp {i j : Fin 4} (hne : i ≠ j)
    (hnadj : ¬ (SimpleGraph.cycleGraph 4).Adj i j) :
    dist (unitCircleFour i) (unitCircleFour j) = 2 := by
  have hsq := dist_sq_unitCircleFour i j
  rw [ite_eq_right hne, ite_eq_right hnadj] at hsq
  exact (sq_eq_sq₀ dist_nonneg zero_le_two).mp (by norm_num [hsq])

private lemma cycleGraph_four_connected : (SimpleGraph.cycleGraph 4).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 4).Adj 2 1)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Reachable.refl 2
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Reachable.refl 3

private lemma cycleGraph_four_cliqueFree_three : (SimpleGraph.cycleGraph 4).CliqueFree 3 := by
  intro τ hτ
  have hcard := hτ.card_eq
  have hcl := hτ.isClique
  revert τ hcard hcl
  decide

private lemma cycleGraph_four_edgeFinset_card : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by
  decide

/-- At intermediate scale `α = 3 / 2 ∈ [√2, 2)`, the closed Vietoris–Rips complex of
`unitCircleFour` on $S^1$ has first Betti number `β₁ = 1` over any division ring `𝔽`. -/
theorem bettiNumber_closedVietorisRipsComplex_unitCircleFour_mid (𝔽 : Type*) [DivisionRing 𝔽] :
    (closedVietorisRipsComplex (fun i j ↦ dist (unitCircleFour i) (unitCircleFour j))
      (3 / 2 : ℝ) (fun _ ↦ by norm_num)).bettiNumber 𝔽 1 = 1 := by
  let d₄ : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (unitCircleFour i) (unitCircleFour j)
  have hsymm : ∀ i j, d₄ i j = d₄ j i := fun i j ↦ dist_comm _ _
  have hgraph : thresholdGraph d₄ hsymm (3 / 2 : ℝ) = SimpleGraph.cycleGraph 4 := by
    ext i j
    rw [thresholdGraph_adj]
    constructor
    · rintro ⟨hne, hle⟩
      by_contra hnadj
      have h2 := dist_unitCircleFour_opp hne hnadj
      change dist (unitCircleFour i) (unitCircleFour j) ≤ 3 / 2 at hle
      linarith
    · intro hadj
      refine ⟨hadj.ne, ?_⟩
      change dist (unitCircleFour i) (unitCircleFour j) ≤ 3 / 2
      rw [dist_unitCircleFour_adj hadj]
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  rw [closedVietorisRipsComplex_eq_cliqueComplex d₄ hsymm (3 / 2 : ℝ) _, hgraph]
  exact bettiNumber_cliqueComplex_one_eq_one (by decide) (SimpleGraph.cycleGraph 4)
    cycleGraph_four_connected cycleGraph_four_cliqueFree_three
    cycleGraph_four_edgeFinset_card 𝔽

/-- Below the adjacent chord length `√2` (at `α = 1`), the closed Vietoris–Rips complex of
`unitCircleFour` reduces to `⊥` with `β₁ = 0`. -/
theorem bettiNumber_closedVietorisRipsComplex_unitCircleFour_small (𝔽 : Type*) [DivisionRing 𝔽] :
    (closedVietorisRipsComplex (fun i j ↦ dist (unitCircleFour i) (unitCircleFour j))
      (1 : ℝ) (fun _ ↦ by norm_num)).bettiNumber 𝔽 1 = 0 := by
  let d₄ : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (unitCircleFour i) (unitCircleFour j)
  have hsymm : ∀ i j, d₄ i j = d₄ j i := fun i j ↦ dist_comm _ _
  have hgraph : thresholdGraph d₄ hsymm (1 : ℝ) = ⊥ := by
    ext i j
    simp only [thresholdGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hne hle
    by_cases hadj : (SimpleGraph.cycleGraph 4).Adj i j
    · have hsqrt := dist_unitCircleFour_adj hadj
      change dist (unitCircleFour i) (unitCircleFour j) ≤ 1 at hle
      rw [hsqrt, Real.sqrt_le_one] at hle
      norm_num at hle
    · have h2 := dist_unitCircleFour_opp hne hadj
      change dist (unitCircleFour i) (unitCircleFour j) ≤ 1 at hle
      linarith
  rw [closedVietorisRipsComplex_eq_cliqueComplex d₄ hsymm 1 _, hgraph,
    SimpleGraph.cliqueComplex_bot]
  exact bettiNumber_bot_fin_one 4 𝔽

/-- At diameter scale `α = 2`, the closed Vietoris–Rips complex of `unitCircleFour` fills to
the `3`-simplex `⊤` with `β₁ = 0`. -/
theorem bettiNumber_closedVietorisRipsComplex_unitCircleFour_large (𝔽 : Type*) [DivisionRing 𝔽] :
    (closedVietorisRipsComplex (fun i j ↦ dist (unitCircleFour i) (unitCircleFour j))
      (2 : ℝ) (fun _ ↦ by norm_num)).bettiNumber 𝔽 1 = 0 := by
  let d₄ : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (unitCircleFour i) (unitCircleFour j)
  have hsymm : ∀ i j, d₄ i j = d₄ j i := fun i j ↦ dist_comm _ _
  have hgraph : thresholdGraph d₄ hsymm (2 : ℝ) = ⊤ := by
    ext i j
    simp only [thresholdGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro hne
    by_cases hadj : (SimpleGraph.cycleGraph 4).Adj i j
    · change dist (unitCircleFour i) (unitCircleFour j) ≤ 2
      rw [dist_unitCircleFour_adj hadj]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · change dist (unitCircleFour i) (unitCircleFour j) ≤ 2
      rw [dist_unitCircleFour_opp hne hadj]
  rw [closedVietorisRipsComplex_eq_cliqueComplex d₄ hsymm 2 _, hgraph,
    SimpleGraph.cliqueComplex_top]
  exact bettiNumber_top_fin_succ_one 3 𝔽

/-- Concrete three-bar barcode witness `[(0, 1), (1, 5), (2, 4)]` with lifespans `1, 4, 2`,
giving `l₁ = 4`, `l₂ = 2`, and ring stability `Δ = 2`. -/
theorem ringStability_threeLoopWitness :
    let B : Fin 3 → ℝ × ℝ := ![(0, 1), (1, 5), (2, 4)]
    longestPersistence B = 4 ∧ secondLongestPersistence B = 2 ∧ ringStability B = 2 := by
  intro B
  have hl1 : longestPersistence B = 4 := by
    rw [longestPersistence_def, dite_eq_left (by simp : 0 < Fintype.card (Fin 3)),
      Fintype.orderStatistic_eq_iff]
    refine ⟨?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
          AlgebraicTopology.persistenceLifespan (B i) ≤ 4) = Finset.univ := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        all_goals simp [B, AlgebraicTopology.persistenceLifespan_apply]
        norm_num
      rw [hfilt, Finset.card_univ]
      simp only [Fintype.card_fin]
      omega
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
          AlgebraicTopology.persistenceLifespan (B i) < 4) = {0, 2} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        all_goals simp [B, AlgebraicTopology.persistenceLifespan_apply]
        norm_num
      rw [hfilt]
      norm_num
  have hl2 : secondLongestPersistence B = 2 := by
    rw [secondLongestPersistence_def, dite_eq_left (by simp : 1 < Fintype.card (Fin 3)),
      Fintype.orderStatistic_eq_iff]
    refine ⟨?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
          AlgebraicTopology.persistenceLifespan (B i) ≤ 2) = {0, 2} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        all_goals simp [B, AlgebraicTopology.persistenceLifespan_apply]
        all_goals norm_num
      rw [hfilt]
      norm_num
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
          AlgebraicTopology.persistenceLifespan (B i) < 2) = {0} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        all_goals simp [B, AlgebraicTopology.persistenceLifespan_apply]
        all_goals norm_num
      rw [hfilt]
      norm_num
  refine ⟨hl1, hl2, ?_⟩
  rw [ringStability_def, hl1, hl2]
  norm_num

end Witnesses

end Papers.arxiv_2203_01720
