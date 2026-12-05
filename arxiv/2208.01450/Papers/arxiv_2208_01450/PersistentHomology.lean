module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Simplicial Homology, Persistent Multiplicity, Barcodes, and Order-Complex Vanishing

This module formalizes the algebraic-topological foundations of `arXiv:2208.01450v1` under standard
Lean axioms:

1. **Ordered simplicial chains, boundaries, cycles, and homology**: paper-aligned interfaces over
   any coefficient ring `k` on an abstract simplicial complex `K` with linearly ordered vertices,
   built on `TauCeti.OrderedSimplicialChain` and `TauCeti.orderedSimplicialChainComplex`, together
   with $\partial_{p + 1} \circ \partial_{p + 2} = 0$, $B_p(K) \le Z_p(K)$, and the explicit
   linear equivalence $\mathrm{H}_p(K; k) \simeq_k Z_p(K; k) / B_p(K; k)$.
2. **Persistent homology groups, birth/death subspaces, subquotients, multiplicities, and
   barcodes**: birth and death predicates `bornAt` and `diesAt`, non-subspace witnesses, the
   birth-death submodules $M^{s, t}$ and $N^{s, t}$, exact set-union agreement on directed
   filtrations over linear orders, the subquotients $P^{s, t} = M^{s, t} / N^{s, t}$ and
   $P^{s, \infty} = M(s) / \sum_{s \le t} M^{s, t}$, persistent multiplicities $\mu^{s, t}$ on
   `WithTop T`, persistent barcodes $\mathcal{B}(M)$, and positivity/vanishing criteria over
   division rings.
3. **Simplicial-set homology persistence bridge**: functorial persistence modules
   `sSetPersistenceModule` associated to filtrations `T ⥤ SSet` and finite-dimensionality of
   simplicial-set homology when each simplex level is finite.
4. **Order-complex sphere example and cone-vanishing theorem**: the 6-element three-tier poset
   `OctahedronPoset` whose order complex triangulates a 2-sphere with 6 vertices, 12 edges, 8
   triangles, and no 3-cells, together with contractibility of the nerve of any preorder possessing
   a greatest element and the resulting vanishing of persistent multiplicities across poset
   filtrations sharing a maximal element.

## Main declarations

- `Papers.«arxiv-2208.01450».SimplicialCell`,
  `Papers.«arxiv-2208.01450».SimplicialChain`,
  `Papers.«arxiv-2208.01450».simplicialBoundary`,
  `Papers.«arxiv-2208.01450».simplicialCycles`,
  `Papers.«arxiv-2208.01450».simplicialBoundaries`,
  `Papers.«arxiv-2208.01450».simplicialHomology`,
  `Papers.«arxiv-2208.01450».simplicialHomologyLinearEquivQuotient`
- `Papers.«arxiv-2208.01450».bornAt`,
  `Papers.«arxiv-2208.01450».diesAt`,
  `Papers.«arxiv-2208.01450».birthDeathSubmoduleM`,
  `Papers.«arxiv-2208.01450».birthDeathSubmoduleN`,
  `Papers.«arxiv-2208.01450».persistentSubquotient`,
  `Papers.«arxiv-2208.01450».persistentSubquotientInf`,
  `Papers.«arxiv-2208.01450».persistentMultiplicity`,
  `Papers.«arxiv-2208.01450».persistentBarcode`
- `Papers.«arxiv-2208.01450».sSetPersistenceModule`,
  `Papers.«arxiv-2208.01450».finiteDimensional_sSet_homology`
- `Papers.«arxiv-2208.01450».OctahedronPoset`,
  `Papers.«arxiv-2208.01450».nerveHomotopyIdConstOfGreatest`,
  `Papers.«arxiv-2208.01450».subposetFiltrationFunctor`,
  `Papers.«arxiv-2208.01450».subposetNervePersistenceModule`,
  `Papers.«arxiv-2208.01450».persistentMultiplicity_nerve_eq_zero_of_pos`,
  `Papers.«arxiv-2208.01450».persistentMultiplicity_nerve_zero_top_eq_zero_of_lt`,
  `Papers.«arxiv-2208.01450».persistentMultiplicity_nerve_zero_coe_eq_zero_of_lt_of_ne`

## Source correspondence

- `\label{sec:persistent}`, `\label{def:simplicial-complex}`, `\label{def:p-simplices}`,
  `\label{def:chain-groups}`, `\label{def:boundary-map}`, `\label{def:simplicial-homology}`:
  `SimplicialCell`, `SimplicialChain`, `simplicialBoundary`,
  `simplicialBoundary_comp_simplicialBoundary`, `simplicialCycles`, `simplicialBoundaries`,
  `simplicialBoundaries_le_simplicialCycles`, `simplicialHomology`,
  `simplicialHomologyLinearEquivQuotient`.
- `\label{not:inclusion}`, `\label{def:persistent}`, `\label{rem:subspaces}`,
  `\label{def:barcode_subspace}`, `\label{rem:barcode_subspace_mean}`,
  `\label{def:barcode_subquotients}`, `\label{def:barcode_multiplicity}`,
  `\label{eqn:def:barcode:multiplicity}`, `\label{eqn:def:barcode}`:
  `persistentHomologySubmodule_self`, `persistentHomologySubmodule_mono_left`,
  `coe_iSup_lt_persistentSubmodule_eq_iUnion`, `bornAt`, `diesAt`, `zero_not_bornAt_of_exists_lt`,
  `zero_not_diesAt`, `not_exists_submodule_carrier_eq_bornAt`, `birthDeathSubmoduleM`,
  `birthDeathSubmoduleN`, `coe_birthDeathSubmoduleM_eq_iUnion`,
  `coe_birthDeathSubmoduleN_eq_iUnion`, `birthDeathSubmoduleN_le_M`,
  `birthDeathSubmoduleM_mono_right`, `persistentSubquotient`, `persistentSubquotientInf`,
  `persistentMultiplicity`, `persistentBarcode`, `persistentMultiplicity_pos_of_mem_notMem`,
  `persistentMultiplicityInf_pos_of_notMem`, `persistentMultiplicity_eq_zero_of_M_le_N`,
  `persistentMultiplicityInf_eq_finrank_of_sup_eq_bot`.
- `\label{sec:topology}` (`main.tex` lines 1036–1101, `\label{fig:sphere}`,
  `\label{fig:barcode-old}`): `OctahedronPoset`, `card_simplicialCell_orderComplex_octahedron_zero`,
  `card_simplicialCell_orderComplex_octahedron_one`,
  `card_simplicialCell_orderComplex_octahedron_two`,
  `isEmpty_simplicialCell_orderComplex_octahedron_add_three`,
  `nerveHomotopyIdConstOfGreatest`, `subsingleton_nerve_homology_of_greatest`,
  `persistentMultiplicity_nerve_eq_zero_of_pos`,
  `persistentMultiplicity_nerve_zero_top_eq_zero_of_lt`,
  `persistentMultiplicity_nerve_zero_coe_eq_zero_of_lt_of_ne`.

See `README.md#formalization-notes` for the diagonal boundary note on `birthDeathSubmoduleN_self`.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

namespace Papers.arxiv_2208_01450

universe w v u

/-! ### 1. Simplicial complexes, chains, boundary maps, cycles, boundaries, and homology -/

section SimplicialHomology

variable {ι : Type u}

/-- A `p`-dimensional simplex of an abstract simplicial complex `K`, i.e., a face of `K` of
cardinality `p + 1`. -/
abbrev SimplicialCell (K : AbstractSimplicialComplex ι) (p : ℕ) : Type u :=
  AbstractSimplicialComplex.RealizationCell K p

variable [LinearOrder ι]

/-- The `p`-th ordered simplicial chain module $C_p(K; k) = \bigoplus_{\sigma \in K^{(p)}} k \cdot
\sigma$ of an abstract simplicial complex `K` with coefficients in `k`. -/
abbrev SimplicialChain (K : AbstractSimplicialComplex ι) (k : Type v) [Semiring k] (p : ℕ) :
    Type (max u v) :=
  TauCeti.OrderedSimplicialChain K k p

/-- The simplicial boundary linear map $\partial_{p + 1}(K) : C_{p + 1}(K; k) \to C_p(K; k)$,
sending an oriented `(p + 1)`-simplex to the alternating sum of its codimension-one faces. -/
noncomputable def simplicialBoundary (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k]
    (p : ℕ) : SimplicialChain K k (p + 1) →ₗ[k] SimplicialChain K k p :=
  TauCeti.OrderedSimplicialChain.boundary (K := K) k p

/-- Definitional unfolding of `simplicialBoundary`. -/
theorem simplicialBoundary_def (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k] (p : ℕ) :
    simplicialBoundary K k p = TauCeti.OrderedSimplicialChain.boundary (K := K) k p :=
  rfl

/-- Evaluation of `simplicialBoundary` on a scalar multiple of a single `(p + 1)`-simplex as the
alternating sum of its deleted-vertex faces. -/
@[simp]
theorem simplicialBoundary_single (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k]
    {p : ℕ} (σ : SimplicialCell K (p + 1)) (a : k) :
    simplicialBoundary K k p (Finsupp.single σ a) =
      ∑ j : Fin (p + 2), (-1 : k) ^ (j : ℕ) • Finsupp.single (σ.face j) a :=
  TauCeti.OrderedSimplicialChain.boundary_single (K := K) k σ a

/-- Consecutive simplicial boundary maps compose to zero:
$\partial_{p + 1}(K) \circ \partial_{p + 2}(K) = 0$. -/
@[simp]
theorem simplicialBoundary_comp_simplicialBoundary (K : AbstractSimplicialComplex ι)
    (k : Type v) [Ring k] (p : ℕ) :
    simplicialBoundary K k p ∘ₗ simplicialBoundary K k (p + 1) = 0 :=
  TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) k p

/-- The submodule $Z_p(K; k) \le C_p(K; k)$ of `p`-dimensional simplicial cycles: all `0`-chains in
degree `0`, and $\ker(\partial_p(K))$ in positive degrees `p + 1`. -/
noncomputable def simplicialCycles (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k] :
    (p : ℕ) → Submodule k (SimplicialChain K k p)
  | 0 => ⊤
  | p + 1 => LinearMap.ker (simplicialBoundary K k p)

/-- Every `0`-chain of `K` is a `0`-cycle: $Z_0(K; k) = C_0(K; k)$. -/
@[simp]
theorem simplicialCycles_zero (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k] :
    simplicialCycles K k 0 = ⊤ :=
  rfl

/-- In degree `p + 1`, the `(p + 1)`-cycles are the kernel of `simplicialBoundary K k p`. -/
@[simp]
theorem simplicialCycles_succ (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k] (p : ℕ) :
    simplicialCycles K k (p + 1) = LinearMap.ker (simplicialBoundary K k p) :=
  rfl

/-- Membership in `simplicialCycles K k (p + 1)` is vanishing under `simplicialBoundary K k p`. -/
@[grind =]
theorem mem_simplicialCycles_succ_iff {K : AbstractSimplicialComplex ι} {k : Type v} [Ring k]
    {p : ℕ} {c : SimplicialChain K k (p + 1)} :
    c ∈ simplicialCycles K k (p + 1) ↔ simplicialBoundary K k p c = 0 :=
  LinearMap.mem_ker

/-- The submodule $B_p(K; k) = \mathrm{Im}(\partial_{p + 1}(K)) \le C_p(K; k)$ of `p`-dimensional
simplicial boundaries. -/
noncomputable def simplicialBoundaries (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k]
    (p : ℕ) : Submodule k (SimplicialChain K k p) :=
  LinearMap.range (simplicialBoundary K k p)

/-- Definitional unfolding of `simplicialBoundaries`. -/
theorem simplicialBoundaries_def (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k]
    (p : ℕ) : simplicialBoundaries K k p = LinearMap.range (simplicialBoundary K k p) :=
  rfl

/-- Membership characterization for `simplicialBoundaries`. -/
@[simp, grind =]
theorem mem_simplicialBoundaries_iff {K : AbstractSimplicialComplex ι} {k : Type v} [Ring k]
    {p : ℕ} {c : SimplicialChain K k p} :
    c ∈ simplicialBoundaries K k p ↔
      ∃ d : SimplicialChain K k (p + 1), simplicialBoundary K k p d = c :=
  LinearMap.mem_range

/-- Every `p`-boundary is a `p`-cycle: $B_p(K; k) \le Z_p(K; k)$. -/
theorem simplicialBoundaries_le_simplicialCycles (K : AbstractSimplicialComplex ι)
    (k : Type v) [Ring k] (p : ℕ) :
    simplicialBoundaries K k p ≤ simplicialCycles K k p := by
  cases p with
  | zero => exact le_top
  | succ p =>
    exact LinearMap.range_le_ker_iff.mpr (simplicialBoundary_comp_simplicialBoundary K k p)

/-- The `p`-th simplicial homology module $\mathrm{H}_p(K; k)$ of `K` with coefficients in `k`,
defined as the `p`-th homology of `TauCeti.orderedSimplicialChainComplex K k`. -/
noncomputable def simplicialHomology (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k]
    (p : ℕ) : ModuleCat.{max u v} k :=
  (TauCeti.orderedSimplicialChainComplex K k).homology p

/-- Definitional unfolding of `simplicialHomology`. -/
theorem simplicialHomology_def (K : AbstractSimplicialComplex ι) (k : Type v) [Ring k] (p : ℕ) :
    simplicialHomology K k p = (TauCeti.orderedSimplicialChainComplex K k).homology p :=
  rfl

/-- Explicit linear equivalence $\mathrm{H}_p(K; k) \simeq_k Z_p(K; k) / B_p(K; k)$ identifying the
categorical homology of `TauCeti.orderedSimplicialChainComplex K k` with the quotient of
`p`-cycles by `p`-boundaries. -/
noncomputable def simplicialHomologyLinearEquivQuotient (K : AbstractSimplicialComplex ι)
    (k : Type u) [Ring k] (p : ℕ) :
    simplicialHomology K k p ≃ₗ[k]
      (simplicialCycles K k p ⧸
        (simplicialBoundaries K k p).comap (simplicialCycles K k p).subtype) := by
  cases p with
  | zero =>
    let Z₀ : ModuleCat.{u} k := ModuleCat.of k (SimplicialChain K k 0)
    let S₀ : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (ModuleCat.ofHom (simplicialBoundary K k 0)) (0 : Z₀ ⟶ Z₀)
        Limits.comp_zero
    have eSc₀ : (TauCeti.orderedSimplicialChainComplex K k).sc' 1 0 0 ≅ S₀ :=
      ShortComplex.isoMk
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) k 1))
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) k 0))
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) k 0))
        (by simp [S₀, eqToIso, simplicialBoundary_def])
        (by simp [S₀])
    have eSc : (TauCeti.orderedSimplicialChainComplex K k).sc 0 ≅ S₀ :=
      (TauCeti.orderedSimplicialChainComplex K k).isoSc' 1 0 0 (by simp) (by simp) ≪≫ eSc₀
    let eH : simplicialHomology K k 0 ≅ S₀.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso eSc ≪≫ S₀.moduleCatHomologyIso
    have hker : LinearMap.ker S₀.g.hom = simplicialCycles K k 0 :=
      top_unique fun _ _ ↦ rfl
    let eKer : LinearMap.ker S₀.g.hom ≃ₗ[k] simplicialCycles K k 0 := LinearEquiv.ofEq _ _ hker
    refine eH.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ eKer ?_)
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and,
      Submodule.mem_comap, Submodule.coe_subtype, mem_simplicialBoundaries_iff]
    refine exists_congr fun y ↦ ?_
    rw [Subtype.ext_iff]
    rfl
  | succ p =>
    let S : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (ModuleCat.ofHom (simplicialBoundary K k (p + 1)))
        (ModuleCat.ofHom (simplicialBoundary K k p))
        (by
          rw [← ModuleCat.ofHom_comp, simplicialBoundary_comp_simplicialBoundary]
          exact ModuleCat.ofHom_zero)
    have eSc₁ : (TauCeti.orderedSimplicialChainComplex K k).sc' (p + 2) (p + 1) p ≅ S :=
      ShortComplex.isoMk
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) k (p + 2)))
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) k (p + 1)))
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) k p))
        (by simp [S, eqToIso, simplicialBoundary_def])
        (by simp [S, eqToIso, simplicialBoundary_def])
    have eSc : (TauCeti.orderedSimplicialChainComplex K k).sc (p + 1) ≅ S :=
      (TauCeti.orderedSimplicialChainComplex K k).isoSc' (p + 2) (p + 1) p
        (by simp) (by simp) ≪≫ eSc₁
    let eH : simplicialHomology K k (p + 1) ≅ S.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso eSc ≪≫ S.moduleCatHomologyIso
    have hker : LinearMap.ker S.g.hom = simplicialCycles K k (p + 1) := rfl
    let eKer : LinearMap.ker S.g.hom ≃ₗ[k] simplicialCycles K k (p + 1) :=
      LinearEquiv.ofEq _ _ hker
    refine eH.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ eKer ?_)
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and,
      Submodule.mem_comap, Submodule.coe_subtype, mem_simplicialBoundaries_iff]
    refine exists_congr fun y ↦ ?_
    rw [Subtype.ext_iff]
    rfl

end SimplicialHomology

/-! ### 2. Persistent homology groups, birth/death subspaces, subquotients, and barcodes -/

section PersistentMultiplicityAndBarcodes

section PreorderRing

variable {T : Type u} [Preorder T] {k : Type v} [Ring k]

/-- Diagonal identity $\mathrm{H}^{s, s}(M) = M(s)$ for persistent homology submodules. -/
theorem persistentHomologySubmodule_self (M : T ⥤ ModuleCat.{w} k) (s : T) :
    CategoryTheory.persistentSubmodule M (le_refl s) = ⊤ :=
  CategoryTheory.persistentSubmodule_self M s

/-- Birth-parameter monotonicity $\mathrm{H}^{s', t}(M) \le \mathrm{H}^{s, t}(M)$ for
$s' \le s \le t$. -/
theorem persistentHomologySubmodule_mono_left (M : T ⥤ ModuleCat.{w} k) {s' s t : T}
    (hs's : s' ≤ s) (hst : s ≤ t) :
    CategoryTheory.persistentSubmodule M (hs's.trans hst) ≤
      CategoryTheory.persistentSubmodule M hst :=
  CategoryTheory.persistentSubmodule_mono_left M hs's hst

/-- Joint monotonicity of the preimage subspaces $(i^{s, t})^{-1}(\mathrm{H}^{s', t}(M)) \le M(s)$
with respect to both $s' \le s$ and $t \ge s$. -/
theorem comap_persistentSubmodule_mono (M : T ⥤ ModuleCat.{w} k) {s'₁ s'₂ s t₁ t₂ : T}
    (hs'₁₂ : s'₁ ≤ s'₂) (hs'₂ : s'₂ ≤ s) (hst₁ : s ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (CategoryTheory.persistentSubmodule M ((hs'₁₂.trans hs'₂).trans hst₁)).comap
        (M.map (homOfLE hst₁)).hom ≤
      (CategoryTheory.persistentSubmodule M (hs'₂.trans (hst₁.trans ht₁₂))).comap
        (M.map (homOfLE (hst₁.trans ht₁₂))).hom := by
  intro γ hγ
  rw [Submodule.mem_comap, CategoryTheory.mem_persistentSubmodule_iff] at hγ ⊢
  obtain ⟨α, hα⟩ := hγ
  have hcomp₁ :
      (M.map (homOfLE ht₁₂)).hom ((M.map (homOfLE hst₁)).hom γ) =
        (M.map (homOfLE (hst₁.trans ht₁₂))).hom γ := by
    have hmor : homOfLE (hst₁.trans ht₁₂) = homOfLE hst₁ ≫ homOfLE ht₁₂ := Subsingleton.elim _ _
    rw [hmor, M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hcomp₂ :
      (M.map (homOfLE ht₁₂)).hom ((M.map (homOfLE ((hs'₁₂.trans hs'₂).trans hst₁))).hom α) =
        (M.map (homOfLE (hs'₂.trans (hst₁.trans ht₁₂)))).hom ((M.map (homOfLE hs'₁₂)).hom α) := by
    have hmor₁ : homOfLE ((hs'₁₂.trans hs'₂).trans hst₁) ≫ homOfLE ht₁₂ =
        homOfLE hs'₁₂ ≫ homOfLE (hs'₂.trans (hst₁.trans ht₁₂)) := Subsingleton.elim _ _
    have hmap := congrArg (fun f ↦ f.hom α)
      ((M.map_comp _ _).symm.trans ((congrArg M.map hmor₁).trans (M.map_comp _ _)))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hmap
  exact ⟨(M.map (homOfLE hs'₁₂)).hom α, hcomp₂.symm.trans ((congrArg _ hα).trans hcomp₁)⟩

/-- A class $\gamma \in M(s)$ is **born at time `s`** if $\gamma \notin \mathrm{H}^{s', s}(M)$ for
every $s' < s$. -/
def bornAt (M : T ⥤ ModuleCat.{w} k) (s : T) (γ : M.obj s) : Prop :=
  ∀ s' (hs' : s' < s), γ ∉ CategoryTheory.persistentSubmodule M hs'.le

/-- Definitional unfolding of `bornAt`. -/
theorem bornAt_def (M : T ⥤ ModuleCat.{w} k) (s : T) (γ : M.obj s) :
    bornAt M s γ ↔ ∀ s' (hs' : s' < s), γ ∉ CategoryTheory.persistentSubmodule M hs'.le :=
  Iff.rfl

/-- A class $\gamma \in M(s)$ **dies at time `t`** (for $s \le t$) if it is born at time `s`,
satisfies $i^{s, t'}(\gamma) \notin \mathrm{H}^{s', t'}(M)$ whenever $s' < s \le t' < t$, and
satisfies $i^{s, t}(\gamma) \in \mathrm{H}^{s'', t}(M)$ for some $s'' < s$. -/
def diesAt (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) (γ : M.obj s) : Prop :=
  bornAt M s γ ∧
    (∀ s' t' (hs' : s' < s) (hst' : s ≤ t') (_ : t' < t),
      (M.map (homOfLE hst')).hom γ ∉ CategoryTheory.persistentSubmodule M (hs'.le.trans hst')) ∧
    (∃ (s'' : T) (hs'' : s'' < s),
      (M.map (homOfLE hst)).hom γ ∈ CategoryTheory.persistentSubmodule M (hs''.le.trans hst))

/-- Definitional unfolding of `diesAt`. -/
theorem diesAt_def (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) (γ : M.obj s) :
    diesAt M hst γ ↔
      bornAt M s γ ∧
        (∀ s' t' (hs' : s' < s) (hst' : s ≤ t') (_ : t' < t),
          (M.map (homOfLE hst')).hom γ ∉
            CategoryTheory.persistentSubmodule M (hs'.le.trans hst')) ∧
        (∃ (s'' : T) (hs'' : s'' < s),
          (M.map (homOfLE hst)).hom γ ∈
            CategoryTheory.persistentSubmodule M (hs''.le.trans hst)) :=
  Iff.rfl

/-- Whenever `s` has a strictly smaller parameter `s' < s`, the zero class `0 : M.obj s` is not born
at `s`. -/
theorem zero_not_bornAt_of_exists_lt (M : T ⥤ ModuleCat.{w} k) {s : T} (hs : ∃ s', s' < s) :
    ¬ bornAt M s 0 := by
  obtain ⟨s', hs'⟩ := hs
  intro h0
  exact h0 s' hs' (Submodule.zero_mem _)

/-- Whenever `s` has a strictly smaller parameter `s' < s`, `{γ | bornAt M s γ}` misses `0` and is
therefore never the carrier of a `Submodule`. -/
theorem not_exists_submodule_carrier_eq_bornAt (M : T ⥤ ModuleCat.{w} k) {s : T}
    (hs : ∃ s', s' < s) :
    ¬ ∃ W : Submodule k (M.obj s), (W : Set (M.obj s)) = {γ | bornAt M s γ} := by
  rintro ⟨W, hW⟩
  have h0 : (0 : M.obj s) ∈ ({γ | bornAt M s γ} : Set (M.obj s)) := hW ▸ W.zero_mem
  exact zero_not_bornAt_of_exists_lt M hs h0

/-- For every $s \le t$, the zero class `0 : M.obj s` never satisfies `diesAt M hst 0`. -/
@[simp]
theorem zero_not_diesAt (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    ¬ diesAt M hst 0 := by
  rintro ⟨hborn, -, ⟨s'', hs'', -⟩⟩
  exact hborn s'' hs'' (Submodule.zero_mem _)

/-- For every $s \le t$, `{γ | diesAt M hst γ}` misses `0` and is therefore never the carrier of a
`Submodule`. -/
theorem not_exists_submodule_carrier_eq_diesAt (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    ¬ ∃ W : Submodule k (M.obj s), (W : Set (M.obj s)) = {γ | diesAt M hst γ} := by
  rintro ⟨W, hW⟩
  have h0 : (0 : M.obj s) ∈ ({γ | diesAt M hst γ} : Set (M.obj s)) := hW ▸ W.zero_mem
  exact zero_not_diesAt M hst h0

/-- The birth-death submodule $M^{s, t} \le M(s)$ of classes born strictly before `s`, or born at
`s` and dying at or before `t`. -/
def birthDeathSubmoduleM (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    Submodule k (M.obj s) :=
  ⨆ (s' : T) (hs' : s' < s),
    (CategoryTheory.persistentSubmodule M (hs'.le.trans hst)).comap (M.map (homOfLE hst)).hom

/-- Definitional unfolding of `birthDeathSubmoduleM`. -/
theorem birthDeathSubmoduleM_def (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    birthDeathSubmoduleM M hst =
      ⨆ (s' : T) (hs' : s' < s),
        (CategoryTheory.persistentSubmodule M (hs'.le.trans hst)).comap (M.map (homOfLE hst)).hom :=
  rfl

/-- The birth-death submodule $N^{s, t} \le M(s)$ generated by preimages of persistent image
subspaces across $s' < s \le t' < t$. -/
def birthDeathSubmoduleN (M : T ⥤ ModuleCat.{w} k) {s t : T} (_ : s ≤ t) :
    Submodule k (M.obj s) :=
  ⨆ (s' : T) (hs' : s' < s) (t' : T) (hst' : s ≤ t') (_ : t' < t),
    (CategoryTheory.persistentSubmodule M (hs'.le.trans hst')).comap (M.map (homOfLE hst')).hom

/-- Definitional unfolding of `birthDeathSubmoduleN`. -/
theorem birthDeathSubmoduleN_def (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    birthDeathSubmoduleN M hst =
      ⨆ (s' : T) (hs' : s' < s) (t' : T) (hst' : s ≤ t') (_ : t' < t),
        (CategoryTheory.persistentSubmodule M (hs'.le.trans hst')).comap
          (M.map (homOfLE hst')).hom :=
  rfl

/-- At the diagonal `t = s`, the condition `s ≤ t' < s` is vacuous, so `birthDeathSubmoduleN`
evaluates to `⊥`. -/
@[simp]
theorem birthDeathSubmoduleN_self (M : T ⥤ ModuleCat.{w} k) (s : T) :
    birthDeathSubmoduleN M (le_refl s) = ⊥ := by
  rw [birthDeathSubmoduleN_def, eq_bot_iff]
  refine iSup₂_le fun s' _ ↦ iSup₂_le fun t' hst' ↦ iSup_le fun ht's ↦ ?_
  exact False.elim ((not_lt_of_ge hst') ht's)

/-- When `s` is minimal (`∀ s', ¬ s' < s`), `birthDeathSubmoduleM M hst = ⊥`. -/
theorem birthDeathSubmoduleM_eq_bot_of_forall_not_lt (M : T ⥤ ModuleCat.{w} k) {s t : T}
    (hst : s ≤ t) (hs : ∀ s', ¬ s' < s) :
    birthDeathSubmoduleM M hst = ⊥ := by
  rw [birthDeathSubmoduleM_def, eq_bot_iff]
  exact iSup₂_le fun s' hs' ↦ False.elim (hs s' hs')

/-- Inclusion $N^{s, t} \le M^{s, t}$ for every $s \le t$. -/
theorem birthDeathSubmoduleN_le_M (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    birthDeathSubmoduleN M hst ≤ birthDeathSubmoduleM M hst := by
  rw [birthDeathSubmoduleN_def]
  refine iSup₂_le fun s' hs' ↦ iSup₂_le fun t' hst' ↦ iSup_le fun ht't ↦ ?_
  refine (comap_persistentSubmodule_mono M le_rfl hs'.le hst' ht't.le).trans ?_
  exact le_iSup₂ (f := fun (s' : T) (hs' : s' < s) ↦
    (CategoryTheory.persistentSubmodule M (hs'.le.trans hst)).comap (M.map (homOfLE hst)).hom)
    s' hs'

/-- Monotonicity of $M^{s, t}$ in the death parameter: for $s \le t_1 \le t_2$,
$M^{s, t_1} \le M^{s, t_2}$. -/
theorem birthDeathSubmoduleM_mono_right (M : T ⥤ ModuleCat.{w} k) {s t₁ t₂ : T}
    (hst₁ : s ≤ t₁) (hst₂ : s ≤ t₂) (ht₁₂ : t₁ ≤ t₂) :
    birthDeathSubmoduleM M hst₁ ≤ birthDeathSubmoduleM M hst₂ := by
  rw [birthDeathSubmoduleM_def]
  refine iSup₂_le fun s' hs' ↦ ?_
  refine (comap_persistentSubmodule_mono M le_rfl hs'.le hst₁ ht₁₂).trans ?_
  exact le_iSup₂ (f := fun (s' : T) (hs' : s' < s) ↦
    (CategoryTheory.persistentSubmodule M (hs'.le.trans hst₂)).comap (M.map (homOfLE hst₂)).hom)
    s' hs'

/-- Monotonicity of $N^{s, t}$ in the death parameter: for $s \le t_1 \le t_2$,
$N^{s, t_1} \le N^{s, t_2}$. -/
theorem birthDeathSubmoduleN_mono_right (M : T ⥤ ModuleCat.{w} k) {s t₁ t₂ : T}
    (hst₁ : s ≤ t₁) (hst₂ : s ≤ t₂) (ht₁₂ : t₁ ≤ t₂) :
    birthDeathSubmoduleN M hst₁ ≤ birthDeathSubmoduleN M hst₂ := by
  rw [birthDeathSubmoduleN_def]
  refine iSup₂_le fun s' hs' ↦ iSup₂_le fun t' hst' ↦ iSup_le fun ht't₁ ↦ ?_
  exact le_iSup₂_of_le s' hs' <| le_iSup₂_of_le t' hst' <|
    le_iSup_of_le (f := fun _ : t' < t₂ ↦
      (CategoryTheory.persistentSubmodule M (hs'.le.trans hst')).comap (M.map (homOfLE hst')).hom)
      (ht't₁.trans_le ht₁₂) le_rfl

/-- The persistent subquotient $P^{s, t} = M^{s, t} / N^{s, t}$ of classes born at time `s` and
dying at finite time `t` ($s \le t$). -/
def persistentSubquotient (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) : Type w :=
  birthDeathSubmoduleM M hst ⧸
    (birthDeathSubmoduleN M hst).comap (birthDeathSubmoduleM M hst).subtype

instance instAddCommGroupPersistentSubquotient (M : T ⥤ ModuleCat.{w} k) {s t : T}
    (hst : s ≤ t) : AddCommGroup (persistentSubquotient M hst) :=
  Submodule.Quotient.addCommGroup _

instance instModulePersistentSubquotient (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t) :
    Module k (persistentSubquotient M hst) :=
  Submodule.Quotient.module _

/-- The persistent subquotient $P^{s, \infty} = M(s) / \sum_{s \le t} M^{s, t}$ of classes born at
time `s` that never die. -/
def persistentSubquotientInf (M : T ⥤ ModuleCat.{w} k) (s : T) : Type w :=
  M.obj s ⧸ (⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst)

instance instAddCommGroupPersistentSubquotientInf (M : T ⥤ ModuleCat.{w} k) (s : T) :
    AddCommGroup (persistentSubquotientInf M s) :=
  Submodule.Quotient.addCommGroup _

instance instModulePersistentSubquotientInf (M : T ⥤ ModuleCat.{w} k) (s : T) :
    Module k (persistentSubquotientInf M s) :=
  Submodule.Quotient.module _

/-- Persistent multiplicity $\mu^{s, t}(M)$ for $s \in T$ and $t \in T \cup \{\infty\}$
(`WithTop T`): $\mathrm{finrank}_k P^{s, t}$ when $t = \uparrow t_0$ with $s \le t_0$, `0` when
$\neg (s \le t_0)$, and $\mathrm{finrank}_k P^{s, \infty}$ when $t = \top$. -/
noncomputable def persistentMultiplicity (M : T ⥤ ModuleCat.{w} k) (s : T) (t : WithTop T) : ℕ :=
  t.recTopCoe (Module.finrank k (persistentSubquotientInf M s)) fun t₀ ↦ by
    classical
    exact if hst : s ≤ t₀ then Module.finrank k (persistentSubquotient M hst) else 0

/-- Definitional unfolding of `persistentMultiplicity` at `⊤`. -/
@[simp]
theorem persistentMultiplicity_top (M : T ⥤ ModuleCat.{w} k) (s : T) :
    persistentMultiplicity M s ⊤ = Module.finrank k (persistentSubquotientInf M s) :=
  rfl

/-- Evaluation of `persistentMultiplicity` at a finite endpoint `(t₀ : WithTop T)` when
`s ≤ t₀`. -/
@[simp]
theorem persistentMultiplicity_coe_of_le (M : T ⥤ ModuleCat.{w} k) {s t₀ : T} (hst : s ≤ t₀) :
    persistentMultiplicity M s (t₀ : WithTop T) =
      Module.finrank k (persistentSubquotient M hst) := by
  classical
  simp [persistentMultiplicity, hst]

/-- Evaluation of `persistentMultiplicity` at `(t₀ : WithTop T)` when `¬ s ≤ t₀`. -/
theorem persistentMultiplicity_coe_of_not_le (M : T ⥤ ModuleCat.{w} k) {s t₀ : T}
    (hst : ¬ s ≤ t₀) :
    persistentMultiplicity M s (t₀ : WithTop T) = 0 := by
  classical
  simp [persistentMultiplicity, hst]

/-- Evaluation of `persistentMultiplicity` at `(t₀ : WithTop T)` when `t₀ < s`. -/
@[simp]
theorem persistentMultiplicity_coe_of_lt (M : T ⥤ ModuleCat.{w} k) {s t₀ : T} (ht : t₀ < s) :
    persistentMultiplicity M s (t₀ : WithTop T) = 0 :=
  persistentMultiplicity_coe_of_not_le M (not_le_of_gt ht)

/-- The persistent barcode $\mathcal{B}(M) = \{(s, t, \mu^{s, t}(M)) \mid \mu^{s, t}(M) > 0\}$
associated to a persistence module `M`. -/
def persistentBarcode (M : T ⥤ ModuleCat.{w} k) : Set (T × WithTop T × ℕ) :=
  {b | b.2.2 = persistentMultiplicity M b.1 b.2.1 ∧ 0 < b.2.2}

/-- Definitional unfolding of `persistentBarcode`. -/
theorem persistentBarcode_def (M : T ⥤ ModuleCat.{w} k) :
    persistentBarcode M = {b | b.2.2 = persistentMultiplicity M b.1 b.2.1 ∧ 0 < b.2.2} :=
  rfl

/-- Membership characterization for `persistentBarcode`. -/
@[simp, grind =]
theorem mem_persistentBarcode_iff {M : T ⥤ ModuleCat.{w} k} {b : T × WithTop T × ℕ} :
    b ∈ persistentBarcode M ↔ b.2.2 = persistentMultiplicity M b.1 b.2.1 ∧ 0 < b.2.2 :=
  Iff.rfl

/-- When the supremum $\sum_{s \le t} M^{s, t}$ vanishes, the infinite-death multiplicity
$\mu^{s, \infty}(M)$ equals $\mathrm{finrank}_k M(s)$. -/
theorem persistentMultiplicityInf_eq_finrank_of_sup_eq_bot {M : T ⥤ ModuleCat.{w} k} {s : T}
    (h : (⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst) = ⊥) :
    persistentMultiplicity M s ⊤ = Module.finrank k (M.obj s) := by
  rw [persistentMultiplicity_top]
  exact LinearEquiv.finrank_eq
    (Submodule.quotEquivOfEqBot (⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst) h)

end PreorderRing

section LinearOrderRing

variable {T : Type u} [LinearOrder T] {k : Type v} [Ring k]

/-- Over a linearly ordered index set `T`, whenever `∃ s', s' < s`, the increasing supremum of
persistent image subspaces $\mathrm{H}^{s', t}(M)$ over $s' < s$ has underlying carrier equal to the
set-theoretic union $\bigcup_{s' < s} \mathrm{H}^{s', t}(M)$. -/
theorem coe_iSup_lt_persistentSubmodule_eq_iUnion (M : T ⥤ ModuleCat.{w} k) {s t : T}
    (hst : s ≤ t) (hs : ∃ s', s' < s) :
    ((⨆ (s' : T) (hs' : s' < s), CategoryTheory.persistentSubmodule M (hs'.le.trans hst) :
        Submodule k (M.obj t)) : Set (M.obj t)) =
      ⋃ (s' : T) (hs' : s' < s),
        (CategoryTheory.persistentSubmodule M (hs'.le.trans hst) : Set (M.obj t)) := by
  obtain ⟨s₀, hs₀⟩ := hs
  let idx := {s' : T // s' < s}
  have : Nonempty idx := ⟨⟨s₀, hs₀⟩⟩
  let F : idx → Submodule k (M.obj t) := fun i ↦
    CategoryTheory.persistentSubmodule M (i.2.le.trans hst)
  have hdir : Directed (· ≤ ·) F := fun i j ↦
    ⟨⟨max i.1 j.1, max_lt i.2 j.2⟩,
      CategoryTheory.persistentSubmodule_mono_left M (le_max_left _ _) _,
      CategoryTheory.persistentSubmodule_mono_left M (le_max_right _ _) _⟩
  have hsup : (⨆ (s' : T) (hs' : s' < s),
      CategoryTheory.persistentSubmodule M (hs'.le.trans hst)) = ⨆ i : idx, F i := by
    simp [idx, F, iSup_subtype]
  rw [hsup, Submodule.coe_iSup_of_directed F hdir]
  ext x
  simp [idx, F]

/-- Over a linearly ordered index set `T`, whenever `∃ s', s' < s`, the carrier of
`birthDeathSubmoduleM M hst` coincides with the literal set union
$\bigcup_{s' < s} (i^{s, t})^{-1}(\mathrm{H}^{s', t}(M))$. -/
theorem coe_birthDeathSubmoduleM_eq_iUnion (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t)
    (hs : ∃ s', s' < s) :
    (birthDeathSubmoduleM M hst : Set (M.obj s)) =
      ⋃ (s' : T) (hs' : s' < s),
        (M.map (homOfLE hst)).hom ⁻¹'
          (CategoryTheory.persistentSubmodule M (hs'.le.trans hst) : Set (M.obj t)) := by
  obtain ⟨s₀, hs₀⟩ := hs
  let idx := {s' : T // s' < s}
  have : Nonempty idx := ⟨⟨s₀, hs₀⟩⟩
  let F : idx → Submodule k (M.obj s) := fun i ↦
    (CategoryTheory.persistentSubmodule M (i.2.le.trans hst)).comap (M.map (homOfLE hst)).hom
  have hdir : Directed (· ≤ ·) F := fun i j ↦
    ⟨⟨max i.1 j.1, max_lt i.2 j.2⟩,
      comap_persistentSubmodule_mono M (le_max_left _ _) (max_lt i.2 j.2).le hst le_rfl,
      comap_persistentSubmodule_mono M (le_max_right _ _) (max_lt i.2 j.2).le hst le_rfl⟩
  have hsup : birthDeathSubmoduleM M hst = ⨆ i : idx, F i := by
    simp [birthDeathSubmoduleM_def, idx, F, iSup_subtype]
  rw [hsup, Submodule.coe_iSup_of_directed F hdir]
  ext x
  simp [idx, F]

/-- Membership characterization for `birthDeathSubmoduleM` over a linear order when `∃ s', s' < s`.
-/
theorem mem_birthDeathSubmoduleM_iff_of_exists_lt {M : T ⥤ ModuleCat.{w} k} {s t : T}
    (hst : s ≤ t) (hs : ∃ s', s' < s) {γ : M.obj s} :
    γ ∈ birthDeathSubmoduleM M hst ↔
      ∃ (s' : T) (hs' : s' < s),
        (M.map (homOfLE hst)).hom γ ∈ CategoryTheory.persistentSubmodule M (hs'.le.trans hst) := by
  rw [← SetLike.mem_coe, coe_birthDeathSubmoduleM_eq_iUnion M hst hs]
  simp

/-- Over a linearly ordered index set `T`, whenever `(∃ s', s' < s)` and `s < t`, the carrier of
`birthDeathSubmoduleN M hst` coincides with the literal set union
$\bigcup_{s' < s \le t' < t} (i^{s, t'})^{-1}(\mathrm{H}^{s', t'}(M))$. -/
theorem coe_birthDeathSubmoduleN_eq_iUnion (M : T ⥤ ModuleCat.{w} k) {s t : T} (hst : s ≤ t)
    (hs : ∃ s', s' < s) (hst_lt : s < t) :
    (birthDeathSubmoduleN M hst : Set (M.obj s)) =
      ⋃ (s' : T) (hs' : s' < s) (t' : T) (hst' : s ≤ t') (_ : t' < t),
        (M.map (homOfLE hst')).hom ⁻¹'
          (CategoryTheory.persistentSubmodule M (hs'.le.trans hst') : Set (M.obj t')) := by
  obtain ⟨s₀, hs₀⟩ := hs
  let idx := {p : T × T // p.1 < s ∧ s ≤ p.2 ∧ p.2 < t}
  have : Nonempty idx := ⟨⟨(s₀, s), hs₀, le_rfl, hst_lt⟩⟩
  let F : idx → Submodule k (M.obj s) := fun p ↦
    (CategoryTheory.persistentSubmodule M (p.2.1.le.trans p.2.2.1)).comap
      (M.map (homOfLE p.2.2.1)).hom
  have hdir : Directed (· ≤ ·) F := fun p q ↦ by
    refine ⟨⟨(max p.1.1 q.1.1, max p.1.2 q.1.2),
      max_lt p.2.1 q.2.1, le_max_of_le_left p.2.2.1, max_lt p.2.2.2 q.2.2.2⟩,
      comap_persistentSubmodule_mono M (le_max_left _ _) (max_lt p.2.1 q.2.1).le
        p.2.2.1 (le_max_left _ _),
      comap_persistentSubmodule_mono M (le_max_right _ _) (max_lt p.2.1 q.2.1).le
        q.2.2.1 (le_max_right _ _)⟩
  have hsup : birthDeathSubmoduleN M hst = ⨆ p : idx, F p := by
    apply le_antisymm
    · rw [birthDeathSubmoduleN_def]
      refine iSup₂_le fun s' hs' ↦ iSup₂_le fun t' hst' ↦ iSup_le fun ht't ↦ ?_
      exact le_iSup F ⟨(s', t'), hs', hst', ht't⟩
    · refine iSup_le fun ⟨⟨s', t'⟩, hs', hst', ht't⟩ ↦ ?_
      rw [birthDeathSubmoduleN_def]
      exact le_iSup₂_of_le s' hs' <| le_iSup₂_of_le t' hst' <|
        le_iSup_of_le (f := fun _ : t' < t ↦
          (CategoryTheory.persistentSubmodule M (hs'.le.trans hst')).comap
            (M.map (homOfLE hst')).hom) ht't le_rfl
  rw [hsup, Submodule.coe_iSup_of_directed F hdir]
  ext x
  simp only [Set.mem_iUnion, Subtype.exists, Prod.exists, idx, F, SetLike.mem_coe,
    Submodule.mem_comap, Set.mem_preimage]
  constructor
  · rintro ⟨s', t', ⟨hs', hst', ht't⟩, hx⟩
    exact ⟨s', hs', t', hst', ht't, hx⟩
  · rintro ⟨s', hs', t', hst', ht't, hx⟩
    exact ⟨s', t', ⟨hs', hst', ht't⟩, hx⟩

/-- Over a linearly ordered index set `T`, the carrier of $\sum_{s \le t} M^{s, t}$ coincides
unconditionally with the set union $\bigcup_{s \le t} M^{s, t}$. -/
theorem coe_iSup_birthDeathSubmoduleM_eq_iUnion (M : T ⥤ ModuleCat.{w} k) (s : T) :
    ((⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst : Submodule k (M.obj s)) :
        Set (M.obj s)) =
      ⋃ (t : T) (hst : s ≤ t), (birthDeathSubmoduleM M hst : Set (M.obj s)) := by
  let idx := {t : T // s ≤ t}
  have : Nonempty idx := ⟨⟨s, le_rfl⟩⟩
  let F : idx → Submodule k (M.obj s) := fun t ↦ birthDeathSubmoduleM M t.2
  have hdir : Directed (· ≤ ·) F := fun t₁ t₂ ↦
    ⟨⟨max t₁.1 t₂.1, le_max_of_le_left t₁.2⟩,
      birthDeathSubmoduleM_mono_right M t₁.2 (le_max_of_le_left t₁.2) (le_max_left _ _),
      birthDeathSubmoduleM_mono_right M t₂.2 (le_max_of_le_left t₁.2) (le_max_right _ _)⟩
  have hsup : (⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst) = ⨆ t : idx, F t := by
    simp [idx, F, iSup_subtype]
  rw [hsup, Submodule.coe_iSup_of_directed F hdir]
  ext x
  simp [idx, F]

/-- Over a linearly ordered index set `T`, for $s < t$, a class $\gamma \in M(s)$ satisfies
`diesAt M hst γ` if and only if it is born at `s`, belongs to `birthDeathSubmoduleM M hst`, and
does not belong to `birthDeathSubmoduleN M hst`. -/
theorem diesAt_iff_bornAt_and_mem_M_notMem_N {M : T ⥤ ModuleCat.{w} k} {s t : T}
    (hst : s ≤ t) (hst_lt : s < t) {γ : M.obj s} :
    diesAt M hst γ ↔
      bornAt M s γ ∧ γ ∈ birthDeathSubmoduleM M hst ∧ γ ∉ birthDeathSubmoduleN M hst := by
  constructor
  · rintro ⟨hborn, hnot, ⟨s'', hs'', hmem⟩⟩
    have hs : ∃ s', s' < s := ⟨s'', hs''⟩
    refine ⟨hborn, (mem_birthDeathSubmoduleM_iff_of_exists_lt hst hs).mpr ⟨s'', hs'', hmem⟩, ?_⟩
    intro hN
    rw [← SetLike.mem_coe, coe_birthDeathSubmoduleN_eq_iUnion M hst hs hst_lt] at hN
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at hN
    obtain ⟨s', hs', t', hst', ht't, hγ⟩ := hN
    exact hnot s' t' hs' hst' ht't hγ
  · rintro ⟨hborn, hM, hN⟩
    have hs : ∃ s', s' < s := by
      by_contra hmin
      have hmin' : ∀ s', ¬ s' < s := fun s' hs' ↦ hmin ⟨s', hs'⟩
      rw [birthDeathSubmoduleM_eq_bot_of_forall_not_lt M hst hmin', Submodule.mem_bot] at hM
      exact hN (hM ▸ Submodule.zero_mem _)
    obtain ⟨s'', hs'', hmem⟩ := (mem_birthDeathSubmoduleM_iff_of_exists_lt hst hs).mp hM
    refine ⟨hborn, fun s' t' hs' hst' ht't hγ ↦ hN ?_, ⟨s'', hs'', hmem⟩⟩
    rw [birthDeathSubmoduleN_def]
    exact Submodule.mem_iSup_of_mem s' <| Submodule.mem_iSup_of_mem hs' <|
      Submodule.mem_iSup_of_mem t' <| Submodule.mem_iSup_of_mem hst' <|
        Submodule.mem_iSup_of_mem ht't hγ

end LinearOrderRing

section DivisionRing

variable {T : Type u} [Preorder T] {k : Type v} [DivisionRing k]

instance instFiniteDimensionalPersistentSubquotient (M : T ⥤ ModuleCat.{w} k) {s t : T}
    (hst : s ≤ t) [FiniteDimensional k (M.obj s)] :
    FiniteDimensional k (persistentSubquotient M hst) :=
  Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)

instance instFiniteDimensionalPersistentSubquotientInf (M : T ⥤ ModuleCat.{w} k) (s : T)
    [FiniteDimensional k (M.obj s)] :
    FiniteDimensional k (persistentSubquotientInf M s) :=
  Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-- When $M(s)$ is finite-dimensional over a division ring `k` and there is a witness
$\gamma \in M^{s, t} \setminus N^{s, t}$, the finite-death persistent multiplicity
$\mu^{s, t}(M)$ is strictly positive. -/
theorem persistentMultiplicity_pos_of_mem_notMem {M : T ⥤ ModuleCat.{w} k} {s t : T}
    [FiniteDimensional k (M.obj s)] (hst : s ≤ t) {γ : M.obj s}
    (hM : γ ∈ birthDeathSubmoduleM M hst) (hN : γ ∉ birthDeathSubmoduleN M hst) :
    0 < persistentMultiplicity M s (t : WithTop T) := by
  rw [persistentMultiplicity_coe_of_le M hst]
  have hne : (Submodule.Quotient.mk ⟨γ, hM⟩ : persistentSubquotient M hst) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hN
  have : Nontrivial (persistentSubquotient M hst) := ⟨_, 0, hne⟩
  exact Module.finrank_pos

/-- When $M(s)$ is finite-dimensional over a division ring `k` and there is a witness
$\gamma \in M(s)$ outside $\sum_{s \le t} M^{s, t}$, the infinite-death persistent multiplicity
$\mu^{s, \infty}(M)$ is strictly positive. -/
theorem persistentMultiplicityInf_pos_of_notMem {M : T ⥤ ModuleCat.{w} k} {s : T}
    [FiniteDimensional k (M.obj s)] {γ : M.obj s}
    (h : γ ∉ ⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst) :
    0 < persistentMultiplicity M s ⊤ := by
  rw [persistentMultiplicity_top]
  have hne : (Submodule.Quotient.mk γ : persistentSubquotientInf M s) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact h
  have : Nontrivial (persistentSubquotientInf M s) := ⟨_, 0, hne⟩
  exact Module.finrank_pos

/-- When $M^{s, t} \le N^{s, t}$ for $s \le t$, the persistent subquotient $P^{s, t}$ is trivial
and the persistent multiplicity $\mu^{s, t}(M)$ equals `0`. -/
theorem persistentMultiplicity_eq_zero_of_M_le_N {M : T ⥤ ModuleCat.{w} k} {s t : T}
    (hst : s ≤ t) (h : birthDeathSubmoduleM M hst ≤ birthDeathSubmoduleN M hst) :
    persistentMultiplicity M s (t : WithTop T) = 0 := by
  rw [persistentMultiplicity_coe_of_le M hst]
  have htop : (birthDeathSubmoduleN M hst).comap (birthDeathSubmoduleM M hst).subtype = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact h x.2
  have : Subsingleton (persistentSubquotient M hst) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact Module.finrank_zero_of_subsingleton

/-- When $M(s)$ is subsingleton, $\mu^{s, t}(M) = 0$ for every $t \in T \cup \{\infty\}$. -/
theorem persistentMultiplicity_eq_zero_of_subsingleton (M : T ⥤ ModuleCat.{w} k) (s : T)
    [Subsingleton (M.obj s)] (t : WithTop T) :
    persistentMultiplicity M s t = 0 := by
  induction t using WithTop.recTopCoe with
  | top =>
    rw [persistentMultiplicity_top]
    have : Subsingleton (persistentSubquotientInf M s) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
        congrArg Submodule.Quotient.mk (Subsingleton.elim x y)⟩
    exact Module.finrank_zero_of_subsingleton
  | coe t₀ =>
    by_cases hst : s ≤ t₀
    · rw [persistentMultiplicity_coe_of_le M hst]
      have : Subsingleton (persistentSubquotient M hst) :=
        ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
          congrArg Submodule.Quotient.mk (Subsingleton.elim x y)⟩
      exact Module.finrank_zero_of_subsingleton
    · exact persistentMultiplicity_coe_of_not_le M hst

end DivisionRing

end PersistentMultiplicityAndBarcodes

/-! ### 3. Simplicial-set homology persistence bridge and finite-dimensionality -/

section SSetPersistenceBridge

/-- The degree-`p` simplicial-set homology persistence module over `k` associated to a filtration
`F : T ⥤ SSet.{w}` of simplicial sets. -/
noncomputable def sSetPersistenceModule {T : Type*} [Preorder T] (F : T ⥤ SSet.{w})
    (k : Type w) [Ring k] (p : ℕ) : T ⥤ ModuleCat.{w} k :=
  F ⋙ SSet.homologyFunctor (ModuleCat.of k k) p

/-- Object evaluation of `sSetPersistenceModule`. -/
@[simp]
theorem sSetPersistenceModule_obj {T : Type*} [Preorder T] (F : T ⥤ SSet.{w})
    (k : Type w) [Ring k] (p : ℕ) (t : T) :
    (sSetPersistenceModule F k p).obj t = SSet.homology (F.obj t) (ModuleCat.of k k) p :=
  rfl

/-- Morphism evaluation of `sSetPersistenceModule`. -/
@[simp]
theorem sSetPersistenceModule_map {T : Type*} [Preorder T] (F : T ⥤ SSet.{w})
    (k : Type w) [Ring k] (p : ℕ) {s t : T} (f : s ⟶ t) :
    (sSetPersistenceModule F k p).map f = SSet.homologyMap (F.map f) (ModuleCat.of k k) p :=
  rfl

/-- When a simplicial set `X` has finitely many `n`-simplices in every degree `n`, its `p`-th
simplicial homology over any division ring `k` is finite-dimensional. -/
theorem finiteDimensional_sSet_homology (X : SSet.{w}) [∀ n, Finite (X _⦋n⦌)]
    (k : Type w) [DivisionRing k] (p : ℕ) :
    FiniteDimensional k ↥(X.homology (ModuleCat.of k k) p) := by
  let R : ModuleCat.{w} k := ModuleCat.of k k
  let S := (X.chainComplex R).sc p
  have hXp : FiniteDimensional k ↥((X.chainComplex R).X p) :=
    Module.Finite.equiv (X.chainsLinearEquivFinsupp k p).symm
  have hX₂ : FiniteDimensional k S.X₂ := hXp
  have hH : FiniteDimensional k S.moduleCatLeftHomologyData.H :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact Module.Finite.equiv S.moduleCatHomologyIso.symm.toLinearEquiv

/-- Degreewise finite-dimensionality of `(sSetPersistenceModule F k p).obj t` when `F.obj t` is
levelwise finite. -/
theorem finiteDimensional_sSetPersistenceModule_obj {T : Type*} [Preorder T] (F : T ⥤ SSet.{w})
    (k : Type w) [DivisionRing k] (p : ℕ) (t : T) [∀ n, Finite ((F.obj t) _⦋n⦌)] :
    FiniteDimensional k ((sSetPersistenceModule F k p).obj t) :=
  finiteDimensional_sSet_homology (F.obj t) k p

end SSetPersistenceBridge

/-! ### 4. Octahedron order-complex example and nerve cone-vanishing theorem -/

section OctahedronAndConeVanishing

/-- The 6-element three-tier poset with Hasse diagram `{4, 5} < {2, 3} < {0, 1}` (corresponding to
1-indexed elements `5, 6 < 3, 4 < 1, 2`), whose order complex triangulates a 2-sphere as an
octahedron. -/
structure OctahedronPoset where
  /-- Underlying vertex index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

namespace OctahedronPoset

/-- Equivalence between `OctahedronPoset` and `Fin 6`. -/
def equivFin6 : OctahedronPoset ≃ Fin 6 where
  toFun x := x.val
  invFun i := ⟨i⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance instFintype : Fintype OctahedronPoset :=
  Fintype.ofEquiv (Fin 6) equivFin6.symm

/-- Tier index `0, 1, 2` of an element of `OctahedronPoset`, grouping `{0, 1}`, `{2, 3}`, and
`{4, 5}`. -/
def tier (x : OctahedronPoset) : Fin 3 :=
  ⟨x.val.val / 2, by omega⟩

instance instPartialOrder : PartialOrder OctahedronPoset where
  le x y := x = y ∨ y.val.val / 2 < x.val.val / 2
  lt x y := y.val.val / 2 < x.val.val / 2
  le_refl _ := by exact Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (lt_trans hyz hxy)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact False.elim (lt_asymm hxy hyx)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact lt_irrefl _ h
      · exact lt_asymm h h'
    · rintro ⟨ rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h

instance instDecidableLE : DecidableRel ((· ≤ ·) : OctahedronPoset → OctahedronPoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y.val.val / 2 < x.val.val / 2))

instance instDecidableLT : DecidableRel ((· < ·) : OctahedronPoset → OctahedronPoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (y.val.val / 2 < x.val.val / 2))

/-- Two distinct vertices of `OctahedronPoset` are comparable if and only if they lie in distinct
tiers. -/
theorem comparable_iff_tier_ne {x y : OctahedronPoset} (hxy : x ≠ y) :
    (x ≤ y ∨ y ≤ x) ↔ x.tier ≠ y.tier := by
  change ((x = y ∨ y.val.val / 2 < x.val.val / 2) ∨ (y = x ∨ x.val.val / 2 < y.val.val / 2)) ↔
    (⟨x.val.val / 2, _⟩ : Fin 3) ≠ ⟨y.val.val / 2, _⟩
  simp only [hxy, hxy.symm, false_or, ne_eq, Fin.ext_iff]
  omega

/-- A finite subset of `OctahedronPoset` is a face of its order complex if and only if it is
nonempty and has at most one vertex in each of the three tiers. -/
theorem mem_orderComplex_iff_injOn_tier {σ : Finset OctahedronPoset} :
    σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset ↔
      σ.Nonempty ∧ Set.InjOn tier (σ : Set OctahedronPoset) := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy htier ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · by_contra hne
    exact (comparable_iff_tier_ne hne).mp (h x hx y hy) htier
  · by_cases hxy : x = y
    · exact Or.inl (le_of_eq hxy)
    · exact (comparable_iff_tier_ne hxy).mpr fun htier ↦ hxy (h hx hy htier)

private def cellFinset (p : ℕ) : Finset (Finset OctahedronPoset) :=
  Finset.univ.filter fun σ ↦
    σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x) ∧ σ.card = p + 1

private def cellEquivCellFinset (p : ℕ) :
    SimplicialCell (TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset) p ≃
      cellFinset p where
  toFun c := ⟨c.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'.mp c.1.2).1,
    (TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'.mp c.1.2).2, c.2⟩⟩
  invFun σ := ⟨⟨σ.1, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'.mpr
    ⟨(Finset.mem_filter.mp σ.2).2.1, (Finset.mem_filter.mp σ.2).2.2.1⟩⟩,
    (Finset.mem_filter.mp σ.2).2.2.2⟩
  left_inv _ := AbstractSimplicialComplex.RealizationCell.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The order complex of `OctahedronPoset` has exactly `6` vertices (`0`-cells). -/
theorem card_simplicialCell_orderComplex_octahedron_zero :
    Nat.card (SimplicialCell
      (TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset) 0) = 6 := by
  rw [Nat.card_congr (cellEquivCellFinset 0), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- The order complex of `OctahedronPoset` has exactly `12` edges (`1`-cells). -/
theorem card_simplicialCell_orderComplex_octahedron_one :
    Nat.card (SimplicialCell
      (TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset) 1) = 12 := by
  rw [Nat.card_congr (cellEquivCellFinset 1), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- The order complex of `OctahedronPoset` has exactly `8` triangles (`2`-cells). -/
theorem card_simplicialCell_orderComplex_octahedron_two :
    Nat.card (SimplicialCell
      (TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset) 2) = 8 := by
  rw [Nat.card_congr (cellEquivCellFinset 2), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- Every chain in `OctahedronPoset` has cardinality at most `3`, so its order complex has no
`(p + 3)`-cells (in particular, no `3`-cells). -/
theorem isEmpty_simplicialCell_orderComplex_octahedron_add_three (p : ℕ) :
    IsEmpty (SimplicialCell
      (TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset) (p + 3)) := by
  refine ⟨fun c ↦ ?_⟩
  have hinj : Set.InjOn tier (c.1.1 : Set OctahedronPoset) :=
    (mem_orderComplex_iff_injOn_tier.mp c.1.2).2
  have hcard : c.1.1.card ≤ 3 := by
    calc c.1.1.card = (c.1.1.image tier).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := Fintype.card_fin 3
  have hc := c.2
  omega

/-- Every `2`-cell of the order complex of `OctahedronPoset` is a maximal face (facet). -/
theorem maximal_of_simplicialCell_orderComplex_octahedron_two
    (c : SimplicialCell (TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset) 2)
    {τ : Finset OctahedronPoset}
    (hτ : τ ∈ TauCeti.AbstractSimplicialComplex.orderComplex OctahedronPoset)
    (hcτ : c.1.1 ⊆ τ) : τ = c.1.1 := by
  have hinj : Set.InjOn tier (τ : Set OctahedronPoset) :=
    (mem_orderComplex_iff_injOn_tier.mp hτ).2
  have hcard : τ.card ≤ 3 := by
    calc τ.card = (τ.image tier).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := Fintype.card_fin 3
  exact (Finset.eq_of_subset_of_card_le hcτ (hcard.trans_eq c.2.symm)).symm

end OctahedronPoset

/-! #### Nerve contractibility and persistent barcode vanishing for coned poset filtrations -/

/-- When a preordered type `Q` has a greatest element `q₀` (`∀ x, x ≤ q₀`), the identity morphism
of `CategoryTheory.nerve Q` is simplicially homotopic to the constant map at `q₀`. -/
@[no_expose]
noncomputable def nerveHomotopyIdConstOfGreatest {Q : Type w} [Preorder Q] (q₀ : Q)
    (hq₀ : ∀ x : Q, x ≤ q₀) :
    SSet.Homotopy (𝟙 (CategoryTheory.nerve Q))
      (SSet.const (CategoryTheory.nerveEquiv.symm q₀)) := by
  let NQ : SSet.{w} := CategoryTheory.nerve Q
  let cyl : SSet.{w} := NQ ⊗ Δ[1]
  let g : cyl _⦋0⦌ → Q := fun u ↦
    if SSet.stdSimplex.obj₀Equiv u.2 = 0 then CategoryTheory.nerveEquiv u.1 else q₀
  have hg : ∀ ⦃u v : cyl _⦋0⦌⦄, cyl.Edge u v → g u ≤ g v := by
    intro u v e
    dsimp only [g]
    split_ifs with hu hv hv
    · let e₁ : NQ.Edge u.1 v.1 := e.map (CartesianMonoidalCategory.fst NQ Δ[1])
      exact CategoryTheory.nerve.le_of_edge (𝟙 (CategoryTheory.nerve Q)) e₁
    · exact hq₀ _
    · let e₂ : (Δ[1] : SSet.{w}).Edge u.2 v.2 := e.map (CartesianMonoidalCategory.snd NQ Δ[1])
      have hle : SSet.stdSimplex.obj₀Equiv u.2 ≤ SSet.stdSimplex.obj₀Equiv v.2 := by
        rw [← SSet.stdSimplex.nonempty_edge_iff.{w}]
        refine ⟨?_⟩
        simpa only [Equiv.symm_apply_apply] using e₂
      exact False.elim (hu (Fin.le_zero_iff.mp (hv ▸ hle)))
    · exact le_rfl
  refine
    { h := CategoryTheory.nerve.homOfVertex g hg
      h₀ := ?_
      h₁ := ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  · refine CategoryTheory.nerve.hom_ext_of_preorder fun x ↦ ?_
    rw [SSet.comp_app, CategoryTheory.comp_apply, CategoryTheory.nerve.nerveEquiv_homOfVertex_app]
    rfl
  · refine CategoryTheory.nerve.hom_ext_of_preorder fun x ↦ ?_
    rw [SSet.comp_app, CategoryTheory.comp_apply, CategoryTheory.nerve.nerveEquiv_homOfVertex_app]
    rfl

/-- A preordered type `Q` with a greatest element `q₀` has a connected nerve. -/
theorem isConnected_nerve_of_greatest {Q : Type w} [Preorder Q] (q₀ : Q)
    (hq₀ : ∀ x : Q, x ≤ q₀) : SSet.IsConnected (CategoryTheory.nerve Q) where
  nonempty := ⟨CategoryTheory.nerveEquiv.symm q₀⟩
  allEq := SSet.π₀.rec fun x ↦ SSet.π₀.rec fun y ↦ by
    have key : ∀ z : (CategoryTheory.nerve Q : SSet.{w}) _⦋0⦌,
        SSet.π₀.mk (X := CategoryTheory.nerve Q) z =
          SSet.π₀.mk (X := CategoryTheory.nerve Q) (CategoryTheory.nerveEquiv.symm q₀) := fun z ↦ by
      have hz : z = CategoryTheory.nerveEquiv.symm (CategoryTheory.nerveEquiv z) :=
        (CategoryTheory.nerveEquiv.symm_apply_apply z).symm
      rw [hz]
      exact SSet.π₀.sound (CategoryTheory.nerve.edgeMk (homOfLE (hq₀ _)))
    exact (key x).trans (key y).symm

/-- For any preordered type `Q` with a greatest element `q₀`, any ring `k`, and any positive degree
`p ≥ 1`, the `p`-th simplicial homology `SSet.homology (nerve Q) (ModuleCat.of k k) p` is
subsingleton. -/
theorem subsingleton_nerve_homology_of_greatest {Q : Type w} [Preorder Q] (q₀ : Q)
    (hq₀ : ∀ x : Q, x ≤ q₀) (k : Type w) [Ring k] {p : ℕ} (hp : 1 ≤ p) :
    Subsingleton ↥(SSet.homology (CategoryTheory.nerve Q) (ModuleCat.of k k) p) := by
  let R : ModuleCat.{w} k := ModuleCat.of k k
  let NQ : SSet.{w} := CategoryTheory.nerve Q
  let H := nerveHomotopyIdConstOfGreatest q₀ hq₀
  let toPt : NQ ⟶ (Δ[0] : SSet.{w}) := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let fromPt : (Δ[0] : SSet.{w}) ⟶ NQ := SSet.const (CategoryTheory.nerveEquiv.symm q₀)
  have hfac : toPt ≫ fromPt = SSet.const (CategoryTheory.nerveEquiv.symm q₀) := rfl
  have hzPt : IsZero (SSet.homology (Δ[0] : SSet.{w}) R p) :=
    SSet.isZero_homology_of_hasDimensionLT (Δ[0] : SSet.{w}) R p 1 hp
  let Hmod : ModuleCat.{w} k := SSet.homology NQ R p
  have hid : (𝟙 Hmod : Hmod ⟶ Hmod) = 0 := by
    change 𝟙 (SSet.homology NQ R p) = 0
    rw [← SSet.homologyMap_id, H.congr_homologyMap R p, ← hfac, SSet.homologyMap_comp,
      hzPt.eq_of_tgt (SSet.homologyMap toPt R p) 0, Limits.zero_comp]
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = ModuleCat.Hom.hom (𝟙 Hmod) x := rfl
  have hy : y = ModuleCat.Hom.hom (𝟙 Hmod) y := rfl
  rw [hx, hy, hid]
  rfl

/-- A monotone family of subposets `S : T → Set P` of a poset `P` assembled as a functor
`T ⥤ PartOrd`. -/
def subposetFiltrationFunctor {T : Type*} [Preorder T] {P : Type w} [PartialOrder P]
    (S : T → Set P) (hS : Monotone S) : T ⥤ PartOrd.{w} where
  obj t := PartOrd.of ↥(S t)
  map h := PartOrd.ofHom ⟨Set.inclusion (hS (leOfHom h)), fun _ _ hxy ↦ hxy⟩

/-- The degree-`p` simplicial-set homology persistence module of the nerves of a monotone family of
subposets `S : T → Set P`. -/
noncomputable def subposetNervePersistenceModule {T : Type*} [Preorder T] {P : Type w}
    [PartialOrder P] (S : T → Set P) (hS : Monotone S) (k : Type w) [Ring k] (p : ℕ) :
    T ⥤ ModuleCat.{w} k :=
  sSetPersistenceModule (subposetFiltrationFunctor S hS ⋙ PartOrd.nerveFunctor) k p

/-- For any poset filtration `F : T ⥤ PartOrd` in which `F.obj s` has a greatest element, every
higher-degree (`p ≥ 1`) persistent multiplicity vanishes for all endpoints `t : WithTop T`. -/
theorem persistentMultiplicity_nerve_eq_zero_of_pos {T : Type*} [Preorder T]
    (F : T ⥤ PartOrd.{w}) (k : Type w) [DivisionRing k] {p : ℕ} (hp : 1 ≤ p)
    (s : T) (hmax : ∃ p₀ : F.obj s, ∀ x : F.obj s, x ≤ p₀) (t : WithTop T) :
    persistentMultiplicity (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k p) s t = 0 := by
  obtain ⟨p₀, hp₀⟩ := hmax
  have : Subsingleton ((sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k p).obj s) :=
    subsingleton_nerve_homology_of_greatest p₀ hp₀ k hp
  exact persistentMultiplicity_eq_zero_of_subsingleton _ s t

/-- Consequently, when every stage `F.obj s` of a poset filtration `F : T ⥤ PartOrd` has a greatest
element, the persistent barcode in every positive degree `p ≥ 1` is empty. -/
theorem persistentBarcode_nerve_eq_empty_of_pos {T : Type*} [Preorder T]
    (F : T ⥤ PartOrd.{w}) (k : Type w) [DivisionRing k] {p : ℕ} (hp : 1 ≤ p)
    (hmax : ∀ s : T, ∃ p₀ : F.obj s, ∀ x : F.obj s, x ≤ p₀) :
    persistentBarcode (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k p) = ∅ := by
  ext ⟨s, t, m⟩
  simp [persistentMultiplicity_nerve_eq_zero_of_pos F k hp s (hmax s) t]

/-- In degree `0`, whenever both `F.obj s` and `F.obj t` have greatest elements (`s ≤ t`), the
induced map on `H_0` of nerves is an isomorphism and `persistentSubmodule` equals `⊤`. -/
theorem persistentSubmodule_nerve_zero_eq_top {T : Type*} [Preorder T]
    (F : T ⥤ PartOrd.{w}) (k : Type w) [Ring k] {s t : T} (hst : s ≤ t)
    (hs : ∃ p₀ : F.obj s, ∀ x : F.obj s, x ≤ p₀)
    (ht : ∃ p₀ : F.obj t, ∀ x : F.obj t, x ≤ p₀) :
    CategoryTheory.persistentSubmodule
      (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0) hst = ⊤ := by
  let R : ModuleCat.{w} k := ModuleCat.of k k
  let Xs : SSet.{w} := CategoryTheory.nerve (F.obj s)
  let Xt : SSet.{w} := CategoryTheory.nerve (F.obj t)
  obtain ⟨p_s, hp_s⟩ := hs
  obtain ⟨p_t, hp_t⟩ := ht
  have : Xs.IsConnected := isConnected_nerve_of_greatest p_s hp_s
  have : Xt.IsConnected := isConnected_nerve_of_greatest p_t hp_t
  let φ : Xs ⟶ Xt := (F ⋙ PartOrd.nerveFunctor).map (homOfLE hst)
  have hε : SSet.homologyMap φ R 0 ≫ Xt.homology₀ε R = Xs.homology₀ε R :=
    SSet.homologyMap_homology₀ε R φ
  have hiso : IsIso (SSet.homologyMap φ R 0) := by
    have : IsIso (SSet.homologyMap φ R 0 ≫ Xt.homology₀ε R) := by
      rw [hε]
      infer_instance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap φ R 0) (Xt.homology₀ε R)
  rw [eq_top_iff]
  intro y _
  rw [CategoryTheory.mem_persistentSubmodule_iff]
  refine ⟨(inv (SSet.homologyMap φ R 0)).hom y, ?_⟩
  exact congrArg (fun f ↦ ModuleCat.Hom.hom f y) (IsIso.inv_hom_id (SSet.homologyMap φ R 0))

/-- In degree `0`, when every `F.obj u` has a greatest element and `s` is strictly above some
earlier parameter `t₀ < s` (in particular when `t₀` is the bottom element of `T` and `t₀ < s`),
no class born at `s` survives to `⊤`: `persistentMultiplicity ... s ⊤ = 0`. -/
theorem persistentMultiplicity_nerve_zero_top_eq_zero_of_lt {T : Type*} [Preorder T]
    (F : T ⥤ PartOrd.{w}) (k : Type w) [DivisionRing k]
    (hmax : ∀ u : T, ∃ p₀ : F.obj u, ∀ x : F.obj u, x ≤ p₀) {t₀ s : T} (ht₀s : t₀ < s) :
    persistentMultiplicity (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0) s ⊤ = 0 := by
  let M := sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0
  rw [persistentMultiplicity_top]
  have hMss : birthDeathSubmoduleM M (le_refl s) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [birthDeathSubmoduleM_def]
    refine Submodule.mem_iSup_of_mem t₀ <| Submodule.mem_iSup_of_mem ht₀s ?_
    rw [Submodule.mem_comap, persistentSubmodule_nerve_zero_eq_top F k ht₀s.le (hmax t₀) (hmax s)]
    exact Submodule.mem_top
  have hsup : (⨆ (t : T) (hst : s ≤ t), birthDeathSubmoduleM M hst) = ⊤ :=
    eq_top_iff.mpr (hMss ▸ le_iSup₂ (f := fun (t : T) (hst : s ≤ t) ↦
      birthDeathSubmoduleM M hst) s le_rfl)
  have : Subsingleton (persistentSubquotientInf M s) :=
    Submodule.Quotient.subsingleton_iff.mpr hsup
  exact Module.finrank_zero_of_subsingleton

/-- In degree `0`, when every `F.obj u` has a greatest element and `t₀ < s`, every non-diagonal
finite endpoint `t ≠ s` also has `persistentMultiplicity ... s (t : WithTop T) = 0`. -/
theorem persistentMultiplicity_nerve_zero_coe_eq_zero_of_lt_of_ne {T : Type*} [LinearOrder T]
    (F : T ⥤ PartOrd.{w}) (k : Type w) [DivisionRing k]
    (hmax : ∀ u : T, ∃ p₀ : F.obj u, ∀ x : F.obj u, x ≤ p₀)
    {t₀ s t : T} (ht₀s : t₀ < s) (hne : t ≠ s) :
    persistentMultiplicity
      (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0) s (t : WithTop T) = 0 := by
  let M := sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0
  rcases lt_or_gt_of_ne hne with hts | hst_lt
  · exact persistentMultiplicity_coe_of_lt M hts
  · apply persistentMultiplicity_eq_zero_of_M_le_N hst_lt.le
    have hN : birthDeathSubmoduleN M hst_lt.le = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rw [birthDeathSubmoduleN_def]
      refine Submodule.mem_iSup_of_mem t₀ <| Submodule.mem_iSup_of_mem ht₀s <|
        Submodule.mem_iSup_of_mem s <| Submodule.mem_iSup_of_mem le_rfl <|
          Submodule.mem_iSup_of_mem hst_lt ?_
      rw [Submodule.mem_comap,
        persistentSubmodule_nerve_zero_eq_top F k ht₀s.le (hmax t₀) (hmax s)]
      exact Submodule.mem_top
    rw [hN]
    exact le_top

/-- At a bottom parameter `t₀` (`∀ u, t₀ ≤ u`) whose poset `F.obj t₀` has a greatest element, the
degree-`0` nerve persistence module has finite-death multiplicity `0` at every `t : T` and
infinite-death multiplicity `1` at `⊤`. -/
theorem persistentMultiplicity_nerve_zero_of_forall_le {T : Type*} [Preorder T]
    (F : T ⥤ PartOrd.{w}) (k : Type w) [DivisionRing k]
    {t₀ : T} (ht₀ : ∀ u : T, t₀ ≤ u) (hmax₀ : ∃ p₀ : F.obj t₀, ∀ x : F.obj t₀, x ≤ p₀) :
    (∀ t : T,
      persistentMultiplicity
        (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0) t₀ (t : WithTop T) = 0) ∧
    persistentMultiplicity (sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0) t₀ ⊤ = 1 := by
  let M := sSetPersistenceModule (F ⋙ PartOrd.nerveFunctor) k 0
  have hmin : ∀ s' : T, ¬ s' < t₀ := fun s' ↦ not_lt_of_ge (ht₀ s')
  refine ⟨fun t ↦ ?_, ?_⟩
  · apply persistentMultiplicity_eq_zero_of_M_le_N (ht₀ t)
    rw [birthDeathSubmoduleM_eq_bot_of_forall_not_lt M (ht₀ t) hmin]
    exact bot_le
  · have hsup : (⨆ (t : T) (hst : t₀ ≤ t), birthDeathSubmoduleM M hst) = ⊥ := by
      rw [eq_bot_iff]
      refine iSup₂_le fun t hst ↦ ?_
      rw [birthDeathSubmoduleM_eq_bot_of_forall_not_lt M hst hmin]
    rw [persistentMultiplicityInf_eq_finrank_of_sup_eq_bot hsup]
    let R : ModuleCat.{w} k := ModuleCat.of k k
    let X₀ : SSet.{w} := CategoryTheory.nerve (F.obj t₀)
    obtain ⟨p₀, hp₀⟩ := hmax₀
    have : X₀.IsConnected := isConnected_nerve_of_greatest p₀ hp₀
    have e : ↥(M.obj t₀) ≃ₗ[k] k := (asIso (X₀.homology₀ε R)).toLinearEquiv
    rw [LinearEquiv.finrank_eq e, Module.finrank_self]

/-- Subposet specialization over `ℚ`: for any monotone family `S : T → Set P` of subposets sharing
a common greatest element `p₀ ∈ S u`, all persistent multiplicities of
`subposetNervePersistenceModule` vanish in every positive degree `p ≥ 1`, and in degree `0` vanish
at `⊤` and at every `t ≠ s` whenever `t₀ < s`. -/
theorem subposetNervePersistenceModule_cone_vanishing {T : Type*} [LinearOrder T] {P : Type}
    [PartialOrder P] (S : T → Set P) (hS : Monotone S) (p₀ : P)
    (hp₀_mem : ∀ u, p₀ ∈ S u) (hp₀_max : ∀ u, ∀ x ∈ S u, x ≤ p₀) :
    (∀ {p : ℕ}, 1 ≤ p → ∀ (s : T) (t : WithTop T),
      persistentMultiplicity (subposetNervePersistenceModule S hS ℚ p) s t = 0) ∧
    (∀ {t₀ s : T}, t₀ < s →
      persistentMultiplicity (subposetNervePersistenceModule S hS ℚ 0) s ⊤ = 0 ∧
      ∀ t : T, t ≠ s →
        persistentMultiplicity (subposetNervePersistenceModule S hS ℚ 0) s (t : WithTop T) =
          0) := by
  have hmax : ∀ u : T, ∃ q₀ : (subposetFiltrationFunctor S hS).obj u,
      ∀ x : (subposetFiltrationFunctor S hS).obj u, x ≤ q₀ :=
    fun u ↦ ⟨⟨p₀, hp₀_mem u⟩, fun x ↦ hp₀_max u x.1 x.2⟩
  refine ⟨fun hp s t ↦ persistentMultiplicity_nerve_eq_zero_of_pos _ ℚ hp s (hmax s) t,
    fun ht₀s ↦ ⟨persistentMultiplicity_nerve_zero_top_eq_zero_of_lt _ ℚ hmax ht₀s,
      fun t hne ↦ persistentMultiplicity_nerve_zero_coe_eq_zero_of_lt_of_ne _ ℚ hmax ht₀s hne⟩⟩

end OctahedronAndConeVanishing

end Papers.arxiv_2208_01450
