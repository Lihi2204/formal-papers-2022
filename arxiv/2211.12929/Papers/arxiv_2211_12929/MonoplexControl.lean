module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?",
   arXiv:2211.12929, https://arxiv.org/abs/2211.12929, DOI: https://doi.org/10.1063/5.0156226.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?"
("Parametric control of PageRank centrality rankings: a geometrical approach"),
arXiv:2211.12929 (v2), https://arxiv.org/abs/2211.12929, DOI: 10.1063/5.0156226,
Chaos 33, 083152 (2023). Original paper copyright (c) 2022 Gonzalo Contreras-Aso,
Regino Criado, Miguel Romance, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12929.Monoplex
public import Papers.arxiv_2211_12929.SimplexRanking
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monoplex PageRank Simplex Map, Ranking Control, and Controllability Index

Formalization of Section 3.2 ("The Ranking control problem") and concrete 3-node loopless
directed network witnesses for Section 3.3 of G. Contreras-Aso, R. Criado, and M. Romance,
*Can the PageRank centrality be manipulated to obtain any desired ranking?* (`arXiv:2211.12929v2`).

We formalize:
1. **Geometric Properties of the PageRank Simplex Map**:
   - Injectivity (`pageRankVec_injective`), open- and closed-simplex preservation
     (`pageRankVec_mapsTo_posSimplex`, `pageRankVec_mapsTo_stdSimplex`), linearity
     (`pageRankVec_smul_add`), convexity (`convex_image_pageRankVec_posSimplex`), and exact
     polytope hull characterization
     `image_pageRankVec_stdSimplex_eq_convexHull`.
   - Relative openness of $\mathrm{Im}(\pi) = \pi(G, \alpha, \Delta_n)$ in the unit-sum affine
     hyperplane (`isOpen_preimage_pageRankVec_image_posSimplex`), verifying that every point of
     $\mathrm{Im}(\pi)$ lies off its relative topological boundary.
2. **Characterization of PageRank Ranking Control and Controllability Index**:
   - Strict permutation (`HasPageRankRankingControl`), weak permutation
     (`HasPageRankWeakRankingControl`), and full preorder (`HasPageRankFullRankingControl`)
     ranking controllability characterizations via $\max_j \sum_i P_{ij} < \alpha^{-1}$ and via
     barycenter membership $\tilde{e} \in \mathrm{Im}(\pi)$.
   - Boundary-reduction remark (`hasPageRankRankingControl_sub_of_le_inv`): if $\tilde{e}$ lies
     in the closed-simplex image (including its boundary), ranking control holds for
     $\tilde{\alpha} = \alpha - \varepsilon$ for every $0 < \varepsilon < \alpha$.
   - The PageRank controllability index `pageRankControllability`
     ($\alpha_0 = (\max_j \sum_i P_{ij})^{-1} \in (0, 1]$).
3. **Concrete 3-Node Loopless Directed Network Witnesses**:
   - Directed 3-cycle $C_3$ ($\alpha_0 = 1$, controllable for all $\alpha \in (0, 1)$).
   - Asymmetric 3-node loopless graph `asymmetricThreeGraphAdj` ($\alpha_0 = 1/2$, controllable
     at $\alpha = 1/3$, uncontrollable at $\alpha = 3/4$, and non-surjectivity of the PageRank
     simplex map).

## Main declarations

- `Papers.arxiv_2211_12929.pageRankVec_injective`,
  `Papers.arxiv_2211_12929.pageRankVec_mapsTo_posSimplex`,
  `Papers.arxiv_2211_12929.pageRankVec_smul_add`,
  `Papers.arxiv_2211_12929.convex_image_pageRankVec_posSimplex`,
  `Papers.arxiv_2211_12929.image_pageRankVec_stdSimplex_eq_convexHull`,
  `Papers.arxiv_2211_12929.isOpen_preimage_pageRankVec_image_posSimplex`,
  `Papers.arxiv_2211_12929.mem_image_pageRankVec_posSimplex_iff`.
- `Papers.arxiv_2211_12929.HasPageRankRankingControl`,
  `Papers.arxiv_2211_12929.HasPageRankWeakRankingControl`,
  `Papers.arxiv_2211_12929.HasPageRankFullRankingControl`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_iff`,
  `Papers.arxiv_2211_12929.hasPageRankWeakRankingControl_iff`,
  `Papers.arxiv_2211_12929.hasPageRankFullRankingControl_iff`,
  `Papers.arxiv_2211_12929.hasPageRankFullRankingControl_iff_simplexBarycenter_mem`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_iff_simplexBarycenter_mem`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_sub_of_le_inv`,
  `Papers.arxiv_2211_12929.simplexBarycenter_mem_image_pageRankVec_stdSimplex_iff`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_sub_of_simplexBarycenter_mem_stdSimplex`.
- `Papers.arxiv_2211_12929.pageRankControllability`,
  `Papers.arxiv_2211_12929.pageRankControllability_pos`,
  `Papers.arxiv_2211_12929.pageRankControllability_le_one`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_iff_lt_pageRankControllability`.
- `Papers.arxiv_2211_12929.pageRankControllability_rowNormalizedAdj_directedCycleAdj_three`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_rowNormalizedAdj_directedCycleAdj_three`,
  `Papers.arxiv_2211_12929.asymmetricThreeGraphAdj`,
  `Papers.arxiv_2211_12929.pageRankControllability_asymmetricThreeGraphAdj`,
  `Papers.arxiv_2211_12929.hasPageRankRankingControl_asymmetricThreeGraphAdj_one_third`,
  `Papers.arxiv_2211_12929.not_hasPageRankRankingControl_asymmetricThreeGraphAdj_three_fourths`,
  `Papers.arxiv_2211_12929.not_surjOn_pageRankVec_asymmetricThreeGraphAdj`.

## Source correspondence

- `monoplex.tex`, Section 3.2:
  - Equation III.11 (`\label{eq-PRmap}`, lines 149–162): `pageRankVec_injective`,
    `pageRankVec_mapsTo_posSimplex`, `pageRankVec_smul_add`,
    `convex_image_pageRankVec_posSimplex`, `image_pageRankVec_stdSimplex_eq_convexHull`,
    `not_surjOn_pageRankVec_asymmetricThreeGraphAdj`.
  - Equation III.13 (`\label{eq-rankingcenter}`, lines 212–216):
    `isOpen_preimage_pageRankVec_image_posSimplex`,
    `hasPageRankFullRankingControl_iff_simplexBarycenter_mem`,
    `hasPageRankRankingControl_iff_simplexBarycenter_mem`.
  - Theorem 3.11 (`\label{thm:ranking}`, Eq. `\label{eq-necessary}`, lines 220–233):
    `HasPageRankRankingControl`, `HasPageRankWeakRankingControl`,
    `HasPageRankFullRankingControl`, `hasPageRankRankingControl_iff`,
    `hasPageRankWeakRankingControl_iff`, `hasPageRankFullRankingControl_iff`.
  - Remark 3.12 (lines 235–237): `hasPageRankRankingControl_sub_of_le_inv`,
    `simplexBarycenter_mem_image_pageRankVec_stdSimplex_iff`,
    `hasPageRankRankingControl_sub_of_simplexBarycenter_mem_stdSimplex`.
  - Equation III.16 (`\label{eq:ControlPR}`, lines 242–246): `pageRankControllability`,
    `pageRankControllability_pos`, `pageRankControllability_le_one`,
    `hasPageRankRankingControl_iff_lt_pageRankControllability`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_12929

open Matrix

@[expose] public section

/-! ### 1. The PageRank Simplex Map and Ranking Control Characterization -/

section RankingControl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The PageRank map $v \mapsto \pi(G, \alpha, v)$ is injective for any row-stochastic matrix `P`
and damping factor $\alpha \in [0, 1)$. -/
theorem pageRankVec_injective {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) :
    Function.Injective (pageRankVec P α) :=
  Function.LeftInverse.injective (personalizationVec_pageRankVec hP hα_nn hα_lt)

/-- The PageRank map $\pi(G, \alpha, \cdot)$ maps the open probability simplex $\Delta_n$ into
itself ($\Delta_n \to \Delta_n$). -/
theorem pageRankVec_mapsTo_posSimplex {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    Set.MapsTo (pageRankVec P α) (posSimplex V) (posSimplex V) := by
  intro v hv
  rw [mem_posSimplex_iff] at hv ⊢
  exact isPosProbVec_pageRankVec hP hα_pos hα_lt hv

/-- The PageRank map $\pi(G, \alpha, \cdot)$ maps the closed probability simplex
`Convexity.StdSimplex ℝ V` into itself. -/
theorem pageRankVec_mapsTo_stdSimplex {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1) :
    Set.MapsTo (pageRankVec P α)
      (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights)
      (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
  intro v hv
  rw [← isProbVec_iff_mem_stdSimplex] at hv ⊢
  exact isProbVec_pageRankVec hP hα_nn hα_lt hv

/-- Linearity of `pageRankVec` with respect to the personalization vector `v`. -/
theorem pageRankVec_smul_add (P : Matrix V V ℝ) (α a b : ℝ) (u w : V → ℝ) :
    pageRankVec P α (a • u + b • w) = a • pageRankVec P α u + b • pageRankVec P α w := by
  simp only [pageRankVec_def, add_vecMul, smul_vecMul, smul_add]
  rw [smul_comm (1 - α) a, smul_comm (1 - α) b]

/-- Bundled linear map `v ↦ pageRankVec P α v` on `V → ℝ`. -/
private noncomputable def pageRankLinearMap (P : Matrix V V ℝ) (α : ℝ) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := pageRankVec P α
  map_add' u w := by
    simpa only [one_smul] using pageRankVec_smul_add P α 1 1 u w
  map_smul' c u := by
    simpa only [zero_smul, add_zero, RingHom.id_apply] using pageRankVec_smul_add P α c 0 u 0

/-- The image $\pi(G, \alpha, \Delta_n)$ of the open probability simplex is convex. -/
theorem convex_image_pageRankVec_posSimplex (P : Matrix V V ℝ) (α : ℝ) :
    Convex ℝ (pageRankVec P α '' posSimplex V) :=
  convex_posSimplex.linear_image (pageRankLinearMap P α)

/-- Polytope characterization of the PageRank map: the image of the closed standard simplex
`Convexity.StdSimplex ℝ V` under `pageRankVec P α` equals the convex hull of the finite set of
vertex images $\{\pi(G, \alpha, e_i) \mid i \in V\}$. -/
theorem image_pageRankVec_stdSimplex_eq_convexHull (P : Matrix V V ℝ) (α : ℝ) :
    pageRankVec P α '' (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) =
      convexHull ℝ (Set.range fun i : V ↦ pageRankVec P α (Pi.single i 1)) := by
  have hconv : Convex ℝ (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
    intro x hx y hy a b ha hb hab
    rw [← isProbVec_iff_mem_stdSimplex] at hx hy ⊢
    exact hx.convexComb hy ha hb hab
  have hsimplex :
      (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) =
        convexHull ℝ (Set.range fun i : V ↦ Pi.single i (1 : ℝ)) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [← isProbVec_iff_mem_stdSimplex] at hx
      have hx_eq : x = Finset.univ.centerMass x (fun i : V ↦ Pi.single i (1 : ℝ)) := by
        rw [Finset.centerMass, hx.sum_eq_one, inv_one, one_smul]
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_eq]
      exact Finset.centerMass_mem_convexHull _ (fun i _ ↦ hx.nonneg i) (by linarith [hx.sum_eq_one])
        (fun i _ ↦ Set.mem_range_self i)
    · refine convexHull_min ?_ hconv
      rintro _ ⟨i, rfl⟩
      rw [← isProbVec_iff_mem_stdSimplex, isProbVec_iff]
      refine ⟨fun j ↦ ?_, by simp⟩
      by_cases h : j = i <;> simp [h]
  rw [hsimplex]
  change (pageRankLinearMap P α) '' convexHull ℝ (Set.range fun i : V ↦ Pi.single i (1 : ℝ)) = _
  rw [LinearMap.image_convexHull, ← Set.range_comp]
  rfl

/-- Bridge between the open-simplex image $\pi(G, \alpha, \Delta_n)$ of the PageRank map and the
general achievable-centrality predicate `IsAchievableCentrality P α`. -/
theorem mem_image_pageRankVec_posSimplex_iff {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) (π : V → ℝ) :
    π ∈ pageRankVec P α '' posSimplex V ↔ IsAchievableCentrality P α π := by
  simp only [Set.mem_image, mem_posSimplex_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hπ : IsPosProbVec (pageRankVec P α v) :=
      isPosProbVec_pageRankVec hP hα_pos hα_lt hv
    have hcol : ∀ j : V, α * (pageRankVec P α v ᵥ* P) j < pageRankVec P α v j :=
      (exists_isPosProbVec_pageRankVec_eq_iff hP hα_pos hα_lt hπ).mp ⟨v, hv, rfl⟩
    exact isAchievableCentrality_iff.mpr ⟨hπ.pos, hπ.sum_eq_one, hcol⟩
  · intro hπ_ach
    rcases isAchievableCentrality_iff.mp hπ_ach with ⟨hpos, hsum, hcol⟩
    have hπ : IsPosProbVec π := isPosProbVec_iff.mpr ⟨hpos, hsum⟩
    exact (exists_isPosProbVec_pageRankVec_eq_iff hP hα_pos hα_lt hπ).mpr hcol

/-- The PageRank image $\pi(G, \alpha, \Delta_n)$ is open in the unit-sum affine hyperplane
$\{x \in \mathbb{R}^V \mid \sum_i x_i = 1\}$; consequently, any point in $\pi(G, \alpha, \Delta_n)$
(in particular the barycenter $\tilde{e}$) automatically avoids its relative topological
boundary. -/
theorem isOpen_preimage_pageRankVec_image_posSimplex {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    IsOpen {x : {y : V → ℝ // ∑ i, y i = 1} |
      x.val ∈ pageRankVec P α '' posSimplex V} := by
  have hset :
      {x : {y : V → ℝ // ∑ i, y i = 1} | x.val ∈ pageRankVec P α '' posSimplex V} =
        (⋂ i : V, {x : {y : V → ℝ // ∑ k, y k = 1} | (0 : ℝ) < x.val i}) ∩
          (⋂ j : V, {x : {y : V → ℝ // ∑ k, y k = 1} |
            α * (x.val ᵥ* P) j < x.val j}) := by
    ext ⟨y, hy⟩
    simp only [Set.mem_ofPred_eq, mem_image_pageRankVec_posSimplex_iff hP hα_pos hα_lt,
      isAchievableCentrality_iff, Set.mem_inter_iff, Set.mem_iInter, hy, true_and]
  rw [hset]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_iInter_of_finite fun j ↦ ?_)
  · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  · have hcont_mul :
        Continuous fun x : {y : V → ℝ // ∑ k, y k = 1} ↦ α * (x.val ᵥ* P) j := by
      have hvec : Continuous fun y : V → ℝ ↦ (y ᵥ* P) j := by
        simp only [vecMul, dotProduct]
        fun_prop
      exact continuous_const.mul (hvec.comp continuous_subtype_val)
    exact isOpen_lt hcont_mul ((continuous_apply j).comp continuous_subtype_val)

/-- Any point belonging to the open-simplex image $\pi(G, \alpha, \Delta_n)$ does not lie on its
relative topological boundary (`frontier`) in the unit-sum hyperplane. -/
theorem notMem_frontier_preimage_pageRankVec_image_posSimplex {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    {x : {y : V → ℝ // ∑ i, y i = 1}} (hx : x.val ∈ pageRankVec P α '' posSimplex V) :
    x ∉ frontier {z : {y : V → ℝ // ∑ i, y i = 1} |
      z.val ∈ pageRankVec P α '' posSimplex V} := by
  have hopen := isOpen_preimage_pageRankVec_image_posSimplex hP hα_pos hα_lt
  rw [frontier, hopen.interior_eq]
  exact fun h ↦ h.2 hx

/-- Helper equivalence translating existential quantification over personalization vectors
$v \in \Delta_n$ into existential quantification over achievable PageRank vectors
$\pi \in \pi(G, \alpha, \Delta_n)$. -/
theorem exists_isPosProbVec_pageRankVec_prop_iff {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (Q : (V → ℝ) → Prop) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ Q (pageRankVec P α v)) ↔
      ∃ π : V → ℝ, IsAchievableCentrality P α π ∧ Q π := by
  constructor
  · rintro ⟨v, hv, hQ⟩
    refine ⟨pageRankVec P α v, ?_, hQ⟩
    rw [← mem_image_pageRankVec_posSimplex_iff hP hα_pos hα_lt]
    exact ⟨v, mem_posSimplex_iff.mpr hv, rfl⟩
  · rintro ⟨π, hπ, hQ⟩
    rw [← mem_image_pageRankVec_posSimplex_iff hP hα_pos hα_lt] at hπ
    rcases hπ with ⟨v, hv, rfl⟩
    exact ⟨v, mem_posSimplex_iff.mp hv, hQ⟩

/-- Strict permutation PageRank ranking controllability on `Fin n`: for every strict permutation
$\sigma \in S_n$ of the nodes, there exists a personalization vector $v \in \Delta_n$ such that
$\pi(G, \alpha, v)$ strictly orders the nodes according to $\sigma$. -/
def HasPageRankRankingControl {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    ∃ v : Fin n → ℝ, IsPosProbVec v ∧ StrictlyOrdersNodesBy (pageRankVec P α v) σ

/-- Definitional unfolding of `HasPageRankRankingControl`. -/
theorem hasPageRankRankingControl_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    HasPageRankRankingControl P α ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ StrictlyOrdersNodesBy (pageRankVec P α v) σ :=
  Iff.rfl

@[simp, grind =]
theorem hasPageRankRankingControl_iff_def {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} :
    HasPageRankRankingControl P α ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ StrictlyOrdersNodesBy (pageRankVec P α v) σ :=
  Iff.rfl

/-- Weak permutation PageRank ranking controllability on `Fin n` (allowing ties): for every
permutation $\sigma \in S_n$ of the nodes, there exists a personalization vector $v \in \Delta_n$
such that $\pi(G, \alpha, v)$ weakly orders the nodes according to $\sigma$. -/
def HasPageRankWeakRankingControl {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    ∃ v : Fin n → ℝ, IsPosProbVec v ∧ OrdersNodesBy (pageRankVec P α v) σ

/-- Definitional unfolding of `HasPageRankWeakRankingControl`. -/
theorem hasPageRankWeakRankingControl_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    HasPageRankWeakRankingControl P α ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ OrdersNodesBy (pageRankVec P α v) σ :=
  Iff.rfl

@[simp, grind =]
theorem hasPageRankWeakRankingControl_iff_def {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {α : ℝ} :
    HasPageRankWeakRankingControl P α ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ OrdersNodesBy (pageRankVec P α v) σ :=
  Iff.rfl

/-- Full preorder PageRank ranking controllability on a finite vertex type `V`: for every target
score vector $r : V \to \mathbb{R}$ (allowing arbitrary ties and strict inequalities), there exists
a personalization vector $v \in \Delta_n$ such that $\pi(G, \alpha, v)$ induces the same pairwise
ranking as $r$. -/
def HasPageRankFullRankingControl (P : Matrix V V ℝ) (α : ℝ) : Prop :=
  ∀ r : V → ℝ, ∃ v : V → ℝ, IsPosProbVec v ∧ SameRanking (pageRankVec P α v) r

/-- Definitional unfolding of `HasPageRankFullRankingControl`. -/
theorem hasPageRankFullRankingControl_def (P : Matrix V V ℝ) (α : ℝ) :
    HasPageRankFullRankingControl P α ↔
      ∀ r : V → ℝ, ∃ v : V → ℝ, IsPosProbVec v ∧ SameRanking (pageRankVec P α v) r :=
  Iff.rfl

@[simp, grind =]
theorem hasPageRankFullRankingControl_iff_def {P : Matrix V V ℝ} {α : ℝ} :
    HasPageRankFullRankingControl P α ↔
      ∀ r : V → ℝ, ∃ v : V → ℝ, IsPosProbVec v ∧ SameRanking (pageRankVec P α v) r :=
  Iff.rfl

/-- Analytical characterization of strict permutation PageRank ranking control on `Fin n`:
given $P \in \mathrm{rowStochastic}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ and $\alpha \in (0, 1)$, it is
possible to obtain any strict permutation ranking of the nodes under $\pi(G, \alpha, v)$ for
$v \in \Delta_n$ if and only if $\max_j \sum_{i=1}^n P_{ij} < \alpha^{-1}$. -/
theorem hasPageRankRankingControl_iff {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    HasPageRankRankingControl P α ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, P i j) < α⁻¹ := by
  rw [hasPageRankRankingControl_def,
    ← exists_isAchievableCentrality_strictlyOrdersNodesBy_iff hα_pos]
  exact forall_congr' fun σ ↦
    exists_isPosProbVec_pageRankVec_prop_iff hP hα_pos hα_lt
      (fun π ↦ StrictlyOrdersNodesBy π σ)

/-- Analytical characterization of weak permutation PageRank ranking control on `Fin n`:
given $P \in \mathrm{rowStochastic}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ and $\alpha \in (0, 1)$, every
node permutation $\sigma \in S_n$ is weakly inducible by $\pi(G, \alpha, v)$ for some
$v \in \Delta_n$ if and only if $\max_j \sum_{i=1}^n P_{ij} < \alpha^{-1}$. -/
theorem hasPageRankWeakRankingControl_iff {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    HasPageRankWeakRankingControl P α ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, P i j) < α⁻¹ := by
  rw [hasPageRankWeakRankingControl_def,
    ← exists_isAchievableCentrality_ordersNodesBy_iff hα_pos]
  exact forall_congr' fun σ ↦
    exists_isPosProbVec_pageRankVec_prop_iff hP hα_pos hα_lt (fun π ↦ OrdersNodesBy π σ)

/-- Analytical characterization of full preorder PageRank ranking control on general `V`:
given $P \in \mathrm{rowStochastic}\,\mathbb{R}\,V$ and $\alpha \in (0, 1)$, every target node
ranking $r : V \to \mathbb{R}$ is inducible by $\pi(G, \alpha, v)$ for some $v \in \Delta_n$ if
and only if $\sum_i P_{ij} < \alpha^{-1}$ for every node $j \in V$. -/
theorem hasPageRankFullRankingControl_iff [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    HasPageRankFullRankingControl P α ↔ ∀ j : V, ∑ i : V, P i j < α⁻¹ := by
  rw [hasPageRankFullRankingControl_def,
    ← exists_isAchievableCentrality_sameRanking_iff hα_pos]
  exact forall_congr' fun r ↦
    exists_isPosProbVec_pageRankVec_prop_iff hP hα_pos hα_lt (fun π ↦ SameRanking π r)

/-- Geometric barycenter criterion: full PageRank ranking control holds if and only if the simplex
barycenter $\tilde{e} = \frac{1}{n} e$ lies in the open-simplex image
$\pi(G, \alpha, \Delta_n) = \mathrm{pageRankVec}\,P\,\alpha '' \mathrm{posSimplex}\,V$. -/
theorem hasPageRankFullRankingControl_iff_simplexBarycenter_mem [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < 1) :
    HasPageRankFullRankingControl P α ↔
      simplexBarycenter V ∈ pageRankVec P α '' posSimplex V := by
  rw [hasPageRankFullRankingControl_iff hP hα_pos hα_lt,
    mem_image_pageRankVec_posSimplex_iff hP hα_pos hα_lt,
    isAchievableCentrality_simplexBarycenter_iff hα_pos]

/-- Geometric barycenter criterion (strict permutation form on `Fin n`):
`HasPageRankRankingControl P α` holds if and only if the simplex barycenter
$\tilde{e} = \frac{1}{n} e$ lies in the open-simplex image $\pi(G, \alpha, \Delta_n)$. -/
theorem hasPageRankRankingControl_iff_simplexBarycenter_mem {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) :
    HasPageRankRankingControl P α ↔
      simplexBarycenter (Fin n) ∈ pageRankVec P α '' posSimplex (Fin n) := by
  rw [hasPageRankRankingControl_iff hP hα_pos hα_lt,
    mem_image_pageRankVec_posSimplex_iff hP hα_pos hα_lt,
    isAchievableCentrality_simplexBarycenter_iff_sup'_lt hα_pos]

/-- Boundary perturbation property: if the barycenter lies in the closed-simplex image at damping
factor $\alpha \in (0, 1)$ (i.e. $\max_j \sum_i P_{ij} \le \alpha^{-1}$, including the boundary
case $\max_j \sum_i P_{ij} = \alpha^{-1}$), then strict ranking control holds at
$\tilde{\alpha} = \alpha - \varepsilon$ for every $0 < \varepsilon < \alpha$. -/
theorem hasPageRankRankingControl_sub_of_le_inv {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) {α ε : ℝ}
    (hα_lt : α < 1) (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hbound : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, P i j) ≤ α⁻¹) :
    HasPageRankRankingControl P (α - ε) := by
  have hsub_pos : 0 < α - ε := sub_pos.mpr hε_lt
  have hsub_lt : α - ε < 1 := by linarith
  rw [hasPageRankRankingControl_iff hP hsub_pos hsub_lt]
  have hinv_lt : α⁻¹ < (α - ε)⁻¹ :=
    inv_strictAnti₀ hsub_pos (by linarith)
  exact lt_of_le_of_lt hbound hinv_lt

/-- The simplex barycenter $\tilde{e}$ lies in the closed-simplex image
$\pi(G, \alpha, \overline{\Delta}_n)$ if and only if $\max_j \sum_i P_{ij} \le \alpha^{-1}$. -/
theorem simplexBarycenter_mem_image_pageRankVec_stdSimplex_iff {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) :
    simplexBarycenter (Fin n) ∈
        pageRankVec P α '' (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, P i j) ≤ α⁻¹ := by
  have hcard_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hpos_inv : 0 < (1 - α)⁻¹ := inv_pos.mpr (by linarith)
  have hiff_vec :
      IsProbVec (personalizationVec P α (simplexBarycenter (Fin n))) ↔
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, P i j) ≤ α⁻¹ := by
    rw [isProbVec_iff,
      sum_personalizationVec_eq_one hP hα_lt.ne sum_simplexBarycenter, and_iff_left rfl,
      Finset.sup'_le_iff]
    refine ⟨fun h j _ ↦ ?_, fun h j ↦ ?_⟩
    · have hj : 0 ≤ personalizationVec P α (simplexBarycenter (Fin n)) j := h j
      rw [personalizationVec_apply] at hj
      have hsub : 0 ≤ simplexBarycenter (Fin n) j - α * (simplexBarycenter (Fin n) ᵥ* P) j :=
        nonneg_of_mul_nonneg_right hj hpos_inv
      have hvec : (simplexBarycenter (Fin n) ᵥ* P) j = (n : ℝ)⁻¹ * ∑ i : Fin n, P i j := by
        simp [vecMul, dotProduct, ← Finset.mul_sum]
      rw [hvec, simplexBarycenter_apply, Fintype.card_fin, sub_nonneg, ← mul_assoc, mul_comm α,
        mul_assoc, mul_le_iff_le_one_right hinv_pos, ← mul_inv_cancel₀ hα_pos.ne',
        mul_le_mul_iff_right₀ hα_pos] at hsub
      exact hsub
    · rw [personalizationVec_apply]
      refine mul_nonneg hpos_inv.le (sub_nonneg.mpr ?_)
      have hvec : (simplexBarycenter (Fin n) ᵥ* P) j = (n : ℝ)⁻¹ * ∑ i : Fin n, P i j := by
        simp [vecMul, dotProduct, ← Finset.mul_sum]
      rw [hvec, simplexBarycenter_apply, Fintype.card_fin, ← mul_assoc, mul_comm α, mul_assoc,
        mul_le_iff_le_one_right hinv_pos, ← mul_inv_cancel₀ hα_pos.ne',
        mul_le_mul_iff_right₀ hα_pos]
      exact h j (Finset.mem_univ j)
  rw [← hiff_vec]
  constructor
  · rintro ⟨v, hv, heq⟩
    rw [← isProbVec_iff_mem_stdSimplex] at hv
    have hv_eq : personalizationVec P α (simplexBarycenter (Fin n)) = v := by
      rw [← heq, personalizationVec_pageRankVec hP hα_pos.le hα_lt v]
    rwa [hv_eq]
  · intro hv
    exact ⟨personalizationVec P α (simplexBarycenter (Fin n)),
      isProbVec_iff_mem_stdSimplex.mp hv,
      pageRankVec_personalizationVec hP hα_pos.le hα_lt (simplexBarycenter (Fin n))⟩

/-- Boundary-image perturbation remark: if the barycenter $\tilde{e}$ lies in the closed-simplex
image $\pi(G, \alpha, \overline{\Delta}_n)$ (in particular, if it lies on the boundary of
$\mathrm{Im}(\pi)$), then strict ranking control holds at $\tilde{\alpha} = \alpha - \varepsilon$
for every $0 < \varepsilon < \alpha$. -/
theorem hasPageRankRankingControl_sub_of_simplexBarycenter_mem_stdSimplex {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) {α ε : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hmem : simplexBarycenter (Fin n) ∈
      pageRankVec P α '' (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) :
    HasPageRankRankingControl P (α - ε) :=
  hasPageRankRankingControl_sub_of_le_inv hP hα_lt hε_pos hε_lt
    ((simplexBarycenter_mem_image_pageRankVec_stdSimplex_iff hP hα_pos hα_lt).mp hmem)

end RankingControl

/-! ### 2. PageRank Controllability Index -/

section ControllabilityIndex

variable {V : Type*} [Fintype V]

/-- The PageRank controllability index $\alpha_0 = (\max_j \sum_i P_{ij})^{-1}$ of a transition
matrix `P`. -/
noncomputable def pageRankControllability [Nonempty V] (P : Matrix V V ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : V, P i j)⁻¹

/-- Definitional formula for `pageRankControllability`. -/
theorem pageRankControllability_def [Nonempty V] (P : Matrix V V ℝ) :
    pageRankControllability P =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : V, P i j)⁻¹ :=
  rfl

variable [DecidableEq V]

/-- For any row-stochastic matrix $P \in \mathrm{rowStochastic}\,\mathbb{R}\,V$ on a nonempty
finite vertex set, the maximum column sum satisfies $\max_j \sum_i P_{ij} \ge 1$ because the
average column sum equals $1$. -/
theorem one_le_sup'_colSum_of_mem_rowStochastic [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) :
    1 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : V, P i j := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : V, P i j
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : (∑ j : V, ∑ i : V, P i j) = (Fintype.card V : ℝ) * 1 := by
    rw [Finset.sum_comm]
    simp [sum_row_of_mem_rowStochastic hP]
  have hsum_le : (∑ j : V, ∑ i : V, P i j) ≤ (Fintype.card V : ℝ) * S := by
    calc
      (∑ j : V, ∑ i : V, P i j) ≤ ∑ _j : V, S :=
        Finset.sum_le_sum fun j _ ↦
          Finset.le_sup' (fun k ↦ ∑ i : V, P i k) (Finset.mem_univ j)
      _ = (Fintype.card V : ℝ) * S := by
        simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hcard_pos

/-- For any row-stochastic matrix `P`, the PageRank controllability index satisfies
$\alpha_0 > 0$. -/
theorem pageRankControllability_pos [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) :
    0 < pageRankControllability P := by
  rw [pageRankControllability_def, inv_pos]
  exact lt_of_lt_of_le one_pos (one_le_sup'_colSum_of_mem_rowStochastic hP)

/-- For any row-stochastic matrix `P`, the PageRank controllability index satisfies
$\alpha_0 \le 1$, so $\alpha_0 \in (0, 1]$. -/
theorem pageRankControllability_le_one [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) :
    pageRankControllability P ≤ 1 := by
  rw [pageRankControllability_def]
  exact inv_le_one_of_one_le₀ (one_le_sup'_colSum_of_mem_rowStochastic hP)

/-- Reformulation of PageRank ranking control in terms of the controllability index
$\alpha_0 = \mathrm{pageRankControllability}\,P$: for $\alpha \in (0, 1)$,
`HasPageRankRankingControl P α` holds if and only if $\alpha < \alpha_0$. -/
theorem hasPageRankRankingControl_iff_lt_pageRankControllability {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) :
    HasPageRankRankingControl P α ↔ α < pageRankControllability P := by
  have hS_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, P i j :=
    lt_of_lt_of_le one_pos (one_le_sup'_colSum_of_mem_rowStochastic hP)
  rw [hasPageRankRankingControl_iff hP hα_pos hα_lt, pageRankControllability_def,
    lt_inv_comm₀ hS_pos hα_pos]

end ControllabilityIndex

/-! ### 3. Concrete Intended-Domain Witnesses on 3-Node Loopless Directed Networks -/

section ConcreteWitnesses

/-- In the positively weighted directed 3-cycle $C_3$, every column sum of the row-normalized
adjacency matrix equals $1$, so the PageRank controllability index is $\alpha_0 = 1$. -/
theorem pageRankControllability_rowNormalizedAdj_directedCycleAdj_three :
    pageRankControllability (rowNormalizedAdj (directedCycleAdj 3 (fun _ ↦ 1))) = 1 := by
  have hw : ∀ i : Fin 3, 0 < (fun _ : Fin 3 ↦ (1 : ℝ)) i := fun _ ↦ one_pos
  have hP : rowNormalizedAdj (directedCycleAdj 3 (fun _ ↦ 1)) ∈ rowStochastic ℝ (Fin 3) :=
    rowNormalizedAdj_mem_rowStochastic (hasNoDanglingNodes_directedCycleAdj hw)
  apply le_antisymm (pageRankControllability_le_one hP)
  rw [pageRankControllability_def, one_le_inv₀
    (lt_of_lt_of_le one_pos (one_le_sup'_colSum_of_mem_rowStochastic hP)), Finset.sup'_le_iff]
  intro j _
  rw [rowNormalizedAdj_directedCycleAdj hw, Fin.sum_univ_three]
  fin_cases j <;> simp

/-- Because $\alpha_0 = 1$ for the directed 3-cycle $C_3$, full PageRank ranking control holds for
every damping factor $\alpha \in (0, 1)$. -/
theorem hasPageRankRankingControl_rowNormalizedAdj_directedCycleAdj_three {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) :
    HasPageRankRankingControl (rowNormalizedAdj (directedCycleAdj 3 (fun _ ↦ 1))) α := by
  have hw : ∀ i : Fin 3, 0 < (fun _ : Fin 3 ↦ (1 : ℝ)) i := fun _ ↦ one_pos
  have hP : rowNormalizedAdj (directedCycleAdj 3 (fun _ ↦ 1)) ∈ rowStochastic ℝ (Fin 3) :=
    rowNormalizedAdj_mem_rowStochastic (hasNoDanglingNodes_directedCycleAdj hw)
  rw [hasPageRankRankingControl_iff_lt_pageRankControllability hP hα_pos hα_lt,
    pageRankControllability_rowNormalizedAdj_directedCycleAdj_three]
  exact hα_lt

/-- An asymmetric 3-node loopless directed graph on `Fin 3` without dangling nodes:
node `0` links to `1` ($0 \to 1$), node `1` links to `0` ($1 \to 0$), and node `2` links to `0`
($2 \to 0$). Every node has out-degree $1$, while node `0` has in-degree $2$. -/
def asymmetricThreeGraphAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- Definitional formula for `asymmetricThreeGraphAdj`. -/
theorem asymmetricThreeGraphAdj_def :
    asymmetricThreeGraphAdj =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else 0 :=
  rfl

@[simp, grind =]
theorem asymmetricThreeGraphAdj_apply (i j : Fin 3) :
    asymmetricThreeGraphAdj i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else 0 :=
  rfl

/-- `asymmetricThreeGraphAdj` has no self-loops ($A_{ii} = 0$). -/
theorem asymmetricThreeGraphAdj_diag_eq_zero (i : Fin 3) :
    asymmetricThreeGraphAdj i i = 0 := by
  fin_cases i <;> simp

/-- Every node in `asymmetricThreeGraphAdj` has unit out-degree ($\deg_{\mathrm{out}}(i) = 1$). -/
theorem outDegree_asymmetricThreeGraphAdj (i : Fin 3) :
    outDegree asymmetricThreeGraphAdj i = 1 := by
  rw [outDegree_def]
  fin_cases i <;> simp

/-- `asymmetricThreeGraphAdj` represents a valid loopless network with no dangling nodes. -/
theorem hasNoDanglingNodes_asymmetricThreeGraphAdj :
    HasNoDanglingNodes asymmetricThreeGraphAdj := by
  rw [hasNoDanglingNodes_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · rw [outDegree_asymmetricThreeGraphAdj]
    exact one_pos

/-- Because every node of `asymmetricThreeGraphAdj` has out-degree $1$, its row-normalized
adjacency matrix equals `asymmetricThreeGraphAdj` itself. -/
theorem rowNormalizedAdj_asymmetricThreeGraphAdj :
    rowNormalizedAdj asymmetricThreeGraphAdj = asymmetricThreeGraphAdj := by
  ext i j
  rw [rowNormalizedAdj_apply, outDegree_asymmetricThreeGraphAdj, div_one]

/-- The row-normalized adjacency matrix of `asymmetricThreeGraphAdj` is row-stochastic. -/
theorem rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic :
    rowNormalizedAdj asymmetricThreeGraphAdj ∈ rowStochastic ℝ (Fin 3) :=
  rowNormalizedAdj_mem_rowStochastic hasNoDanglingNodes_asymmetricThreeGraphAdj

/-- The maximum column sum of `rowNormalizedAdj asymmetricThreeGraphAdj` is $2$ (attained at hub
node `0`). -/
theorem sup'_colSum_rowNormalizedAdj_asymmetricThreeGraphAdj :
    (Finset.univ.sup' Finset.univ_nonempty
      fun j : Fin 3 ↦ ∑ i : Fin 3, rowNormalizedAdj asymmetricThreeGraphAdj i j) = 2 := by
  rw [rowNormalizedAdj_asymmetricThreeGraphAdj]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro j _
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
    norm_num
  · have h0 : (2 : ℝ) ≤ ∑ i : Fin 3, asymmetricThreeGraphAdj i 0 := by
      rw [Fin.sum_univ_three]
      simp
      norm_num
    exact h0.trans (Finset.le_sup'
      (fun j : Fin 3 ↦ ∑ i : Fin 3, asymmetricThreeGraphAdj i j) (Finset.mem_univ 0))

/-- The PageRank controllability index $\alpha_0$ of `rowNormalizedAdj asymmetricThreeGraphAdj` is
exactly $1/2$. -/
theorem pageRankControllability_asymmetricThreeGraphAdj :
    pageRankControllability (rowNormalizedAdj asymmetricThreeGraphAdj) = 1 / 2 := by
  rw [pageRankControllability_def, sup'_colSum_rowNormalizedAdj_asymmetricThreeGraphAdj]
  norm_num

/-- Non-vacuity witness for positive ranking controllability: at damping factor
$\alpha = 1/3 < \alpha_0 = 1/2$, the asymmetric 3-node loopless network admits full PageRank
ranking control over all $3! = 6$ strict node orderings. -/
theorem hasPageRankRankingControl_asymmetricThreeGraphAdj_one_third :
    HasPageRankRankingControl (rowNormalizedAdj asymmetricThreeGraphAdj) (1 / 3) := by
  rw [hasPageRankRankingControl_iff_lt_pageRankControllability
    rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic (by norm_num) (by norm_num),
    pageRankControllability_asymmetricThreeGraphAdj]
  norm_num

/-- Non-vacuity witness for the failure of ranking controllability above the threshold $\alpha_0$:
at damping factor $\alpha = 3/4 > \alpha_0 = 1/2$, the asymmetric 3-node loopless network cannot
achieve all node rankings via PageRank personalization. -/
theorem not_hasPageRankRankingControl_asymmetricThreeGraphAdj_three_fourths :
    ¬ HasPageRankRankingControl (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4) := by
  rw [hasPageRankRankingControl_iff_lt_pageRankControllability
    rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic (by norm_num) (by norm_num),
    pageRankControllability_asymmetricThreeGraphAdj]
  norm_num

/-- Non-surjectivity witness for the PageRank simplex map $\pi(G, \alpha, \cdot) : \Delta_3 \to
\Delta_3$: at $\alpha = 3/4$ on `asymmetricThreeGraphAdj`, the barycenter $\tilde{e} \in \Delta_3$
does not lie in the image, so the map is not surjective onto $\Delta_3$. -/
theorem not_surjOn_pageRankVec_asymmetricThreeGraphAdj :
    ¬ Set.SurjOn (pageRankVec (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4))
      (posSimplex (Fin 3)) (posSimplex (Fin 3)) := by
  intro hsurj
  have hmem : simplexBarycenter (Fin 3) ∈
      pageRankVec (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4) '' posSimplex (Fin 3) :=
    hsurj simplexBarycenter_mem_posSimplex
  have hctrl : HasPageRankRankingControl (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4) :=
    (hasPageRankRankingControl_iff_simplexBarycenter_mem
      rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic (by norm_num) (by norm_num)).mpr
      hmem
  exact not_hasPageRankRankingControl_asymmetricThreeGraphAdj_three_fourths hctrl

end ConcreteWitnesses

end

end Papers.arxiv_2211_12929
