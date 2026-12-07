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

public import Papers.arxiv_2211_12929.Biplex
public import Papers.arxiv_2211_12929.MonoplexControl
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Biplex PageRank Simplex Map, Ranking Control, and Comparison Witnesses

Formalization of Equations (IV.7)–(IV.10), Theorem 4.4, and concrete comparison witnesses for
Section 4.1 ("Comparison to the monoplex result") of Gonzalo Contreras-Aso, Regino Criado, and
Miguel Romance, *Can the PageRank centrality be manipulated to obtain any desired ranking?*
(`arXiv:2211.12929v2`).

We formalize:
1. **Geometric Properties of the Biplex PageRank Simplex Map**:
   - Injectivity (`biplexPageRankVec_injective`), open- and closed-simplex preservation
     (`biplexPageRankVec_mapsTo_posSimplex`, `biplexPageRankVec_mapsTo_stdSimplex`), linearity
     (`biplexPageRankVec_smul_add`), convexity (`convex_image_biplexPageRankVec_posSimplex`),
     polytope hull characterization (`image_biplexPageRankVec_stdSimplex_eq_convexHull`), and
     relative openness in the unit-sum hyperplane
     (`isOpen_preimage_biplexPageRankVec_image_posSimplex`).
2. **Characterization of Biplex Ranking Control**:
   - Strict permutation (`HasBiplexRankingControl`), weak permutation
     (`HasBiplexWeakRankingControl`), and full preorder (`HasBiplexFullRankingControl`)
     equivalences via $\max_j \sum_i \mathcal{P}_{ij} < \beta^{-1}$, via barycenter membership
     $\tilde{e} \in \mathrm{Im}(\pi_{\mathrm{BPR}})$, and in rewritten resolvent form
     $\frac{2 - \beta}{1 + \beta} \max_j \sum_i [(I_n - \frac{\beta}{1 + \beta} P)^{-1}]_{ij} <
     \beta^{-1}$.
3. **Intended-Domain Witnesses and Monoplex vs. Biplex Comparison**:
   - Universal biplex ranking control on doubly-stochastic and directed cycle networks $C_n$/$C_3$
     for all $\beta \in (0, 1)$.
   - Exact biplex resolvent and column-sum formula on the asymmetric 3-node loopless graph
     `asymmetricThreeGraphAdj`: biplex ranking control holds at $\beta = 1/2$ (strictly exceeding
     the monoplex threshold $\alpha_0 = 1/2$) and fails at $\beta = 3/4$ (also witnessing
     non-surjectivity of the biplex simplex map).

## Main declarations

- `Papers.arxiv_2211_12929.biplexPageRankVec_injective`,
  `Papers.arxiv_2211_12929.biplexPageRankVec_mapsTo_posSimplex`,
  `Papers.arxiv_2211_12929.biplexPageRankVec_smul_add`,
  `Papers.arxiv_2211_12929.convex_image_biplexPageRankVec_posSimplex`,
  `Papers.arxiv_2211_12929.image_biplexPageRankVec_stdSimplex_eq_convexHull`,
  `Papers.arxiv_2211_12929.isOpen_preimage_biplexPageRankVec_image_posSimplex`,
  `Papers.arxiv_2211_12929.mem_image_biplexPageRankVec_posSimplex_iff`.
- `Papers.arxiv_2211_12929.HasBiplexRankingControl`,
  `Papers.arxiv_2211_12929.HasBiplexWeakRankingControl`,
  `Papers.arxiv_2211_12929.HasBiplexFullRankingControl`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_iff`,
  `Papers.arxiv_2211_12929.hasBiplexWeakRankingControl_iff`,
  `Papers.arxiv_2211_12929.hasBiplexFullRankingControl_iff`,
  `Papers.arxiv_2211_12929.hasBiplexFullRankingControl_iff_simplexBarycenter_mem`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_iff_simplexBarycenter_mem`,
  `Papers.arxiv_2211_12929.sup'_colSum_biplexCalP_eq`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_iff_rewritten`.
- `Papers.arxiv_2211_12929.colSum_biplexCalP_eq_of_colSum_eq_one`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_of_colSum_eq_one`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_directedCycleAdj`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_directedCycleAdj_three`,
  `Papers.arxiv_2211_12929.hasBiplexRankingControl_asymmetricThreeGraphAdj_one_half`,
  `Papers.arxiv_2211_12929.not_hasBiplexRankingControl_asymmetricThreeGraphAdj_three_fourths`,
  `Papers.arxiv_2211_12929.not_surjOn_biplexPageRankVec_asymmetricThreeGraphAdj`.

## Source correspondence

- `biplex.tex`, Section 4:
  - Eq. (IV.7) (`\label{eq-BPRmap}`, lines 72–78) and Eq. (IV.8)
    (`\label{eq-rankingcenter-biplex}`, lines 78–82): `biplexPageRankVec_injective`,
    `biplexPageRankVec_mapsTo_posSimplex`, `biplexPageRankVec_smul_add`,
    `convex_image_biplexPageRankVec_posSimplex`,
    `image_biplexPageRankVec_stdSimplex_eq_convexHull`,
    `isOpen_preimage_biplexPageRankVec_image_posSimplex`,
    `mem_image_biplexPageRankVec_posSimplex_iff`,
    `hasBiplexFullRankingControl_iff_simplexBarycenter_mem`,
    `hasBiplexRankingControl_iff_simplexBarycenter_mem`.
  - Theorem 4.4 (`\label{thm:biplex}`, lines 85–90) and
    Eq. (IV.10) (`\label{eq-biplex-minalpha}`, lines 92–96): `HasBiplexRankingControl`,
    `HasBiplexWeakRankingControl`, `HasBiplexFullRankingControl`, `hasBiplexRankingControl_iff`,
    `hasBiplexWeakRankingControl_iff`, `hasBiplexFullRankingControl_iff`,
    `sup'_colSum_biplexCalP_eq`, `hasBiplexRankingControl_iff_rewritten`.
  - Section 4.1 (lines 99–104): concrete comparison witnesses on $C_n$/$C_3$ and
    `asymmetricThreeGraphAdj`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_12929

open Matrix

@[expose] public section

/-! ### 1. Biplex Simplex Map and Ranking Control Characterization -/

section BiplexRankingControl

variable {V : Type*} [Fintype V]

/-- The biplex PageRank map $v \mapsto \pi_{\mathrm{BPR}}(P, \beta, v)$ is injective for
$P \in \mathrm{rowStochastic}(\mathbb{R}, V)$ and $\beta \in (0, 1)$. -/
theorem biplexPageRankVec_injective [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    Function.Injective (biplexPageRankVec P β) :=
  Function.LeftInverse.injective (biplexPersonalizationVec_biplexPageRankVec hP hβ_pos hβ_lt)

/-- The biplex PageRank map sends the open probability simplex $\Delta_n$ into itself. -/
theorem biplexPageRankVec_mapsTo_posSimplex [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    Set.MapsTo (biplexPageRankVec P β) (posSimplex V) (posSimplex V) := by
  intro v hv
  rw [mem_posSimplex_iff] at hv ⊢
  exact isPosProbVec_biplexPageRankVec hP hβ_pos hβ_lt hv

/-- The biplex PageRank map sends the closed probability simplex `Convexity.StdSimplex ℝ V`
into itself. -/
theorem biplexPageRankVec_mapsTo_stdSimplex [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    Set.MapsTo (biplexPageRankVec P β)
      (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights)
      (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
  intro v hv
  rw [← isProbVec_iff_mem_stdSimplex] at hv ⊢
  exact isProbVec_biplexPageRankVec hP hβ_pos hβ_lt hv

/-- Linearity of `biplexPageRankVec` in the personalization vector $v$. -/
theorem biplexPageRankVec_smul_add [DecidableEq V] (P : Matrix V V ℝ) (β a b : ℝ)
    (u w : V → ℝ) :
    biplexPageRankVec P β (a • u + b • w) =
      a • biplexPageRankVec P β u + b • biplexPageRankVec P β w := by
  simp only [biplexPageRankVec_def, biplexUpperVec_def, biplexLowerVec_def, add_vecMul,
    smul_vecMul, smul_add]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bundled linear map `v ↦ biplexPageRankVec P β v` on `V → ℝ`. -/
private noncomputable def biplexPageRankLinearMap [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := biplexPageRankVec P β
  map_add' u w := by
    simpa only [one_smul] using biplexPageRankVec_smul_add P β 1 1 u w
  map_smul' c u := by
    simpa only [zero_smul, add_zero, RingHom.id_apply] using biplexPageRankVec_smul_add P β c 0 u 0

/-- The image $\pi_{\mathrm{BPR}}(P, \beta, \Delta_n)$ of the open probability simplex is
convex. -/
theorem convex_image_biplexPageRankVec_posSimplex [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    Convex ℝ (biplexPageRankVec P β '' posSimplex V) :=
  convex_posSimplex.linear_image (biplexPageRankLinearMap P β)

/-- Polytope characterization of the biplex PageRank map: the image of the closed standard simplex
equals the convex hull of $\{\pi_{\mathrm{BPR}}(P, \beta, e_i) \mid i \in V\}$. -/
theorem image_biplexPageRankVec_stdSimplex_eq_convexHull [DecidableEq V] (P : Matrix V V ℝ)
    (β : ℝ) :
    biplexPageRankVec P β '' (Set.range fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) =
      convexHull ℝ (Set.range fun i : V ↦ biplexPageRankVec P β (Pi.single i 1)) := by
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
  change (biplexPageRankLinearMap P β) ''
      convexHull ℝ (Set.range fun i : V ↦ Pi.single i (1 : ℝ)) = _
  rw [LinearMap.image_convexHull, ← Set.range_comp]
  rfl

/-- Exact characterization of the image of the open simplex $\Delta_n$ under
`biplexPageRankVec P β` via `IsAchievableCentrality (biplexCalP P β) β`. -/
theorem mem_image_biplexPageRankVec_posSimplex_iff [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) (π : V → ℝ) :
    π ∈ biplexPageRankVec P β '' posSimplex V ↔
      IsAchievableCentrality (biplexCalP P β) β π := by
  rw [isAchievableCentrality_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_posSimplex_iff] at hv
    have hπ : IsPosProbVec (biplexPageRankVec P β v) :=
      isPosProbVec_biplexPageRankVec hP hβ_pos hβ_lt hv
    refine ⟨hπ.pos, hπ.sum_eq_one, ?_⟩
    exact (exists_isPosProbVec_biplexPageRankVec_eq_iff hP hβ_pos hβ_lt hπ).mp ⟨v, hv, rfl⟩
  · rintro ⟨hpos, hsum, hcond⟩
    have hπ : IsPosProbVec π := isPosProbVec_iff.mpr ⟨hpos, hsum⟩
    rcases (exists_isPosProbVec_biplexPageRankVec_eq_iff hP hβ_pos hβ_lt hπ).mpr hcond with
      ⟨v, hv, hv_eq⟩
    exact ⟨v, mem_posSimplex_iff.mpr hv, hv_eq⟩

/-- Relative openness of $\mathrm{Im}(\pi_{\mathrm{BPR}}) = \pi_{\mathrm{BPR}}(P, \beta, \Delta_n)$
in the unit-sum hyperplane $\{x \in \mathbb{R}^V \mid \sum_i x_i = 1\}$. -/
theorem isOpen_preimage_biplexPageRankVec_image_posSimplex [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    IsOpen {x : {y : V → ℝ // ∑ i, y i = 1} |
      x.val ∈ biplexPageRankVec P β '' posSimplex V} := by
  have hset :
      {x : {y : V → ℝ // ∑ i, y i = 1} | x.val ∈ biplexPageRankVec P β '' posSimplex V} =
        (⋂ i : V, {x : {y : V → ℝ // ∑ k, y k = 1} | (0 : ℝ) < x.val i}) ∩
          (⋂ j : V, {x : {y : V → ℝ // ∑ k, y k = 1} |
            β * (x.val ᵥ* biplexCalP P β) j < x.val j}) := by
    ext ⟨y, hy⟩
    simp only [Set.mem_ofPred_eq, mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt,
      isAchievableCentrality_iff, Set.mem_inter_iff, Set.mem_iInter, hy, true_and]
  rw [hset]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_iInter_of_finite fun j ↦ ?_)
  · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  · have hcont_mul :
        Continuous fun x : {y : V → ℝ // ∑ k, y k = 1} ↦
          β * (x.val ᵥ* biplexCalP P β) j := by
      have hvec : Continuous fun y : V → ℝ ↦ (y ᵥ* biplexCalP P β) j := by
        simp only [vecMul, dotProduct]
        fun_prop
      exact continuous_const.mul (hvec.comp continuous_subtype_val)
    exact isOpen_lt hcont_mul ((continuous_apply j).comp continuous_subtype_val)

/-- Any point belonging to the open-simplex image $\pi_{\mathrm{BPR}}(P, \beta, \Delta_n)$ avoids
its relative topological boundary (`frontier`) in the unit-sum hyperplane. -/
theorem notMem_frontier_preimage_biplexPageRankVec_image_posSimplex [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {x : {y : V → ℝ // ∑ i, y i = 1}} (hx : x.val ∈ biplexPageRankVec P β '' posSimplex V) :
    x ∉ frontier {z : {y : V → ℝ // ∑ i, y i = 1} |
      z.val ∈ biplexPageRankVec P β '' posSimplex V} := by
  have hopen := isOpen_preimage_biplexPageRankVec_image_posSimplex hP hβ_pos hβ_lt
  rw [frontier, hopen.interior_eq]
  exact fun h ↦ h.2 hx

/-- Strict permutation biplex ranking controllability on `Fin n`: for every node permutation
$\sigma \in S_n$, there exists a strictly positive personalization vector $v \in \Delta_n$ such
that $\pi_{\mathrm{BPR}}(P, \beta, v)$ strictly orders the nodes according to $\sigma$. -/
def HasBiplexRankingControl {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    ∃ v : Fin n → ℝ, IsPosProbVec v ∧ StrictlyOrdersNodesBy (biplexPageRankVec P β v) σ

/-- Definitional unfolding of `HasBiplexRankingControl`. -/
theorem hasBiplexRankingControl_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    HasBiplexRankingControl P β ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ StrictlyOrdersNodesBy (biplexPageRankVec P β v) σ :=
  Iff.rfl

@[simp, grind =]
theorem hasBiplexRankingControl_iff_def {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} :
    HasBiplexRankingControl P β ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ StrictlyOrdersNodesBy (biplexPageRankVec P β v) σ :=
  Iff.rfl

/-- Weak permutation biplex ranking controllability on `Fin n`: for every node permutation
$\sigma \in S_n$, there exists a strictly positive personalization vector $v \in \Delta_n$ such
that $\pi_{\mathrm{BPR}}(P, \beta, v)$ weakly orders the nodes according to $\sigma$. -/
def HasBiplexWeakRankingControl {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    ∃ v : Fin n → ℝ, IsPosProbVec v ∧ OrdersNodesBy (biplexPageRankVec P β v) σ

/-- Definitional unfolding of `HasBiplexWeakRankingControl`. -/
theorem hasBiplexWeakRankingControl_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    HasBiplexWeakRankingControl P β ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ OrdersNodesBy (biplexPageRankVec P β v) σ :=
  Iff.rfl

@[simp, grind =]
theorem hasBiplexWeakRankingControl_iff_def {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} :
    HasBiplexWeakRankingControl P β ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∃ v : Fin n → ℝ, IsPosProbVec v ∧ OrdersNodesBy (biplexPageRankVec P β v) σ :=
  Iff.rfl

/-- Universal (full) biplex ranking controllability on $V$: for every target score vector
$r : V \to \mathbb{R}$ (including rankings with arbitrary ties), there exists $v \in \Delta_n$
such that $\pi_{\mathrm{BPR}}(P, \beta, v)$ induces the same pairwise node ranking as $r$. -/
def HasBiplexFullRankingControl [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) : Prop :=
  ∀ r : V → ℝ,
    ∃ v : V → ℝ, IsPosProbVec v ∧ SameRanking (biplexPageRankVec P β v) r

/-- Definitional unfolding of `HasBiplexFullRankingControl`. -/
theorem hasBiplexFullRankingControl_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    HasBiplexFullRankingControl P β ↔
      ∀ r : V → ℝ, ∃ v : V → ℝ, IsPosProbVec v ∧ SameRanking (biplexPageRankVec P β v) r :=
  Iff.rfl

@[simp, grind =]
theorem hasBiplexFullRankingControl_iff_def [DecidableEq V] {P : Matrix V V ℝ} {β : ℝ} :
    HasBiplexFullRankingControl P β ↔
      ∀ r : V → ℝ, ∃ v : V → ℝ, IsPosProbVec v ∧ SameRanking (biplexPageRankVec P β v) r :=
  Iff.rfl

/-- Analytical characterization of strict permutation biplex ranking control: given
$P \in \mathrm{rowStochastic}(\mathbb{R}, \mathrm{Fin}\, n)$ and $\beta \in (0, 1)$, any strict
node ranking is achievable under biplex PageRank if and only if
$\max_j \sum_i \mathcal{P}_{ij} < \beta^{-1}$. -/
theorem hasBiplexRankingControl_iff {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexRankingControl P β ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, biplexCalP P β i j) < β⁻¹ := by
  rw [hasBiplexRankingControl_def,
    ← exists_isAchievableCentrality_strictlyOrdersNodesBy_iff (M := biplexCalP P β) hβ_pos]
  refine forall_congr' fun σ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hord⟩
    refine ⟨biplexPageRankVec P β v, ?_, hord⟩
    exact (mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt _).mp
      ⟨v, mem_posSimplex_iff.mpr hv, rfl⟩
  · rintro ⟨π, hπ, hord⟩
    rcases (mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt π).mpr hπ with
      ⟨v, hv, rfl⟩
    exact ⟨v, mem_posSimplex_iff.mp hv, hord⟩

/-- Analytical characterization of weak permutation biplex ranking control: given
$P \in \mathrm{rowStochastic}(\mathbb{R}, \mathrm{Fin}\, n)$ and $\beta \in (0, 1)$, any weak
node permutation ordering is achievable under biplex PageRank if and only if
$\max_j \sum_i \mathcal{P}_{ij} < \beta^{-1}$. -/
theorem hasBiplexWeakRankingControl_iff {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexWeakRankingControl P β ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, biplexCalP P β i j) < β⁻¹ := by
  rw [hasBiplexWeakRankingControl_def,
    ← exists_isAchievableCentrality_ordersNodesBy_iff (M := biplexCalP P β) hβ_pos]
  refine forall_congr' fun σ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hord⟩
    refine ⟨biplexPageRankVec P β v, ?_, hord⟩
    exact (mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt _).mp
      ⟨v, mem_posSimplex_iff.mpr hv, rfl⟩
  · rintro ⟨π, hπ, hord⟩
    rcases (mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt π).mpr hπ with
      ⟨v, hv, rfl⟩
    exact ⟨v, mem_posSimplex_iff.mp hv, hord⟩

/-- Analytical characterization of full biplex ranking control on general $V$: given
$P \in \mathrm{rowStochastic}(\mathbb{R}, V)$ and $\beta \in (0, 1)$, every target score ranking
$r : V \to \mathbb{R}$ is inducible under biplex PageRank if and only if every column sum of
$\mathcal{P}$ is strictly less than $\beta^{-1}$. -/
theorem hasBiplexFullRankingControl_iff [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexFullRankingControl P β ↔
      ∀ j : V, ∑ i : V, biplexCalP P β i j < β⁻¹ := by
  rw [hasBiplexFullRankingControl_def,
    ← exists_isAchievableCentrality_sameRanking_iff (M := biplexCalP P β) hβ_pos]
  refine forall_congr' fun r ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hrank⟩
    refine ⟨biplexPageRankVec P β v, ?_, hrank⟩
    exact (mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt _).mp
      ⟨v, mem_posSimplex_iff.mpr hv, rfl⟩
  · rintro ⟨π, hπ, hrank⟩
    rcases (mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt π).mpr hπ with
      ⟨v, hv, rfl⟩
    exact ⟨v, mem_posSimplex_iff.mp hv, hrank⟩

/-- Geometric barycenter criterion for full biplex ranking control: full biplex ranking control
holds if and only if the simplex barycenter $\tilde{e} = \frac{1}{|V|} e$ lies in the open-simplex
image $\pi_{\mathrm{BPR}}(P, \beta, \Delta_n)$. -/
theorem hasBiplexFullRankingControl_iff_simplexBarycenter_mem [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexFullRankingControl P β ↔
      simplexBarycenter V ∈ biplexPageRankVec P β '' posSimplex V := by
  rw [hasBiplexFullRankingControl_iff hP hβ_pos hβ_lt,
    mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt,
    isAchievableCentrality_simplexBarycenter_iff hβ_pos]

/-- Geometric barycenter criterion for strict permutation biplex ranking control on `Fin n`. -/
theorem hasBiplexRankingControl_iff_simplexBarycenter_mem {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexRankingControl P β ↔
      simplexBarycenter (Fin n) ∈ biplexPageRankVec P β '' posSimplex (Fin n) := by
  rw [hasBiplexRankingControl_iff hP hβ_pos hβ_lt,
    mem_image_biplexPageRankVec_posSimplex_iff hP hβ_pos hβ_lt,
    isAchievableCentrality_simplexBarycenter_iff_sup'_lt hβ_pos]

/-- Column-sum supremum identity for $\mathcal{P}$:
$\max_j \sum_i \mathcal{P}_{ij} =
\frac{2 - \beta}{1 + \beta} \max_j \sum_i [(I_n - \frac{\beta}{1 + \beta} P)^{-1}]_{ij}$. -/
theorem sup'_colSum_biplexCalP_eq {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 2) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, biplexCalP P β i j) =
      ((2 - β) / (1 + β)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - (β / (1 + β)) • P)⁻¹ i j) := by
  have hc_nn : 0 ≤ (2 - β) / (1 + β) := div_nonneg (by linarith) (by linarith)
  have hcol : ∀ j : Fin n,
      ∑ i : Fin n, biplexCalP P β i j =
        ((2 - β) / (1 + β)) *
          ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - (β / (1 + β)) • P)⁻¹ i j := by
    intro j
    rw [biplexCalP_eq_div_smul_inv P hβ_nn]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp_rw [hcol]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro j _
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup'
        (fun k ↦ ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - (β / (1 + β)) • P)⁻¹ i k)
        (Finset.mem_univ j))
      hc_nn
  · rcases hc_nn.eq_or_lt with hc_zero | hc_pos
    · have hc0 : (2 - β) / (1 + β) = 0 := hc_zero.symm
      simp [hc0]
    · rw [← le_div_iff₀' hc_pos, Finset.sup'_le_iff]
      intro j _
      rw [le_div_iff₀' hc_pos]
      exact Finset.le_sup'
        (fun k ↦
          ((2 - β) / (1 + β)) *
            ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - (β / (1 + β)) • P)⁻¹ i k)
        (Finset.mem_univ j)

/-- Rewritten characterization of biplex ranking control in terms of the damped resolvent
$(I_n - \frac{\beta}{1 + \beta} P)^{-1}$. -/
theorem hasBiplexRankingControl_iff_rewritten {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexRankingControl P β ↔
      ((2 - β) / (1 + β)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          ∑ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - (β / (1 + β)) • P)⁻¹ i j) < β⁻¹ := by
  rw [hasBiplexRankingControl_iff hP hβ_pos hβ_lt,
    sup'_colSum_biplexCalP_eq P hβ_pos.le (by linarith)]

end BiplexRankingControl

/-! ### 2. Doubly-Stochastic, Directed Cycle, and Asymmetric Comparison Witnesses -/

section ConcreteBiplexWitnesses

variable {V : Type*} [Fintype V]

/-- For any row-stochastic matrix $P$ whose column sums all equal $1$ (i.e. $P$ is doubly
stochastic), every column sum of $(I_n - c P)^{-1}$ equals $(1 - c)^{-1}$ for $0 \le c < 1$. -/
theorem colSum_inv_one_sub_smul_eq_of_colSum_eq_one [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) (hcol : ∀ j : V, ∑ i : V, P i j = 1)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1) (j : V) :
    ∑ i : V, ((1 : Matrix V V ℝ) - c • P)⁻¹ i j = (1 - c)⁻¹ := by
  set M : Matrix V V ℝ := (1 : Matrix V V ℝ) - c • P
  have hdet : IsUnit M.det := isUnit_det_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP
  have h1P : (1 : V → ℝ) ᵥ* P = (1 : V → ℝ) := by
    ext k
    simp [vecMul, dotProduct, hcol k]
  have h1M : (1 : V → ℝ) ᵥ* M = (1 - c) • (1 : V → ℝ) := by
    rw [vecMul_sub, vecMul_one, vecMul_smul, h1P, sub_smul, one_smul]
  have hinv : ((1 : V → ℝ) ᵥ* M) ᵥ* M⁻¹ = (1 : V → ℝ) := by
    rw [vecMul_vecMul, mul_nonsing_inv M hdet, vecMul_one]
  rw [h1M, smul_vecMul] at hinv
  have hc_ne : 1 - c ≠ 0 := by linarith
  have h1Minv : (1 : V → ℝ) ᵥ* M⁻¹ = (1 - c)⁻¹ • (1 : V → ℝ) := by
    calc
      (1 : V → ℝ) ᵥ* M⁻¹ = (1 - c)⁻¹ • ((1 - c) • ((1 : V → ℝ) ᵥ* M⁻¹)) := by
        rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      _ = (1 - c)⁻¹ • (1 : V → ℝ) := by rw [hinv]
  have hj := congr_fun h1Minv j
  simpa [vecMul, dotProduct] using hj

/-- For any doubly-stochastic matrix $P$ and $\beta \ge 0$, every column sum of $\mathcal{P}$
equals $2 - \beta$. -/
theorem colSum_biplexCalP_eq_of_colSum_eq_one [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) (hcol : ∀ j : V, ∑ i : V, P i j = 1)
    {β : ℝ} (hβ_nn : 0 ≤ β) (j : V) :
    ∑ i : V, biplexCalP P β i j = 2 - β := by
  have h1β_pos : 0 < 1 + β := by linarith
  have hdiv_nn : 0 ≤ β / (1 + β) := div_nonneg hβ_nn h1β_pos.le
  have hdiv_lt : β / (1 + β) < 1 := (div_lt_one h1β_pos).mpr (by linarith)
  rw [biplexCalP_eq_div_smul_inv P hβ_nn]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [colSum_inv_one_sub_smul_eq_of_colSum_eq_one hP hcol hdiv_nn hdiv_lt j]
  have h1β_ne : 1 + β ≠ 0 := h1β_pos.ne'
  field_simp
  ring

/-- Every doubly-stochastic matrix $P$ on `Fin n` (`[NeZero n]`) enjoys full strict permutation
biplex ranking control (`HasBiplexRankingControl P β`) for all $\beta \in (0, 1)$. -/
theorem hasBiplexRankingControl_of_colSum_eq_one {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    (hcol : ∀ j : Fin n, ∑ i : Fin n, P i j = 1) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexRankingControl P β := by
  rw [hasBiplexRankingControl_iff hP hβ_pos hβ_lt, Finset.sup'_lt_iff]
  intro j _
  rw [colSum_biplexCalP_eq_of_colSum_eq_one hP hcol hβ_pos.le j, ← one_div, lt_div_iff₀ hβ_pos]
  have hsq : 0 < (1 - β) ^ 2 := sq_pos_of_pos (sub_pos.mpr hβ_lt)
  linarith [show (2 - β) * β = 1 - (1 - β) ^ 2 by ring]

/-- Every column sum of the row-normalized adjacency matrix of a positively weighted directed
$n$-cycle $C_n$ equals $1$. -/
theorem colSum_rowNormalizedAdj_directedCycleAdj {n : ℕ} [NeZero n] {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (j : Fin n) :
    ∑ i : Fin n, rowNormalizedAdj (directedCycleAdj n w) i j = 1 := by
  rw [rowNormalizedAdj_directedCycleAdj hw]
  have h_ite :
      (∑ i : Fin n, (Matrix.of fun i j : Fin n ↦ if j = i + 1 then (1 : ℝ) else 0) i j) =
        ∑ i : Fin n, if i = j - 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [of_apply]
    have hiff : j = i + 1 ↔ i = j - 1 :=
      ⟨fun h ↦ eq_sub_iff_add_eq.mpr h.symm, fun h ↦ (eq_sub_iff_add_eq.mp h).symm⟩
    simp only [hiff]
  rw [h_ite]
  simp

/-- On any positively weighted directed cycle $C_n$, biplex PageRank achieves full strict ranking
control (`HasBiplexRankingControl`) for every damping factor $\beta \in (0, 1)$. -/
theorem hasBiplexRankingControl_directedCycleAdj {n : ℕ} [NeZero n] {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    HasBiplexRankingControl (rowNormalizedAdj (directedCycleAdj n w)) β :=
  hasBiplexRankingControl_of_colSum_eq_one
    (rowNormalizedAdj_mem_rowStochastic (hasNoDanglingNodes_directedCycleAdj hw))
    (colSum_rowNormalizedAdj_directedCycleAdj hw) hβ_pos hβ_lt

/-- Concrete intended-domain witness on the $3$-node unweighted directed cycle $C_3$:
`HasBiplexRankingControl` holds for every damping factor $\beta \in (0, 1)$. -/
theorem hasBiplexRankingControl_directedCycleAdj_three {β : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < 1) :
    HasBiplexRankingControl (rowNormalizedAdj (directedCycleAdj 3 (fun _ ↦ 1))) β :=
  hasBiplexRankingControl_directedCycleAdj (fun _ ↦ one_pos) hβ_pos hβ_lt

/-- Closed-form damped resolvent $(I_3 - r P)^{-1}$ for `asymmetricThreeGraphAdj` with
$|r| < 1$. -/
private lemma inv_one_sub_smul_asymmetricThreeGraphAdj {r : ℝ} (hr : 1 - r ^ 2 ≠ 0) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - r • asymmetricThreeGraphAdj)⁻¹ =
      (1 - r ^ 2)⁻¹ • Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then r
        else if i = 1 ∧ j = 0 then r
        else if i = 1 ∧ j = 1 then 1
        else if i = 2 ∧ j = 0 then r
        else if i = 2 ∧ j = 1 then r ^ 2
        else if i = 2 ∧ j = 2 then 1 - r ^ 2
        else 0 := by
  refine inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [asymmetricThreeGraphAdj_apply, Matrix.sub_apply, Matrix.smul_apply] <;>
    field_simp <;> ring

/-- Exact biplex ranking control witness on `asymmetricThreeGraphAdj` at $\beta = 1/2$: whereas
standard PageRank loses ranking control at $\alpha = \alpha_0 = 1/2$, biplex PageRank retains
full strict ranking control at $\beta = 1/2$ because
$\max_j \sum_i \mathcal{P}_{ij} = 15/8 < 2 = (1/2)^{-1}$. -/
theorem hasBiplexRankingControl_asymmetricThreeGraphAdj_one_half :
    HasBiplexRankingControl (rowNormalizedAdj asymmetricThreeGraphAdj) (1 / 2) := by
  rw [hasBiplexRankingControl_iff_rewritten
    rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic (by norm_num) (by norm_num),
    rowNormalizedAdj_asymmetricThreeGraphAdj]
  have hr : ((1 / 2 : ℝ) / (1 + 1 / 2)) = 1 / 3 := by norm_num
  rw [hr, inv_one_sub_smul_asymmetricThreeGraphAdj (by norm_num)]
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦
        ∑ i : Fin 3, ((1 - (1 / 3 : ℝ) ^ 2)⁻¹ • Matrix.of fun i j : Fin 3 ↦
          if i = 0 ∧ j = 0 then (1 : ℝ)
          else if i = 0 ∧ j = 1 then 1 / 3
          else if i = 1 ∧ j = 0 then 1 / 3
          else if i = 1 ∧ j = 1 then 1
          else if i = 2 ∧ j = 0 then 1 / 3
          else if i = 2 ∧ j = 1 then (1 / 3) ^ 2
          else if i = 2 ∧ j = 2 then 1 - (1 / 3) ^ 2
          else 0) i j) ≤ 15 / 8 := by
    rw [Finset.sup'_le_iff]
    intro j _
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp <;> norm_num
  have hcoeff : (2 - (1 / 2 : ℝ)) / (1 + 1 / 2) = 1 := by norm_num
  rw [hcoeff, one_mul]
  linarith

/-- Non-vacuity witness for failure of biplex ranking control on `asymmetricThreeGraphAdj`:
at $\beta = 3/4$, $\max_j \sum_i \mathcal{P}_{ij} = 13/8 > 4/3 = (3/4)^{-1}$, so biplex PageRank
does not achieve all strict node rankings. -/
theorem not_hasBiplexRankingControl_asymmetricThreeGraphAdj_three_fourths :
    ¬ HasBiplexRankingControl (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4) := by
  rw [hasBiplexRankingControl_iff_rewritten
    rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic (by norm_num) (by norm_num),
    rowNormalizedAdj_asymmetricThreeGraphAdj]
  have hr : ((3 / 4 : ℝ) / (1 + 3 / 4)) = 3 / 7 := by norm_num
  rw [hr, inv_one_sub_smul_asymmetricThreeGraphAdj (by norm_num)]
  have hcol0 :
      (91 / 40 : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦
          ∑ i : Fin 3, ((1 - (3 / 7 : ℝ) ^ 2)⁻¹ • Matrix.of fun i j : Fin 3 ↦
            if i = 0 ∧ j = 0 then (1 : ℝ)
            else if i = 0 ∧ j = 1 then 3 / 7
            else if i = 1 ∧ j = 0 then 3 / 7
            else if i = 1 ∧ j = 1 then 1
            else if i = 2 ∧ j = 0 then 3 / 7
            else if i = 2 ∧ j = 1 then (3 / 7) ^ 2
            else if i = 2 ∧ j = 2 then 1 - (3 / 7) ^ 2
            else 0) i j := by
    refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin 3 ↦
      ∑ i : Fin 3, ((1 - (3 / 7 : ℝ) ^ 2)⁻¹ • Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then (1 : ℝ)
        else if i = 0 ∧ j = 1 then 3 / 7
        else if i = 1 ∧ j = 0 then 3 / 7
        else if i = 1 ∧ j = 1 then 1
        else if i = 2 ∧ j = 0 then 3 / 7
        else if i = 2 ∧ j = 1 then (3 / 7) ^ 2
        else if i = 2 ∧ j = 2 then 1 - (3 / 7) ^ 2
        else 0) i j) (Finset.mem_univ 0))
    rw [Fin.sum_univ_three]
    simp
    norm_num
  have hcoeff : (2 - (3 / 4 : ℝ)) / (1 + 3 / 4) = 5 / 7 := by norm_num
  rw [hcoeff]
  linarith

/-- Non-surjectivity witness for the biplex PageRank simplex map
$\pi_{\mathrm{BPR}}(G, \beta, \cdot) : \Delta_3 \to \Delta_3$: at $\beta = 3/4$ on
`asymmetricThreeGraphAdj`, the barycenter $\tilde{e} \in \Delta_3$ is omitted from the image. -/
theorem not_surjOn_biplexPageRankVec_asymmetricThreeGraphAdj :
    ¬ Set.SurjOn (biplexPageRankVec (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4))
      (posSimplex (Fin 3)) (posSimplex (Fin 3)) := by
  intro hsurj
  have hmem : simplexBarycenter (Fin 3) ∈
      biplexPageRankVec (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4) ''
        posSimplex (Fin 3) :=
    hsurj simplexBarycenter_mem_posSimplex
  have hctrl : HasBiplexRankingControl (rowNormalizedAdj asymmetricThreeGraphAdj) (3 / 4) :=
    (hasBiplexRankingControl_iff_simplexBarycenter_mem
      rowNormalizedAdj_asymmetricThreeGraphAdj_mem_rowStochastic (by norm_num) (by norm_num)).mpr
      hmem
  exact not_hasBiplexRankingControl_asymmetricThreeGraphAdj_three_fourths hctrl

end ConcreteBiplexWitnesses

end

end Papers.arxiv_2211_12929
