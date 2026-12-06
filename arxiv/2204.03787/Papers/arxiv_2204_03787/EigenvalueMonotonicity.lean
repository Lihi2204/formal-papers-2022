module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.JoinSpectra

import Papers.arxiv_2204_03787.WeylEquality
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Eigenvalue and Spectral Radius Monotonicity for $RD_\alpha(G)$

This module establishes edge-addition and parameter monotonicity properties of the sorted
eigenvalues and spectral radius of the generalized reciprocal distance matrix $RD_\alpha(G)$,
together with the bipartite spectral radius bound and its strict equality characterization and
counterexample at $\alpha = 1$, under standard Lean axioms.

## Main declarations

- **Edge-addition eigenvalue monotonicity and complete-graph upper bound**:
  `reciprocalDistMatrix_le_of_le`, `reciprocalTransmission_le_of_le`,
  `dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum`,
  `genReciprocalDistMatrix_sub_posSemidef_of_le`, `genReciprocalDistEigenvalues_mono_of_le`,
  `genReciprocalDistEigenvalues_le_sup_edge`, `genReciprocalDistEigenvalues_le_top_of_pos`.
- **Strict spectral radius monotonicity and bipartite upper bound**:
  `Connected.genReciprocalDistSpectralRadius_lt_of_lt`,
  `Connected.genReciprocalDistSpectralRadius_lt_sup_edge`,
  `Connected.genReciprocalDistSpectralRadius_mono_of_le`,
  `Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le`,
  `Connected.genReciprocalDistSpectralRadius_le_of_isBipartiteWith`,
  `Connected.genReciprocalDistSpectralRadius_eq_iff_of_isBipartiteWith`,
  `genReciprocalDistSpectralRadius_one_pathGraph_four_bipartite_errata`.
- **Parameter monotonicity in $\alpha$ and transmission-regular equality criterion**:
  `genReciprocalDistEigenvalues_mono_of_param_le`,
  `Connected.genReciprocalDistEigenvalues_mono_of_le`,
  `Connected.genReciprocalDistEigenvalues_lt_zero_of_pos`,
  `Connected.genReciprocalDistEigenvalues_eq_iff_of_lt`,
  `Connected.genReciprocalDistEigenvalues_zero_le`,
  `Connected.genReciprocalDistEigenvalues_le_sortedReciprocalTransmission`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 3
(Lines 314–389):
- Proposition 3.2 (Lines 314–331): `genReciprocalDistMatrix_sub_posSemidef_of_le`,
  `genReciprocalDistEigenvalues_mono_of_le`, `genReciprocalDistEigenvalues_le_sup_edge`.
- Complete-graph eigenvalue upper bound (Lines 333–337):
  `genReciprocalDistEigenvalues_le_top_of_pos`.
- Proposition 3.3 (Lines 339–345): `Connected.genReciprocalDistSpectralRadius_lt_of_lt`,
  `Connected.genReciprocalDistSpectralRadius_lt_sup_edge`,
  `Connected.genReciprocalDistSpectralRadius_mono_of_le`,
  `Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le`.
- Corollary 3.4 (Lines 347–359):
  `Connected.genReciprocalDistSpectralRadius_le_of_isBipartiteWith`,
  `Connected.genReciprocalDistSpectralRadius_eq_iff_of_isBipartiteWith`, and the verified
  counterexample at $\alpha = 1$
  `genReciprocalDistSpectralRadius_one_pathGraph_four_bipartite_errata`.
- Proposition 3.5 (Lines 361–381): `genReciprocalDistEigenvalues_mono_of_param_le`,
  `Connected.genReciprocalDistEigenvalues_mono_of_le`,
  `Connected.genReciprocalDistEigenvalues_lt_zero_of_pos`,
  `Connected.genReciprocalDistEigenvalues_eq_iff_of_lt`.
- Corollary 3.6 (Lines 383–389): `Connected.genReciprocalDistEigenvalues_zero_le`,
  `Connected.genReciprocalDistEigenvalues_le_sortedReciprocalTransmission`.

## Formalization Notes

- Corollary 3.4 (Lines 347–359) claims that equality in the bipartite upper bound holds if and
  only if $G = K_{a, n-a}$ without restricting $\alpha < 1$. At $\alpha = 1$, the path graph
  $P_4$ (`SimpleGraph.pathGraph 4`) with parts $\{0, 2\}$ and $\{1, 3\}$ achieves equality
  $\rho(RD_1(P_4)) = 5/2$ without being isomorphic to $K_{2,2}$
  (`genReciprocalDistSpectralRadius_one_pathGraph_four_bipartite_errata`). The sharp equivalence
  holds for $0 \le \alpha < 1$.
- Note: Proposition 3.5's inequality $\lambda_i(RD_\beta(G)) \le \lambda_i(RD_\alpha(G))$ holds
  for arbitrary finite simple graphs $G$ and arbitrary real parameters $\beta \le \alpha$
  (`genReciprocalDistEigenvalues_mono_of_param_le` and
  `Connected.genReciprocalDistEigenvalues_mono_of_le`), without requiring $0 \le \beta$ or
  $\alpha \le 1$; likewise Corollary 3.6's lower and upper bounds hold for $0 \le \alpha$ and
  $\alpha \le 1$, respectively.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. Edge-Addition Eigenvalue Monotonicity and Upper Bound -/

section EdgeMonotonicity

private lemma eigenvalues₀_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card V)) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  subst hAB; rfl

/-- Entrywise monotonicity of `reciprocalDistMatrix` under subgraph inclusion `G ≤ G'`. -/
theorem reciprocalDistMatrix_le_of_le {V : Type*} {G G' : SimpleGraph V} (hGG' : G ≤ G')
    (u v : V) : reciprocalDistMatrix G u v ≤ reciprocalDistMatrix G' u v := by
  rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply]
  change (((G.edist u v).toNat : ℝ))⁻¹ ≤ (((G'.edist u v).toNat : ℝ))⁻¹
  have hanti : G'.edist u v ≤ G.edist u v := SimpleGraph.edist_anti hGG'
  cases ha : G.edist u v with
  | top =>
    simp only [ENat.toNat_top, Nat.cast_zero, inv_zero]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  | coe k =>
    have hb_ne : G'.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) (ha ▸ hanti)
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hb_ne
    have hmk : m ≤ k := Nat.cast_le.mp (hm ▸ ha ▸ hanti)
    simp only [hm, ENat.toNat_natCast]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have huv : u = v := SimpleGraph.edist_eq_zero_iff.mp hm
      have hk0 : k = 0 :=
        Nat.cast_injective (ha.symm.trans (SimpleGraph.edist_eq_zero_iff.mpr huv))
      simp [hk0]
    · exact inv_anti₀ (Nat.cast_pos.mpr hm_pos) (Nat.cast_le.mpr hmk)

/-- Vertex-wise monotonicity of `reciprocalTransmission` under subgraph inclusion `G ≤ G'`. -/
theorem reciprocalTransmission_le_of_le {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hGG' : G ≤ G') (u : V) :
    reciprocalTransmission G u ≤ reciprocalTransmission G' u := by
  rw [reciprocalTransmission_def, reciprocalTransmission_def]
  exact Finset.sum_le_sum fun v _ ↦ reciprocalDistMatrix_le_of_le hGG' u v

/-- Symmetric double-sum expansion of the quadratic-form difference
`x ⬝ᵥ (RD_α(G') *ᵥ x) - x ⬝ᵥ (RD_α(G) *ᵥ x)` in terms of pairwise reciprocal-distance
differences. -/
theorem dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum {V : Type*} [Fintype V]
    [DecidableEq V] (α : ℝ) (G' G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) *
          (α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * x u * x v) := by
  let d : V → V → ℝ := fun u v ↦ reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v
  have hd_sym : ∀ u v : V, d v u = d u v := fun u v ↦ by
    simp only [d, reciprocalDistMatrix_apply, G'.dist_comm, G.dist_comm]
  have htr : ∑ u : V, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 =
      ∑ u : V, ∑ v : V, d u v * x u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [reciprocalTransmission_def, reciprocalTransmission_def, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
  have hswap : ∑ u : V, ∑ v : V, d u v * x v ^ 2 = ∑ u : V, ∑ v : V, d u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [hd_sym u v]
  have h2tr : 2 * ∑ u : V, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 =
      ∑ u : V, ∑ v : V, d u v * (x u ^ 2 + x v ^ 2) := by
    rw [htr, two_mul]
    conv_lhs => enter [2]; rw [← hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [dotProduct_genReciprocalDistMatrix_sub]
  have hcomb :
      α * ∑ u : V, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 +
          (1 - α) * ∑ u : V, ∑ v : V, d u v * x u * x v =
        (1 / 2 : ℝ) *
          (α * ∑ u : V, ∑ v : V, d u v * (x u ^ 2 + x v ^ 2) +
            2 * (1 - α) * ∑ u : V, ∑ v : V, d u v * x u * x v) := by
    rw [← h2tr]; ring
  rw [hcomb]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [d]; ring

/-- For `G ≤ G'` and `1 / 2 ≤ α ≤ 1`, the difference `RD_α(G') - RD_α(G)` is positive
semidefinite. -/
theorem genReciprocalDistMatrix_sub_posSemidef_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hGG' : G ≤ G') {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) :
    (genReciprocalDistMatrix α G' - genReciprocalDistMatrix α G).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg
    ((isHermitian_genReciprocalDistMatrix α G').sub (isHermitian_genReciprocalDistMatrix α G))
    fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  have hd_nn : 0 ≤ reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v :=
    sub_nonneg.mpr (reciprocalDistMatrix_le_of_le hGG' u v)
  have hquad_eq : α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * x u * x v =
      (2 * α - 1) * (x u ^ 2 + x v ^ 2) + (1 - α) * (x u + x v) ^ 2 := by ring
  rw [hquad_eq]
  have hquad_nn : 0 ≤ (2 * α - 1) * (x u ^ 2 + x v ^ 2) + (1 - α) * (x u + x v) ^ 2 := by
    have h1 : 0 ≤ 2 * α - 1 := by linarith
    have h2 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    positivity
  exact mul_nonneg hd_nn hquad_nn

/-- **Subgraph eigenvalue monotonicity (`1 / 2 ≤ α ≤ 1`)**: if `G ≤ G'`, then every sorted
eigenvalue of `RD_α(G)` is at most the corresponding sorted eigenvalue of `RD_α(G')`. -/
theorem genReciprocalDistEigenvalues_mono_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hGG' : G ≤ G') {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (i : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues α G i ≤ genReciprocalDistEigenvalues α G' i := by
  have hPSD := genReciprocalDistMatrix_sub_posSemidef_of_le hGG' hα_half hα1
  have hle := isHermitian_eigenvalues₀_le_add_of_posSemidef
    (isHermitian_genReciprocalDistMatrix α G) hPSD i
  rw [genReciprocalDistEigenvalues_def, genReciprocalDistEigenvalues_def]
  exact hle.trans_eq (eigenvalues₀_eq_of_eq (add_sub_cancel _ _) _ _ i)

/-- **Edge-addition eigenvalue monotonicity (`1 / 2 ≤ α ≤ 1`)**: adding an edge `{u, v}` not
currently in `G` does not decrease any sorted eigenvalue of `RD_α(G)`. -/
theorem genReciprocalDistEigenvalues_le_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) (i : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues α G i ≤
      genReciprocalDistEigenvalues α (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) i :=
  genReciprocalDistEigenvalues_mono_of_le (G.lt_sup_edge u v huv hnadj).le hα_half hα1 i

/-- For `1 / 2 ≤ α ≤ 1` and `0 < i.val`, every non-leading sorted eigenvalue of `RD_α(G)` is
bounded above by `α * |V| - 1`. -/
theorem genReciprocalDistEigenvalues_le_top_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    genReciprocalDistEigenvalues α G i ≤ α * (Fintype.card V : ℝ) - 1 :=
  (genReciprocalDistEigenvalues_mono_of_le (le_top : G ≤ ⊤) hα_half hα1 i).trans_eq
    (genReciprocalDistEigenvalues_top_of_pos hα1 hi)

end EdgeMonotonicity

/-! ### 2. Strict Spectral Radius Monotonicity and Connected Bipartite Bound -/

section SpectralRadiusMonotonicity

/-- **Strict subgraph monotonicity for spectral radius (`0 ≤ α < 1`)**: if `G` is connected and
`G < G'`, then `ρ(RD_α(G)) < ρ(RD_α(G'))`. -/
theorem Connected.genReciprocalDistSpectralRadius_lt_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hG : G.Connected) (hGG' : G < G') {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G < genReciprocalDistSpectralRadius α G' := by
  obtain ⟨u, v, huv, hadj', hnadj⟩ : ∃ u v : V, u ≠ v ∧ G'.Adj u v ∧ ¬ G.Adj u v := by
    by_contra hnone
    push Not at hnone
    have hle : G' ≤ G := fun a b hab ↦ by
      by_contra hna
      exact hna (hnone a b (G'.ne_of_adj hab) hab)
    exact hGG'.ne (le_antisymm hGG'.le hle)
  let x := Connected.genReciprocalDistPerronVec hG hα0 hα1
  have hx_pos : ∀ w : V, 0 < x w := Connected.genReciprocalDistPerronVec_pos hG hα0 hα1
  have hterm_nn : ∀ a b : V,
      0 ≤ (reciprocalDistMatrix G' a b - reciprocalDistMatrix G a b) *
        (α * (x a ^ 2 + x b ^ 2) + 2 * (1 - α) * x a * x b) := fun a b ↦ by
    have hd_nn : 0 ≤ reciprocalDistMatrix G' a b - reciprocalDistMatrix G a b :=
      sub_nonneg.mpr (reciprocalDistMatrix_le_of_le hGG'.le a b)
    have hq_nn : 0 ≤ α * (x a ^ 2 + x b ^ 2) + 2 * (1 - α) * x a * x b := by
      have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
      have ha_nn : 0 ≤ x a := (hx_pos a).le
      have hb_nn : 0 ≤ x b := (hx_pos b).le
      positivity
    exact mul_nonneg hd_nn hq_nn
  have hd_pos : 0 < reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v := by
    have h1 : 1 < G.dist u v := hG.one_lt_dist_of_ne_of_not_adj huv hnadj
    have hlt1 : reciprocalDistMatrix G u v < 1 := by
      rw [reciprocalDistMatrix_apply]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h1)
    rw [reciprocalDistMatrix_apply_of_adj hadj']
    linarith
  have hq_pos : 0 < α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * x u * x v := by
    have h1 : 0 < 2 * (1 - α) * x u * x v :=
      mul_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hα1)) (hx_pos u)) (hx_pos v)
    have h2 : 0 ≤ α * (x u ^ 2 + x v ^ 2) := by positivity
    linarith
  have hinner_pos :
      0 < ∑ b : V, (reciprocalDistMatrix G' u b - reciprocalDistMatrix G u b) *
        (α * (x u ^ 2 + x b ^ 2) + 2 * (1 - α) * x u * x b) :=
    Finset.sum_pos' (fun b _ ↦ hterm_nn u b) ⟨v, Finset.mem_univ v, mul_pos hd_pos hq_pos⟩
  have hsum_pos :
      0 < ∑ a : V, ∑ b : V, (reciprocalDistMatrix G' a b - reciprocalDistMatrix G a b) *
        (α * (x a ^ 2 + x b ^ 2) + 2 * (1 - α) * x a * x b) :=
    Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nn a b)
      ⟨u, Finset.mem_univ u, hinner_pos⟩
  have hdot_pos :
      0 < x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) -
        x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) := by
    rw [dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum]
    positivity
  exact genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos hα0 hα1.le
    (Connected.genReciprocalDistPerronVec_dotProduct_self hG hα0 hα1)
    (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1) hdot_pos

/-- **Edge-addition strict monotonicity (`0 ≤ α < 1`)**: adding an edge `{u, v}` not present in a
connected graph `G` strictly increases `ρ(RD_α(G))`. -/
theorem Connected.genReciprocalDistSpectralRadius_lt_sup_edge {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G <
      genReciprocalDistSpectralRadius α (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) :=
  Connected.genReciprocalDistSpectralRadius_lt_of_lt hG (G.lt_sup_edge u v huv hnadj) hα0 hα1

/-- **Subgraph monotonicity for spectral radius (`0 ≤ α ≤ 1`)**: if `G` is connected and
`G ≤ G'`, then `ρ(RD_α(G)) ≤ ρ(RD_α(G'))`. -/
theorem Connected.genReciprocalDistSpectralRadius_mono_of_le {V : Type*} [Fintype V]
    [DecidableEq V] {G G' : SimpleGraph V} (hG : G.Connected) (hGG' : G ≤ G') {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G ≤ genReciprocalDistSpectralRadius α G' := by
  rcases lt_or_eq_of_le hα1 with hlt | rfl
  · rcases eq_or_lt_of_le hGG' with rfl | hGlt
    · exact le_rfl
    · exact (Connected.genReciprocalDistSpectralRadius_lt_of_lt hG hGlt hα0 hlt).le
  · have : Nonempty V := hG.nonempty
    rw [genReciprocalDistSpectralRadius_one, genReciprocalDistSpectralRadius_one]
    conv_lhs => rw [maxReciprocalTransmission_def]
    exact Finset.sup'_le _ _ fun u _ ↦
      (reciprocalTransmission_le_of_le hGG' u).trans (le_maxReciprocalTransmission G' u)

/-- **Equality criterion for subgraph spectral radius (`0 ≤ α < 1`)**: if `G` is connected and
`G ≤ G'`, then `ρ(RD_α(G)) = ρ(RD_α(G'))` iff `G = G'`. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le {V : Type*} [Fintype V]
    [DecidableEq V] {G G' : SimpleGraph V} (hG : G.Connected) (hGG' : G ≤ G') {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G = genReciprocalDistSpectralRadius α G' ↔ G = G' := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_contra hne
  exact (Connected.genReciprocalDistSpectralRadius_lt_of_lt hG (lt_of_le_of_ne hGG' hne)
    hα0 hα1).ne heq

private lemma isBipartiteWith_union_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {s t : Finset V}
    (hbip : G.IsBipartiteWith (s : Set V) (t : Set V)) : s ∪ t = Finset.univ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨w, hwv⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  have hv_supp : v ∈ G.support := by
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  simpa only [Set.mem_union, Finset.mem_coe, Finset.mem_union] using
    SimpleGraph.isBipartiteWith_support_subset hbip hv_supp

private lemma exists_completeBipartite_supergraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {s t : Finset V}
    (hbip : G.IsBipartiteWith (s : Set V) (t : Set V)) {a : ℕ} (hsa : s.card = a) :
    ∃ K : SimpleGraph V, G ≤ K ∧
      Nonempty (K ≃g completeBipartiteGraph (Fin a) (Fin (Fintype.card V - a))) := by
  classical
  have hdisj : Disjoint s t := Finset.disjoint_coe.mp hbip.disjoint
  have huniv : s ∪ t = Finset.univ := isBipartiteWith_union_eq_univ hG hn hbip
  have hcard : s.card + t.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have htb : t.card = Fintype.card V - a := by omega
  let K : SimpleGraph V :=
    { Adj := fun u v ↦ (u ∈ s ∧ v ∈ t) ∨ (u ∈ t ∧ v ∈ s)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)
        (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hus, hut⟩ | ⟨hut, hus⟩ <;> exact (Finset.disjoint_left.mp hdisj hus) hut⟩ }
  have hGK : G ≤ K := fun _ _ hadj ↦ hbip.mem_of_adj hadj
  let e₀ : V ≃ s ⊕ t :=
    { toFun := fun v ↦
        if hv : v ∈ s then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ s <;> simp [hv]
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hns : v ∉ s := Finset.disjoint_right.mp hdisj hv
          simp [hns] }
  let es : s ≃ Fin a := (Finset.equivFin s).trans (finCongr hsa)
  let et : t ≃ Fin (Fintype.card V - a) := (Finset.equivFin t).trans (finCongr htb)
  let e : V ≃ Fin a ⊕ Fin (Fintype.card V - a) := e₀.trans (Equiv.sumCongr es et)
  refine ⟨K, hGK, ⟨⟨e, @fun u v ↦ ?_⟩⟩⟩
  change (completeBipartiteGraph (Fin a) (Fin (Fintype.card V - a))).Adj
    (Equiv.sumCongr es et (e₀ u)) (Equiv.sumCongr es et (e₀ v)) ↔ K.Adj u v
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
  · have hnu : u ∉ t := Finset.disjoint_left.mp hdisj hu
    have hnv : v ∉ t := Finset.disjoint_left.mp hdisj hv
    simp [e₀, hu, hv, hnu, hnv, K]
  · have hvt : v ∈ t := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv
    simp [e₀, hu, hv, hvt, K]
  · have hut : u ∈ t := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_left hu
    simp [e₀, hu, hv, hut, K]
  · simp [e₀, hu, hv, K]

/-- **Connected bipartite spectral radius upper bound (`0 ≤ α ≤ 1`)**: for a connected bipartite
graph `G` on `n ≥ 2` vertices with bipartition parts of sizes `a` and `n - a`
(`1 ≤ a ≤ ⌊n / 2⌋`), `ρ(RD_α(G)) ≤ ρ(RD_α(K_{a, n-a}))`. -/
theorem Connected.genReciprocalDistSpectralRadius_le_of_isBipartiteWith {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    {s t : Finset V} (hbip : G.IsBipartiteWith (s : Set V) (t : Set V)) {a : ℕ}
    (hsa : s.card = a) (ha1 : 1 ≤ a) (ha_le : a ≤ Fintype.card V / 2) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G ≤
      ((α + 1 / 2) * (Fintype.card V : ℝ) - 1 +
        Real.sqrt ((α - 1 / 2) ^ 2 * (2 * (a : ℝ) - Fintype.card V) ^ 2 +
          4 * (1 - α) ^ 2 * a * (Fintype.card V - a))) / 2 := by
  obtain ⟨K, hGK, ⟨isoK⟩⟩ := exists_completeBipartite_supergraph hG hn hbip hsa
  have : Nonempty (Fin a) := ⟨⟨0, ha1⟩⟩
  have : Nonempty (Fin (Fintype.card V - a)) := ⟨⟨0, by omega⟩⟩
  have hmono := Connected.genReciprocalDistSpectralRadius_mono_of_le hG hGK hα0 hα1
  rw [Iso.genReciprocalDistSpectralRadius_eq isoK α,
    genReciprocalDistSpectralRadius_completeBipartiteGraph hα0 hα1] at hmono
  have hsub : ((Fintype.card V - a : ℕ) : ℝ) = (Fintype.card V : ℝ) - (a : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ Fintype.card V)]
  simp only [Fintype.card_fin, hsub] at hmono
  refine hmono.trans_eq ?_
  have h1 : (a : ℝ) + ((Fintype.card V : ℝ) - (a : ℝ)) = Fintype.card V := by ring
  have h2 : (a : ℝ) - ((Fintype.card V : ℝ) - (a : ℝ)) = 2 * (a : ℝ) - Fintype.card V := by ring
  rw [h1, h2]

/-- **Sharp equality criterion for the connected bipartite spectral radius bound (`0 ≤ α < 1`)**:
for `0 ≤ α < 1`, equality holds in the connected bipartite upper bound if and only if `G` is
isomorphic to `completeBipartiteGraph (Fin a) (Fin (|V| - a))`. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_iff_of_isBipartiteWith
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) {s t : Finset V}
    (hbip : G.IsBipartiteWith (s : Set V) (t : Set V)) {a : ℕ} (hsa : s.card = a)
    (ha1 : 1 ≤ a) (ha_le : a ≤ Fintype.card V / 2) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        ((α + 1 / 2) * (Fintype.card V : ℝ) - 1 +
          Real.sqrt ((α - 1 / 2) ^ 2 * (2 * (a : ℝ) - Fintype.card V) ^ 2 +
            4 * (1 - α) ^ 2 * a * (Fintype.card V - a))) / 2 ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin (Fintype.card V - a))) := by
  obtain ⟨K, hGK, ⟨isoK⟩⟩ := exists_completeBipartite_supergraph hG hn hbip hsa
  have : Nonempty (Fin a) := ⟨⟨0, ha1⟩⟩
  have : Nonempty (Fin (Fintype.card V - a)) := ⟨⟨0, by omega⟩⟩
  have hK_val : genReciprocalDistSpectralRadius α K =
      ((α + 1 / 2) * (Fintype.card V : ℝ) - 1 +
        Real.sqrt ((α - 1 / 2) ^ 2 * (2 * (a : ℝ) - Fintype.card V) ^ 2 +
          4 * (1 - α) ^ 2 * a * (Fintype.card V - a))) / 2 := by
    rw [Iso.genReciprocalDistSpectralRadius_eq isoK α,
      genReciprocalDistSpectralRadius_completeBipartiteGraph hα0 hα1.le]
    have hsub : ((Fintype.card V - a : ℕ) : ℝ) = (Fintype.card V : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ Fintype.card V)]
    simp only [Fintype.card_fin, hsub]
    have h1 : (a : ℝ) + ((Fintype.card V : ℝ) - (a : ℝ)) = Fintype.card V := by ring
    have h2 : (a : ℝ) - ((Fintype.card V : ℝ) - (a : ℝ)) = 2 * (a : ℝ) - Fintype.card V := by ring
    rw [h1, h2]
  rw [← hK_val, Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGK hα0 hα1]
  refine ⟨fun h ↦ ⟨h ▸ isoK⟩, fun ⟨isoG⟩ ↦ ?_⟩
  rw [← Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGK hα0 hα1,
    Iso.genReciprocalDistSpectralRadius_eq isoG α,
    ← Iso.genReciprocalDistSpectralRadius_eq isoK α]

/-- **Counterexample to the bipartite equality criterion at `α = 1`**: the path graph
`P_4 = SimpleGraph.pathGraph 4` with bipartition `{0, 2}` and `{1, 3}` attains the upper bound
`5 / 2` for `ρ(RD_1(G))` despite not being isomorphic to `K_{2,2}`. -/
theorem genReciprocalDistSpectralRadius_one_pathGraph_four_bipartite_errata :
    let G := SimpleGraph.pathGraph 4
    let s : Finset (Fin 4) := {0, 2}
    let t : Finset (Fin 4) := {1, 3}
    G.Connected ∧ 2 ≤ Fintype.card (Fin 4) ∧
      G.IsBipartiteWith (s : Set (Fin 4)) (t : Set (Fin 4)) ∧
      s.card = 2 ∧ 1 ≤ 2 ∧ 2 ≤ Fintype.card (Fin 4) / 2 ∧
      genReciprocalDistSpectralRadius 1 G =
        ((1 + 1 / 2 : ℝ) * 4 - 1 +
          Real.sqrt (((1 : ℝ) - 1 / 2) ^ 2 * (2 * 2 - 4) ^ 2 +
            4 * (1 - 1) ^ 2 * 2 * (4 - 2))) / 2 ∧
      IsEmpty (G ≃g completeBipartiteGraph (Fin 2) (Fin 2)) := by
  intro G s t
  have hconn : G.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hbip : G.IsBipartiteWith (s : Set (Fin 4)) (t : Set (Fin 4)) := by
    refine ⟨?_, fun {v w} hvw ↦ ?_⟩
    · rw [Finset.disjoint_coe]
      decide
    · rw [SimpleGraph.pathGraph_adj] at hvw
      fin_cases v <;> fin_cases w <;> simp_all [s, t]
  have hrtr_one : reciprocalTransmission G 1 = 5 / 2 := by
    have hd10 : G.dist 1 0 = 1 :=
      G.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
    have hd12 : G.dist 1 2 = 1 :=
      G.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
    have hd13 : G.dist 1 3 = 2 := by
      have h1 : 1 < G.dist 1 3 := hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by simp [G, SimpleGraph.pathGraph_adj])
      have hadj12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have hadj23 : G.Adj 2 3 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have h2 : G.dist 1 3 ≤ 2 := G.dist_le (.cons hadj12 (.cons hadj23 .nil))
      omega
    rw [reciprocalTransmission_def, Fin.sum_univ_four]
    simp only [reciprocalDistMatrix_apply, SimpleGraph.dist_self, hd10, hd12, hd13]
    norm_num
  have hrtr_le : ∀ v : Fin 4, reciprocalTransmission G v ≤ 5 / 2 := fun v ↦ by
    fin_cases v
    · have hd01 : G.dist 0 1 = 1 :=
        G.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      have hd02 : 2 ≤ G.dist 0 2 := hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by simp [G, SimpleGraph.pathGraph_adj])
      have hd03 : 2 ≤ G.dist 0 3 := hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by simp [G, SimpleGraph.pathGraph_adj])
      have hinv2 : ((G.dist 0 2 : ℝ))⁻¹ ≤ 1 / 2 := by
        have h : (2 : ℝ) ≤ (G.dist 0 2 : ℝ) := by exact_mod_cast hd02
        simpa using inv_anti₀ two_pos h
      have hinv3 : ((G.dist 0 3 : ℝ))⁻¹ ≤ 1 / 2 := by
        have h : (2 : ℝ) ≤ (G.dist 0 3 : ℝ) := by exact_mod_cast hd03
        simpa using inv_anti₀ two_pos h
      rw [reciprocalTransmission_def, Fin.sum_univ_four]
      simp only [reciprocalDistMatrix_apply]
      change ((G.dist 0 0 : ℝ))⁻¹ + ((G.dist 0 1 : ℝ))⁻¹ + ((G.dist 0 2 : ℝ))⁻¹ +
        ((G.dist 0 3 : ℝ))⁻¹ ≤ 5 / 2
      rw [SimpleGraph.dist_self, hd01]
      norm_num at hinv2 hinv3 ⊢
      linarith
    · exact hrtr_one.le
    · have hd20 : 2 ≤ G.dist 2 0 := hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by simp [G, SimpleGraph.pathGraph_adj])
      have hd21 : G.dist 2 1 = 1 :=
        G.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
      have hd23 : G.dist 2 3 = 1 :=
        G.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      have hinv0 : ((G.dist 2 0 : ℝ))⁻¹ ≤ 1 / 2 := by
        have h : (2 : ℝ) ≤ (G.dist 2 0 : ℝ) := by exact_mod_cast hd20
        simpa using inv_anti₀ two_pos h
      rw [reciprocalTransmission_def, Fin.sum_univ_four]
      simp only [reciprocalDistMatrix_apply]
      change ((G.dist 2 0 : ℝ))⁻¹ + ((G.dist 2 1 : ℝ))⁻¹ + ((G.dist 2 2 : ℝ))⁻¹ +
        ((G.dist 2 3 : ℝ))⁻¹ ≤ 5 / 2
      rw [SimpleGraph.dist_self, hd21, hd23]
      norm_num at hinv0 ⊢
      linarith
    · have hd30 : 2 ≤ G.dist 3 0 := hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by simp [G, SimpleGraph.pathGraph_adj])
      have hd31 : 2 ≤ G.dist 3 1 := hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by simp [G, SimpleGraph.pathGraph_adj])
      have hd32 : G.dist 3 2 = 1 :=
        G.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
      have hinv0 : ((G.dist 3 0 : ℝ))⁻¹ ≤ 1 / 2 := by
        have h : (2 : ℝ) ≤ (G.dist 3 0 : ℝ) := by exact_mod_cast hd30
        simpa using inv_anti₀ two_pos h
      have hinv1 : ((G.dist 3 1 : ℝ))⁻¹ ≤ 1 / 2 := by
        have h : (2 : ℝ) ≤ (G.dist 3 1 : ℝ) := by exact_mod_cast hd31
        simpa using inv_anti₀ two_pos h
      rw [reciprocalTransmission_def, Fin.sum_univ_four]
      simp only [reciprocalDistMatrix_apply]
      change ((G.dist 3 0 : ℝ))⁻¹ + ((G.dist 3 1 : ℝ))⁻¹ + ((G.dist 3 2 : ℝ))⁻¹ +
        ((G.dist 3 3 : ℝ))⁻¹ ≤ 5 / 2
      rw [SimpleGraph.dist_self, hd32]
      norm_num at hinv0 hinv1 ⊢
      linarith
  have hrad : genReciprocalDistSpectralRadius 1 G =
      ((1 + 1 / 2 : ℝ) * 4 - 1 +
        Real.sqrt (((1 : ℝ) - 1 / 2) ^ 2 * (2 * 2 - 4) ^ 2 +
          4 * (1 - 1) ^ 2 * 2 * (4 - 2))) / 2 := by
    have hsqrt : Real.sqrt (((1 : ℝ) - 1 / 2) ^ 2 * (2 * 2 - 4) ^ 2 +
        4 * (1 - 1) ^ 2 * 2 * (4 - 2)) = 0 := by
      rw [show ((1 : ℝ) - 1 / 2) ^ 2 * (2 * 2 - 4) ^ 2 + 4 * (1 - 1) ^ 2 * 2 * (4 - 2) = 0 by
        norm_num, Real.sqrt_zero]
    rw [hsqrt, genReciprocalDistSpectralRadius_one]
    have hmax : maxReciprocalTransmission G = 5 / 2 := by
      refine le_antisymm ?_ (hrtr_one ▸ le_maxReciprocalTransmission G 1)
      rw [maxReciprocalTransmission_def]
      exact Finset.sup'_le _ _ fun v _ ↦ hrtr_le v
    rw [hmax]; norm_num
  have hiso_empty : IsEmpty (G ≃g completeBipartiteGraph (Fin 2) (Fin 2)) := ⟨fun e ↦ by
    have hadj0 : ∀ x : Fin 4, G.Adj 0 x → x = 1 := fun x hx ↦ by
      fin_cases x <;> simp [G, SimpleGraph.pathGraph_adj] at hx ⊢
    rcases h0 : e 0 with i | j
    · have ha0 : G.Adj 0 (e.symm (Sum.inr 0)) := by
        rw [← e.map_rel_iff, e.apply_symm_apply, h0]; simp
      have ha1 : G.Adj 0 (e.symm (Sum.inr 1)) := by
        rw [← e.map_rel_iff, e.apply_symm_apply, h0]; simp
      have h01 : e.symm (Sum.inr 0) = e.symm (Sum.inr 1) :=
        (hadj0 _ ha0).trans (hadj0 _ ha1).symm
      exact absurd (e.symm.injective h01) (by decide)
    · have ha0 : G.Adj 0 (e.symm (Sum.inl 0)) := by
        rw [← e.map_rel_iff, e.apply_symm_apply, h0]; simp
      have ha1 : G.Adj 0 (e.symm (Sum.inl 1)) := by
        rw [← e.map_rel_iff, e.apply_symm_apply, h0]; simp
      have h01 : e.symm (Sum.inl 0) = e.symm (Sum.inl 1) :=
        (hadj0 _ ha0).trans (hadj0 _ ha1).symm
      exact absurd (e.symm.injective h01) (by decide)⟩
  refine ⟨hconn, by simp, hbip, by decide, by decide, by decide, hrad, hiso_empty⟩

end SpectralRadiusMonotonicity

/-! ### 3. Monotonicity in $\alpha$ and Equality Criterion -/

section AlphaMonotonicity

private lemma IsReciprocalTransmissionRegular.genReciprocalDistEigenvalues_zero {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {r : ℝ}
    (hreg : IsReciprocalTransmissionRegular G r) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    genReciprocalDistEigenvalues γ G ⟨0, Fintype.card_pos⟩ = r := by
  rw [isReciprocalTransmissionRegular_iff] at hreg
  rw [← genReciprocalDistSpectralRadius_eq_eigenvalues_zero hγ0 hγ1,
    genReciprocalDistSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (genReciprocalDistMatrix_nonneg hγ0 hγ1 G)
    (fun _ ↦ zero_lt_one) ?_
  ext u
  change (genReciprocalDistMatrix γ G *ᵥ Function.const V (1 : ℝ)) u = _
  rw [genReciprocalDistMatrix_mulVec_const, one_mul, hreg u, Pi.smul_apply, smul_eq_mul, mul_one]

/-- **Unrestricted parameter monotonicity**: for any finite simple graph `G` and any parameters
`β ≤ α`, `λ_i(RD_β(G)) ≤ λ_i(RD_α(G))`. -/
theorem genReciprocalDistEigenvalues_mono_of_param_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {β α : ℝ} (hβα : β ≤ α) (i : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues β G i ≤ genReciprocalDistEigenvalues α G i := by
  have hPSD : ((α - β) • reciprocalLapMatrix G).PosSemidef :=
    (posSemidef_reciprocalLapMatrix G).smul (sub_nonneg.mpr hβα)
  have hle := isHermitian_eigenvalues₀_le_add_of_posSemidef
    (isHermitian_genReciprocalDistMatrix β G) hPSD i
  have heq : genReciprocalDistMatrix β G + (α - β) • reciprocalLapMatrix G =
      genReciprocalDistMatrix α G := by
    rw [← genReciprocalDistMatrix_sub_eq α β G, add_sub_cancel]
  rw [genReciprocalDistEigenvalues_def, genReciprocalDistEigenvalues_def]
  exact hle.trans_eq (eigenvalues₀_eq_of_eq heq _ _ i)

/-- **Parameter monotonicity (`β ≤ α`)**: for a connected graph `G` and `β ≤ α`,
`λ_i(RD_β(G)) ≤ λ_i(RD_α(G))` for all `i`. -/
theorem Connected.genReciprocalDistEigenvalues_mono_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {β α : ℝ} (hβα : β ≤ α)
    (i : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues β G i ≤ genReciprocalDistEigenvalues α G i := by
  have : Nonempty V := hG.nonempty
  have hPSD : ((α - β) • reciprocalLapMatrix G).PosSemidef :=
    (posSemidef_reciprocalLapMatrix G).smul (sub_nonneg.mpr hβα)
  have hweyl := isHermitian_le_eigenvalues₀_add_last
    (isHermitian_genReciprocalDistMatrix β G) hPSD.isHermitian i
  have hnn : 0 ≤ hPSD.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hPSD.eigenvalues₀_nonneg _
  have heq : genReciprocalDistMatrix β G + (α - β) • reciprocalLapMatrix G =
      genReciprocalDistMatrix α G := by
    rw [← genReciprocalDistMatrix_sub_eq α β G, add_sub_cancel]
  rw [genReciprocalDistEigenvalues_def, genReciprocalDistEigenvalues_def]
  exact (le_add_of_nonneg_right hnn).trans
    (hweyl.trans_eq (eigenvalues₀_eq_of_eq heq _ _ i))

/-- **Simplicity of the spectral radius (`0 ≤ α < 1`)**: on a connected graph with at least two
vertices, every non-leading sorted eigenvalue of `RD_α(G)` is strictly smaller than
`λ_0(RD_α(G))`. -/
theorem Connected.genReciprocalDistEigenvalues_lt_zero_of_pos {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i : Fin (Fintype.card V)) (hi : 0 < i.val) :
    genReciprocalDistEigenvalues α G i <
      genReciprocalDistEigenvalues α G ⟨0, Fintype.card_pos⟩ := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hle : genReciprocalDistEigenvalues α G i ≤ genReciprocalDistEigenvalues α G i₀ :=
    genReciprocalDistEigenvalues_antitone α G (Fin.zero_le i)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmult :
      (genReciprocalDistMatrix α G).charpoly.rootMultiplicity
          (genReciprocalDistSpectralRadius α G) = 1 :=
    (Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hα1).rootMultiplicity_charpoly_eq_one
      (Connected.genReciprocalDistPerronVec_pos hG hα0 hα1)
      (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1)
  have hρ : genReciprocalDistEigenvalues α G i₀ = genReciprocalDistSpectralRadius α G :=
    (genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1.le G).symm
  have hcount :
      Multiset.count (genReciprocalDistSpectralRadius α G)
          (Multiset.map (genReciprocalDistEigenvalues α G) Finset.univ.val) = 1 := by
    rw [← genReciprocalDistSpectrum_eq_map_eigenvalues, genReciprocalDistSpectrum_def,
      genReciprocalDistCharpoly_def, Polynomial.count_roots]
    exact hmult
  have huniv : (Finset.univ : Finset (Fin (Fintype.card V))).val =
      i₀ ::ₘ (Finset.univ.erase i₀).val := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i₀)]
    exact Finset.insert_val_of_notMem (Finset.notMem_erase _ _)
  rw [huniv, Multiset.map_cons, hρ, Multiset.count_cons_self] at hcount
  have hi_mem : i ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨fun h ↦ hi.ne' (congrArg Fin.val h), Finset.mem_univ i⟩
  have hmem : genReciprocalDistSpectralRadius α G ∈
      Multiset.map (genReciprocalDistEigenvalues α G) (Finset.univ.erase i₀).val :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr hi_mem, heq.trans hρ⟩
  have hpos := Multiset.count_pos.mpr hmem
  omega

/-- **Equality criterion for parameter monotonicity (`0 ≤ β < α ≤ 1`)**: for a connected graph
`G`, `λ_i(RD_α(G)) = λ_i(RD_β(G))` holds if and only if `i = 0` and `G` is reciprocal
transmission regular. -/
theorem Connected.genReciprocalDistEigenvalues_eq_iff_of_lt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {β α : ℝ} (hβ0 : 0 ≤ β) (hβα : β < α)
    (hα1 : α ≤ 1) (i : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues α G i = genReciprocalDistEigenvalues β G i ↔
      i.val = 0 ∧ IsReciprocalTransmissionRegularGraph G := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro heq
    let B : Matrix V V ℝ := (α - β) • reciprocalLapMatrix G
    have hB_psd : B.PosSemidef := (posSemidef_reciprocalLapMatrix G).smul (sub_nonneg.mpr hβα.le)
    let hA := isHermitian_genReciprocalDistMatrix β G
    let hB := hB_psd.isHermitian
    have heq_sum : genReciprocalDistMatrix β G + B = genReciprocalDistMatrix α G := by
      dsimp only [B]
      rw [← genReciprocalDistMatrix_sub_eq α β G, add_sub_cancel]
    have hAB_eq : (hA.add hB).eigenvalues₀ i = hA.eigenvalues₀ i := by
      rw [eigenvalues₀_eq_of_eq heq_sum (hA.add hB) (isHermitian_genReciprocalDistMatrix α G) i,
        ← genReciprocalDistEigenvalues_def, ← genReciprocalDistEigenvalues_def, heq]
    let i_last : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hweyl := isHermitian_le_eigenvalues₀_add_last hA hB i
    have hB_nn : 0 ≤ hB.eigenvalues₀ i_last := hB_psd.eigenvalues₀_nonneg i_last
    have hB_last0 : hB.eigenvalues₀ i_last = 0 := by
      change hA.eigenvalues₀ i + hB.eigenvalues₀ i_last ≤ (hA.add hB).eigenvalues₀ i at hweyl
      linarith
    have hweyl_eq : hA.eigenvalues₀ i + hB.eigenvalues₀ i_last = (hA.add hB).eigenvalues₀ i := by
      linarith
    obtain ⟨x, hx0, -, hxA, hxB⟩ := (isHermitian_eigenvalues₀_add_last_eq_iff hA hB i).mp hweyl_eq
    rw [hB_last0, zero_smul] at hxB
    have hRLx : reciprocalLapMatrix G *ᵥ x = 0 := by
      have hsmul : (α - β) • (reciprocalLapMatrix G *ᵥ x) = 0 := by
        simpa only [B, Matrix.smul_mulVec] using hxB
      exact (smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hβα.ne')
    obtain ⟨c, hc⟩ := (Connected.reciprocalLapMatrix_mulVec_eq_zero_iff hG x).mp hRLx
    have hc0 : c ≠ 0 := by
      intro hc0; apply hx0; subst hc; subst hc0; ext u; simp
    have hreg : IsReciprocalTransmissionRegular G (hA.eigenvalues₀ i) := by
      rw [isReciprocalTransmissionRegular_iff]
      intro u
      have hu := congrFun hxA u
      rw [hc, genReciprocalDistMatrix_mulVec_const, Pi.smul_apply, Function.const_apply,
        smul_eq_mul, mul_comm (hA.eigenvalues₀ i) c] at hu
      exact mul_left_cancel₀ hc0 hu
    have hi0 : i.val = 0 := by
      rcases subsingleton_or_nontrivial V with hsub | hnt
      · have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        have := i.isLt
        omega
      · by_contra hi_ne
        have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi_ne
        have hlt := Connected.genReciprocalDistEigenvalues_lt_zero_of_pos
          hG hβ0 (hβα.trans_le hα1) i hi_pos
        have hzero : genReciprocalDistEigenvalues β G ⟨0, Fintype.card_pos⟩ =
            hA.eigenvalues₀ i :=
          hreg.genReciprocalDistEigenvalues_zero hβ0 (hβα.le.trans hα1)
        rw [← genReciprocalDistEigenvalues_def] at hzero
        linarith
    rw [isReciprocalTransmissionRegularGraph_def]
    exact ⟨hi0, hA.eigenvalues₀ i, hreg⟩
  · rintro ⟨hi0, hregG⟩
    rw [isReciprocalTransmissionRegularGraph_def] at hregG
    obtain ⟨r, hreg⟩ := hregG
    have hi_eq : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    subst hi_eq
    rw [hreg.genReciprocalDistEigenvalues_zero (hβ0.trans hβα.le) hα1,
      hreg.genReciprocalDistEigenvalues_zero hβ0 (hβα.le.trans hα1)]

/-- **Reciprocal-distance lower bound (`0 ≤ α`)**: `λ_k(RD(G)) ≤ λ_k(RD_α(G))`. -/
theorem Connected.genReciprocalDistEigenvalues_zero_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α)
    (k : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues 0 G k ≤ genReciprocalDistEigenvalues α G k :=
  Connected.genReciprocalDistEigenvalues_mono_of_le hG hα0 k

/-- **Reciprocal-transmission upper bound (`α ≤ 1`)**: `λ_k(RD_α(G)) ≤ RTr_k(G)`. -/
theorem Connected.genReciprocalDistEigenvalues_le_sortedReciprocalTransmission {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα1 : α ≤ 1)
    (k : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues α G k ≤ sortedReciprocalTransmission G k :=
  (Connected.genReciprocalDistEigenvalues_mono_of_le hG hα1 k).trans_eq
    (congrFun (genReciprocalDistEigenvalues_one G) k)

end AlphaMonotonicity

end Papers.arxiv_2204_03787
