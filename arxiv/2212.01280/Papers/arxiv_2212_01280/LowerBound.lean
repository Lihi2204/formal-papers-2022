module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Bate and Ana Lucía García Pulido,
"Bi-Lipschitz embeddings of the space of unordered m-tuples with a partial transportation metric",
arXiv:2212.01280, https://arxiv.org/abs/2212.01280 (DOI: 10.1007/s00208-024-02831-x,
Mathematische Annalen, 2024). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_01280.CoordinateProjections
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion

import PaperLib.Geometry.Euclidean.DirectionalCone

/-!
# Lower Lipschitz Bound and Bi-Lipschitz Coordinate Embedding

This module formalizes the lower Lipschitz bound and bi-Lipschitz coordinate embedding
(`\label{notation}` through `\label{embed-into-wass}`) of David Bate and Ana Lucía García Pulido,
*Bi-Lipschitz embeddings of the space of unordered $m$-tuples with a partial transportation metric*
(`arXiv:2212.01280`, `shortcut-almgren.tex`).

Combining the empty-annulus moat construction around each Whitney cube with a nonincreasing
side-length slice decomposition of the well-matched region $E = \bigcup_{Q \in \mathcal{C}'}
\widehat{Q}$, we construct a bijection $\tau : p^{-1}(E) \to q^{-1}(E)$ controlling the Euclidean
squared transport cost on $E$ by $\sum_{Q \in \mathcal{C}'} W_2(\phi_Q^*(p), \phi_Q^*(q))^2$.
Outside $E$, any bijection is bounded through the boundary distance by
$m^3 c_2 \sum_{Q \notin \mathcal{C}'} W_2(\phi_Q^*(p), \phi_Q^*(q))^2$. Together with the upper
Lipschitz bound from `Papers.«arxiv-2212.01280».CoordinateProjections`, this establishes that
`coordEmbedding W` is a bi-Lipschitz embedding with distortion $O_n(m^{3/2})$.

## Main declarations

- `Papers.«arxiv-2212.01280».optimalPerm`,
  `Papers.«arxiv-2212.01280».sum_norm_localCoordMap_optimalPerm`,
  `Papers.«arxiv-2212.01280».norm_localCoordMap_optimalPerm_le`: optimal per-cube permutations
  $\sigma_Q \in \Sigma_m$.
- `Papers.«arxiv-2212.01280».annulusRadius`, `Papers.«arxiv-2212.01280».annulusBall`,
  `Papers.«arxiv-2212.01280».cubeAnnulus`, `Papers.«arxiv-2212.01280».pairwiseDisjoint_cubeAnnulus`,
  `Papers.«arxiv-2212.01280».exists_empty_cubeAnnulus`,
  `Papers.«arxiv-2212.01280».emptyAnnulusIdx`, `Papers.«arxiv-2212.01280».hatCube`,
  `Papers.«arxiv-2212.01280».hatCubeScut`, `Papers.«arxiv-2212.01280».mem_hatCube_of_dist_lt`:
  pigeonhole empty-annulus selection, thickened cubes $\widehat{Q}$, and the moat property.
- `Papers.«arxiv-2212.01280».goodCubeConst`, `Papers.«arxiv-2212.01280».goodCubes`,
  `Papers.«arxiv-2212.01280».goodRegion`, `Papers.«arxiv-2212.01280».goodRegionScut`,
  `Papers.«arxiv-2212.01280».shortcutVal`: the well-matched cube set $\mathcal{C}'$ and region $E$.
- `Papers.«arxiv-2212.01280».dist_lt_moat_of_mem_hatCube`,
  `Papers.«arxiv-2212.01280».preimage_hatCube_eq`,
  `Papers.«arxiv-2212.01280».norm_localCoordMap_eq_dist_of_mem_hatCube`,
  `Papers.«arxiv-2212.01280».preimage_hatCube_inter_eq`: moat crossing exclusion and local
  isometry (`\label{annbij}`).
- `Papers.«arxiv-2212.01280».exists_bij_goodRegion_sum_le`,
  `Papers.«arxiv-2212.01280».exists_bij_goodRegion_shortcut_sum_le`: lower bound on the
  well-matched region $E$ (`\label{lowerbound-euclidean}`).
- `Papers.«arxiv-2212.01280».boundaryLowerConst`,
  `Papers.«arxiv-2212.01280».sum_dist_boundary_sq_le_compl_goodRegion`,
  `Papers.«arxiv-2212.01280».lowerbound_boundary`: exterior boundary lower bound
  (`\label{lowerbound-boundary}`).
- `Papers.«arxiv-2212.01280».coordEmbeddingConst`,
  `Papers.«arxiv-2212.01280».coordEmbedding_biLipschitz_sq`,
  `Papers.«arxiv-2212.01280».coordEmbedding_dist_sq_bounds`,
  `Papers.«arxiv-2212.01280».isBiLipschitzDistortion_coordEmbedding`: bi-Lipschitz coordinate
  embedding (`\label{embed-into-wass}`).

## Source correspondence

- `shortcut-almgren.tex`, lines 719–906:
  - Notation `\label{notation}` (`\eqref{min-sigma}`, `\eqref{empty-annulus}`,
    `\eqref{close-match}`): `optimalPerm`, `annulusRadius`, `annulusBall`, `cubeAnnulus`,
    `exists_empty_cubeAnnulus`, `emptyAnnulusIdx`, `hatCube`, `hatCubeScut`, `goodCubeConst`,
    `goodCubes`, `goodRegion`, `goodRegionScut`.
  - Moat and local isometry (`\label{annbij}`, `\eqref{eq-bij}`, `\eqref{inner-isom}`,
    `\eqref{equal-index}`): `dist_lt_moat_of_mem_hatCube`, `preimage_hatCube_eq`,
    `norm_localCoordMap_eq_dist_of_mem_hatCube`, `preimage_hatCube_inter_eq`.
  - Euclidean matching on $E$ (`\label{lowerbound-euclidean}`): `exists_bij_goodRegion_sum_le`,
    `exists_bij_goodRegion_shortcut_sum_le`.
  - Boundary estimate (`\label{lowerbound-boundary}`): `boundaryLowerConst`,
    `sum_dist_boundary_sq_le_compl_goodRegion`, `lowerbound_boundary`.
  - Bi-Lipschitz coordinate embedding (`\label{embed-into-wass}`): `coordEmbeddingConst`,
    `coordEmbedding_biLipschitz_sq`, `coordEmbedding_dist_sq_bounds`,
    `isBiLipschitzDistortion_coordEmbedding`.

## Formalization Notes

In the proof of Proposition 4.10 (`\label{lowerbound-euclidean}`, `shortcut-almgren.tex`, line
825), the prose writes
"with $Q = Q_k$ and $R = Q_i$" for $1 \le i \le k \le j$ and $l(Q_1) \ge \cdots \ge l(Q_j)$, whereas
equation `\eqref{claim-step}` immediately below uses $\sigma_{Q_k}$ and requires applying
`\label{annbij}` (`\eqref{equal-index}`) with $Q = Q_i$ and $R = Q_k$ (since $l(Q_k) \le l(Q_i)$).
Our proof applies `preimage_hatCube_inter_eq` with the correct assignment `Q = L.get i`,
`R = L.get k`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_01280

open Set Metric EuclideanGeometry MeasureTheory

/-! ### 1. Optimal Permutations, Empty Annuli, and Well-Matched Cubes -/

section GoodCubesAndAnnuli

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Ambient Euclidean point underlying `z : Metric.ShortcutSpace Ω`, defaulting to `0` at
`Metric.ShortcutSpace.boundary`. On interior points `ofMem x`, `shortcutVal (ofMem x) = x.1`. -/
def shortcutVal (z : Metric.ShortcutSpace Ω) : EuclideanSpace ℝ (Fin n) :=
  z.elim 0 Subtype.val

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».shortcutVal`. -/
theorem shortcutVal_def (z : Metric.ShortcutSpace Ω) : shortcutVal z = z.elim 0 Subtype.val :=
  rfl

@[simp, grind =]
theorem shortcutVal_ofMem (x : Ω) : shortcutVal (ShortcutSpace.ofMem x) = x.1 :=
  rfl

@[simp, grind =]
theorem shortcutVal_boundary : shortcutVal (ShortcutSpace.boundary : Metric.ShortcutSpace Ω) = 0 :=
  rfl

/-- Square-summability of `Q ↦ dist (coordProj Q.1 p) (coordProj Q.1 q) ^ 2` over `W.cubes`. -/
theorem summable_dist_coordProj_sq (W : WhitneyDecomposition Ω)
    (p q : UnorderedTuple m (Metric.ShortcutSpace Ω)) :
    Summable fun Q : W.cubes ↦ dist (coordProj Q.1 p) (coordProj Q.1 q) ^ 2 := by
  simpa [coordEmbedding_apply] using
    TupleL2Sum.summable_dist_sq (coordEmbedding W p) (coordEmbedding W q)

/-- Optimal permutation $\sigma_Q \in \Sigma_m$ attaining
`dist (coordProj Q (UnorderedTuple.ofTuple p)) (coordProj Q (UnorderedTuple.ofTuple q)) ^ 2`. -/
def optimalPerm (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) : Equiv.Perm (Fin m) :=
  (UnorderedTuple.exists_perm_dist_ofTuple_sq (localCoordMap Q ∘ p) (localCoordMap Q ∘ q)).choose

/-- Equation `\eqref{min-sigma}`: `optimalPerm Q p q` achieves the squared Wasserstein distance
between `coordProj Q (ofTuple p)` and `coordProj Q (ofTuple q)`. -/
theorem sum_norm_localCoordMap_optimalPerm (Q : WhitneyCube n)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    ∑ k : Fin m, ‖localCoordMap Q (p k) - localCoordMap Q (q (optimalPerm Q p q k))‖ ^ 2 =
      dist (coordProj Q (UnorderedTuple.ofTuple p))
        (coordProj Q (UnorderedTuple.ofTuple q)) ^ 2 := by
  have hspec :=
    (UnorderedTuple.exists_perm_dist_ofTuple_sq
      (localCoordMap Q ∘ p) (localCoordMap Q ∘ q)).choose_spec
  rw [coordProj_ofTuple, coordProj_ofTuple, hspec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, dist_eq_norm, optimalPerm]

/-- Each matched coordinate pair under `optimalPerm Q p q` is bounded in norm by the cube
Wasserstein distance `dist (coordProj Q (ofTuple p)) (coordProj Q (ofTuple q))`. -/
theorem norm_localCoordMap_optimalPerm_le (Q : WhitneyCube n)
    (p q : Fin m → Metric.ShortcutSpace Ω) (k : Fin m) :
    ‖localCoordMap Q (p k) - localCoordMap Q (q (optimalPerm Q p q k))‖ ≤
      dist (coordProj Q (UnorderedTuple.ofTuple p))
        (coordProj Q (UnorderedTuple.ofTuple q)) := by
  have hsq : ‖localCoordMap Q (p k) - localCoordMap Q (q (optimalPerm Q p q k))‖ ^ 2 ≤
      dist (coordProj Q (UnorderedTuple.ofTuple p))
        (coordProj Q (UnorderedTuple.ofTuple q)) ^ 2 := by
    rw [← sum_norm_localCoordMap_optimalPerm]
    exact Finset.single_le_sum
      (f := fun j : Fin m ↦ ‖localCoordMap Q (p j) - localCoordMap Q (q (optimalPerm Q p q j))‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).1 hsq

/-- Annulus thickening radius $\frac{r}{3m} \cdot \frac{\ell(Q)}{8}$ around a Whitney cube `Q`. -/
def annulusRadius (Q : WhitneyCube n) (m r : ℕ) : ℝ :=
  (r : ℝ) / (3 * (m : ℝ)) * (Q.sideLength / 8)

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».annulusRadius`. -/
theorem annulusRadius_def (Q : WhitneyCube n) (m r : ℕ) :
    annulusRadius Q m r = (r : ℝ) / (3 * (m : ℝ)) * (Q.sideLength / 8) :=
  rfl

/-- `annulusRadius Q m r` is nonnegative. -/
theorem annulusRadius_nonneg (Q : WhitneyCube n) (m r : ℕ) : 0 ≤ annulusRadius Q m r :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg r) (by positivity))
    (div_nonneg Q.sideLength_nonneg (by norm_num))

/-- `annulusRadius Q m r` is monotone in `r`. -/
theorem annulusRadius_mono (Q : WhitneyCube n) (m : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    annulusRadius Q m r₁ ≤ annulusRadius Q m r₂ :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
    (div_nonneg Q.sideLength_nonneg (by norm_num))

/-- Successor formula: `annulusRadius Q m (r + 1)` shifts `annulusRadius Q m r` by
`Q.sideLength / (24 * m)`. -/
theorem annulusRadius_succ (Q : WhitneyCube n) (m r : ℕ) :
    annulusRadius Q m (r + 1) = annulusRadius Q m r + Q.sideLength / (24 * (m : ℝ)) := by
  rw [annulusRadius_def, annulusRadius_def]
  by_cases hm : m = 0
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    push_cast
    field_simp [hm']
    ring

/-- For `r ≤ 3 * m`, `annulusRadius Q m r ≤ Q.sideLength / 8`. -/
theorem annulusRadius_le_eighth (Q : WhitneyCube n) {m r : ℕ} (hr : r ≤ 3 * m) :
    annulusRadius Q m r ≤ Q.sideLength / 8 := by
  rw [annulusRadius_def]
  by_cases hm : m = 0
  · simp [hm, div_nonneg Q.sideLength_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  · have hdiv : (r : ℝ) / (3 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hr
    exact mul_le_of_le_one_left (div_nonneg Q.sideLength_nonneg (by norm_num)) hdiv

/-- Closed thickening $B(Q, \frac{r}{3m} \frac{\ell(Q)}{8})$ around a Whitney cube `Q`. -/
def annulusBall (Q : WhitneyCube n) (m r : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.cthickening (annulusRadius Q m r) Q.toSet

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».annulusBall`. -/
theorem annulusBall_def (Q : WhitneyCube n) (m r : ℕ) :
    annulusBall Q m r = Metric.cthickening (annulusRadius Q m r) Q.toSet :=
  rfl

/-- `annulusBall Q m r` is monotone in `r`. -/
theorem annulusBall_mono (Q : WhitneyCube n) (m : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    annulusBall Q m r₁ ⊆ annulusBall Q m r₂ :=
  Metric.cthickening_mono (annulusRadius_mono Q m h) Q.toSet

/-- `Q.toSet` is contained in every `annulusBall Q m r`. -/
theorem toSet_subset_annulusBall (Q : WhitneyCube n) (m r : ℕ) : Q.toSet ⊆ annulusBall Q m r :=
  Metric.self_subset_cthickening Q.toSet

/-- Concentric annulus $Q^r = B(Q, \frac{r+1}{3m} \frac{\ell(Q)}{8}) \setminus
B(Q, \frac{r}{3m} \frac{\ell(Q)}{8})$. -/
def cubeAnnulus (Q : WhitneyCube n) (m r : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  annulusBall Q m (r + 1) \ annulusBall Q m r

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».cubeAnnulus`. -/
theorem cubeAnnulus_def (Q : WhitneyCube n) (m r : ℕ) :
    cubeAnnulus Q m r = annulusBall Q m (r + 1) \ annulusBall Q m r :=
  rfl

/-- Distinct annuli `cubeAnnulus Q m r₁` and `cubeAnnulus Q m r₂` are disjoint. -/
theorem pairwiseDisjoint_cubeAnnulus (Q : WhitneyCube n) (m : ℕ) :
    Pairwise fun r₁ r₂ : ℕ ↦ Disjoint (cubeAnnulus Q m r₁) (cubeAnnulus Q m r₂) := by
  intro r₁ r₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hx₂.2 (annulusBall_mono Q m (Nat.succ_le_of_lt hlt) hx₁.1)
  · apply Disjoint.symm
    exact Set.disjoint_left.mpr fun x hx₂ hx₁ ↦
      hx₁.2 (annulusBall_mono Q m (Nat.succ_le_of_lt hlt) hx₂.1)

/-- Pigeonhole principle (`\eqref{empty-annulus}`): among the `2 * m + 1` disjoint annuli
`cubeAnnulus Q m r` (`0 ≤ r ≤ 2 * m`), at least one avoids all points of both `p` and `q`. -/
theorem exists_empty_cubeAnnulus (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    ∃ r : Fin (2 * m + 1), ∀ k : Fin m,
      (∀ x : Ω, p k = ShortcutSpace.ofMem x → x.1 ∉ cubeAnnulus Q m r.1) ∧
      (∀ y : Ω, q k = ShortcutSpace.ofMem y → y.1 ∉ cubeAnnulus Q m r.1) := by
  classical
  let hit (z : Metric.ShortcutSpace Ω) : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter fun r ↦ ∃ x : Ω, z = ShortcutSpace.ofMem x ∧ x.1 ∈ cubeAnnulus Q m r.1
  have hhit_card : ∀ z : Metric.ShortcutSpace Ω, (hit z).card ≤ 1 := fun z ↦
    Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ by
      rw [Finset.mem_filter] at hr₁ hr₂
      obtain ⟨x₁, hz₁, hx₁⟩ := hr₁.2
      obtain ⟨x₂, hz₂, hx₂⟩ := hr₂.2
      have hxeq : x₁ = x₂ := ShortcutSpace.ofMem_injective (hz₁.symm.trans hz₂)
      subst hxeq
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_cubeAnnulus Q m (fun h ↦ hne (Fin.ext h)))
        hx₁ hx₂
  let U : Finset (Fin (2 * m + 1)) :=
    (Finset.univ.biUnion fun k : Fin m ↦ hit (p k)) ∪
      (Finset.univ.biUnion fun k : Fin m ↦ hit (q k))
  have hU_card : U.card < (Finset.univ : Finset (Fin (2 * m + 1))).card := by
    have h1 : (Finset.univ.biUnion fun k : Fin m ↦ hit (p k)).card ≤ m :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ hhit_card (p k)).trans (by simp)
    have h2 : (Finset.univ.biUnion fun k : Fin m ↦ hit (q k)).card ≤ m :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ hhit_card (q k)).trans (by simp)
    have hu : U.card ≤
        (Finset.univ.biUnion fun k : Fin m ↦ hit (p k)).card +
          (Finset.univ.biUnion fun k : Fin m ↦ hit (q k)).card :=
      Finset.card_union_le _ _
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hex : ∃ r : Fin (2 * m + 1), r ∉ U := by
    by_contra hall
    push Not at hall
    exact hU_card.not_ge (Finset.card_le_card fun r _ ↦ hall r)
  obtain ⟨r, hrU⟩ := hex
  refine ⟨r, fun k ↦ ⟨fun x hpk hx ↦ hrU ?_, fun y hqk hy ↦ hrU ?_⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, x, hpk, hx⟩⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, y, hqk, hy⟩⟩)

/-- Chosen empty-annulus index `r : Fin (2 * m + 1)` avoiding all points of `p` and `q`. -/
def emptyAnnulusIdx (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    Fin (2 * m + 1) :=
  (exists_empty_cubeAnnulus Q p q).choose

/-- Specification of `emptyAnnulusIdx`: neither `p k` nor `q k` lies in the chosen annulus. -/
theorem emptyAnnulusIdx_spec (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω)
    (k : Fin m) :
    (∀ x : Ω, p k = ShortcutSpace.ofMem x → x.1 ∉ cubeAnnulus Q m (emptyAnnulusIdx Q p q).1) ∧
    (∀ y : Ω, q k = ShortcutSpace.ofMem y → y.1 ∉ cubeAnnulus Q m (emptyAnnulusIdx Q p q).1) :=
  (exists_empty_cubeAnnulus Q p q).choose_spec k

/-- Thickened cube $\widehat{Q} = B(Q, \frac{r}{3m} \frac{\ell(Q)}{8})$ selected using the empty
annulus index `emptyAnnulusIdx Q p q`. -/
def hatCube (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  annulusBall Q m (emptyAnnulusIdx Q p q).1

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».hatCube`. -/
theorem hatCube_def (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    hatCube Q p q = annulusBall Q m (emptyAnnulusIdx Q p q).1 :=
  rfl

/-- Lift of `hatCube Q p q` into `Metric.ShortcutSpace Ω` via `Metric.ShortcutSpace.ofMem`. -/
def hatCubeScut (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    Set (Metric.ShortcutSpace Ω) :=
  ShortcutSpace.ofMem '' (Subtype.val ⁻¹' hatCube Q p q)

/-- Membership characterization for `hatCubeScut Q p q`. -/
theorem mem_hatCubeScut_iff {Q : WhitneyCube n} {p q : Fin m → Metric.ShortcutSpace Ω}
    {z : Metric.ShortcutSpace Ω} :
    z ∈ hatCubeScut Q p q ↔ ∃ x : Ω, z = ShortcutSpace.ofMem x ∧ x.1 ∈ hatCube Q p q :=
  ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hzx.symm, hx⟩, fun ⟨x, hzx, hx⟩ ↦ ⟨x, hx, hzx.symm⟩⟩

@[simp, grind =]
theorem ofMem_mem_hatCubeScut_iff {Q : WhitneyCube n} {p q : Fin m → Metric.ShortcutSpace Ω}
    {x : Ω} :
    ShortcutSpace.ofMem x ∈ hatCubeScut Q p q ↔ x.1 ∈ hatCube Q p q := by
  simp [hatCubeScut, ShortcutSpace.ofMem_injective.eq_iff]

@[simp]
theorem boundary_notMem_hatCubeScut (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    (ShortcutSpace.boundary : Metric.ShortcutSpace Ω) ∉ hatCubeScut Q p q := by
  rintro ⟨x, -, hx⟩
  exact ShortcutSpace.ofMem_ne_boundary x hx

/-- `Q.toSet` is contained in `hatCube Q p q`. -/
theorem toSet_subset_hatCube (Q : WhitneyCube n) (p q : Fin m → Metric.ShortcutSpace Ω) :
    Q.toSet ⊆ hatCube Q p q :=
  toSet_subset_annulusBall Q m (emptyAnnulusIdx Q p q).1

/-- `hatCube Q p q` is contained in `Metric.cthickening (Q.sideLength / 8) Q.toSet`. -/
theorem hatCube_subset_cthickening_eighth (Q : WhitneyCube n)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    hatCube Q p q ⊆ Metric.cthickening (Q.sideLength / 8) Q.toSet :=
  Metric.cthickening_mono (annulusRadius_le_eighth Q (by have := (emptyAnnulusIdx Q p q).2; omega))
    Q.toSet

/-- `hatCube Q p q` is contained in `Metric.cthickening (Q.sideLength / 4) Q.toSet`. -/
theorem hatCube_subset_cthickening_fourth (Q : WhitneyCube n)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    hatCube Q p q ⊆ Metric.cthickening (Q.sideLength / 4) Q.toSet :=
  (hatCube_subset_cthickening_eighth Q p q).trans
    (Metric.cthickening_mono (by linarith [Q.sideLength_nonneg]) Q.toSet)

/-- For every Whitney cube `Q ∈ W.cubes`, `hatCube Q p q ⊆ Ω`. -/
theorem hatCube_subset_domain (W : WhitneyDecomposition Ω) {Q : WhitneyCube n} (hQ : Q ∈ W.cubes)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    hatCube Q p q ⊆ Ω :=
  (hatCube_subset_cthickening_fourth Q p q).trans (W.cthickening_subset_domain hQ)

/-- **Moat lemma**: a point `y` within distance `< Q.sideLength / (24 * m)` of `x ∈ hatCube Q p q`
that avoids the empty annulus around `hatCube Q p q` must itself lie in `hatCube Q p q`. -/
theorem mem_hatCube_of_dist_lt {Q : WhitneyCube n} {p q : Fin m → Metric.ShortcutSpace Ω}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ hatCube Q p q)
    (hxy : dist x y < Q.sideLength / (24 * (m : ℝ)))
    (hy : y ∉ cubeAnnulus Q m (emptyAnnulusIdx Q p q).1) :
    y ∈ hatCube Q p q := by
  set r := (emptyAnnulusIdx Q p q).1
  have hx' : x ∈ Metric.cthickening (annulusRadius Q m r) Q.toSet := hx
  rw [Q.isCompact_toSet.cthickening_eq_biUnion_closedBall (annulusRadius_nonneg Q m r),
    Set.mem_iUnion₂] at hx'
  obtain ⟨z, hzQ, hxz⟩ := hx'
  rw [Metric.mem_closedBall] at hxz
  have hyz : dist y z ≤ annulusRadius Q m (r + 1) := by
    rw [annulusRadius_succ]
    have htri := dist_triangle y x z
    rw [dist_comm y x] at htri
    linarith
  have hy_next : y ∈ annulusBall Q m (r + 1) := by
    rw [annulusBall_def,
      Q.isCompact_toSet.cthickening_eq_biUnion_closedBall (annulusRadius_nonneg Q m (r + 1)),
      Set.mem_iUnion₂]
    exact ⟨z, hzQ, Metric.mem_closedBall.mpr hyz⟩
  by_contra hnot
  exact hy ⟨hy_next, hnot⟩

/-- Dimensional threshold constant $c_1 = (48 \sqrt{n})^{-1}$ separating well-matched cubes
$\mathcal{C}'$ from bad cubes $\mathcal{C} \setminus \mathcal{C}'$. -/
def goodCubeConst (n : ℕ) : ℝ :=
  1 / (48 * Real.sqrt n)

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».goodCubeConst`. -/
theorem goodCubeConst_def (n : ℕ) : goodCubeConst n = 1 / (48 * Real.sqrt n) :=
  rfl

/-- `goodCubeConst n` is positive in positive dimension `[NeZero n]`. -/
theorem goodCubeConst_pos (n : ℕ) [NeZero n] : 0 < goodCubeConst n := by
  rw [goodCubeConst_def]
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
  positivity

/-- Set $\mathcal{C}'$ of well-matched Whitney cubes (`\eqref{close-match}`): cubes `Q ∈ W.cubes`
satisfying `dist (coordProj Q (ofTuple p)) (coordProj Q (ofTuple q)) < c₁ * l(Q) / m`. -/
def goodCubes (W : WhitneyDecomposition Ω) (p q : Fin m → Metric.ShortcutSpace Ω) : Set W.cubes :=
  {Q : W.cubes |
    dist (coordProj Q.1 (UnorderedTuple.ofTuple p))
        (coordProj Q.1 (UnorderedTuple.ofTuple q)) <
      goodCubeConst n * (Q.1.sideLength / (m : ℝ))}

/-- Any cube `Q ∈ goodCubes W p q` forces `1 ≤ m`. -/
theorem one_le_of_mem_goodCubes {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {Q : W.cubes} (hQ : Q ∈ goodCubes W p q) :
    1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  have hlt : dist (coordProj Q.1 (UnorderedTuple.ofTuple p))
      (coordProj Q.1 (UnorderedTuple.ofTuple q)) < 0 := by
    simpa [goodCubes, hm0] using hQ
  exact hlt.not_ge dist_nonneg

/-- Ambient well-matched region $E = \bigcup_{Q \in \mathcal{C}'} \widehat{Q} \subseteq \Omega$. -/
def goodRegion (W : WhitneyDecomposition Ω) (p q : Fin m → Metric.ShortcutSpace Ω) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Q ∈ goodCubes W p q, hatCube Q.1 p q

/-- Well-matched region $E$ viewed as a subset of `Metric.ShortcutSpace Ω`. -/
def goodRegionScut (W : WhitneyDecomposition Ω) (p q : Fin m → Metric.ShortcutSpace Ω) :
    Set (Metric.ShortcutSpace Ω) :=
  ShortcutSpace.ofMem '' (Subtype.val ⁻¹' goodRegion W p q)

/-- `goodRegionScut W p q` equals the union of `hatCubeScut Q.1 p q` over `Q ∈ goodCubes W p q`. -/
theorem goodRegionScut_eq_biUnion (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    goodRegionScut W p q = ⋃ Q ∈ goodCubes W p q, hatCubeScut Q.1 p q := by
  ext z
  simp only [goodRegionScut, goodRegion, hatCubeScut, Set.mem_image, Set.mem_preimage,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, ⟨Q, hQ, hxQ⟩, rfl⟩
    exact ⟨Q, hQ, x, hxQ, rfl⟩
  · rintro ⟨Q, hQ, x, hxQ, rfl⟩
    exact ⟨x, ⟨Q, hQ, hxQ⟩, rfl⟩

/-- Membership characterization for `goodRegionScut W p q`. -/
theorem mem_goodRegionScut_iff {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {z : Metric.ShortcutSpace Ω} :
    z ∈ goodRegionScut W p q ↔ ∃ x : Ω, z = ShortcutSpace.ofMem x ∧ x.1 ∈ goodRegion W p q :=
  ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hzx.symm, hx⟩, fun ⟨x, hzx, hx⟩ ↦ ⟨x, hx, hzx.symm⟩⟩

@[simp, grind =]
theorem ofMem_mem_goodRegionScut_iff {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {x : Ω} :
    ShortcutSpace.ofMem x ∈ goodRegionScut W p q ↔ x.1 ∈ goodRegion W p q := by
  simp [goodRegionScut, ShortcutSpace.ofMem_injective.eq_iff]

@[simp]
theorem boundary_notMem_goodRegionScut (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    (ShortcutSpace.boundary : Metric.ShortcutSpace Ω) ∉ goodRegionScut W p q := by
  rintro ⟨x, -, hx⟩
  exact ShortcutSpace.ofMem_ne_boundary x hx

/-- `goodRegion W p q` is contained in `Ω`. -/
theorem goodRegion_subset_domain (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    goodRegion W p q ⊆ Ω :=
  Set.iUnion₂_subset fun Q _ ↦ hatCube_subset_domain W Q.2 p q

/-- On `goodRegionScut W p q`, the shortcut distance is bounded above by the Euclidean distance
between underlying ambient points. -/
theorem dist_le_dist_shortcutVal_of_mem_goodRegionScut {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {z w : Metric.ShortcutSpace Ω}
    (hz : z ∈ goodRegionScut W p q) (hw : w ∈ goodRegionScut W p q) :
    dist z w ≤ dist (shortcutVal z) (shortcutVal w) := by
  obtain ⟨x, rfl, -⟩ := mem_goodRegionScut_iff.mp hz
  obtain ⟨y, rfl, -⟩ := mem_goodRegionScut_iff.mp hw
  exact ShortcutSpace.dist_ofMem_le x y

end GoodCubesAndAnnuli

/-! ### 2. Moat Crossing Exclusion and Local Isometry on Well-Matched Cubes -/

section MoatAndLocalIsometry

variable {n m : ℕ} [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma exists_ofMem_dist_lt_moat (Q : WhitneyCube n) (hm : 1 ≤ m) {x : Ω}
    (hx : x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet) {w : Metric.ShortcutSpace Ω}
    (hnorm : ‖localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q w‖ <
      goodCubeConst n * (Q.sideLength / (m : ℝ))) :
    ∃ y : Ω, w = ShortcutSpace.ofMem y ∧ dist x.1 y.1 < Q.sideLength / (24 * (m : ℝ)) := by
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt n :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_ge_one
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge_one
  have hconst_lt : goodCubeConst n * (Q.sideLength / (m : ℝ)) < Q.sideLength := by
    have h48 : (1 : ℝ) < 48 * Real.sqrt n * (m : ℝ) := by nlinarith
    have hdiv : goodCubeConst n * (Q.sideLength / (m : ℝ)) =
        Q.sideLength / (48 * Real.sqrt n * (m : ℝ)) := by rw [goodCubeConst_def]; ring
    rw [hdiv, div_lt_iff₀ (by positivity)]
    nlinarith [Q.sideLength_pos, h48]
  cases w with
  | boundary => linarith [localCoordMap_ge_sideLength_of_notMem Q hx (Or.inl rfl)]
  | ofMem y =>
    have hmin := (localCoordMap_lower_bound_euclidean Q hx (y := y)).trans_lt hnorm
    have hlt_div : dist x.1 y.1 / (2 * Real.sqrt n) <
        goodCubeConst n * (Q.sideLength / (m : ℝ)) := by
      rcases le_total (dist x.1 y.1 / (2 * Real.sqrt n)) Q.sideLength with hle | hle
      · rwa [min_eq_left hle] at hmin
      · rw [min_eq_right hle] at hmin; linarith
    refine ⟨y, rfl, ?_⟩
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt n)).mp hlt_div
    have hsimp : goodCubeConst n * (Q.sideLength / (m : ℝ)) * (2 * Real.sqrt n) =
        Q.sideLength / (24 * (m : ℝ)) := by
      rw [goodCubeConst_def]; field_simp [hsqrt_pos.ne', hm_pos.ne']; ring
    linarith

/-- Moat exclusion (forward direction): for `Q ∈ goodCubes W p q`, any point
`p k = ofMem x` inside `hatCube Q.1 p q` is matched by `optimalPerm Q.1 p q` to an interior point
`q (σ_Q k) = ofMem y` at Euclidean distance `< Q.1.sideLength / (24 * m)`. -/
theorem dist_lt_moat_of_mem_hatCube {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {Q : W.cubes} (hQ : Q ∈ goodCubes W p q)
    {k : Fin m} {x : Ω} (hpk : p k = ShortcutSpace.ofMem x) (hx : x.1 ∈ hatCube Q.1 p q) :
    ∃ y : Ω, q (optimalPerm Q.1 p q k) = ShortcutSpace.ofMem y ∧
      dist x.1 y.1 < Q.1.sideLength / (24 * (m : ℝ)) :=
  exists_ofMem_dist_lt_moat Q.1 (one_le_of_mem_goodCubes hQ)
    (hatCube_subset_cthickening_eighth Q.1 p q hx)
    (hpk ▸ (norm_localCoordMap_optimalPerm_le Q.1 p q k).trans_lt hQ)

/-- Moat exclusion (symmetric direction): if `q (σ_Q k) = ofMem y` lies in `hatCube Q.1 p q`, then
`p k = ofMem x` is an interior point at distance `< Q.1.sideLength / (24 * m)`. -/
theorem dist_lt_moat_of_mem_hatCube_symm {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {Q : W.cubes} (hQ : Q ∈ goodCubes W p q)
    {k : Fin m} {y : Ω} (hqk : q (optimalPerm Q.1 p q k) = ShortcutSpace.ofMem y)
    (hy : y.1 ∈ hatCube Q.1 p q) :
    ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧
      dist x.1 y.1 < Q.1.sideLength / (24 * (m : ℝ)) := by
  have hnorm : ‖localCoordMap Q.1 (ShortcutSpace.ofMem y) - localCoordMap Q.1 (p k)‖ <
      goodCubeConst n * (Q.1.sideLength / (m : ℝ)) := by
    rw [← hqk, norm_sub_rev]
    exact (norm_localCoordMap_optimalPerm_le Q.1 p q k).trans_lt hQ
  obtain ⟨x, hpk, hyx⟩ := exists_ofMem_dist_lt_moat Q.1 (one_le_of_mem_goodCubes hQ)
    (hatCube_subset_cthickening_eighth Q.1 p q hy) hnorm
  exact ⟨x, hpk, by rwa [dist_comm] at hyx⟩

/-- **Thickened-cube bijection (`\label{annbij}`)**: for every `Q ∈ goodCubes W p q`,
`optimalPerm Q.1 p q` preserves membership in `hatCubeScut Q.1 p q`. -/
theorem preimage_hatCube_eq {W : WhitneyDecomposition Ω} {p q : Fin m → Metric.ShortcutSpace Ω}
    {Q : W.cubes} (hQ : Q ∈ goodCubes W p q) :
    p ⁻¹' hatCubeScut Q.1 p q = (q ∘ optimalPerm Q.1 p q) ⁻¹' hatCubeScut Q.1 p q := by
  ext k
  simp only [Set.mem_preimage, Function.comp_apply, mem_hatCubeScut_iff]
  constructor
  · rintro ⟨x, hpk, hx⟩
    obtain ⟨y, hqk, hxy⟩ := dist_lt_moat_of_mem_hatCube hQ hpk hx
    exact ⟨y, hqk, mem_hatCube_of_dist_lt hx hxy
      ((emptyAnnulusIdx_spec Q.1 p q (optimalPerm Q.1 p q k)).2 y hqk)⟩
  · rintro ⟨y, hqk, hy⟩
    obtain ⟨x, hpk, hxy⟩ := dist_lt_moat_of_mem_hatCube_symm hQ hqk hy
    exact ⟨x, hpk, mem_hatCube_of_dist_lt hy (by rwa [dist_comm])
      ((emptyAnnulusIdx_spec Q.1 p q k).1 x hpk)⟩

/-- **Local coordinate isometry on thickened cubes (`\label{annbij}`)**: on
`p ⁻¹' hatCubeScut Q.1 p q`, the local coordinate distance matches the ambient Euclidean distance
exactly and upper-bounds the shortcut distance. -/
theorem norm_localCoordMap_eq_dist_of_mem_hatCube {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {Q : W.cubes} (hQ : Q ∈ goodCubes W p q)
    {k : Fin m} (hk : p k ∈ hatCubeScut Q.1 p q) :
    ∃ x y : Ω, p k = ShortcutSpace.ofMem x ∧
      q (optimalPerm Q.1 p q k) = ShortcutSpace.ofMem y ∧
      ‖localCoordMap Q.1 (p k) - localCoordMap Q.1 (q (optimalPerm Q.1 p q k))‖ = dist x.1 y.1 ∧
      dist (p k) (q (optimalPerm Q.1 p q k)) ≤
        ‖localCoordMap Q.1 (p k) - localCoordMap Q.1 (q (optimalPerm Q.1 p q k))‖ := by
  have hqk_mem : q (optimalPerm Q.1 p q k) ∈ hatCubeScut Q.1 p q :=
    (Set.ext_iff.mp (preimage_hatCube_eq hQ) k).mp hk
  obtain ⟨x, hpk, hx⟩ := mem_hatCubeScut_iff.mp hk
  obtain ⟨y, hqk, hy⟩ := mem_hatCubeScut_iff.mp hqk_mem
  have hnorm : ‖localCoordMap Q.1 (p k) - localCoordMap Q.1 (q (optimalPerm Q.1 p q k))‖ =
      dist x.1 y.1 := by
    rw [hpk, hqk]
    exact norm_localCoordMap_sub_eq_of_mem
      (hatCube_subset_cthickening_eighth Q.1 p q hx)
      (hatCube_subset_cthickening_eighth Q.1 p q hy)
  refine ⟨x, y, hpk, hqk, hnorm, ?_⟩
  rw [hnorm, hpk, hqk]
  exact ShortcutSpace.dist_ofMem_le x y

/-- **Nested-cube index preservation (`\label{annbij}`)**: for any cube `Q : WhitneyCube n` and
any `R ∈ goodCubes W p q` with `R.1.sideLength ≤ Q.sideLength`, the smaller cube's permutation
`optimalPerm R.1 p q` also preserves membership in `hatCubeScut Q p q ∩ hatCubeScut R.1 p q`. -/
theorem preimage_hatCube_inter_eq {W : WhitneyDecomposition Ω}
    {p q : Fin m → Metric.ShortcutSpace Ω} {Q : WhitneyCube n} {R : W.cubes}
    (hR : R ∈ goodCubes W p q) (hside : R.1.sideLength ≤ Q.sideLength) :
    p ⁻¹' (hatCubeScut Q p q ∩ hatCubeScut R.1 p q) =
      (q ∘ optimalPerm R.1 p q) ⁻¹' (hatCubeScut Q p q ∩ hatCubeScut R.1 p q) := by
  ext k
  simp only [Set.mem_preimage, Set.mem_inter_iff, Function.comp_apply]
  have hR_iff : p k ∈ hatCubeScut R.1 p q ↔ q (optimalPerm R.1 p q k) ∈ hatCubeScut R.1 p q :=
    Set.ext_iff.mp (preimage_hatCube_eq hR) k
  have hside_div : R.1.sideLength / (24 * (m : ℝ)) ≤ Q.sideLength / (24 * (m : ℝ)) :=
    div_le_div_of_nonneg_right hside (by positivity)
  constructor
  · rintro ⟨hkQ, hkR⟩
    refine ⟨?_, hR_iff.mp hkR⟩
    obtain ⟨x, hpk, hxQ⟩ := mem_hatCubeScut_iff.mp hkQ
    obtain ⟨x', hpk', hxR⟩ := mem_hatCubeScut_iff.mp hkR
    rw [ShortcutSpace.ofMem_injective (hpk'.symm.trans hpk)] at hxR
    obtain ⟨y, hqk, hxy⟩ := dist_lt_moat_of_mem_hatCube hR hpk hxR
    exact mem_hatCubeScut_iff.mpr ⟨y, hqk, mem_hatCube_of_dist_lt hxQ (hxy.trans_le hside_div)
      ((emptyAnnulusIdx_spec Q p q (optimalPerm R.1 p q k)).2 y hqk)⟩
  · rintro ⟨hkQ, hkR⟩
    refine ⟨?_, hR_iff.mpr hkR⟩
    obtain ⟨y, hqk, hyQ⟩ := mem_hatCubeScut_iff.mp hkQ
    obtain ⟨y', hqk', hyR⟩ := mem_hatCubeScut_iff.mp hkR
    rw [ShortcutSpace.ofMem_injective (hqk'.symm.trans hqk)] at hyR
    obtain ⟨x, hpk, hxy⟩ := dist_lt_moat_of_mem_hatCube_symm hR hqk hyR
    have hyx : dist y.1 x.1 < Q.sideLength / (24 * (m : ℝ)) := by
      rw [dist_comm]; exact hxy.trans_le hside_div
    exact mem_hatCubeScut_iff.mpr ⟨x, hpk,
      mem_hatCube_of_dist_lt hyQ hyx ((emptyAnnulusIdx_spec Q p q k).1 x hpk)⟩

end MoatAndLocalIsometry

/-! ### 3. Lower Bound on the Well-Matched Region `E` -/

section GoodRegionLowerBound

variable {n m : ℕ} [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma exists_sorted_list_of_finset {α : Type*} (f : α → ℝ) (A : Finset α) :
    ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ A) ∧ L.Pairwise fun x y ↦ f y ≤ f x := by
  classical
  induction hcard : A.card generalizing A with
  | zero => exact ⟨[], List.nodup_nil, by simp [Finset.card_eq_zero.mp hcard], List.Pairwise.nil⟩
  | succ k ih =>
    obtain ⟨x₀, hx₀A, hmax⟩ := A.exists_max_image f (Finset.card_pos.mp (by omega))
    obtain ⟨L', hnodup', hmem', hpair'⟩ :=
      ih (A.erase x₀) (by rw [Finset.card_erase_of_mem hx₀A, hcard]; omega)
    refine ⟨x₀ :: L', List.nodup_cons.mpr ⟨fun h ↦ Finset.notMem_erase x₀ A ((hmem' x₀).mp h),
      hnodup'⟩, fun y ↦ ?_, List.pairwise_cons.mpr ⟨fun y hy ↦
        hmax y (Finset.mem_of_mem_erase ((hmem' y).mp hy)), hpair'⟩⟩
    rw [List.mem_cons, hmem', Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (fun he ↦ he ▸ hx₀A) And.right,
      fun hyA ↦ if hy : y = x₀ then Or.inl hy else Or.inr ⟨hy, hyA⟩⟩

private lemma activeCubes_finite (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    {Q : W.cubes | Q ∈ goodCubes W p q ∧ ∃ k : Fin m, p k ∈ hatCubeScut Q.1 p q}.Finite := by
  let S : Fin m → Set W.cubes := fun k ↦
    {Q : W.cubes | ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧
      x.1 ∈ Metric.cthickening (Q.1.sideLength / 4) Q.1.toSet}
  have hS_fin : ∀ k : Fin m, (S k).Finite := fun k ↦ by
    cases hpk : p k with
    | boundary =>
      have hemp : S k = ∅ := Set.eq_empty_of_forall_notMem fun Q ⟨x, hx, _⟩ ↦
        ShortcutSpace.boundary_ne_ofMem x (hpk.symm.trans hx)
      rw [hemp]; exact Set.finite_empty
    | ofMem x =>
      refine ((W.finite_mem_cthickening x.1).preimage Subtype.coe_injective.injOn).subset ?_
      rintro Q ⟨x', hx', hth⟩
      exact ⟨Q.2, ShortcutSpace.ofMem_injective (hx'.symm.trans hpk) ▸ hth⟩
  refine (Set.finite_iUnion hS_fin).subset ?_
  rintro Q ⟨-, k, hk⟩
  obtain ⟨x, hpk, hx⟩ := mem_hatCubeScut_iff.mp hk
  exact Set.mem_iUnion.mpr ⟨k, x, hpk, hatCube_subset_cthickening_fourth Q.1 p q hx⟩

omit [NeZero n] in
private lemma sum_list_coordProj_le_tsum (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) (L : List W.cubes) (hL_nodup : L.Nodup)
    (hL_good : ∀ i : Fin L.length, L.get i ∈ goodCubes W p q) :
    ∑ i : Fin L.length,
        dist (coordProj (L.get i).1 (UnorderedTuple.ofTuple p))
          (coordProj (L.get i).1 (UnorderedTuple.ofTuple q)) ^ 2 ≤
      ∑' Q : {Q : W.cubes // Q ∈ goodCubes W p q},
        dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
          (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 := by
  classical
  let g : Fin L.length → {Q : W.cubes // Q ∈ goodCubes W p q} := fun i ↦ ⟨L.get i, hL_good i⟩
  have hg_inj : Function.Injective g :=
    fun i₁ i₂ h ↦ (List.Nodup.get_inj_iff hL_nodup).mp (congrArg Subtype.val h)
  have hsum :
      ∑ i : Fin L.length,
          dist (coordProj (L.get i).1 (UnorderedTuple.ofTuple p))
            (coordProj (L.get i).1 (UnorderedTuple.ofTuple q)) ^ 2 =
        ∑ Q ∈ Finset.univ.image g,
          dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
            (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 :=
    (Finset.sum_image (s := Finset.univ) (g := g)
      (f := fun Q : {Q : W.cubes // Q ∈ goodCubes W p q} ↦
        dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
          (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2)
      fun _ _ _ _ h ↦ hg_inj h).symm
  rw [hsum]
  exact Summable.sum_le_tsum (Finset.univ.image g) (fun _ _ ↦ sq_nonneg _)
    ((summable_dist_coordProj_sq W (UnorderedTuple.ofTuple p)
      (UnorderedTuple.ofTuple q)).subtype _)

/-- **Well-matched region Euclidean transport bound (`\label{lowerbound-euclidean}`)**: there exists
a bijection `τ : p ⁻¹' E ≃ q ⁻¹' E` whose squared Euclidean transport cost (expressed as `∑'`
over the finite subtype `{k : Fin m // p k ∈ goodRegionScut W p q}`) is bounded above by the sum
of squared cube Wasserstein distances over `goodCubes W p q`. -/
theorem exists_bij_goodRegion_sum_le (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    ∃ τ : {k : Fin m // p k ∈ goodRegionScut W p q} ≃
        {k : Fin m // q k ∈ goodRegionScut W p q},
      (∀ k, (∃ x : Ω, p k.1 = ShortcutSpace.ofMem x) ∧
        (∃ y : Ω, q (τ k).1 = ShortcutSpace.ofMem y)) ∧
      ∑' k : {k : Fin m // p k ∈ goodRegionScut W p q},
          dist (shortcutVal (p k.1)) (shortcutVal (q (τ k).1)) ^ 2 ≤
        ∑' Q : {Q : W.cubes // Q ∈ goodCubes W p q},
          dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
            (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 := by
  classical
  have hActive_fin := activeCubes_finite W p q
  obtain ⟨L, hL_nodup, hL_mem, hL_pair⟩ :=
    exists_sorted_list_of_finset (fun Q : W.cubes ↦ Q.1.sideLength) hActive_fin.toFinset
  have hL_good : ∀ i : Fin L.length, L.get i ∈ goodCubes W p q := fun i ↦
    (hActive_fin.mem_toFinset.mp ((hL_mem (L.get i)).mp (List.get_mem L i))).1
  have hL_side : ∀ {i j : Fin L.length}, i < j →
      (L.get j).1.sideLength ≤ (L.get i).1.sideLength :=
    fun {i j} hij ↦ (List.pairwise_iff_get.mp hL_pair) i j hij
  let B : Fin L.length → Set (Metric.ShortcutSpace Ω) := fun i ↦
    hatCubeScut (L.get i).1 p q \ ⋃ (j : Fin L.length) (_ : j < i), hatCubeScut (L.get j).1 p q
  have hB_disj : ∀ {i₁ i₂ : Fin L.length} {z : Metric.ShortcutSpace Ω},
      z ∈ B i₁ → z ∈ B i₂ → i₁ = i₂ := by
    intro i₁ i₂ z hz₁ hz₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hz₂.2 (Set.mem_iUnion₂.mpr ⟨i₁, hlt, hz₁.1⟩)
    · exact hz₁.2 (Set.mem_iUnion₂.mpr ⟨i₂, hlt, hz₂.1⟩)
  have hB_equiv : ∀ (i : Fin L.length) (k : Fin m),
      p k ∈ B i ↔ q (optimalPerm (L.get i).1 p q k) ∈ B i := by
    intro i k
    have hi_iff : p k ∈ hatCubeScut (L.get i).1 p q ↔
        q (optimalPerm (L.get i).1 p q k) ∈ hatCubeScut (L.get i).1 p q :=
      Set.ext_iff.mp (preimage_hatCube_eq (hL_good i)) k
    have hj_iff : ∀ j : Fin L.length, j < i → p k ∈ hatCubeScut (L.get i).1 p q →
        (p k ∈ hatCubeScut (L.get j).1 p q ↔
          q (optimalPerm (L.get i).1 p q k) ∈ hatCubeScut (L.get j).1 p q) := by
      intro j hji hki
      have heq := Set.ext_iff.mp
        (preimage_hatCube_inter_eq (Q := (L.get j).1) (hL_good i) (hL_side hji)) k
      exact ⟨fun h ↦ (heq.mp ⟨h, hki⟩).1, fun h ↦ (heq.mpr ⟨h, hi_iff.mp hki⟩).1⟩
    exact ⟨fun ⟨hki, hnot⟩ ↦ ⟨hi_iff.mp hki, fun hm ↦
        let ⟨j, hji, hqj⟩ := Set.mem_iUnion₂.mp hm
        hnot (Set.mem_iUnion₂.mpr ⟨j, hji, (hj_iff j hji hki).mpr hqj⟩)⟩,
      fun ⟨hqi, hnot⟩ ↦
        have hki := hi_iff.mpr hqi
        ⟨hki, fun hm ↦
          let ⟨j, hji, hkj⟩ := Set.mem_iUnion₂.mp hm
          hnot (Set.mem_iUnion₂.mpr ⟨j, hji, (hj_iff j hji hki).mp hkj⟩)⟩⟩
  have hB_sub_good : ∀ {i : Fin L.length} {z : Metric.ShortcutSpace Ω},
      z ∈ B i → z ∈ goodRegionScut W p q := fun {i z} hz ↦
    (Set.ext_iff.mp (goodRegionScut_eq_biUnion W p q) z).mpr
      (Set.mem_iUnion₂.mpr ⟨L.get i, hL_good i, hz.1⟩)
  have hex_slice_of_mem_list : ∀ {z : Metric.ShortcutSpace Ω},
      (∃ i : Fin L.length, z ∈ hatCubeScut (L.get i).1 p q) → ∃ i : Fin L.length, z ∈ B i := by
    intro z ⟨i, hi⟩
    have hex_nat : ∃ idx : ℕ, ∃ hidx : idx < L.length, z ∈ hatCubeScut (L.get ⟨idx, hidx⟩).1 p q :=
      ⟨i.1, i.2, hi⟩
    obtain ⟨hi₀_lt, hz₀⟩ := Nat.find_spec hex_nat
    refine ⟨⟨Nat.find hex_nat, hi₀_lt⟩, hz₀, fun hmem ↦ ?_⟩
    obtain ⟨j, hjlt, hzj⟩ := Set.mem_iUnion₂.mp hmem
    exact Nat.find_min hex_nat hjlt ⟨j.2, hzj⟩
  have hsliceP_ex : ∀ k : {k : Fin m // p k ∈ goodRegionScut W p q},
      ∃ i : Fin L.length, p k.1 ∈ B i := fun k ↦ by
    obtain ⟨Q, hQgood, hkQ⟩ :=
      Set.mem_iUnion₂.mp ((Set.ext_iff.mp (goodRegionScut_eq_biUnion W p q) (p k.1)).mp k.2)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((hL_mem Q).mpr (hActive_fin.mem_toFinset.mpr
      ⟨hQgood, k.1, hkQ⟩))
    exact hex_slice_of_mem_list ⟨i, hkQ⟩
  have hsliceQ_ex : ∀ l : {l : Fin m // q l ∈ goodRegionScut W p q},
      ∃ i : Fin L.length, q l.1 ∈ B i := fun l ↦ by
    obtain ⟨Q, hQgood, hlQ⟩ :=
      Set.mem_iUnion₂.mp ((Set.ext_iff.mp (goodRegionScut_eq_biUnion W p q) (q l.1)).mp l.2)
    let k' : Fin m := (optimalPerm Q.1 p q).symm l.1
    have hk'Q : p k' ∈ hatCubeScut Q.1 p q :=
      (Set.ext_iff.mp (preimage_hatCube_eq hQgood) k').mpr (by simpa [k'] using hlQ)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((hL_mem Q).mpr (hActive_fin.mem_toFinset.mpr
      ⟨hQgood, k', hk'Q⟩))
    exact hex_slice_of_mem_list ⟨i, hlQ⟩
  let sliceP : {k : Fin m // p k ∈ goodRegionScut W p q} → Fin L.length :=
    fun k ↦ (hsliceP_ex k).choose
  let sliceQ : {l : Fin m // q l ∈ goodRegionScut W p q} → Fin L.length :=
    fun l ↦ (hsliceQ_ex l).choose
  have hsliceP_mem : ∀ k, p k.1 ∈ B (sliceP k) := fun k ↦ (hsliceP_ex k).choose_spec
  have hsliceQ_mem : ∀ l, q l.1 ∈ B (sliceQ l) := fun l ↦ (hsliceQ_ex l).choose_spec
  let toFun : {k : Fin m // p k ∈ goodRegionScut W p q} →
      {l : Fin m // q l ∈ goodRegionScut W p q} := fun k ↦
    ⟨optimalPerm (L.get (sliceP k)).1 p q k.1,
      hB_sub_good ((hB_equiv (sliceP k) k.1).mp (hsliceP_mem k))⟩
  let invFun : {l : Fin m // q l ∈ goodRegionScut W p q} →
      {k : Fin m // p k ∈ goodRegionScut W p q} := fun l ↦
    ⟨(optimalPerm (L.get (sliceQ l)).1 p q).symm l.1,
      hB_sub_good ((hB_equiv (sliceQ l) _).mpr (by simpa using hsliceQ_mem l))⟩
  have hsliceQ_toFun : ∀ k, sliceQ (toFun k) = sliceP k := fun k ↦
    hB_disj (hsliceQ_mem (toFun k)) ((hB_equiv (sliceP k) k.1).mp (hsliceP_mem k))
  have hsliceP_invFun : ∀ l, sliceP (invFun l) = sliceQ l := fun l ↦
    hB_disj (hsliceP_mem (invFun l)) ((hB_equiv (sliceQ l) (invFun l).1).mpr <| by
      change q (optimalPerm (L.get (sliceQ l)).1 p q
        ((optimalPerm (L.get (sliceQ l)).1 p q).symm l.1)) ∈ B (sliceQ l)
      simpa using hsliceQ_mem l)
  let τ : {k : Fin m // p k ∈ goodRegionScut W p q} ≃
      {l : Fin m // q l ∈ goodRegionScut W p q} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun k ↦ Subtype.ext <| by
        change (optimalPerm (L.get (sliceQ (toFun k))).1 p q).symm (toFun k).1 = k.1
        rw [hsliceQ_toFun k]
        exact Equiv.symm_apply_apply _ _
      right_inv := fun l ↦ Subtype.ext <| by
        change optimalPerm (L.get (sliceP (invFun l))).1 p q (invFun l).1 = l.1
        rw [hsliceP_invFun l]
        exact Equiv.apply_symm_apply _ _ }
  refine ⟨τ, fun k ↦ ?_, ?_⟩
  · exact ⟨let ⟨x, hx, _⟩ := mem_goodRegionScut_iff.mp k.2; ⟨x, hx⟩,
      let ⟨y, hy, _⟩ := mem_goodRegionScut_iff.mp (τ k).2; ⟨y, hy⟩⟩
  · rw [tsum_fintype]
    have hslice_bound : ∀ i : Fin L.length,
        ∑ k ∈ Finset.univ.filter (fun k ↦ sliceP k = i),
            dist (shortcutVal (p k.1)) (shortcutVal (q (τ k).1)) ^ 2 ≤
          dist (coordProj (L.get i).1 (UnorderedTuple.ofTuple p))
            (coordProj (L.get i).1 (UnorderedTuple.ofTuple q)) ^ 2 := by
      intro i
      rw [← sum_norm_localCoordMap_optimalPerm (L.get i).1 p q]
      have hterm : ∀ k ∈ Finset.univ.filter (fun k ↦ sliceP k = i),
          dist (shortcutVal (p k.1)) (shortcutVal (q (τ k).1)) ^ 2 =
            ‖localCoordMap (L.get i).1 (p k.1) -
              localCoordMap (L.get i).1 (q (optimalPerm (L.get i).1 p q k.1))‖ ^ 2 := by
        intro k hk
        have hsi : sliceP k = i := (Finset.mem_filter.mp hk).2
        obtain ⟨x, y, hpk, hqk, hnorm, -⟩ :=
          norm_localCoordMap_eq_dist_of_mem_hatCube (hL_good i) (hsi ▸ hsliceP_mem k).1
        have hτk : (τ k).1 = optimalPerm (L.get i).1 p q k.1 := by
          change optimalPerm (L.get (sliceP k)).1 p q k.1 = _
          rw [hsi]
        rw [hτk, hnorm, hpk, hqk, shortcutVal_ofMem, shortcutVal_ofMem]
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_image (f := fun j : Fin m ↦ ‖localCoordMap (L.get i).1 (p j) -
            localCoordMap (L.get i).1 (q (optimalPerm (L.get i).1 p q j))‖ ^ 2)
          (g := Subtype.val) fun _ _ _ _ h ↦ Subtype.ext h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    calc
      ∑ k : {k : Fin m // p k ∈ goodRegionScut W p q},
          dist (shortcutVal (p k.1)) (shortcutVal (q (τ k).1)) ^ 2
          = ∑ i : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k ↦ sliceP k = i),
              dist (shortcutVal (p k.1)) (shortcutVal (q (τ k).1)) ^ 2 :=
            (Finset.sum_fiberwise Finset.univ sliceP _).symm
      _ ≤ ∑ i : Fin L.length,
            dist (coordProj (L.get i).1 (UnorderedTuple.ofTuple p))
              (coordProj (L.get i).1 (UnorderedTuple.ofTuple q)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hslice_bound i
      _ ≤ ∑' Q : {Q : W.cubes // Q ∈ goodCubes W p q},
            dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
              (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 :=
            sum_list_coordProj_le_tsum W p q L hL_nodup hL_good

/-- Shortcut-metric corollary of the well-matched Euclidean transport bound
(`\label{lowerbound-euclidean}`): since `δ ≤ d` on `Ω`, the bijection `τ` also bounds the squared
shortcut transport cost on `E`. -/
theorem exists_bij_goodRegion_shortcut_sum_le (W : WhitneyDecomposition Ω)
    (p q : Fin m → Metric.ShortcutSpace Ω) :
    ∃ τ : {k : Fin m // p k ∈ goodRegionScut W p q} ≃
        {k : Fin m // q k ∈ goodRegionScut W p q},
      ∑' k : {k : Fin m // p k ∈ goodRegionScut W p q}, dist (p k.1) (q (τ k).1) ^ 2 ≤
        ∑' Q : {Q : W.cubes // Q ∈ goodCubes W p q},
          dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
            (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 := by
  classical
  obtain ⟨τ, -, hle⟩ := exists_bij_goodRegion_sum_le W p q
  rw [tsum_fintype] at hle
  refine ⟨τ, ?_⟩
  rw [tsum_fintype]
  exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ dist_nonneg
    (dist_le_dist_shortcutVal_of_mem_goodRegionScut k.2 (τ k).2) 2).trans hle

end GoodRegionLowerBound

/-! ### 4. Lower Bound Outside the Well-Matched Region `E` -/

section BoundaryLowerBound

/-- Dimensional constant $c_2 = 4 \cdot 25 n / c_1^2 = 230400 n^2$ for the exterior boundary
transport lower bound. -/
def boundaryLowerConst (n : ℕ) : ℝ :=
  4 * 25 * (n : ℝ) / goodCubeConst n ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».boundaryLowerConst`. -/
theorem boundaryLowerConst_def (n : ℕ) :
    boundaryLowerConst n = 4 * 25 * (n : ℝ) / goodCubeConst n ^ 2 :=
  rfl

/-- Explicit closed form `boundaryLowerConst n = 230400 * n ^ 2`. -/
theorem boundaryLowerConst_eq (n : ℕ) : boundaryLowerConst n = 230400 * (n : ℝ) ^ 2 := by
  rw [boundaryLowerConst_def, goodCubeConst_def]
  by_cases hn : n = 0
  · simp [hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq : (48 * Real.sqrt n) ^ 2 = 2304 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
    rw [one_div, inv_pow, div_inv_eq_mul, hsq]; ring

/-- In positive dimension `[NeZero n]`, `1 ≤ boundaryLowerConst n`. -/
theorem boundaryLowerConst_ge_one (n : ℕ) [NeZero n] : 1 ≤ boundaryLowerConst n := by
  rw [boundaryLowerConst_eq]
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  nlinarith

/-- In positive dimension `[NeZero n]`, `0 < boundaryLowerConst n`. -/
theorem boundaryLowerConst_pos (n : ℕ) [NeZero n] : 0 < boundaryLowerConst n :=
  lt_of_lt_of_le zero_lt_one (boundaryLowerConst_ge_one n)

private lemma sum_dist_boundary_sq_le_one_side {n m : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p q f : Fin m → Metric.ShortcutSpace Ω) :
    ∑' k : {k : Fin m // f k ∉ goodRegionScut W p q}, dist (f k.1) ShortcutSpace.boundary ^ 2 ≤
      (25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 *
        ∑' Q : {Q : W.cubes // Q ∉ goodCubes W p q},
          dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
            (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 := by
  classical
  rw [tsum_fintype]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hc1_pos : 0 < goodCubeConst n := goodCubeConst_pos n
    have hsumm : Summable fun Q : {Q : W.cubes // Q ∉ goodCubes W p q} ↦
        dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
          (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 :=
      (summable_dist_coordProj_sq W (UnorderedTuple.ofTuple p)
        (UnorderedTuple.ofTuple q)).subtype _
    set S : ℝ :=
      ∑' Q : {Q : W.cubes // Q ∉ goodCubes W p q},
        dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
          (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2
    have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
    have hterm : ∀ k : {k : Fin m // f k ∉ goodRegionScut W p q},
        dist (f k.1) ShortcutSpace.boundary ^ 2 ≤
          (25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 2 * S := by
      intro k
      cases hfk : f k.1 with
      | boundary => rw [dist_self, zero_pow two_ne_zero]; positivity
      | ofMem x =>
        obtain ⟨Q, hQW, hxQ⟩ := W.exists_mem_cubes x.2
        have hQ_not_good : (⟨Q, hQW⟩ : W.cubes) ∉ goodCubes W p q := fun hgood ↦ k.2 <| by
          rw [hfk, ofMem_mem_goodRegionScut_iff]
          exact Set.mem_iUnion₂.mpr ⟨⟨Q, hQW⟩, hgood, toSet_subset_hatCube Q p q hxQ⟩
        set dQ : ℝ := dist (coordProj Q (UnorderedTuple.ofTuple p))
          (coordProj Q (UnorderedTuple.ofTuple q))
        have hdist_ge : goodCubeConst n * (Q.sideLength / (m : ℝ)) ≤ dQ := not_lt.mp hQ_not_good
        have hbd : dist (ShortcutSpace.ofMem x) ShortcutSpace.boundary ≤
            5 * Real.sqrt n * Q.sideLength := by
          rw [ShortcutSpace.dist_ofMem_boundary]
          exact (whitney_infDist_compl_bounds W hQW hxQ).2
        have hside_le : Q.sideLength ≤ ((m : ℝ) / goodCubeConst n) * dQ := by
          have h1 : Q.sideLength / (m : ℝ) ≤ dQ / goodCubeConst n :=
            (le_div_iff₀' hc1_pos).mpr hdist_ge
          linarith [(div_le_iff₀ hm_pos).mp h1,
            show dQ / goodCubeConst n * (m : ℝ) = ((m : ℝ) / goodCubeConst n) * dQ by ring]
        have hdist_le : dist (ShortcutSpace.ofMem x) ShortcutSpace.boundary ≤
            (5 * Real.sqrt n * (m : ℝ) / goodCubeConst n) * dQ :=
          hbd.trans ((mul_le_mul_of_nonneg_left hside_le (by positivity)).trans_eq (by ring))
        have hcoeff : ((5 * Real.sqrt n * (m : ℝ) / goodCubeConst n) * dQ) ^ 2 =
            (25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 2 * dQ ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        have hle_tsum : dQ ^ 2 ≤ S :=
          Summable.le_tsum hsumm ⟨⟨Q, hQW⟩, hQ_not_good⟩ fun _ _ ↦ sq_nonneg _
        exact (pow_le_pow_left₀ dist_nonneg hdist_le 2).trans
          (hcoeff ▸ mul_le_mul_of_nonneg_left hle_tsum (by positivity))
    have hcard_le : (Fintype.card {k : Fin m // f k ∉ goodRegionScut W p q} : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m)
    calc
      ∑ k : {k : Fin m // f k ∉ goodRegionScut W p q}, dist (f k.1) ShortcutSpace.boundary ^ 2
          ≤ ∑ _k : {k : Fin m // f k ∉ goodRegionScut W p q},
              ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 2 * S) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (Fintype.card {k : Fin m // f k ∉ goodRegionScut W p q} : ℝ) *
            ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 2 * S) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (m : ℝ) * ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 2 * S) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 * S := by ring

/-- **Exterior boundary lower bound (`\label{lowerbound-boundary}`, `Ω* \ E` version)**: for any
bijection `σ : p ⁻¹' (Ω* \ E) ≃ q ⁻¹' (Ω* \ E)`, the squared boundary-shortcut transport sum is
bounded by `m ^ 3 * boundaryLowerConst n * ∑'_{Q ∉ goodCubes} W₂(φ_Q^*(p), φ_Q^*(q)) ^ 2`. -/
theorem sum_dist_boundary_sq_le_compl_goodRegion {n m : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p q : Fin m → Metric.ShortcutSpace Ω)
    (σ : {k : Fin m // p k ∉ goodRegionScut W p q} ≃
      {k : Fin m // q k ∉ goodRegionScut W p q}) :
    ∑' k : {k : Fin m // p k ∉ goodRegionScut W p q},
        (dist (p k.1) ShortcutSpace.boundary + dist (q (σ k).1) ShortcutSpace.boundary) ^ 2 ≤
      (m : ℝ) ^ 3 * boundaryLowerConst n *
        ∑' Q : {Q : W.cubes // Q ∉ goodCubes W p q},
          dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
            (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 := by
  classical
  have hp := sum_dist_boundary_sq_le_one_side W p q p
  have hq := sum_dist_boundary_sq_le_one_side W p q q
  rw [tsum_fintype] at hp hq ⊢
  set S : ℝ :=
    ∑' Q : {Q : W.cubes // Q ∉ goodCubes W p q},
      dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
        (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2
  have hsplit :
      ∑ k : {k : Fin m // p k ∉ goodRegionScut W p q},
          (dist (p k.1) ShortcutSpace.boundary + dist (q (σ k).1) ShortcutSpace.boundary) ^ 2 ≤
        2 * (∑ k : {k : Fin m // p k ∉ goodRegionScut W p q},
              dist (p k.1) ShortcutSpace.boundary ^ 2) +
          2 * (∑ l : {l : Fin m // q l ∉ goodRegionScut W p q},
              dist (q l.1) ShortcutSpace.boundary ^ 2) := by
    rw [← Equiv.sum_comp σ fun l ↦ dist (q l.1) ShortcutSpace.boundary ^ 2,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      nlinarith [sq_nonneg (dist (p k.1) ShortcutSpace.boundary -
        dist (q (σ k).1) ShortcutSpace.boundary)]
  calc
    ∑ k : {k : Fin m // p k ∉ goodRegionScut W p q},
        (dist (p k.1) ShortcutSpace.boundary + dist (q (σ k).1) ShortcutSpace.boundary) ^ 2
        ≤ 2 * ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 * S) +
            2 * ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 * S) := by linarith
    _ = (m : ℝ) ^ 3 * boundaryLowerConst n * S := by rw [boundaryLowerConst_def]; ring

/-- **Exterior boundary lower bound (`\label{lowerbound-boundary}`, `Ω \ E` version)**: for any
bijection `σ : p ⁻¹' (Ω \ E) ≃ q ⁻¹' (Ω \ E)`, the sum of squared sums of distances to
`frontier Ω` is bounded by
`m ^ 3 * boundaryLowerConst n * ∑'_{Q ∉ goodCubes} W₂(φ_Q^*(p), φ_Q^*(q)) ^ 2`. -/
theorem lowerbound_boundary {n m : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p q : Fin m → Metric.ShortcutSpace Ω)
    (σ : {k : Fin m // ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q} ≃
      {k : Fin m // ∃ y : Ω, q k = ShortcutSpace.ofMem y ∧ y.1 ∉ goodRegion W p q}) :
    ∑' k : {k : Fin m // ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q},
        (Metric.infDist (shortcutVal (p k.1)) (frontier Ω) +
          Metric.infDist (shortcutVal (q (σ k).1)) (frontier Ω)) ^ 2 ≤
      (m : ℝ) ^ 3 * boundaryLowerConst n *
        ∑' Q : {Q : W.cubes // Q ∉ goodCubes W p q},
          dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
            (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2 := by
  classical
  rw [tsum_fintype]
  set S : ℝ :=
    ∑' Q : {Q : W.cubes // Q ∉ goodCubes W p q},
      dist (coordProj Q.1.1 (UnorderedTuple.ofTuple p))
        (coordProj Q.1.1 (UnorderedTuple.ofTuple q)) ^ 2
  have hone : ∀ (f : Fin m → Metric.ShortcutSpace Ω),
      ∑ k : {k : Fin m // ∃ x : Ω, f k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q},
          Metric.infDist (shortcutVal (f k.1)) (frontier Ω) ^ 2 ≤
        (25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 * S := by
    intro f
    let emb : {k : Fin m // ∃ x : Ω, f k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q} →
        {k : Fin m // f k ∉ goodRegionScut W p q} := fun k ↦
      ⟨k.1, fun hmem ↦
        let ⟨x, hfk, hxnot⟩ := k.2
        hxnot ((ofMem_mem_goodRegionScut_iff (W := W) (p := p) (q := q)).mp (hfk ▸ hmem))⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦
      Subtype.ext (congrArg (Subtype.val : {k : Fin m // f k ∉ goodRegionScut W p q} → Fin m) h)
    have hterm_eq : ∀ k : {k : Fin m // ∃ x : Ω, f k = ShortcutSpace.ofMem x ∧
          x.1 ∉ goodRegion W p q},
        Metric.infDist (shortcutVal (f k.1)) (frontier Ω) ^ 2 =
          dist (f (emb k).1) ShortcutSpace.boundary ^ 2 := fun k ↦ by
      obtain ⟨x, hfk, -⟩ := k.2
      change Metric.infDist (shortcutVal (f k.1)) (frontier Ω) ^ 2 =
        dist (f k.1) ShortcutSpace.boundary ^ 2
      rw [hfk, shortcutVal_ofMem, ShortcutSpace.dist_ofMem_boundary,
        EuclideanGeometry.infDist_frontier_eq_infDist_compl x.2]
    have hsub :
        ∑ k : {k : Fin m // ∃ x : Ω, f k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q},
            Metric.infDist (shortcutVal (f k.1)) (frontier Ω) ^ 2 ≤
          ∑ k : {k : Fin m // f k ∉ goodRegionScut W p q},
            dist (f k.1) ShortcutSpace.boundary ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k,
        ← Finset.sum_image (f := fun k : {k : Fin m // f k ∉ goodRegionScut W p q} ↦
            dist (f k.1) ShortcutSpace.boundary ^ 2)
          (g := emb) fun _ _ _ _ h ↦ hemb_inj h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hside := sum_dist_boundary_sq_le_one_side W p q f
    rw [tsum_fintype] at hside
    exact hsub.trans hside
  have hsplit :
      ∑ k : {k : Fin m // ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q},
          (Metric.infDist (shortcutVal (p k.1)) (frontier Ω) +
            Metric.infDist (shortcutVal (q (σ k).1)) (frontier Ω)) ^ 2 ≤
        2 * (∑ k : {k : Fin m // ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q},
              Metric.infDist (shortcutVal (p k.1)) (frontier Ω) ^ 2) +
          2 * (∑ l : {l : Fin m // ∃ y : Ω, q l = ShortcutSpace.ofMem y ∧ y.1 ∉ goodRegion W p q},
              Metric.infDist (shortcutVal (q l.1)) (frontier Ω) ^ 2) := by
    rw [← Equiv.sum_comp σ fun l ↦ Metric.infDist (shortcutVal (q l.1)) (frontier Ω) ^ 2,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      nlinarith [sq_nonneg (Metric.infDist (shortcutVal (p k.1)) (frontier Ω) -
        Metric.infDist (shortcutVal (q (σ k).1)) (frontier Ω))]
  have hp := hone p
  have hq := hone q
  calc
    ∑ k : {k : Fin m // ∃ x : Ω, p k = ShortcutSpace.ofMem x ∧ x.1 ∉ goodRegion W p q},
        (Metric.infDist (shortcutVal (p k.1)) (frontier Ω) +
          Metric.infDist (shortcutVal (q (σ k).1)) (frontier Ω)) ^ 2
        ≤ 2 * ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 * S) +
            2 * ((25 * (n : ℝ) / goodCubeConst n ^ 2) * (m : ℝ) ^ 3 * S) := by linarith
    _ = (m : ℝ) ^ 3 * boundaryLowerConst n * S := by rw [boundaryLowerConst_def]; ring

end BoundaryLowerBound

/-! ### 5. Bi-Lipschitz Bounds and Distortion of `coordEmbedding` -/

section CoordinateEmbeddingBiLipschitz

/-- Dimensional constant $c_3 = \max(2 \cdot 9^2 \cdot 12^n (n + 1), c_2) \ge 1$ depending only on
`n`, unifying the upper and lower Lipschitz bounds for `coordEmbedding`. -/
def coordEmbeddingConst (n : ℕ) : ℝ :=
  max (2 * 9 ^ 2 * 12 ^ n * (n + 1 : ℝ)) (boundaryLowerConst n)

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».coordEmbeddingConst`. -/
theorem coordEmbeddingConst_def (n : ℕ) :
    coordEmbeddingConst n = max (2 * 9 ^ 2 * 12 ^ n * (n + 1 : ℝ)) (boundaryLowerConst n) :=
  rfl

/-- In positive dimension `[NeZero n]`, `1 ≤ coordEmbeddingConst n`. -/
theorem coordEmbeddingConst_ge_one (n : ℕ) [NeZero n] : 1 ≤ coordEmbeddingConst n :=
  (boundaryLowerConst_ge_one n).trans (le_max_right _ _)

/-- In positive dimension `[NeZero n]`, `0 < coordEmbeddingConst n`. -/
theorem coordEmbeddingConst_pos (n : ℕ) [NeZero n] : 0 < coordEmbeddingConst n :=
  lt_of_lt_of_le zero_lt_one (coordEmbeddingConst_ge_one n)

/-- **Bi-Lipschitz coordinate embedding (`\label{embed-into-wass}`)**: for any domain
$\Omega \subseteq \mathbb{R}^n$ (`[NeZero n]`) with Whitney decomposition `W`, every `m : ℕ`,
and all `p, q : UnorderedTuple m (Metric.ShortcutSpace Ω)`,
`dist p q ^ 2 / (c₃ * m ^ 3) ≤ ∑' Q : W.cubes, dist (coordProj Q.1 p) (coordProj Q.1 q) ^ 2 ≤
c₃ * dist p q ^ 2`. -/
theorem coordEmbedding_biLipschitz_sq {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω) (m : ℕ)
    (p q : UnorderedTuple m (Metric.ShortcutSpace Ω)) :
    dist p q ^ 2 / (coordEmbeddingConst n * (m : ℝ) ^ 3) ≤
        ∑' Q : W.cubes, dist (coordProj Q.1 p) (coordProj Q.1 q) ^ 2 ∧
      ∑' Q : W.cubes, dist (coordProj Q.1 p) (coordProj Q.1 q) ^ 2 ≤
        coordEmbeddingConst n * dist p q ^ 2 := by
  classical
  refine ⟨?_, (coordEmbedding_lipschitz_sq W m p q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  induction p using UnorderedTuple.ind with
  | h pt =>
    induction q using UnorderedTuple.ind with
    | h qt =>
      by_cases hm0 : m = 0
      · subst hm0; rw [Subsingleton.elim pt qt]; simp
      · have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hc2_ge_one : 1 ≤ boundaryLowerConst n := boundaryLowerConst_ge_one n
        have hcm_ge_one : 1 ≤ (m : ℝ) ^ 3 * boundaryLowerConst n := by
          have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm_ge_one
          nlinarith
        have hc3_pos : 0 < coordEmbeddingConst n * (m : ℝ) ^ 3 := by
          have := coordEmbeddingConst_pos n; positivity
        obtain ⟨τ_good, hgood_bound⟩ := exists_bij_goodRegion_shortcut_sum_le W pt qt
        rw [tsum_fintype] at hgood_bound
        let P : Fin m → Prop := fun k ↦ pt k ∈ goodRegionScut W pt qt
        let Qp : Fin m → Prop := fun k ↦ qt k ∈ goodRegionScut W pt qt
        have hcard_compl :
            Fintype.card {k : Fin m // ¬ P k} = Fintype.card {k : Fin m // ¬ Qp k} := by
          have h1 := Fintype.card_subtype_compl P
          have h2 := Fintype.card_subtype_compl Qp
          have h3 : Fintype.card {k : Fin m // P k} = Fintype.card {k : Fin m // Qp k} :=
            Fintype.card_congr τ_good
          omega
        let τ_bad : {k : Fin m // ¬ P k} ≃ {k : Fin m // ¬ Qp k} :=
          Fintype.equivOfCardEq hcard_compl
        let τ : Equiv.Perm (Fin m) :=
          (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr τ_good τ_bad).trans (Equiv.sumCompl Qp))
        have hsum_split :
            ∑ k : Fin m, dist (pt k) (qt (τ k)) ^ 2 =
              (∑ k : {k : Fin m // P k}, dist (pt k.1) (qt (τ_good k).1) ^ 2) +
                (∑ k : {k : Fin m // ¬ P k}, dist (pt k.1) (qt (τ_bad k).1) ^ 2) := by
          rw [← Equiv.sum_comp (Equiv.sumCompl P), Fintype.sum_sum_type]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp [τ]
        have hbad_tri :
            ∑ k : {k : Fin m // ¬ P k}, dist (pt k.1) (qt (τ_bad k).1) ^ 2 ≤
              ∑ k : {k : Fin m // ¬ P k},
                (dist (pt k.1) ShortcutSpace.boundary +
                  dist (qt (τ_bad k).1) ShortcutSpace.boundary) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ dist_nonneg ?_ 2
          simpa [dist_comm (qt (τ_bad k).1) ShortcutSpace.boundary] using
            dist_triangle (pt k.1) ShortcutSpace.boundary (qt (τ_bad k).1)
        have hbad_bound := sum_dist_boundary_sq_le_compl_goodRegion W pt qt τ_bad
        rw [tsum_fintype] at hbad_bound
        have htsum_split :
            (∑' Q : {Q : W.cubes // Q ∈ goodCubes W pt qt},
                dist (coordProj Q.1.1 (UnorderedTuple.ofTuple pt))
                  (coordProj Q.1.1 (UnorderedTuple.ofTuple qt)) ^ 2) +
              (∑' Q : {Q : W.cubes // Q ∉ goodCubes W pt qt},
                dist (coordProj Q.1.1 (UnorderedTuple.ofTuple pt))
                  (coordProj Q.1.1 (UnorderedTuple.ofTuple qt)) ^ 2) =
              ∑' Q : W.cubes,
                dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
                  (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2 :=
          Summable.tsum_subtype_add_tsum_subtype_compl
            (summable_dist_coordProj_sq W (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt))
            (goodCubes W pt qt)
        have hgood_scaled :
            ∑ k : {k : Fin m // P k}, dist (pt k.1) (qt (τ_good k).1) ^ 2 ≤
              (m : ℝ) ^ 3 * boundaryLowerConst n *
                ∑' Q : {Q : W.cubes // Q ∈ goodCubes W pt qt},
                  dist (coordProj Q.1.1 (UnorderedTuple.ofTuple pt))
                    (coordProj Q.1.1 (UnorderedTuple.ofTuple qt)) ^ 2 :=
          hgood_bound.trans (le_mul_of_one_le_left (tsum_nonneg fun _ ↦ sq_nonneg _) hcm_ge_one)
        have h1 :
            dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) ^ 2 ≤
              (m : ℝ) ^ 3 * boundaryLowerConst n *
                ∑' Q : W.cubes,
                  dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
                    (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2 := by
          rw [← htsum_split, mul_add]
          linarith [UnorderedTuple.dist_ofTuple_sq_le_sum pt qt τ, hsum_split,
            hgood_scaled, hbad_tri, hbad_bound]
        have hcoeff : (m : ℝ) ^ 3 * boundaryLowerConst n ≤
            coordEmbeddingConst n * (m : ℝ) ^ 3 := by
          have hle : boundaryLowerConst n ≤ coordEmbeddingConst n := le_max_right _ _
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]
        exact (div_le_iff₀' hc3_pos).mpr
          (h1.trans (mul_le_mul_of_nonneg_right hcoeff (tsum_nonneg fun _ ↦ sq_nonneg _)))

/-- Two-sided squared distance bounds for `coordEmbedding W` in `TupleL2Sum`. -/
theorem coordEmbedding_dist_sq_bounds {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω) {m : ℕ}
    (p q : UnorderedTuple m (Metric.ShortcutSpace Ω)) :
    dist p q ^ 2 / (coordEmbeddingConst n * (m : ℝ) ^ 3) ≤
        dist (coordEmbedding W p) (coordEmbedding W q) ^ 2 ∧
      dist (coordEmbedding W p) (coordEmbedding W q) ^ 2 ≤
        coordEmbeddingConst n * dist p q ^ 2 := by
  rw [TupleL2Sum.dist_sq_eq_tsum]
  simpa [coordEmbedding_apply] using coordEmbedding_biLipschitz_sq W m p q

/-- **Bi-Lipschitz distortion of `coordEmbedding W`**: for any domain
$\Omega \subseteq \mathbb{R}^n$ (`[NeZero n]`) with Whitney decomposition `W` and any `m : ℕ`,
`coordEmbedding W` has bi-Lipschitz distortion at most
`coordEmbeddingConst n * (m : ℝ) ^ ((3 : ℝ) / 2)`. -/
theorem isBiLipschitzDistortion_coordEmbedding {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω) {m : ℕ} :
    Metric.IsBiLipschitzDistortion (coordEmbeddingConst n * (m : ℝ) ^ ((3 : ℝ) / 2))
      (coordEmbedding (m := m) W) := by
  by_cases hm0 : m = 0
  · subst hm0
    have : Subsingleton (UnorderedTuple 0 (Metric.ShortcutSpace Ω)) := ⟨fun a b ↦ by
      induction a using UnorderedTuple.ind with
      | h pa =>
        induction b using UnorderedTuple.ind with
        | h pb => exact congrArg UnorderedTuple.ofTuple (Subsingleton.elim pa pb)⟩
    exact Metric.IsBiLipschitzDistortion.of_subsingleton _ _
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hc_pos : 0 < coordEmbeddingConst n := coordEmbeddingConst_pos n
    let a : ℝ := (Real.sqrt (coordEmbeddingConst n * (m : ℝ) ^ 3))⁻¹
    let b : ℝ := Real.sqrt (coordEmbeddingConst n)
    have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hba : b / a = coordEmbeddingConst n * (m : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp only [a, b]
      rw [div_inv_eq_mul, Real.sqrt_mul hc_pos.le, ← mul_assoc,
        Real.mul_self_sqrt hc_pos.le, Real.sqrt_eq_rpow]
      congr 1
      rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le]
      norm_num
    refine Metric.IsBiLipschitzDistortion.of_dist_bounds ha hba.le fun p q ↦ ?_
    obtain ⟨hlo, hhi⟩ := coordEmbedding_dist_sq_bounds W p q
    refine ⟨?_, ?_⟩
    · have hsqrt := Real.sqrt_le_sqrt hlo
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg,
        div_eq_inv_mul] at hsqrt
      exact hsqrt
    · have hsqrt := Real.sqrt_le_sqrt hhi
      rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hc_pos.le, Real.sqrt_sq dist_nonneg] at hsqrt
      exact hsqrt

end CoordinateEmbeddingBiLipschitz

end Papers.arxiv_2212_01280
