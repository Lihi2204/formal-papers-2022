module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Papers.arxiv_2202_12418.InnerRieszCapacity
public import Papers.arxiv_2202_12418.PotentialUniqueness

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sphere Inversion, Kelvin Transformation, and Riesz Capacity Scaling

This module develops unit-sphere inversion $J_y$, the punctured set inverse $A_y^*$, the
$\alpha$-Riesz Kelvin transformation $\mathcal{K}_y \nu$, and transformation laws for inner
$\alpha$-Riesz capacity $c_\alpha$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in Lean with
standard axioms:
1. **Unit-sphere inversion $J_y$ and punctured set inverse $A_y^*$**: involutivity, chordal
   distance formula $\|J_y(x) - J_y(z)\| = \|x - z\| / (\|x - y\|\,\|z - y\|)$, continuity on
   $\{y\}^c$, Borel measurability, characterization $y \in \overline{A_y^*} \iff A$ is unbounded,
   and annular shell inversion identities.
2. **Kelvin transformation $\mathcal{K}_y \nu$**: punctured weighted pushforward measure with zero
   mass at $\{y\}$, involutivity on $\{y\}^c$, pointwise Riesz kernel and potential covariance,
   mutual and self-energy invariance, and preservation of $\mathfrak{M}^+$, $\mathcal{E}^+_\alpha$,
   and measure concentration.
3. **Capacity polarity, scaling, Lipschitz contraction, and annular inversion bounds**: polarity of
   singletons, reverse-Lipschitz and forward-Lipschitz capacity inequalities, translation
   invariance, homothety scaling, contraction under $1$-Lipschitz maps on compact/closed/
   $\sigma$-compact sets, annular and Wiener-shell capacity bounds under $J_y$, and equivalence of
   zero inner capacity and nearly-everywhere predicates under $J_y$.

## Main declarations
* `Papers.arxiv_2202_12418.sphereInversion`,
  `Papers.arxiv_2202_12418.invertedSet`,
  `Papers.arxiv_2202_12418.norm_sphereInversion_sub_sphereInversion`,
  `Papers.arxiv_2202_12418.mem_closure_invertedSet_center_iff`
* `Papers.arxiv_2202_12418.kelvinTransform`,
  `Papers.arxiv_2202_12418.kelvinTransform_kelvinTransform`,
  `Papers.arxiv_2202_12418.rieszPotential_kelvinTransform_center`,
  `Papers.arxiv_2202_12418.rieszPotential_kelvinTransform_sphereInversion`,
  `Papers.arxiv_2202_12418.rieszMutualEnergy_kelvinTransform`,
  `Papers.arxiv_2202_12418.rieszEnergy_kelvinTransform`,
  `Papers.arxiv_2202_12418.IsRieszAdmissible.kelvinTransform`,
  `Papers.arxiv_2202_12418.IsFiniteRieszEnergy.kelvinTransform`
* `Papers.arxiv_2202_12418.innerRieszCapacity_singleton`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_le_mul_image_of_lipschitz`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_image_le_of_lipschitzOn_isCompact`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_image_le_of_lipschitzOn_isClosed`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_translate`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_smul`,
  `Papers.arxiv_2202_12418.le_innerRieszCapacity_invertedSet_of_subset_annulus`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_invertedSet_le_of_subset_annulus`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_invertedSet_wienerShell_bounds`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_invertedSet_eq_zero_iff`,
  `Papers.arxiv_2202_12418.nearlyEverywhereOn_invertedSet_iff`

## Source correspondence
* Section 4, Eq. `\label{inv}`: `sphereInversion`, `invertedSet`,
  `norm_sphereInversion_sub_sphereInversion`, `mem_closure_invertedSet_center_iff`,
  `invertedSet_inter_Ico_norm_sub`, `invertedSet_inter_Ioc_norm_sub`
* Section 4, Eqs. `\label{kelv-m}`, `\label{k1}`: `kelvinTransform`,
  `kelvinTransform_kelvinTransform_of_singleton_eq_zero`,
  `rieszPotential_kelvinTransform_center_of_singleton_eq_zero`,
  `rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero`,
  `rieszEnergy_kelvinTransform`, `IsRieszAdmissible.kelvinTransform`,
  `IsFiniteRieszEnergy.kelvinTransform`
* Section 4, Eq. `\label{est}`: `le_innerRieszCapacity_invertedSet_of_subset_annulus`,
  `innerRieszCapacity_invertedSet_le_of_subset_annulus`,
  `innerRieszCapacity_invertedSet_wienerShell_bounds`,
  `innerRieszCapacity_invertedSet_exteriorShell_bounds`,
  `innerRieszCapacity_invertedSet_eq_zero_iff`, `nearlyEverywhereOn_invertedSet_iff`

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

/-! ### 1. Unit-sphere inversion $J_y$ and punctured set inverse $A_y^*$ -/

/-- Inversion $J_y$ with respect to the unit sphere
$S(y, 1) = \{x \in \mathbb{R}^n : \|x - y\| = 1\}$ centered at $y \in \mathbb{R}^n$, mapping each
$x \neq y$ to the unique point $x^*$ on the ray from $y$ through $x$ with
$\|x - y\| \cdot \|x^* - y\| = 1$ (and sending $y$ to $y$). -/
def sphereInversion {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  EuclideanGeometry.inversion y 1

/-- The punctured unit-sphere inverse $A_y^* = J_y(A \setminus \{y\})$ of a subset
$A \subseteq \mathbb{R}^n$ with respect to $S(y, 1)$, excluding the center $y$ so that $A_y^*$
depends only on $A \cap (\mathbb{R}^n \setminus \{y\})$ and never contains $y$. -/
def invertedSet {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  sphereInversion y '' (A \ {y})

theorem sphereInversion_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    sphereInversion y = EuclideanGeometry.inversion y 1 := rfl
theorem invertedSet_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y A = sphereInversion y '' (A \ {y}) := rfl
@[simp, grind =] theorem sphereInversion_self {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    sphereInversion y y = y := EuclideanGeometry.inversion_self y 1
@[simp] theorem sphereInversion_eq_center_iff {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)} :
    sphereInversion y x = y ↔ x = y := EuclideanGeometry.inversion_eq_center one_ne_zero
theorem sphereInversion_ne_center_iff {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)} :
    sphereInversion y x ≠ y ↔ x ≠ y := sphereInversion_eq_center_iff.not
@[simp, grind =] theorem sphereInversion_involutive {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    sphereInversion y (sphereInversion y x) = x :=
  EuclideanGeometry.inversion_inversion y one_ne_zero x
theorem sphereInversion_comp_self {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    sphereInversion y ∘ sphereInversion y = id := funext (sphereInversion_involutive y)
theorem sphereInversion_injective {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Injective (sphereInversion y) := EuclideanGeometry.inversion_injective y one_ne_zero
theorem sphereInversion_surjective {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Surjective (sphereInversion y) := EuclideanGeometry.inversion_surjective y one_ne_zero
theorem sphereInversion_bijective {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Bijective (sphereInversion y) := EuclideanGeometry.inversion_bijective y one_ne_zero

theorem sphereInversion_sub_center {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    sphereInversion y x - y = ‖x - y‖⁻¹ ^ 2 • (x - y) := by
  simpa [sphereInversion_def, dist_eq_norm, one_div] using
    EuclideanGeometry.inversion_vsub_center y 1 x

/-- For $x \neq y$, the distances from $x$ and $J_y(x)$ to the center $y$ satisfy
$\|x - y\| \cdot \|J_y(x) - y\| = 1$. -/
theorem norm_sub_mul_norm_sphereInversion_sub {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ y) : ‖x - y‖ * ‖sphereInversion y x - y‖ = 1 := by
  have hdist : dist x y ≠ 0 := dist_ne_zero.mpr hx
  rw [← dist_eq_norm, ← dist_eq_norm, sphereInversion_def,
    EuclideanGeometry.dist_inversion_center, one_pow, mul_one_div_cancel hdist]

/-- For $x \neq y$, $\|J_y(x) - y\| = \|x - y\|^{-1}$. -/
theorem norm_sphereInversion_sub_center {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ y) : ‖sphereInversion y x - y‖ = ‖x - y‖⁻¹ :=
  eq_inv_of_mul_eq_one_right (norm_sub_mul_norm_sphereInversion_sub hx)

/-- Extended-norm distance to the center under unit-sphere inversion: for $x \neq y$,
$\|J_y(x) - y\|_{\mathrm{e}} = (\|x - y\|_{\mathrm{e}})^{-1}$. -/
theorem enorm_sphereInversion_sub_center {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ y) : ‖sphereInversion y x - y‖ₑ = (‖x - y‖ₑ)⁻¹ := by
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hx
  rw [← ofReal_norm, ← ofReal_norm, norm_sphereInversion_sub_center hx,
    ENNReal.ofReal_inv_of_pos hpos]

/-- **Chordal identity for unit-sphere inversion**: for $x \neq y$ and $z \neq y$,
$\|J_y(x) - J_y(z)\| = \|x - z\| / (\|x - y\| \cdot \|z - y\|)$. -/
theorem norm_sphereInversion_sub_sphereInversion {n : ℕ} {y x z : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ y) (hz : z ≠ y) :
    ‖sphereInversion y x - sphereInversion y z‖ = ‖x - z‖ / (‖x - y‖ * ‖z - y‖) := by
  have h := EuclideanGeometry.dist_inversion_inversion hx hz 1
  simp only [← sphereInversion_def, dist_eq_norm, one_pow] at h
  rw [h, one_div_mul_eq_div]

theorem continuousAt_sphereInversion {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ y) :
    ContinuousAt (sphereInversion y) x :=
  continuousAt_const.inversion continuousAt_const continuousAt_id hx

/-- Unit-sphere inversion $J_y$ is continuous on the punctured space
$\mathbb{R}^n \setminus \{y\}$. -/
theorem continuousOn_sphereInversion {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (sphereInversion y) {y}ᶜ :=
  fun _ hx ↦ (continuousAt_sphereInversion hx).continuousWithinAt

/-- Unit-sphere inversion $J_y : \mathbb{R}^n \to \mathbb{R}^n$ is globally Borel measurable. -/
theorem measurable_sphereInversion {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (sphereInversion y) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have heq : sphereInversion y ⁻¹' U =
      ({y}ᶜ ∩ sphereInversion y ⁻¹' U) ∪ ({y} ∩ sphereInversion y ⁻¹' U) := by
    ext x; by_cases hx : x = y <;> simp [hx]
  rw [heq]
  refine ((continuousOn_sphereInversion y).isOpen_inter_preimage
    isOpen_compl_singleton hU).measurableSet.union ?_
  by_cases hy : y ∈ sphereInversion y ⁻¹' U
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hy)]; exact measurableSet_singleton y
  · convert MeasurableSet.empty
    ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, mem_empty_iff_false,
      iff_false, not_and]; rintro rfl; exact hy

theorem image_sphereInversion_subset_compl_center {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : s ⊆ {y}ᶜ) :
    sphereInversion y '' s ⊆ {y}ᶜ := by
  rintro _ ⟨x, hxs, rfl⟩; exact sphereInversion_ne_center_iff.mpr (hs hxs)

/-- For every compact set $K \subseteq \mathbb{R}^n \setminus \{y\}$, its image $J_y(K)$ is compact
and contained in $\mathbb{R}^n \setminus \{y\}$. -/
theorem isCompact_image_sphereInversion {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKy : K ⊆ {y}ᶜ) :
    IsCompact (sphereInversion y '' K) ∧ sphereInversion y '' K ⊆ {y}ᶜ :=
  ⟨hK.image_of_continuousOn ((continuousOn_sphereInversion y).mono hKy),
    image_sphereInversion_subset_compl_center hKy⟩

@[simp, grind =] theorem invertedSet_empty {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    invertedSet y ∅ = ∅ := by simp [invertedSet_def]
@[simp, grind =] theorem invertedSet_singleton_center {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    invertedSet y {y} = ∅ := by simp [invertedSet_def]
@[simp] theorem notMem_invertedSet_center {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : y ∉ invertedSet y A := by
  rintro ⟨x, ⟨_, hxy⟩, heq⟩; exact hxy (sphereInversion_eq_center_iff.mp heq)
theorem invertedSet_subset_compl_center {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : invertedSet y A ⊆ {y}ᶜ :=
  fun _ hz hzy ↦ notMem_invertedSet_center y A (mem_singleton_iff.mp hzy ▸ hz)

@[simp, grind =] theorem mem_invertedSet_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ invertedSet y A ↔ z ≠ y ∧ sphereInversion y z ∈ A :=
  ⟨by rintro ⟨x, ⟨hxA, hxy⟩, rfl⟩; exact ⟨sphereInversion_ne_center_iff.mpr hxy, by simpa⟩,
    fun ⟨hzy, hzA⟩ ↦ ⟨sphereInversion y z, ⟨hzA, sphereInversion_ne_center_iff.mpr hzy⟩,
      sphereInversion_involutive y z⟩⟩

theorem invertedSet_eq_compl_inter_preimage {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y A = {y}ᶜ ∩ sphereInversion y ⁻¹' A := by ext z; exact mem_invertedSet_iff
theorem measurableSet_invertedSet {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    MeasurableSet (invertedSet y A) := by
  rw [invertedSet_eq_compl_inter_preimage]
  exact (measurableSet_singleton y).compl.inter (measurable_sphereInversion y hA)
@[simp, grind =] theorem invertedSet_diff_singleton_center {n : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y (A \ {y}) = invertedSet y A := by
  ext z
  simp only [mem_invertedSet_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    sphereInversion_ne_center_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1⟩⟩
theorem invertedSet_eq_image_of_notMem {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hy : y ∉ A) :
    invertedSet y A = sphereInversion y '' A := by
  rw [invertedSet_def, sdiff_singleton_eq_self hy]
theorem isCompact_invertedSet_of_notMem {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hy : y ∉ K) :
    IsCompact (invertedSet y K) := by
  rw [invertedSet_eq_image_of_notMem hy]
  exact (isCompact_image_sphereInversion hK fun x hxK hxy ↦ by
    rw [mem_singleton_iff.mp hxy] at hxK; exact hy hxK).1
@[simp, grind =] theorem invertedSet_invertedSet {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y (invertedSet y A) = A \ {y} := by ext x; simp [mem_invertedSet_iff, and_comm]
theorem invertedSet_mono {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    invertedSet y A ⊆ invertedSet y B := image_mono (sdiff_subset_sdiff_left hAB)
theorem invertedSet_union {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y (A ∪ B) = invertedSet y A ∪ invertedSet y B := by
  ext z; simp [mem_invertedSet_iff, and_or_left]
theorem invertedSet_iUnion {n : ℕ} {ι : Sort*} (y : EuclideanSpace ℝ (Fin n))
    (A : ι → Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y (⋃ i, A i) = ⋃ i, invertedSet y (A i) := by ext z; simp [mem_invertedSet_iff]
theorem invertedSet_inter {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) :
    invertedSet y (A ∩ B) = invertedSet y A ∩ invertedSet y B := by
  ext z; simp only [mem_invertedSet_iff, mem_inter_iff]; tauto

/-- The inversion center $y$ lies in the closure of $A_y^*$ if and only if $A$ is unbounded in
$\mathbb{R}^n$. -/
theorem mem_closure_invertedSet_center_iff {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    y ∈ closure (invertedSet y A) ↔ ¬ Bornology.IsBounded A := by
  rw [Metric.mem_closure_iff, Metric.isBounded_iff_subset_closedBall y]
  simp only [subset_def]
  push Not
  refine ⟨fun h R ↦ ?_, fun h ε hε ↦ ?_⟩
  · let M : ℝ := max R 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right R 1)
    obtain ⟨z, hz_mem, hz_dist⟩ := h M⁻¹ (inv_pos.mpr hM_pos)
    obtain ⟨hzy, hxA⟩ := mem_invertedSet_iff.mp hz_mem
    refine ⟨sphereInversion y z, hxA, fun hx_ball ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm, norm_sphereInversion_sub_center hzy] at hx_ball
    rw [dist_comm, dist_eq_norm] at hz_dist
    have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    have hM_lt : M < ‖z - y‖⁻¹ := by simpa only [inv_inv] using inv_strictAnti₀ hz_pos hz_dist
    linarith [le_max_left R 1]
  · obtain ⟨x, hxA, hx_not_ball⟩ := h ε⁻¹
    rw [mem_closedBall, dist_eq_norm, not_le] at hx_not_ball
    have hx_pos : 0 < ‖x - y‖ := (inv_pos.mpr hε).trans hx_not_ball
    have hxy : x ≠ y := norm_sub_pos_iff.mp hx_pos
    refine ⟨sphereInversion y x,
      mem_invertedSet_iff.mpr ⟨sphereInversion_ne_center_iff.mpr hxy, by simpa using hxA⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, norm_sphereInversion_sub_center hxy]
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε) hx_not_ball

/-- Shell inversion for half-open exterior shells $\{r_1 \le \|x - y\| < r_2\}$ when $0 < r_1$
and $r_1 \le r_2$. -/
theorem invertedSet_inter_Ico_norm_sub {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    invertedSet y (A ∩ {x | r₁ ≤ ‖x - y‖ ∧ ‖x - y‖ < r₂}) =
      invertedSet y A ∩ {z | r₂⁻¹ < ‖z - y‖ ∧ ‖z - y‖ ≤ r₁⁻¹} := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  ext z; simp only [mem_invertedSet_iff, mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hzy, hzA, hle, hlt⟩ ↦ ?_, fun ⟨⟨hzy, hzA⟩, hgt, hle⟩ ↦ ?_⟩
  · have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    rw [norm_sphereInversion_sub_center hzy] at hle hlt
    exact ⟨⟨hzy, hzA⟩, (inv_lt_comm₀ hz_pos hr₂).mp hlt, (le_inv_comm₀ hr₁ hz_pos).mp hle⟩
  · have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    rw [norm_sphereInversion_sub_center hzy]
    exact ⟨hzy, hzA, (le_inv_comm₀ hr₁ hz_pos).mpr hle, (inv_lt_comm₀ hz_pos hr₂).mpr hgt⟩

/-- Shell inversion for half-open interior shells $\{r_1 < \|x - y\| \le r_2\}$ when $0 < r_1$
and $r_1 \le r_2$. -/
theorem invertedSet_inter_Ioc_norm_sub {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    invertedSet y (A ∩ {x | r₁ < ‖x - y‖ ∧ ‖x - y‖ ≤ r₂}) =
      invertedSet y A ∩ {z | r₂⁻¹ ≤ ‖z - y‖ ∧ ‖z - y‖ < r₁⁻¹} := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  ext z; simp only [mem_invertedSet_iff, mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hzy, hzA, hgt, hle⟩ ↦ ?_, fun ⟨⟨hzy, hzA⟩, hle, hlt⟩ ↦ ?_⟩
  · have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    rw [norm_sphereInversion_sub_center hzy] at hgt hle
    exact ⟨⟨hzy, hzA⟩, (inv_le_comm₀ hz_pos hr₂).mp hle, (lt_inv_comm₀ hr₁ hz_pos).mp hgt⟩
  · have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    rw [norm_sphereInversion_sub_center hzy]
    exact ⟨hzy, hzA, (lt_inv_comm₀ hr₁ hz_pos).mpr hlt, (inv_le_comm₀ hz_pos hr₂).mpr hle⟩

/-- Shell inversion for closed annuli $\{r_1 \le \|x - y\| \le r_2\}$ when $0 < r_1$ and
$r_1 \le r_2$. -/
theorem invertedSet_inter_Icc_norm_sub {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    invertedSet y (A ∩ {x | r₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r₂}) =
      invertedSet y A ∩ {z | r₂⁻¹ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ r₁⁻¹} := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  ext z; simp only [mem_invertedSet_iff, mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hzy, hzA, hle₁, hle₂⟩ ↦ ?_, fun ⟨⟨hzy, hzA⟩, hle₂, hle₁⟩ ↦ ?_⟩
  · have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    rw [norm_sphereInversion_sub_center hzy] at hle₁ hle₂
    exact ⟨⟨hzy, hzA⟩, (inv_le_comm₀ hz_pos hr₂).mp hle₂, (le_inv_comm₀ hr₁ hz_pos).mp hle₁⟩
  · have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hzy
    rw [norm_sphereInversion_sub_center hzy]
    exact ⟨hzy, hzA, (le_inv_comm₀ hr₁ hz_pos).mpr hle₁, (inv_le_comm₀ hz_pos hr₂).mpr hle₂⟩

/-! ### 2. Kelvin transformation $\mathcal{K}_y \nu$ -/

/-- **Kelvin transformation** $\mathcal{K}_y \nu$ of a positive Borel measure $\nu$ on
$\mathbb{R}^n$ with respect to the $\alpha$-Riesz kernel and inversion center $y \in \mathbb{R}^n$,
defined by restricting $\nu$ to $\{y\}^c$, weighting by $\|x - y\|^{\alpha - n}$, and pushing
forward along $J_y$. -/
def kelvinTransform {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((ν.restrict {y}ᶜ).withDensity fun x ↦ ‖x - y‖ₑ ^ (α - (n : ℝ))).map (sphereInversion y)

theorem kelvinTransform_def {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    kelvinTransform α y ν =
      ((ν.restrict {y}ᶜ).withDensity fun x ↦ ‖x - y‖ₑ ^ (α - (n : ℝ))).map
        (sphereInversion y) := rfl

private theorem measurable_kelvinWeight {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ₑ ^ (α - (n : ℝ))) :=
  (ENNReal.continuous_rpow_const.comp (continuous_id.sub continuous_const).eNorm).measurable

private theorem measurable_rieszKernel_snd {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (rieszKernel n α x) :=
  (ENNReal.continuous_rpow_const.comp (continuous_const.sub continuous_id).eNorm).measurable

/-- Explicit evaluation of $\mathcal{K}_y \nu(s)$ on any Borel set $s \subseteq \mathbb{R}^n$ as a
weighted integral over the punctured inverse $s_y^*$. -/
theorem kelvinTransform_apply {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) :
    kelvinTransform α y ν s = ∫⁻ x in invertedSet y s, ‖x - y‖ₑ ^ (α - (n : ℝ)) ∂ν := by
  rw [kelvinTransform_def, Measure.map_apply (measurable_sphereInversion y) hs,
    withDensity_apply _ (measurable_sphereInversion y hs),
    Measure.restrict_restrict (measurable_sphereInversion y hs), inter_comm,
    ← invertedSet_eq_compl_inter_preimage]

@[simp, grind =] theorem kelvinTransform_zero {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kelvinTransform α y 0 = 0 := by simp [kelvinTransform_def]
@[simp, grind =] theorem kelvinTransform_add {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    kelvinTransform α y (μ + ν) = kelvinTransform α y μ + kelvinTransform α y ν := by
  ext s hs
  rw [FunLike.coe_add, Pi.add_apply, kelvinTransform_apply α y (μ + ν) hs,
    kelvinTransform_apply α y μ hs, kelvinTransform_apply α y ν hs,
    Measure.restrict_add, lintegral_add_measure]
@[simp, grind =] theorem kelvinTransform_smul {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (c : ℝ≥0∞) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    kelvinTransform α y (c • ν) = c • kelvinTransform α y ν := by
  ext s hs
  rw [_root_.smul_apply, kelvinTransform_apply α y (c • ν) hs,
    kelvinTransform_apply α y ν hs, Measure.restrict_smul, lintegral_smul_measure]
theorem kelvinTransform_mono {n : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμν : μ ≤ ν) :
    kelvinTransform α y μ ≤ kelvinTransform α y ν := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [kelvinTransform_apply α y μ hs, kelvinTransform_apply α y ν hs]
  exact lintegral_mono' (Measure.restrict_mono Subset.rfl hμν) le_rfl

/-- The Kelvin transform $\mathcal{K}_y \nu$ never charges the inversion center $\{y\}$. -/
@[simp, grind =] theorem kelvinTransform_singleton_center {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    kelvinTransform α y ν {y} = 0 := by
  rw [kelvinTransform_apply α y ν (measurableSet_singleton y), invertedSet_singleton_center,
    Measure.restrict_empty, lintegral_zero_measure]
@[simp, grind =] theorem kelvinTransform_restrict_compl_center {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    kelvinTransform α y (ν.restrict {y}ᶜ) = kelvinTransform α y ν := by
  rw [kelvinTransform_def, Measure.restrict_restrict (measurableSet_singleton y).compl,
    inter_self, ← kelvinTransform_def]
@[simp, grind =] theorem restrict_compl_center_kelvinTransform {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    (kelvinTransform α y ν).restrict {y}ᶜ = kelvinTransform α y ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simp))
private theorem restrict_compl_singleton_eq_self {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0) :
    ν.restrict {y}ᶜ = ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hνy))

/-- Lebesgue integral of a nonnegative Borel measurable function against $\mathcal{K}_y \nu$. -/
theorem lintegral_kelvinTransform {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(kelvinTransform α y ν) =
      ∫⁻ x in {y}ᶜ, f (sphereInversion y x) * ‖x - y‖ₑ ^ (α - (n : ℝ)) ∂ν := by
  rw [kelvinTransform_def, lintegral_map hf (measurable_sphereInversion y)]
  change (∫⁻ x, (f ∘ sphereInversion y) x ∂((ν.restrict {y}ᶜ).withDensity _)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_kelvinWeight α y).aemeasurable
    (hf.comp (measurable_sphereInversion y)).aemeasurable]
  exact lintegral_congr fun _ ↦ mul_comm _ _

/-- Lebesgue integral against $\mathcal{K}_y \nu$ when $\nu(\{y\}) = 0$. -/
theorem lintegral_kelvinTransform_of_singleton_eq_zero {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(kelvinTransform α y ν) =
      ∫⁻ x, f (sphereInversion y x) * ‖x - y‖ₑ ^ (α - (n : ℝ)) ∂ν := by
  rw [lintegral_kelvinTransform α y ν hf, restrict_compl_singleton_eq_self hνy]

private theorem enorm_sphereInversion_rpow_mul_cancel {n : ℕ} (α : ℝ)
    {y x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ y) :
    ‖sphereInversion y x - y‖ₑ ^ (α - (n : ℝ)) * ‖x - y‖ₑ ^ (α - (n : ℝ)) = 1 := by
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hx
  rw [← ofReal_norm, ← ofReal_norm, norm_sphereInversion_sub_center hx,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_rpow_of_pos hpos,
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (inv_nonneg.mpr hpos.le) hpos.le,
    inv_mul_cancel₀ hpos.ne', Real.one_rpow, ENNReal.ofReal_one]
private theorem enorm_rpow_sub_mul_cancel {n : ℕ} (α : ℝ)
    {y x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ y) :
    ‖x - y‖ₑ ^ ((n : ℝ) - α) * ‖x - y‖ₑ ^ (α - (n : ℝ)) = 1 := by
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hx
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hpos,
    sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]

/-- **Involutivity of the Kelvin transformation** up to restriction away from $\{y\}$:
$\mathcal{K}_y(\mathcal{K}_y \nu) = \nu|_{\{y\}^c}$. -/
@[simp, grind =] theorem kelvinTransform_kelvinTransform {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    kelvinTransform α y (kelvinTransform α y ν) = ν.restrict {y}ᶜ := by
  ext s hs; have hsi := @measurableSet_invertedSet n y s hs
  rw [kelvinTransform_apply α y _ hs, ← lintegral_indicator hsi,
    lintegral_kelvinTransform α y ν ((measurable_kelvinWeight α y).indicator hsi)]
  have hcongr : ∀ x ∈ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      (invertedSet y s).indicator (fun z ↦ ‖z - y‖ₑ ^ (α - (n : ℝ))) (sphereInversion y x) *
        ‖x - y‖ₑ ^ (α - (n : ℝ)) = s.indicator 1 x := fun x hx ↦ by
    have hmem : sphereInversion y x ∈ invertedSet y s ↔ x ∈ s := by
      rw [mem_invertedSet_iff, sphereInversion_ne_center_iff, sphereInversion_involutive]
      exact ⟨And.right, fun hxs ↦ ⟨hx, hxs⟩⟩
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem (hmem.mpr hxs), indicator_of_mem hxs, Pi.one_apply]
      exact enorm_sphereInversion_rpow_mul_cancel α hx
    · rw [indicator_of_notMem (mt hmem.mp hxs), indicator_of_notMem hxs, zero_mul]
  rw [setLIntegral_congr_fun (measurableSet_singleton y).compl hcongr, lintegral_indicator_one hs]

/-- When $\nu(\{y\}) = 0$, the Kelvin transformation is an exact involution:
$\mathcal{K}_y(\mathcal{K}_y \nu) = \nu$. -/
theorem kelvinTransform_kelvinTransform_of_singleton_eq_zero {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0) :
    kelvinTransform α y (kelvinTransform α y ν) = ν := by
  rw [kelvinTransform_kelvinTransform, restrict_compl_singleton_eq_self hνy]

/-- **Pointwise Riesz kernel covariance under sphere inversion**: for $\alpha < n$, $x \neq y$,
and $z \neq y$,
$\kappa_\alpha(J_y(x), J_y(z)) \, \|z - y\|^{\alpha - n} =
  \|x - y\|^{n - \alpha} \, \kappa_\alpha(x, z)$. -/
theorem rieszKernel_sphereInversion_mul {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {y x z : EuclideanSpace ℝ (Fin n)} (hx : x ≠ y) (hz : z ≠ y) :
    rieszKernel n α (sphereInversion y x) (sphereInversion y z) * ‖z - y‖ₑ ^ (α - (n : ℝ)) =
      ‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x z := by
  have hx_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hx
  have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hz
  rcases eq_or_ne x z with rfl | hxz
  · have hpos1 : (0 : ℝ≥0∞) < ‖x - y‖ₑ ^ (α - (n : ℝ)) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx_pos]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx_pos _)
    have hpos2 : (0 : ℝ≥0∞) < ‖x - y‖ₑ ^ ((n : ℝ) - α) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx_pos]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx_pos _)
    rw [rieszKernel_diag_eq_top hαn, rieszKernel_diag_eq_top hαn,
      ENNReal.top_mul hpos1.ne', ENNReal.mul_top hpos2.ne']
  · have hinv_ne : sphereInversion y x ≠ sphereInversion y z :=
      fun heq ↦ hxz (sphereInversion_injective y heq)
    have hxz_pos : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
    rw [rieszKernel_of_ne hinv_ne, rieszKernel_of_ne hxz,
      norm_sphereInversion_sub_sphereInversion hx hz, ← ofReal_norm (z - y), ← ofReal_norm (x - y),
      ENNReal.ofReal_rpow_of_pos hz_pos, ENNReal.ofReal_rpow_of_pos hx_pos,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hxz_pos.le (by positivity), Real.mul_rpow hx_pos.le hz_pos.le,
      div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hz_pos _).ne',
      div_eq_inv_mul, ← Real.rpow_neg hx_pos.le, neg_sub]

/-- **Potential of $\mathcal{K}_y \nu$ at the center $y$**:
$\kappa_\alpha(\mathcal{K}_y \nu)(y) = \nu(\{y\}^c)$. -/
theorem rieszPotential_kelvinTransform_center {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszPotential n α (kelvinTransform α y ν) y = ν {y}ᶜ := by
  rw [rieszPotential_def, lintegral_kelvinTransform α y ν (measurable_rieszKernel_snd α y)]
  have hcongr : ∀ x ∈ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      rieszKernel n α y (sphereInversion y x) * ‖x - y‖ₑ ^ (α - (n : ℝ)) = 1 := fun x hx ↦ by
    rw [rieszKernel_comm, rieszKernel_def]; exact enorm_sphereInversion_rpow_mul_cancel α hx
  rw [setLIntegral_congr_fun (measurableSet_singleton y).compl hcongr, setLIntegral_one]

/-- When $\nu(\{y\}) = 0$, the Riesz potential of $\mathcal{K}_y \nu$ at $y$ equals the total mass
$\nu(\mathbb{R}^n)$. -/
theorem rieszPotential_kelvinTransform_center_of_singleton_eq_zero {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0) :
    rieszPotential n α (kelvinTransform α y ν) y = ν univ := by
  rw [rieszPotential_kelvinTransform_center]
  have hsum := measure_add_measure_compl (μ := ν) (measurableSet_singleton y)
  rwa [hνy, zero_add] at hsum

/-- **Pointwise covariance of the Riesz potential under $\mathcal{K}_y$**: for $\alpha < n$ and
$x \neq y$,
$\kappa_\alpha(\mathcal{K}_y \nu)(J_y(x)) =
  \|x - y\|^{n - \alpha} \kappa_\alpha(\nu|_{\{y\}^c})(x)$. -/
theorem rieszPotential_kelvinTransform_sphereInversion {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {y x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ y)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszPotential n α (kelvinTransform α y ν) (sphereInversion y x) =
      ‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α (ν.restrict {y}ᶜ) x := by
  rw [rieszPotential_def,
    lintegral_kelvinTransform α y ν (measurable_rieszKernel_snd α (sphereInversion y x))]
  have hcongr : ∀ z ∈ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      rieszKernel n α (sphereInversion y x) (sphereInversion y z) * ‖z - y‖ₑ ^ (α - (n : ℝ)) =
        ‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x z :=
    fun _ hz ↦ rieszKernel_sphereInversion_mul hαn hx hz
  rw [setLIntegral_congr_fun (measurableSet_singleton y).compl hcongr,
    lintegral_const_mul _ (measurable_rieszKernel_snd α x), ← rieszPotential_def]

/-- When $\nu(\{y\}) = 0$, $\alpha < n$, and $x \neq y$,
$\kappa_\alpha(\mathcal{K}_y \nu)(J_y(x)) = \|x - y\|^{n - \alpha} \kappa_\alpha \nu(x)$. -/
theorem rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {y x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ y)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0) :
    rieszPotential n α (kelvinTransform α y ν) (sphereInversion y x) =
      ‖x - y‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α ν x := by
  rw [rieszPotential_kelvinTransform_sphereInversion hαn hx,
    restrict_compl_singleton_eq_self hνy]

/-- Direct evaluation of $\kappa_\alpha(\mathcal{K}_y \nu)(z)$ at any $z \neq y$ when
$\alpha < n$. -/
theorem rieszPotential_kelvinTransform_of_ne {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {y z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ y)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszPotential n α (kelvinTransform α y ν) z =
      ‖z - y‖ₑ ^ (α - (n : ℝ)) *
        rieszPotential n α (ν.restrict {y}ᶜ) (sphereInversion y z) := by
  have hz' : sphereInversion y z ≠ y := sphereInversion_ne_center_iff.mpr hz
  have h := rieszPotential_kelvinTransform_sphereInversion hαn hz' ν
  rw [sphereInversion_involutive] at h; rw [h]; congr 1
  have hz_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hz
  rw [← ofReal_norm, ← ofReal_norm, norm_sphereInversion_sub_center hz,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hz_pos), ENNReal.ofReal_rpow_of_pos hz_pos,
    Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le, neg_sub]

/-- Direct evaluation of $\kappa_\alpha(\mathcal{K}_y \nu)(z)$ at $z \neq y$ when $\alpha < n$ and
$\nu(\{y\}) = 0$. -/
theorem rieszPotential_kelvinTransform_of_ne_of_singleton_eq_zero {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {y z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ y)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0) :
    rieszPotential n α (kelvinTransform α y ν) z =
      ‖z - y‖ₑ ^ (α - (n : ℝ)) * rieszPotential n α ν (sphereInversion y z) := by
  rw [rieszPotential_kelvinTransform_of_ne hαn hz, restrict_compl_singleton_eq_self hνy]

/-- Mutual energy of Kelvin transforms agrees with the mutual energy of the punctured restrictions
for $\alpha < n$. -/
theorem rieszMutualEnergy_kelvinTransform_restrict {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α (kelvinTransform α y μ) (kelvinTransform α y ν) =
      rieszMutualEnergy n α (μ.restrict {y}ᶜ) (ν.restrict {y}ᶜ) := by
  rw [rieszMutualEnergy_def,
    lintegral_kelvinTransform α y μ (measurable_rieszPotential n α (kelvinTransform α y ν))]
  have hcongr : ∀ x ∈ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      rieszPotential n α (kelvinTransform α y ν) (sphereInversion y x) *
        ‖x - y‖ₑ ^ (α - (n : ℝ)) = rieszPotential n α (ν.restrict {y}ᶜ) x := fun x hx ↦ by
    rw [rieszPotential_kelvinTransform_sphereInversion hαn hx,
      mul_right_comm, enorm_rpow_sub_mul_cancel α hx, one_mul]
  rw [setLIntegral_congr_fun (measurableSet_singleton y).compl hcongr, ← rieszMutualEnergy_def]

/-- **Mutual energy invariance under the Kelvin transformation**: for $\alpha < n$ and measures
$\mu, \nu$ with $\mu(\{y\}) = \nu(\{y\}) = 0$,
$\kappa_\alpha(\mathcal{K}_y \mu, \mathcal{K}_y \nu) = \kappa_\alpha(\mu, \nu)$. -/
theorem rieszMutualEnergy_kelvinTransform {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {y : EuclideanSpace ℝ (Fin n)} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμy : μ {y} = 0) (hνy : ν {y} = 0) :
    rieszMutualEnergy n α (kelvinTransform α y μ) (kelvinTransform α y ν) =
      rieszMutualEnergy n α μ ν := by
  rw [rieszMutualEnergy_kelvinTransform_restrict hαn,
    restrict_compl_singleton_eq_self hμy, restrict_compl_singleton_eq_self hνy]
/-- Self-energy of $\mathcal{K}_y \nu$ equals the self-energy of $\nu|_{\{y\}^c}$ for
$\alpha < n$. -/
theorem rieszEnergy_kelvinTransform_restrict {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszEnergy n α (kelvinTransform α y ν) = rieszEnergy n α (ν.restrict {y}ᶜ) :=
  rieszMutualEnergy_kelvinTransform_restrict hαn y ν ν
/-- **Self-energy invariance under the Kelvin transformation**: for $\alpha < n$ and any Borel
measure $\nu$ with $\nu(\{y\}) = 0$,
$\kappa_\alpha(\mathcal{K}_y \nu, \mathcal{K}_y \nu) = \kappa_\alpha(\nu, \nu)$. -/
theorem rieszEnergy_kelvinTransform {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {y : EuclideanSpace ℝ (Fin n)} {ν : Measure (EuclideanSpace ℝ (Fin n))} (hνy : ν {y} = 0) :
    rieszEnergy n α (kelvinTransform α y ν) = rieszEnergy n α ν :=
  rieszMutualEnergy_kelvinTransform hαn hνy hνy

/-- For $0 < \alpha < n$, the Kelvin transformation maps $\mathfrak{M}^+$ into $\mathfrak{M}^+$. -/
theorem IsRieszAdmissible.kelvinTransform {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsRieszAdmissible n α ν)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsRieszAdmissible n α (Papers.arxiv_2202_12418.kelvinTransform α y ν) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hn1 : 1 ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hn_pos)
  let z₀ : E := y + EuclideanSpace.single ⟨0, hn1⟩ 2
  let B : Set E := ball z₀ 1
  have hB_pos : 0 < volume B := measure_ball_pos volume z₀ one_pos
  have : NeZero (volume.restrict B) := ⟨fun h0 ↦ hB_pos.ne' <| by
    have h1 := congrArg (fun ρ : Measure E ↦ ρ univ) h0
    simpa [Measure.restrict_apply_univ] using h1⟩
  have hae : ∀ᵐ x ∂(volume.restrict B), rieszPotential n α ν x < ⊤ ∧ x ∈ B :=
    (ae_restrict_of_ae (ae_rieszPotential_lt_top hα0 hαn hν)).and
      (ae_restrict_mem measurableSet_ball)
  obtain ⟨x₀, hx₀_fin, hx₀_B⟩ := hae.exists
  have hx₀_ne : x₀ ≠ y := fun hxy ↦ by
    subst hxy
    rw [mem_ball, dist_eq_norm, show x₀ - z₀ = -(EuclideanSpace.single ⟨0, hn1⟩ (2 : ℝ)) by
      dsimp only [z₀]; abel, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by norm_num)] at hx₀_B
    linarith
  refine isRieszAdmissible_of_exists_rieszPotential_lt_top hαn ⟨sphereInversion y x₀, ?_⟩
  rw [rieszPotential_kelvinTransform_sphereInversion hαn hx₀_ne]
  exact (mul_le_mul_right (rieszPotential_mono Measure.restrict_le_self x₀) _).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hαn.le) eNorm_ne_top) hx₀_fin)

/-- For $0 < \alpha < n$, the Kelvin transformation maps the finite-energy cone
$\mathcal{E}^+_\alpha$ into $\mathcal{E}^+_\alpha$. -/
theorem IsFiniteRieszEnergy.kelvinTransform {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsFiniteRieszEnergy n α ν)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsFiniteRieszEnergy n α (Papers.arxiv_2202_12418.kelvinTransform α y ν) := by
  refine ⟨(hν.isRieszAdmissible.kelvinTransform hα0 hαn y).isLocallyFiniteMeasure, ?_⟩
  rw [rieszEnergy_kelvinTransform hαn (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hν y)]
  exact hν.rieszEnergy_lt_top

/-- If $\nu$ is concentrated on an arbitrary subset $A \subseteq \mathbb{R}^n$, then
$\mathcal{K}_y \nu$ is concentrated on the punctured inverse $A_y^*$. -/
theorem IsConcentratedOn.kelvinTransform {n : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsConcentratedOn ν A) :
    IsConcentratedOn (Papers.arxiv_2202_12418.kelvinTransform α y ν) (invertedSet y A) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := (toMeasurable ν Aᶜ)ᶜ
  have hBm : MeasurableSet B := (measurableSet_toMeasurable ν Aᶜ).compl
  have hBA : B ⊆ A := compl_subset_comm.mp (subset_toMeasurable ν Aᶜ)
  have hBc0 : ν Bᶜ = 0 := by
    rw [show Bᶜ = toMeasurable ν Aᶜ from compl_compl _, measure_toMeasurable Aᶜ]; exact hA
  rw [isConcentratedOn_iff]
  refine measure_mono_null (compl_subset_compl.mpr (invertedSet_mono hBA)) ?_
  rw [kelvinTransform_apply α y ν (measurableSet_invertedSet hBm).compl]
  have hsub : invertedSet y (invertedSet y B)ᶜ ⊆ Bᶜ := fun x hx hxB ↦ by
    obtain ⟨hxy, hx_not⟩ := mem_invertedSet_iff.mp hx
    exact hx_not (mem_invertedSet_iff.mpr
      ⟨sphereInversion_ne_center_iff.mpr hxy, by simpa using hxB⟩)
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null hsub hBc0), lintegral_zero_measure]

/-! ### 3. Capacity polarity, scaling, Lipschitz contraction, and annular inversion bounds -/

/-- Every singleton $\{y\} \subseteq \mathbb{R}^n$ has zero inner $\alpha$-Riesz capacity when
$\alpha < n$. -/
theorem innerRieszCapacity_singleton {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (y : EuclideanSpace ℝ (Fin n)) :
    innerRieszCapacity n α {y} = 0 := by
  rw [innerRieszCapacity_eq_zero_iff]
  intro μ hμ hconc
  have hy0 : μ {y} = 0 := measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ y
  have huniv : μ univ = 0 := by
    rw [← measure_add_measure_compl (measurableSet_singleton y), hy0,
      isConcentratedOn_iff.mp hconc, add_zero]
  exact Measure.measure_univ_eq_zero.mp huniv

/-- Removing a single point does not change inner $\alpha$-Riesz capacity when $\alpha < n$. -/
theorem innerRieszCapacity_diff_singleton {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    innerRieszCapacity n α (A \ {y}) = innerRieszCapacity n α A := by
  refine le_antisymm (innerRieszCapacity_mono sdiff_subset) ?_
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hA ↦ iSup_le fun h1 ↦ ?_
  have hAy : IsConcentratedOn μ (A \ {y}) := by
    rw [isConcentratedOn_iff, sdiff_eq, compl_inter, compl_compl]
    exact measure_union_null hA (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ y)
  exact le_iSup_of_le μ (le_iSup_of_le hμ (le_iSup_of_le hAy (le_iSup_of_le h1 le_rfl)))

private theorem measurable_piecewise_of_continuousOn_isClosed {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    [DecidablePred (· ∈ K)] :
    Measurable (K.piecewise f 0) := by
  refine measurable_of_isClosed fun F hF ↦ ?_
  have heq : K.piecewise f 0 ⁻¹' F =
      (K ∩ f ⁻¹' F) ∪ (Kᶜ ∩ (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' F) := by
    ext x; by_cases hx : x ∈ K <;> simp [hx]
  rw [heq]
  exact (hf.preimage_isClosed_of_isClosed hK hF).measurableSet.union
    (hK.measurableSet.compl.inter (measurable_const hF.measurableSet))

private theorem inv_le_mul_inv_of_le_mul {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hle : a ≤ c * b) : b⁻¹ ≤ c * a⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [ENNReal.inv_zero, ENNReal.mul_top hc0]; exact le_top
  rcases eq_or_ne b ⊤ with rfl | hbt
  · rw [ENNReal.inv_top]; exact _root_.zero_le
  have h_inv : (c * b)⁻¹ ≤ a⁻¹ := ENNReal.inv_le_inv.mpr hle
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)] at h_inv
  calc b⁻¹ = c * (c⁻¹ * b⁻¹) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
    _ ≤ c * a⁻¹ := mul_le_mul_right h_inv c

private theorem measurable_rieszKernel_comp {X : Type*} [MeasurableSpace X] {n : ℕ} (α : ℝ)
    {f₁ f₂ : X → EuclideanSpace ℝ (Fin n)} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x : X ↦ rieszKernel n α (f₁ x) (f₂ x)) :=
  ENNReal.continuous_rpow_const.measurable.comp (hf₁.sub hf₂).eNorm

/-- **Reverse-Lipschitz capacity bound on arbitrary sets**: if $f : \mathbb{R}^n \to \mathbb{R}^n$
is continuous on $A$, $0 < L$, $\alpha < n$, and $\|x - z\| \le L \|f(x) - f(z)\|$ for all
$x, z \in A$, then $c_\alpha(A) \le L^{n - \alpha} c_\alpha(f(A))$. -/
theorem innerRieszCapacity_le_mul_image_of_lipschitz {n : ℕ} {α L : ℝ}
    (hαn : α < (n : ℝ)) (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hf : ContinuousOn f A)
    (hlip : ∀ x ∈ A, ∀ z ∈ A, ‖x - z‖ ≤ L * ‖f x - f z‖) :
    innerRieszCapacity n α A ≤
      ENNReal.ofReal (L ^ ((n : ℝ) - α)) * innerRieszCapacity n α (f '' A) := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : ℝ≥0∞ := ENNReal.ofReal (L ^ ((n : ℝ) - α))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL _)).ne'
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [innerRieszCapacity_eq_iSup_isCompact A]
  refine iSup_le fun K ↦ iSup_le fun hKc ↦ iSup_le fun hKA ↦ ?_
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hconc ↦ iSup_le fun h1 ↦ ?_
  classical
  have := hμ.isLocallyFiniteMeasure; have : IsFiniteMeasure μ := ⟨h1 ▸ ENNReal.one_lt_top⟩
  let g : E → E := K.piecewise f 0
  have hg : Measurable g :=
    measurable_piecewise_of_continuousOn_isClosed hKc.isClosed (hf.mono hKA)
  let σ : Measure E := μ.map g
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_map μ g
  have hσ_1 : σ univ = 1 := by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, h1]
  have hσ_conc : IsConcentratedOn σ (f '' A) := by
    have hKf_cpct : IsCompact (f '' K) := hKc.image_of_continuousOn (hf.mono hKA)
    rw [isConcentratedOn_iff]
    refine measure_mono_null (compl_subset_compl.mpr (image_mono hKA)) ?_
    rw [Measure.map_apply hg hKf_cpct.measurableSet.compl]
    have hsub : g ⁻¹' (f '' K)ᶜ ⊆ Kᶜ := fun x hx hxK ↦ by
      have hgx : g x = f x := Set.piecewise_eq_of_mem K f 0 hxK
      exact hx (hgx ▸ mem_image_of_mem f hxK)
    exact measure_mono_null hsub hconc
  have hμ_rest : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hconc)
  have hE_le : rieszEnergy n α σ ≤ C * rieszEnergy n α μ := by
    have hm_gg : Measurable (fun p : E × E ↦ rieszKernel n α (g p.1) (g p.2)) :=
      measurable_rieszKernel_comp α (hg.comp measurable_fst) (hg.comp measurable_snd)
    have hm_wg : Measurable (fun w : E ↦ ∫⁻ z, rieszKernel n α w (g z) ∂μ) :=
      (measurable_rieszKernel_comp α measurable_fst
        (hg.comp measurable_snd)).lintegral_prod_right'
    have hprod_eq : rieszEnergy n α σ = ∫⁻ p, rieszKernel n α (g p.1) (g p.2) ∂(μ.prod μ) := by
      rw [rieszEnergy_def, rieszMutualEnergy_def]; simp_rw [rieszPotential_def]
      dsimp only [σ]
      rw [lintegral_congr fun w ↦ lintegral_map (measurable_rieszKernel_snd α w) hg,
        lintegral_map hm_wg hg, ← lintegral_prod _ hm_gg.aemeasurable]
    rw [hprod_eq, rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod, ← hμ_rest,
      Measure.prod_restrict, ← lintegral_const_mul _ (measurable_rieszKernel n α)]
    refine setLIntegral_mono' (hKc.measurableSet.prod hKc.measurableSet) fun p ⟨hp1, hp2⟩ ↦ ?_
    dsimp only [g]
    rw [Set.piecewise_eq_of_mem K f 0 hp1, Set.piecewise_eq_of_mem K f 0 hp2]
    rcases eq_or_ne (f p.1) (f p.2) with hfeq | hfne
    · have hp_eq : p.1 = p.2 := by
        have h0 := hlip p.1 (hKA hp1) p.2 (hKA hp2)
        rw [hfeq, sub_self, norm_zero, mul_zero] at h0
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
      simp_rw [hfeq, hp_eq, rieszKernel_diag_eq_top hαn, ENNReal.mul_top hC0]; exact le_rfl
    · rcases eq_or_ne p.1 p.2 with hp_eq | hpne
      · exact absurd (congrArg f hp_eq) hfne
      · have hp_pos : 0 < ‖p.1 - p.2‖ := norm_sub_pos_iff.mpr hpne
        rw [rieszKernel_of_ne hfne, rieszKernel_of_ne hpne, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiv : L⁻¹ * ‖p.1 - p.2‖ ≤ ‖f p.1 - f p.2‖ :=
          (inv_mul_le_iff₀ hL).mpr (hlip p.1 (hKA hp1) p.2 (hKA hp2))
        calc ‖f p.1 - f p.2‖ ^ (α - (n : ℝ))
            ≤ (L⁻¹ * ‖p.1 - p.2‖) ^ (α - (n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (sub_nonpos.mpr hαn.le)
          _ = L ^ ((n : ℝ) - α) * ‖p.1 - p.2‖ ^ (α - (n : ℝ)) := by
              rw [Real.mul_rpow (inv_nonneg.mpr hL.le) hp_pos.le,
                Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, neg_sub]
  have hσ_fin : IsFiniteRieszEnergy n α σ :=
    ⟨inferInstance, hE_le.trans_lt (ENNReal.mul_lt_top hCt.lt_top hμ.rieszEnergy_lt_top)⟩
  have hcap_σ : (rieszEnergy n α σ)⁻¹ ≤ innerRieszCapacity n α (f '' A) :=
    le_iSup_of_le σ (le_iSup_of_le hσ_fin (le_iSup_of_le hσ_conc (le_iSup_of_le hσ_1 le_rfl)))
  exact (inv_le_mul_inv_of_le_mul hC0 hCt hE_le).trans (mul_le_mul_right hcap_σ C)

/-- Lift of a probability measure along a continuous surjection between compact subsets of
$\mathbb{R}^n$, via Hahn–Banach extension on $C(K, \mathbb{R})$ and Riesz–Markov–Kakutani. -/
private theorem exists_probability_lift_of_isCompact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hπ : ContinuousOn π K)
    {σ : Measure (EuclideanSpace ℝ (Fin n))}
    (hconc : IsConcentratedOn σ (π '' K)) (hσ1 : σ univ = 1) :
    ∃ μX : Measure K, μX univ = 1 ∧
      ∀ φ : (π '' K) → ℝ≥0∞, Measurable φ →
        (∫⁻ y : (π '' K), φ y ∂(σ.comap Subtype.val)) =
          ∫⁻ x : K, φ ⟨π x.1, mem_image_of_mem π x.2⟩ ∂μX := by
  let E := EuclideanSpace ℝ (Fin n); let K' : Set E := π '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn hπ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  have : IsFiniteMeasure σ := ⟨hσ1 ▸ ENNReal.one_lt_top⟩
  have hK'_one : σ K' = 1 := by
    have hsum := measure_add_measure_compl (μ := σ) hK'.measurableSet
    rw [isConcentratedOn_iff.mp hconc, add_zero, hσ1] at hsum; exact hsum
  let q : K → K' := fun x ↦ ⟨π x.1, mem_image_of_mem π x.2⟩
  have hq_cont : Continuous q := hπ.domRestrict.subtype_mk fun x ↦ mem_image_of_mem π x.2
  have hq_surj : Surjective q := by rintro ⟨_, x, hxK, rfl⟩; exact ⟨⟨x, hxK⟩, rfl⟩
  let σY : Measure K' := σ.comap Subtype.val
  have hemb_Y : MeasurableEmbedding (Subtype.val : K' → E) :=
    MeasurableEmbedding.subtype_coe hK'.measurableSet
  have hσY_univ : σY univ = 1 := by
    rw [hemb_Y.comap_apply, image_univ, Subtype.range_coe, hK'_one]
  have : IsProbabilityMeasure σY := ⟨hσY_univ⟩
  let pull : C(K', ℝ) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun g ↦ g.comp ⟨q, hq_cont⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpull_norm : ∀ g : C(K', ℝ), ‖pull g‖ = ‖g‖ := fun g ↦ by
    refine le_antisymm (ContinuousMap.norm_le _ (norm_nonneg g) |>.mpr fun x ↦ g.norm_coe_le_norm _)
      (ContinuousMap.norm_le _ (norm_nonneg (pull g)) |>.mpr fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := hq_surj y; exact (pull g).norm_coe_le_norm x
  have hpull_inj : Injective pull := fun g₁ g₂ heq ↦ by
    have h0 : ‖g₁ - g₂‖ = 0 := by rw [← hpull_norm, map_sub, heq, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let W : Subspace ℝ C(K, ℝ) := LinearMap.range pull
  let eW : W ≃ₗ[ℝ] C(K', ℝ) := (LinearEquiv.ofInjective pull hpull_inj).symm
  let fW_lin : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∫ y, (eW w) y ∂σY
      map_add' := fun w₁ w₂ ↦ by
        rw [map_add]
        exact integral_add
          ((eW w₁).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((eW w₂).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c w ↦ by
        rw [map_smul]; simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact integral_const_mul c _ }
  let fW : StrongDual ℝ W := fW_lin.mkContinuous 1 fun w ↦ by
    have hpull_w : pull (eW w) = w.1 :=
      congrArg Subtype.val ((LinearEquiv.ofInjective pull hpull_inj).apply_symm_apply w)
    calc ‖fW_lin w‖ = ‖∫ y, (eW w) y ∂σY‖ := rfl
      _ ≤ ‖eW w‖ * σY.real univ :=
          norm_integral_le_of_norm_le_const (.of_forall fun y ↦ (eW w).norm_coe_le_norm y)
      _ = 1 * ‖w‖ := by
          rw [Measure.real_def, hσY_univ, ENNReal.toReal_one, mul_one, ← hpull_norm,
            hpull_w, one_mul]; rfl
  obtain ⟨Λ₀, hΛ₀_ext, hΛ₀_norm_eq⟩ := exists_extension_norm_eq W fW
  have hΛ₀_norm : ‖Λ₀‖ ≤ 1 := hΛ₀_norm_eq.trans_le (fW_lin.mkContinuous_norm_le zero_le_one _)
  have hΛ₀_pull : ∀ g : C(K', ℝ), Λ₀ (pull g) = ∫ y, g y ∂σY := fun g ↦ by
    have hw : pull g ∈ W := ⟨g, rfl⟩
    have heW : eW ⟨pull g, hw⟩ = g :=
      (LinearEquiv.ofInjective pull hpull_inj).symm_apply_apply g
    exact (hΛ₀_ext ⟨pull g, hw⟩).trans (by change ∫ y, eW ⟨pull g, hw⟩ y ∂σY = _; rw [heW])
  have hΛ₀_one : Λ₀ 1 = 1 := by
    have h1 : (1 : C(K, ℝ)) = pull 1 := rfl
    rw [h1, hΛ₀_pull 1]; simp [Measure.real_def, hσY_univ]
  have hΛ₀_pos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ Λ₀ f := fun f hf ↦ by
    let M : ℝ := ‖f‖ + 1
    have hM_pos : 0 < M := by positivity
    have hbd : ‖M • (1 : C(K, ℝ)) - (2 : ℝ) • f‖ ≤ M := by
      refine (ContinuousMap.norm_le _ hM_pos.le).mpr fun x ↦ ?_
      rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_one, Pi.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul, mul_one, smul_eq_mul, Real.norm_eq_abs, abs_le]
      have hfx : f x ≤ ‖f‖ := (le_abs_self (f x)).trans (f.norm_coe_le_norm x)
      exact ⟨by dsimp only [M]; linarith [hf x], by linarith [hf x]⟩
    have hval : M - 2 * Λ₀ f ≤ M := by
      calc M - 2 * Λ₀ f = Λ₀ (M • (1 : C(K, ℝ)) - (2 : ℝ) • f) := by
            rw [map_sub, map_smul, map_smul, hΛ₀_one, smul_eq_mul, mul_one, smul_eq_mul]
        _ ≤ ‖Λ₀‖ * ‖M • (1 : C(K, ℝ)) - (2 : ℝ) • f‖ := (le_abs_self _).trans (Λ₀.le_opNorm _)
        _ ≤ 1 * M := mul_le_mul hΛ₀_norm hbd (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    linarith
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f ↦ Λ₀ f.toContinuousMap
      map_add' := fun f₁ f₂ ↦ Λ₀.map_add f₁.toContinuousMap f₂.toContinuousMap
      map_smul' := fun c f ↦ Λ₀.map_smul c f.toContinuousMap }
    fun f hf ↦ hΛ₀_pos f.toContinuousMap hf
  let μX : Measure K := RealRMK.rieszMeasure Λ
  have hμX_fin : μX univ < ⊤ := (isCompact_univ (X := K)).measure_lt_top
  have : IsFiniteMeasure μX := ⟨hμX_fin⟩
  have hμX_1 : μX univ = 1 := by
    have hint := RealRMK.integral_rieszMeasure Λ ⟨1, HasCompactSupport.of_compactSpace _⟩
    change (∫ _ : K, (1 : ℝ) ∂μX) = Λ₀ 1 at hint
    rw [hΛ₀_one, integral_const, Measure.real_def, smul_eq_mul, mul_one] at hint
    rw [← ENNReal.ofReal_toReal hμX_fin.ne, hint, ENNReal.ofReal_one]
  have hmap_eq : μX.map q = σY := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    have h1 := integral_map hq_cont.aemeasurable (μ := μX) g.continuous.aestronglyMeasurable
    let gK : C_c(K, ℝ) := ⟨pull g.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
    exact h1.trans ((RealRMK.integral_rieszMeasure Λ gK).trans (hΛ₀_pull g.toContinuousMap))
  refine ⟨μX, hμX_1, fun φ hφ ↦ ?_⟩
  change ∫⁻ y : K', φ y ∂σY = ∫⁻ x : K, φ (q x) ∂μX
  rw [← hmap_eq, lintegral_map hφ hq_cont.measurable]

/-- **Forward-Lipschitz capacity bound on compact sets**: for any compact
$K \subseteq \mathbb{R}^n$, $\alpha < n$, $0 < L$, and map $\pi : \mathbb{R}^n \to \mathbb{R}^n$
continuous on $K$ satisfying $\|\pi(x) - \pi(z)\| \le L \|x - z\|$ for all $x, z \in K$,
$c_\alpha(\pi(K)) \le L^{n - \alpha} c_\alpha(K)$. -/
theorem innerRieszCapacity_image_le_of_lipschitzOn_isCompact {n : ℕ} {α L : ℝ}
    (hαn : α < (n : ℝ)) (hL : 0 < L)
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hπ : ContinuousOn π K)
    (hlip : ∀ x ∈ K, ∀ z ∈ K, ‖π x - π z‖ ≤ L * ‖x - z‖) :
    innerRieszCapacity n α (π '' K) ≤
      ENNReal.ofReal (L ^ ((n : ℝ) - α)) * innerRieszCapacity n α K := by
  let E := EuclideanSpace ℝ (Fin n); let K' : Set E := π '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn hπ
  let C : ℝ≥0∞ := ENNReal.ofReal (L ^ ((n : ℝ) - α))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL _)).ne'
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  refine iSup_le fun σ ↦ iSup_le fun hσ ↦ iSup_le fun hconc ↦ iSup_le fun hσ1 ↦ ?_
  have := hσ.isLocallyFiniteMeasure
  obtain ⟨μX, hμX_1, hlift⟩ := exists_probability_lift_of_isCompact hK hπ hconc hσ1
  have : IsFiniteMeasure μX := ⟨hμX_1 ▸ ENNReal.one_lt_top⟩
  let μ : Measure E := μX.map Subtype.val
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μX Subtype.val
  have hμ_1 : μ univ = 1 := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, hμX_1]
  have hμ_conc : IsConcentratedOn μ K := by
    rw [isConcentratedOn_iff, Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
    have hpre : (Subtype.val : K → E) ⁻¹' Kᶜ = ∅ := by ext x; simp
    rw [hpre, measure_empty]
  have hemb_Y : MeasurableEmbedding (Subtype.val : K' → E) :=
    MeasurableEmbedding.subtype_coe hK'.measurableSet
  have hσ_map : (σ.comap (Subtype.val : K' → E)).map Subtype.val = σ := by
    rw [hemb_Y.map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hconc)]
  have hm_πK : Measurable (fun x : K ↦ π x.1) := hπ.domRestrict.measurable
  have hE_σ : rieszEnergy n α σ =
      ∫⁻ x : K, ∫⁻ z : K, rieszKernel n α (π x.1) (π z.1) ∂μX ∂μX := by
    rw [rieszEnergy_def, rieszMutualEnergy_def, ← hσ_map]; simp_rw [rieszPotential_def]
    have hm2 : Measurable (fun w : E ↦ ∫⁻ z : K, rieszKernel n α w (π z.1) ∂μX) :=
      (measurable_rieszKernel_comp α measurable_fst
        (hm_πK.comp measurable_snd)).lintegral_prod_right'
    have hinner : ∀ w : E,
        (∫⁻ u, rieszKernel n α w u ∂((σ.comap (Subtype.val : K' → E)).map Subtype.val)) =
          ∫⁻ z : K, rieszKernel n α w (π z.1) ∂μX := fun w ↦ by
      rw [lintegral_map (measurable_rieszKernel_snd α w) measurable_subtype_coe]
      exact hlift _ ((measurable_rieszKernel_snd α w).comp measurable_subtype_coe)
    rw [lintegral_congr hinner, lintegral_map hm2 measurable_subtype_coe]
    exact hlift _ (hm2.comp measurable_subtype_coe)
  have hE_μ : rieszEnergy n α μ = ∫⁻ x : K, ∫⁻ z : K, rieszKernel n α x.1 z.1 ∂μX ∂μX := by
    rw [rieszEnergy_def, rieszMutualEnergy_def]; simp_rw [rieszPotential_def]
    have hm2 : Measurable (fun w : E ↦ ∫⁻ z : K, rieszKernel n α w z.1 ∂μX) :=
      (measurable_rieszKernel_comp α measurable_fst
        (measurable_subtype_coe.comp measurable_snd)).lintegral_prod_right'
    rw [lintegral_congr fun w ↦
        lintegral_map (measurable_rieszKernel_snd α w) measurable_subtype_coe,
      lintegral_map hm2 measurable_subtype_coe]
  have hE_le : rieszEnergy n α μ ≤ C * rieszEnergy n α σ := by
    rw [hE_μ, hE_σ]
    have hm_prod1 : Measurable (fun p : K × K ↦ rieszKernel n α p.1.1 p.2.1) :=
      measurable_rieszKernel_comp α (measurable_subtype_coe.comp measurable_fst)
        (measurable_subtype_coe.comp measurable_snd)
    have hm_prod2 : Measurable (fun p : K × K ↦ rieszKernel n α (π p.1.1) (π p.2.1)) :=
      measurable_rieszKernel_comp α (hm_πK.comp measurable_fst) (hm_πK.comp measurable_snd)
    rw [← lintegral_prod _ hm_prod1.aemeasurable, ← lintegral_prod _ hm_prod2.aemeasurable,
      ← lintegral_const_mul _ hm_prod2]
    refine lintegral_mono fun p ↦ ?_
    rcases eq_or_ne (π p.1.1) (π p.2.1) with hπeq | hπne
    · rw [hπeq, rieszKernel_diag_eq_top hαn, ENNReal.mul_top hC0]; exact le_top
    · have hpne : p.1.1 ≠ p.2.1 := fun heq ↦ hπne (congrArg π heq)
      have hπ_pos : 0 < ‖π p.1.1 - π p.2.1‖ := norm_sub_pos_iff.mpr hπne
      have hp_pos : 0 < ‖p.1.1 - p.2.1‖ := norm_sub_pos_iff.mpr hpne
      rw [rieszKernel_of_ne hpne, rieszKernel_of_ne hπne, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow := Real.rpow_le_rpow_of_nonpos hπ_pos (hlip p.1.1 p.1.2 p.2.1 p.2.2)
        (sub_nonpos.mpr hαn.le)
      have hcancel : L ^ ((n : ℝ) - α) * (L * ‖p.1.1 - p.2.1‖) ^ (α - (n : ℝ)) =
          ‖p.1.1 - p.2.1‖ ^ (α - (n : ℝ)) := by
        rw [Real.mul_rpow hL.le hp_pos.le, ← mul_assoc, ← Real.rpow_add hL,
          sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
      calc ‖p.1.1 - p.2.1‖ ^ (α - (n : ℝ))
          = L ^ ((n : ℝ) - α) * (L * ‖p.1.1 - p.2.1‖) ^ (α - (n : ℝ)) := hcancel.symm
        _ ≤ L ^ ((n : ℝ) - α) * ‖π p.1.1 - π p.2.1‖ ^ (α - (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  have hμ_fin : IsFiniteRieszEnergy n α μ :=
    ⟨inferInstance, hE_le.trans_lt (ENNReal.mul_lt_top hCt.lt_top hσ.rieszEnergy_lt_top)⟩
  have hcap_μ : (rieszEnergy n α μ)⁻¹ ≤ innerRieszCapacity n α K :=
    le_iSup_of_le μ (le_iSup_of_le hμ_fin (le_iSup_of_le hμ_conc (le_iSup_of_le hμ_1 le_rfl)))
  exact (inv_le_mul_inv_of_le_mul hC0 hCt hE_le).trans (mul_le_mul_right hcap_μ C)

/-- Monotone Borel exhaustion identity: if $B = \bigcup_{k \in \mathbb{N}} F_k$ for an increasing
sequence of Borel sets $F_k$, then $c_\alpha(B) = \sup_{k \in \mathbb{N}} c_\alpha(F_k)$. -/
theorem innerRieszCapacity_iUnion_monotone_borel {n : ℕ} {α : ℝ}
    {F : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hF_mono : Monotone F)
    (hF_meas : ∀ k, MeasurableSet (F k)) :
    innerRieszCapacity n α (⋃ k : ℕ, F k) = ⨆ k : ℕ, innerRieszCapacity n α (F k) := by
  let E := EuclideanSpace ℝ (Fin n)
  refine le_antisymm ?_ (iSup_le fun k ↦ innerRieszCapacity_mono (subset_iUnion F k))
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hconc ↦ iSup_le fun h1 ↦ ?_
  have := hμ.isLocallyFiniteMeasure; have : IsFiniteMeasure μ := ⟨h1 ▸ ENNReal.one_lt_top⟩
  have hU_one : μ (⋃ k : ℕ, F k) = 1 := by
    have hsum := measure_add_measure_compl (μ := μ) (MeasurableSet.iUnion hF_meas)
    rw [isConcentratedOn_iff.mp hconc, add_zero, h1] at hsum; exact hsum
  have hF_lim : Tendsto (fun k : ℕ ↦ μ (F k)) atTop (𝓝 1) := by
    rw [← hU_one, hF_mono.measure_iUnion]
    exact tendsto_atTop_iSup fun _ _ hk ↦ measure_mono (hF_mono hk)
  have hF_pos : ∀ᶠ k in atTop, 0 < μ (F k) := hF_lim.eventually (Ioi_mem_nhds zero_lt_one)
  let R : ℝ≥0∞ := ⨆ k : ℕ, innerRieszCapacity n α (F k)
  have h_le_R : ∀ᶠ k in atTop, (μ (F k)) ^ 2 * (rieszEnergy n α (μ.restrict (F k)))⁻¹ ≤ R := by
    filter_upwards [hF_pos] with k hk_pos
    have hk_top : μ (F k) ≠ ⊤ := measure_ne_top μ (F k)
    let νk : Measure E := (μ (F k))⁻¹ • (μ.restrict (F k))
    have hνk_fin : IsFiniteRieszEnergy n α νk :=
      (hμ.restrict (F k)).smul (ENNReal.inv_ne_top.mpr hk_pos.ne')
    have hνk_conc : IsConcentratedOn νk (F k) := by
      rw [isConcentratedOn_iff, _root_.smul_apply, Measure.restrict_apply (hF_meas k).compl,
        compl_inter_self, measure_empty, smul_eq_mul, mul_zero]
    have hνk_1 : νk univ = 1 := by
      rw [_root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hk_pos.ne' hk_top]
    have hEk : rieszEnergy n α νk = (μ (F k))⁻¹ ^ 2 * rieszEnergy n α (μ.restrict (F k)) := by
      rw [rieszEnergy_def, rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_right,
        ← rieszEnergy_def, sq, mul_assoc]
    have hcap_Fk : (rieszEnergy n α νk)⁻¹ ≤ innerRieszCapacity n α (F k) :=
      le_iSup_of_le νk (le_iSup_of_le hνk_fin (le_iSup_of_le hνk_conc (le_iSup_of_le hνk_1 le_rfl)))
    have hcap_k : (rieszEnergy n α νk)⁻¹ ≤ R :=
      hcap_Fk.trans (le_iSup (fun m ↦ innerRieszCapacity n α (F m)) k)
    have hinv_ne0 : (μ (F k))⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.inv_ne_zero.mpr hk_top)
    have hinv_net : (μ (F k))⁻¹ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hk_pos.ne')
    rw [hEk, ENNReal.mul_inv (Or.inl hinv_ne0) (Or.inl hinv_net), ENNReal.inv_pow, inv_inv]
      at hcap_k
    exact hcap_k
  have hE_eq : ⨆ k : ℕ, rieszEnergy n α (μ.restrict (F k)) = rieszEnergy n α μ := by
    have hmono_prod : Monotone (fun k : ℕ ↦ F k ×ˢ F k) :=
      fun _ _ hk ↦ prod_mono (hF_mono hk) (hF_mono hk)
    have hiUnion_prod : (⋃ k : ℕ, F k ×ˢ F k) = (⋃ k : ℕ, F k) ×ˢ (⋃ k : ℕ, F k) := by
      ext ⟨x, z⟩; simp only [mem_iUnion, mem_prod]
      exact ⟨fun ⟨k, hx, hz⟩ ↦ ⟨⟨k, hx⟩, ⟨k, hz⟩⟩,
        fun ⟨⟨k₁, hx⟩, ⟨k₂, hz⟩⟩ ↦ ⟨max k₁ k₂,
          hF_mono (le_max_left _ _) hx, hF_mono (le_max_right _ _) hz⟩⟩
    have hrest_μ : μ.restrict (⋃ k : ℕ, F k) = μ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hconc)
    calc ⨆ k : ℕ, rieszEnergy n α (μ.restrict (F k))
        = ⨆ k : ℕ, ∫⁻ p, (F k ×ˢ F k).indicator
            (fun p ↦ rieszKernel n α p.1 p.2) p ∂(μ.prod μ) := by
          refine iSup_congr fun k ↦ ?_
          rw [rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod, Measure.prod_restrict,
            lintegral_indicator ((hF_meas k).prod (hF_meas k))]
      _ = ∫⁻ p, (⨆ k : ℕ, (F k ×ˢ F k).indicator
            (fun p ↦ rieszKernel n α p.1 p.2) p) ∂(μ.prod μ) :=
          (lintegral_iSup
            (fun k ↦ (measurable_rieszKernel n α).indicator ((hF_meas k).prod (hF_meas k)))
            (fun _ _ hk p ↦ Set.indicator_le_indicator_of_subset (hmono_prod hk)
              (fun _ ↦ _root_.zero_le) p)).symm
      _ = ∫⁻ p in (⋃ k : ℕ, F k) ×ˢ (⋃ k : ℕ, F k), rieszKernel n α p.1 p.2 ∂(μ.prod μ) := by
          rw [← hiUnion_prod, ← lintegral_indicator
            (MeasurableSet.iUnion fun k ↦ (hF_meas k).prod (hF_meas k))]
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p ∈ ⋃ k : ℕ, F k ×ˢ F k
          · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hp
            rw [indicator_of_mem hp]
            exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ p)
              (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
          · rw [indicator_of_notMem hp]; simp only [mem_iUnion, not_exists] at hp; simp [hp]
      _ = rieszEnergy n α μ := by
          rw [← Measure.prod_restrict, hrest_μ, ← rieszMutualEnergy_eq_lintegral_prod,
            ← rieszEnergy_def]
  have hE_lim : Tendsto (fun k : ℕ ↦ rieszEnergy n α (μ.restrict (F k)))
      atTop (𝓝 (rieszEnergy n α μ)) :=
    hE_eq ▸ tendsto_atTop_iSup fun _ _ hk ↦
      rieszEnergy_mono (Measure.restrict_mono (hF_mono hk) le_rfl)
  have h_prod_lim : Tendsto (fun k : ℕ ↦ (μ (F k)) ^ 2 * (rieszEnergy n α (μ.restrict (F k)))⁻¹)
      atTop (𝓝 ((1 : ℝ≥0∞) ^ 2 * (rieszEnergy n α μ)⁻¹)) :=
    ENNReal.Tendsto.mul ((ENNReal.continuous_pow 2).tendsto 1 |>.comp hF_lim) (Or.inl (by simp))
      (_root_.tendsto_inv_iff.mpr hE_lim) (Or.inr (by simp))
  rw [one_pow, one_mul] at h_prod_lim
  exact le_of_tendsto h_prod_lim h_le_R

/-- **Forward-Lipschitz capacity bound on $\sigma$-compact sets**: if $A \subseteq \mathbb{R}^n$ is
$\sigma$-compact, $\alpha < n$, $0 < L$, $\pi$ is continuous on $A$, and
$\|\pi(x) - \pi(z)\| \le L \|x - z\|$ on $A$, then
$c_\alpha(\pi(A)) \le L^{n - \alpha} c_\alpha(A)$. -/
theorem innerRieszCapacity_image_le_of_lipschitzOn_isSigmaCompact {n : ℕ} {α L : ℝ}
    (hαn : α < (n : ℝ)) (hL : 0 < L)
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsSigmaCompact A) (hπ : ContinuousOn π A)
    (hlip : ∀ x ∈ A, ∀ z ∈ A, ‖π x - π z‖ ≤ L * ‖x - z‖) :
    innerRieszCapacity n α (π '' A) ≤
      ENNReal.ofReal (L ^ ((n : ℝ) - α)) * innerRieszCapacity n α A := by
  obtain ⟨K₀, hK₀_cpct, hK₀_union⟩ := hA
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ ⋃ i ≤ m, K₀ i
  have hK_cpct : ∀ m, IsCompact (K m) :=
    fun m ↦ (finite_le_nat m).isCompact_biUnion fun i _ ↦ hK₀_cpct i
  have hK_sub : ∀ m, K m ⊆ A :=
    fun m ↦ iUnion₂_subset fun i _ ↦ hK₀_union ▸ subset_iUnion K₀ i
  have hK_mono : Monotone K := fun _ _ hm ↦
    iUnion₂_subset fun i hi ↦ subset_iUnion₂_of_subset i (hi.trans hm) Subset.rfl
  have hA_eq : A = ⋃ m : ℕ, K m := Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hK₀_union ▸ hx)
      exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩⟩)
    (iUnion_subset hK_sub)
  rw [show π '' A = ⋃ m : ℕ, π '' K m by rw [hA_eq, image_iUnion],
    innerRieszCapacity_iUnion_monotone_borel (fun _ _ hm ↦ image_mono (hK_mono hm))
      (fun m ↦ ((hK_cpct m).image_of_continuousOn (hπ.mono (hK_sub m))).measurableSet)]
  refine iSup_le fun m ↦ ?_
  exact (innerRieszCapacity_image_le_of_lipschitzOn_isCompact hαn hL (hK_cpct m)
    (hπ.mono (hK_sub m)) fun x hx z hz ↦ hlip x (hK_sub m hx) z (hK_sub m hz)).trans
    (mul_le_mul_right (innerRieszCapacity_mono (hK_sub m)) _)

/-- **Forward-Lipschitz capacity bound on closed sets**: for any closed $F \subseteq \mathbb{R}^n$,
$\alpha < n$, $0 < L$, and map $\pi$ continuous on $F$ with $\|\pi(x) - \pi(z)\| \le L \|x - z\|$
on $F$, $c_\alpha(\pi(F)) \le L^{n - \alpha} c_\alpha(F)$. -/
theorem innerRieszCapacity_image_le_of_lipschitzOn_isClosed {n : ℕ} {α L : ℝ}
    (hαn : α < (n : ℝ)) (hL : 0 < L)
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F) (hπ : ContinuousOn π F)
    (hlip : ∀ x ∈ F, ∀ z ∈ F, ‖π x - π z‖ ≤ L * ‖x - z‖) :
    innerRieszCapacity n α (π '' F) ≤
      ENNReal.ofReal (L ^ ((n : ℝ) - α)) * innerRieszCapacity n α F :=
  innerRieszCapacity_image_le_of_lipschitzOn_isSigmaCompact hαn hL
    ⟨fun k : ℕ ↦ F ∩ closedBall 0 k, fun k ↦ (isCompact_closedBall 0 k).inter_left hF,
      by ext x; simp [exists_nat_ge ‖x‖]⟩ hπ hlip

/-- **Contraction of inner Riesz capacity under $1$-Lipschitz maps on compact sets**: for any
compact $K \subseteq \mathbb{R}^n$, $\alpha < n$, and $1$-Lipschitz map $\pi$ on $K$,
$c_\alpha(\pi(K)) \le c_\alpha(K)$. -/
theorem innerRieszCapacity_image_le_of_contraction_isCompact {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hlip : ∀ x ∈ K, ∀ z ∈ K, ‖π x - π z‖ ≤ ‖x - z‖) :
    innerRieszCapacity n α (π '' K) ≤ innerRieszCapacity n α K := by
  have hπ : ContinuousOn π K := (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx z hz ↦ by
    simpa [dist_eq_norm] using hlip x hx z hz).continuousOn
  simpa using innerRieszCapacity_image_le_of_lipschitzOn_isCompact hαn one_pos hK hπ
    fun x hx z hz ↦ by simpa using hlip x hx z hz

/-- **Contraction of inner Riesz capacity under $1$-Lipschitz maps on closed sets**: for any
closed $F \subseteq \mathbb{R}^n$, $\alpha < n$, and $1$-Lipschitz map $\pi$ on $F$,
$c_\alpha(\pi(F)) \le c_\alpha(F)$. -/
theorem innerRieszCapacity_image_le_of_contraction_isClosed {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F)
    (hlip : ∀ x ∈ F, ∀ z ∈ F, ‖π x - π z‖ ≤ ‖x - z‖) :
    innerRieszCapacity n α (π '' F) ≤ innerRieszCapacity n α F := by
  have hπ : ContinuousOn π F := (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx z hz ↦ by
    simpa [dist_eq_norm] using hlip x hx z hz).continuousOn
  simpa using innerRieszCapacity_image_le_of_lipschitzOn_isClosed hαn one_pos hF hπ
    fun x hx z hz ↦ by simpa using hlip x hx z hz

private theorem enorm_pos_mul_rpow {r : ℝ} (hr : 0 < r) (b : ℝ≥0∞) (hb : b ≠ ⊤) (p : ℝ) :
    (ENNReal.ofReal r * b) ^ p = ENNReal.ofReal (r ^ p) * b ^ p := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rcases lt_trichotomy p 0 with hp | rfl | hp
    · rw [mul_zero, ENNReal.zero_rpow_of_neg hp,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr p)).ne']
    · simp
    · rw [mul_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
    rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul hr.le,
      ENNReal.ofReal_rpow_of_pos (mul_pos hr hb_pos), ENNReal.ofReal_rpow_of_pos hb_pos,
      Real.mul_rpow hr.le hb_pos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le p)]

private theorem innerRieszCapacity_homeomorph_le {n : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) {C : ℝ≥0∞} (hC0 : C ≠ 0)
    (hCt : C ≠ ⊤) (hK : ∀ x z, rieszKernel n α (e x) (e z) ≤ C * rieszKernel n α x z)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α A ≤ C * innerRieszCapacity n α (e '' A) := by
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hconc ↦ iSup_le fun h1 ↦ ?_
  have := hμ.isLocallyFiniteMeasure; have : IsFiniteMeasure μ := ⟨h1 ▸ ENNReal.one_lt_top⟩
  let σ : Measure (EuclideanSpace ℝ (Fin n)) := μ.map e
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_map μ e
  have hσ_1 : σ univ = 1 := by
    rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, h1]
  have hσ_conc : IsConcentratedOn σ (e '' A) := by
    let B : Set (EuclideanSpace ℝ (Fin n)) := (toMeasurable μ Aᶜ)ᶜ
    have hBm : MeasurableSet B := (measurableSet_toMeasurable μ Aᶜ).compl
    have hBA : B ⊆ A := compl_subset_comm.mp (subset_toMeasurable μ Aᶜ)
    have hBc0 : μ Bᶜ = 0 := by
      rw [show Bᶜ = toMeasurable μ Aᶜ from compl_compl _, measure_toMeasurable Aᶜ]; exact hconc
    rw [isConcentratedOn_iff]
    refine measure_mono_null (compl_subset_compl.mpr (image_mono hBA)) ?_
    have heB : (e '' B)ᶜ = e.symm ⁻¹' Bᶜ := by ext y; simp [e.image_eq_preimage_symm]
    rw [heB, Measure.map_apply e.measurable (e.symm.measurable hBm.compl)]
    have hpre : e ⁻¹' (e.symm ⁻¹' Bᶜ) = Bᶜ := by ext x; simp
    rw [hpre, hBc0]
  have hE_le : rieszEnergy n α σ ≤ C * rieszEnergy n α μ := by
    have hm_ee : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        rieszKernel n α (e p.1) (e p.2)) :=
      measurable_rieszKernel_comp α (e.measurable.comp measurable_fst)
        (e.measurable.comp measurable_snd)
    have hm_we : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∫⁻ z, rieszKernel n α w (e z) ∂μ) :=
      (measurable_rieszKernel_comp α measurable_fst
        (e.measurable.comp measurable_snd)).lintegral_prod_right'
    rw [rieszEnergy_def, rieszMutualEnergy_def]; simp_rw [rieszPotential_def]
    dsimp only [σ]
    rw [lintegral_congr fun w ↦ lintegral_map (measurable_rieszKernel_snd α w) e.measurable,
      lintegral_map hm_we e.measurable, ← lintegral_prod _ hm_ee.aemeasurable,
      rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod,
      ← lintegral_const_mul _ (measurable_rieszKernel n α)]
    exact lintegral_mono fun p ↦ hK p.1 p.2
  have hσ_fin : IsFiniteRieszEnergy n α σ :=
    ⟨inferInstance, hE_le.trans_lt (ENNReal.mul_lt_top hCt.lt_top hμ.rieszEnergy_lt_top)⟩
  have hcap_σ : (rieszEnergy n α σ)⁻¹ ≤ innerRieszCapacity n α (e '' A) :=
    le_iSup_of_le σ (le_iSup_of_le hσ_fin (le_iSup_of_le hσ_conc (le_iSup_of_le hσ_1 le_rfl)))
  exact (inv_le_mul_inv_of_le_mul hC0 hCt hE_le).trans (mul_le_mul_right hcap_σ C)

/-- **Translation invariance of inner $\alpha$-Riesz capacity**:
$c_\alpha(A + v) = c_\alpha(A)$ for every $v \in \mathbb{R}^n$ and arbitrary
$A \subseteq \mathbb{R}^n$. -/
theorem innerRieszCapacity_translate {n : ℕ} (α : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α ((· + v) '' A) = innerRieszCapacity n α A := by
  have h_le : ∀ (w : EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n))),
      innerRieszCapacity n α S ≤ innerRieszCapacity n α ((· + w) '' S) := fun w S ↦ by
    simpa using innerRieszCapacity_homeomorph_le (α := α) (Homeomorph.addRight w) (C := 1)
      one_ne_zero ENNReal.one_ne_top
      (fun x z ↦ by simp [rieszKernel_def, add_sub_add_right_eq_sub]) S
  refine le_antisymm ?_ (h_le v A)
  have h2 := h_le (-v) ((· + v) '' A)
  rwa [← image_comp, show ((· + -v) ∘ (· + v) : EuclideanSpace ℝ (Fin n) → _) = id by
    ext x; simp, image_id] at h2

theorem innerRieszCapacity_translate_left {n : ℕ} (α : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α ((v + ·) '' A) = innerRieszCapacity n α A := by
  simpa [add_comm v] using innerRieszCapacity_translate α v A

/-- **Linear isometry invariance of inner $\alpha$-Riesz capacity**: $c_\alpha(U(A)) = c_\alpha(A)$
for every linear isometric equivalence $U : \mathbb{R}^n \simeq_{\mathrm{li}} \mathbb{R}^n$. -/
@[simp, grind =] theorem innerRieszCapacity_linearIsometryEquiv {n : ℕ} (α : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α (U '' A) = innerRieszCapacity n α A := by
  have h_le : ∀ (V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (S : Set (EuclideanSpace ℝ (Fin n))),
      innerRieszCapacity n α S ≤ innerRieszCapacity n α (V '' S) := fun V S ↦ by
    simpa using innerRieszCapacity_homeomorph_le (α := α) V.toHomeomorph (C := 1)
      one_ne_zero ENNReal.one_ne_top (fun x z ↦ by
        change rieszKernel n α (V x) (V z) ≤ 1 * rieszKernel n α x z
        rw [one_mul, rieszKernel_def, rieszKernel_def, ← map_sub, V.eNorm_map]) S
  refine le_antisymm ?_ (h_le U A)
  have h2 := h_le U.symm (U '' A)
  rwa [← image_comp, show (U.symm ∘ U : EuclideanSpace ℝ (Fin n) → _) = id by ext x; simp,
    image_id] at h2

/-- **Homothety scaling of inner $\alpha$-Riesz capacity**: for every $r > 0$ and arbitrary
$A \subseteq \mathbb{R}^n$, $c_\alpha(r A) = r^{n - \alpha} c_\alpha(A)$. -/
theorem innerRieszCapacity_smul {n : ℕ} (α : ℝ) {r : ℝ} (hr : 0 < r)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α ((r • ·) '' A) =
      ENNReal.ofReal (r ^ ((n : ℝ) - α)) * innerRieszCapacity n α A := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 r hr.ne')
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = (r • ·) := rfl
  have he_symm :
      (e.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = (r⁻¹ • ·) := rfl
  let C₁ : ℝ≥0∞ := ENNReal.ofReal (r ^ (α - (n : ℝ)))
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (r ^ ((n : ℝ) - α))
  have hC₁0 : C₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
  have hC₂0 : C₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
  have hC₁C₂ : C₂ * C₁ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
      sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
  have h1 := innerRieszCapacity_homeomorph_le (α := α) e hC₁0 ENNReal.ofReal_ne_top (fun x z ↦ by
    rw [he_coe, rieszKernel_def, rieszKernel_def, ← smul_sub, eNorm_smul,
      Real.eNorm_eq_ofReal hr.le, enorm_pos_mul_rpow hr _ eNorm_ne_top]) A
  have h2 := innerRieszCapacity_homeomorph_le (α := α) e.symm hC₂0 ENNReal.ofReal_ne_top
    (fun x z ↦ by
      rw [he_symm, rieszKernel_def, rieszKernel_def, ← smul_sub, eNorm_smul,
        Real.eNorm_eq_ofReal (inv_nonneg.mpr hr.le),
        enorm_pos_mul_rpow (inv_pos.mpr hr) _ eNorm_ne_top,
        Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_sub]) (e '' A)
  rw [show (e.symm : _ → _) '' (e '' A) = A by rw [← image_comp, e.symm_comp_self, image_id]] at h2
  rw [he_coe] at h1 h2
  exact le_antisymm h2 ((mul_le_mul_right h1 C₂).trans_eq (by rw [← mul_assoc, hC₁C₂, one_mul]))

/-- **Lower annular capacity bound under sphere inversion**: if $0 < r_1$, $\alpha < n$, and
$E \subseteq \{x : r_1 \le \|x - y\| \le r_2\}$, then
$r_2^{-2(n - \alpha)} c_\alpha(E) \le c_\alpha(E_y^*)$. -/
theorem le_innerRieszCapacity_invertedSet_of_subset_annulus {n : ℕ} {α r₁ r₂ : ℝ}
    (hαn : α < (n : ℝ)) (hr₁ : 0 < r₁)
    {y : EuclideanSpace ℝ (Fin n)} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E ⊆ {x | r₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r₂}) :
    ENNReal.ofReal (r₂ ^ (-2 * ((n : ℝ) - α))) * innerRieszCapacity n α E ≤
      innerRieszCapacity n α (invertedSet y E) := by
  rcases le_or_gt r₁ r₂ with hr₁₂ | hgt
  · have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
    have hyE : y ∉ E := fun hy ↦ by have h := (hE hy).1; rw [sub_self, norm_zero] at h; linarith
    have hEy : E ⊆ {y}ᶜ := fun x hx hxy ↦ by rw [mem_singleton_iff.mp hxy] at hx; exact hyE hx
    have hle := innerRieszCapacity_le_mul_image_of_lipschitz hαn (sq_pos_of_pos hr₂)
      ((continuousOn_sphereInversion y).mono hEy) fun x hx z hz ↦ by
        rw [norm_sphereInversion_sub_sphereInversion (hEy hx) (hEy hz), mul_div_left_comm]
        have hmul_le : ‖x - y‖ * ‖z - y‖ ≤ r₂ ^ 2 := by
          rw [sq]; exact mul_le_mul (hE hx).2 (hE hz).2 (norm_nonneg (z - y)) hr₂.le
        have hpos_prod : 0 < ‖x - y‖ * ‖z - y‖ :=
          mul_pos (hr₁.trans_le (hE hx).1) (hr₁.trans_le (hE hz).1)
        exact le_mul_of_one_le_right (norm_nonneg (x - z)) ((one_le_div hpos_prod).mpr hmul_le)
    rw [← invertedSet_eq_image_of_notMem hyE] at hle
    have hcancel : ENNReal.ofReal (r₂ ^ (-2 * ((n : ℝ) - α))) *
        ENNReal.ofReal ((r₂ ^ 2) ^ ((n : ℝ) - α)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast r₂ 2,
        ← Real.rpow_mul hr₂.le, ← Real.rpow_add hr₂,
        show -2 * ((n : ℝ) - α) + ((2 : ℕ) : ℝ) * ((n : ℝ) - α) = 0 by push_cast; ring,
        Real.rpow_zero, ENNReal.ofReal_one]
    exact (mul_le_mul_right hle _).trans_eq (by rw [← mul_assoc, hcancel, one_mul])
  · have hE_empty : E = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      not_lt.mpr ((hE hx).1.trans (hE hx).2) hgt
    simp [hE_empty]

/-- **Upper annular capacity bound under sphere inversion**: if $0 < r_1$, $\alpha < n$, and
$E \subseteq \{x : r_1 \le \|x - y\| \le r_2\}$, then
$c_\alpha(E_y^*) \le r_1^{-2(n - \alpha)} c_\alpha(E)$. -/
theorem innerRieszCapacity_invertedSet_le_of_subset_annulus {n : ℕ} {α r₁ r₂ : ℝ}
    (hαn : α < (n : ℝ)) (hr₁ : 0 < r₁)
    {y : EuclideanSpace ℝ (Fin n)} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E ⊆ {x | r₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r₂}) :
    innerRieszCapacity n α (invertedSet y E) ≤
      ENNReal.ofReal (r₁ ^ (-2 * ((n : ℝ) - α))) * innerRieszCapacity n α E := by
  have hyE : y ∉ E := fun hy ↦ by have h := (hE hy).1; rw [sub_self, norm_zero] at h; linarith
  have hle := innerRieszCapacity_le_mul_image_of_lipschitz hαn (inv_pos.mpr (sq_pos_of_pos hr₁))
    ((continuousOn_sphereInversion y).mono (invertedSet_subset_compl_center y E))
    fun u hu w hw ↦ by
      obtain ⟨huy, hxE⟩ := mem_invertedSet_iff.mp hu
      obtain ⟨hwy, hzE⟩ := mem_invertedSet_iff.mp hw
      have hx_ne : sphereInversion y u ≠ y := sphereInversion_ne_center_iff.mpr huy
      have hz_ne : sphereInversion y w ≠ y := sphereInversion_ne_center_iff.mpr hwy
      conv_lhs => rw [← sphereInversion_involutive y u, ← sphereInversion_involutive y w]
      rw [norm_sphereInversion_sub_sphereInversion hx_ne hz_ne, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hr₁) ?_) (norm_nonneg _)
      rw [sq]; exact mul_le_mul (hE hxE).1 (hE hzE).1 hr₁.le (hr₁.le.trans (hE hxE).1)
  rw [show sphereInversion y '' invertedSet y E = E by
    rw [← invertedSet_eq_image_of_notMem (notMem_invertedSet_center y E),
      invertedSet_invertedSet, sdiff_singleton_eq_self hyE]] at hle
  have hexp : ((r₁ ^ 2)⁻¹) ^ ((n : ℝ) - α) = r₁ ^ (-2 * ((n : ℝ) - α)) := by
    rw [Real.inv_rpow (sq_nonneg r₁), ← Real.rpow_natCast r₁ 2, ← Real.rpow_mul hr₁.le,
      ← Real.rpow_neg hr₁.le]; congr 1; push_cast; ring
  rwa [hexp] at hle

/-- **Wiener-shell capacity bounds under sphere inversion**: for $\alpha < n$, $q \in (0, 1)$,
$j \in \mathbb{N}$, and $A_j = A \cap \{x : q^{j+1} < \|x - y\| \le q^j\}$,
$q^{-2 j (n - \alpha)} c_\alpha(A_j) \le c_\alpha((A_j)_y^*) \le
  q^{-(2 j + 2)(n - \alpha)} c_\alpha(A_j)$. -/
theorem innerRieszCapacity_invertedSet_wienerShell_bounds {n : ℕ} {α q : ℝ}
    (hαn : α < (n : ℝ)) (hq : q ∈ Ioo (0 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    let Aj := A ∩ {x | q ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j}
    ENNReal.ofReal (q ^ (-2 * (j : ℝ) * ((n : ℝ) - α))) * innerRieszCapacity n α Aj ≤
        innerRieszCapacity n α (invertedSet y Aj) ∧
      innerRieszCapacity n α (invertedSet y Aj) ≤
        ENNReal.ofReal (q ^ (-(2 * (j : ℝ) + 2) * ((n : ℝ) - α))) *
          innerRieszCapacity n α Aj := by
  intro Aj
  have hsub : Aj ⊆ {x | q ^ (j + 1) ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ j} :=
    fun _ hx ↦ ⟨hx.2.1.le, hx.2.2⟩
  have hlow := le_innerRieszCapacity_invertedSet_of_subset_annulus hαn
    (pow_pos hq.1 (j + 1)) hsub
  have hhigh := innerRieszCapacity_invertedSet_le_of_subset_annulus hαn
    (pow_pos hq.1 (j + 1)) hsub
  have hexp1 : (q ^ j) ^ (-2 * ((n : ℝ) - α)) = q ^ (-2 * (j : ℝ) * ((n : ℝ) - α)) := by
    rw [← Real.rpow_natCast q j, ← Real.rpow_mul hq.1.le]; congr 1; ring
  have hexp2 : (q ^ (j + 1)) ^ (-2 * ((n : ℝ) - α)) =
      q ^ (-(2 * (j : ℝ) + 2) * ((n : ℝ) - α)) := by
    rw [← Real.rpow_natCast q (j + 1), ← Real.rpow_mul hq.1.le]; congr 1; push_cast; ring
  rw [hexp1] at hlow; rw [hexp2] at hhigh; exact ⟨hlow, hhigh⟩

/-- **Exterior Wiener-shell capacity bounds under sphere inversion**: for $\alpha < n$, $1 < q$,
$j \in \mathbb{N}$, and $A_j = A \cap \{x : q^j \le \|x - y\| < q^{j+1}\}$,
$q^{-(2 j + 2)(n - \alpha)} c_\alpha(A_j) \le c_\alpha((A_j)_y^*) \le
  q^{-2 j (n - \alpha)} c_\alpha(A_j)$. -/
theorem innerRieszCapacity_invertedSet_exteriorShell_bounds {n : ℕ} {α q : ℝ}
    (hαn : α < (n : ℝ)) (hq : 1 < q)
    (y : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    let Aj := A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)}
    ENNReal.ofReal (q ^ (-(2 * (j : ℝ) + 2) * ((n : ℝ) - α))) * innerRieszCapacity n α Aj ≤
        innerRieszCapacity n α (invertedSet y Aj) ∧
      innerRieszCapacity n α (invertedSet y Aj) ≤
        ENNReal.ofReal (q ^ (-2 * (j : ℝ) * ((n : ℝ) - α))) * innerRieszCapacity n α Aj := by
  intro Aj
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsub : Aj ⊆ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ q ^ (j + 1)} :=
    fun _ hx ↦ ⟨hx.2.1, hx.2.2.le⟩
  have hlow := le_innerRieszCapacity_invertedSet_of_subset_annulus hαn (pow_pos hq0 j) hsub
  have hhigh := innerRieszCapacity_invertedSet_le_of_subset_annulus hαn (pow_pos hq0 j) hsub
  have hexp1 : (q ^ (j + 1)) ^ (-2 * ((n : ℝ) - α)) =
      q ^ (-(2 * (j : ℝ) + 2) * ((n : ℝ) - α)) := by
    rw [← Real.rpow_natCast q (j + 1), ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
  have hexp2 : (q ^ j) ^ (-2 * ((n : ℝ) - α)) = q ^ (-2 * (j : ℝ) * ((n : ℝ) - α)) := by
    rw [← Real.rpow_natCast q j, ← Real.rpow_mul hq0.le]; congr 1; ring
  rw [hexp1] at hlow; rw [hexp2] at hhigh; exact ⟨hlow, hhigh⟩

/-- **Invariance of zero inner $\alpha$-Riesz capacity under sphere inversion**: for
$0 < \alpha < n$ and arbitrary $E \subseteq \mathbb{R}^n$,
$c_\alpha(E_y^*) = 0 \iff c_\alpha(E) = 0$. -/
theorem innerRieszCapacity_invertedSet_eq_zero_iff {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (y : EuclideanSpace ℝ (Fin n))
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α (invertedSet y E) = 0 ↔ innerRieszCapacity n α E = 0 := by
  have h_imp : ∀ S : Set (EuclideanSpace ℝ (Fin n)),
      innerRieszCapacity n α S = 0 → innerRieszCapacity n α (invertedSet y S) = 0 :=
    fun S hS0 ↦ by
      rw [innerRieszCapacity_eq_zero_iff]
      intro μ hμ hconc
      let ν := kelvinTransform α y μ
      have hν_fin : IsFiniteRieszEnergy n α ν := hμ.kelvinTransform hα0 hαn y
      have hν_conc : IsConcentratedOn ν S := by
        have hc := hconc.kelvinTransform (α := α) (y := y)
        rw [invertedSet_invertedSet] at hc; rw [isConcentratedOn_iff] at hc ⊢
        exact measure_mono_null (compl_subset_compl.mpr sdiff_subset) hc
      have hν0 : ν = 0 := innerRieszCapacity_eq_zero_iff.mp hS0 ν hν_fin hν_conc
      have hμy : μ {y} = 0 := measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ y
      calc μ = kelvinTransform α y ν :=
            (kelvinTransform_kelvinTransform_of_singleton_eq_zero α y hμy).symm
        _ = 0 := by rw [hν0, kelvinTransform_zero]
  refine ⟨fun hi0 ↦ ?_, h_imp E⟩
  have hii := h_imp (invertedSet y E) hi0
  rwa [invertedSet_invertedSet, innerRieszCapacity_diff_singleton hαn] at hii

/-- **Invariance of nearly-everywhere predicates under sphere inversion**: for $0 < \alpha < n$,
arbitrary $A \subseteq \mathbb{R}^n$, and any predicate $Q$ on $\mathbb{R}^n$, $Q$ holds nearly
everywhere on $A_y^*$ if and only if $x \mapsto Q(J_y(x))$ holds nearly everywhere on $A$. -/
theorem nearlyEverywhereOn_invertedSet_iff {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (Q : EuclideanSpace ℝ (Fin n) → Prop) :
    NearlyEverywhereOn n α (invertedSet y A) Q ↔
      NearlyEverywhereOn n α A (fun x ↦ Q (sphereInversion y x)) := by
  rw [nearlyEverywhereOn_iff, nearlyEverywhereOn_iff,
    ← innerRieszCapacity_invertedSet_eq_zero_iff hα0 hαn y {x ∈ A | ¬ Q (sphereInversion y x)}]
  have hset : {z ∈ invertedSet y A | ¬ Q z} =
      invertedSet y {x ∈ A | ¬ Q (sphereInversion y x)} := by
    ext z; simp only [Set.mem_ofPred_eq, mem_invertedSet_iff, sphereInversion_involutive]; tauto
  rw [hset]

/-- Dual form of nearly-everywhere invariance under sphere inversion: $z \mapsto P(J_y(z))$ holds
nearly everywhere on $A_y^*$ if and only if $P$ holds nearly everywhere on $A$. -/
theorem nearlyEverywhereOn_invertedSet_comp_iff {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (y : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (P : EuclideanSpace ℝ (Fin n) → Prop) :
    NearlyEverywhereOn n α (invertedSet y A) (fun z ↦ P (sphereInversion y z)) ↔
      NearlyEverywhereOn n α A P := by
  simpa only [sphereInversion_involutive] using
    nearlyEverywhereOn_invertedSet_iff hα0 hαn y A (fun z ↦ P (sphereInversion y z))

end Papers.arxiv_2202_12418
