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

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import PaperLib.Topology.MetricSpace.ShortcutMetric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Doubling and Non-Embeddability of the Shortcut Space

This module formalizes Section 3.1 of David Bate and Ana Lucía García Pulido,
*Bi-Lipschitz embeddings of the space of unordered $m$-tuples with a partial transportation metric*
(`arXiv:2212.01280`, `shortcut-almgren.tex`).

Whenever $n \ge 2$ and $\Omega \subseteq \mathbb{R}^n$ is nonempty and open with
$\overline{\Omega} \neq \mathbb{R}^n$, the one-point shortcut space `Metric.ShortcutSpace Ω`
contains equidistant $N$-tuples at every sufficiently small scale $\varepsilon > 0$. Consequently,
`Metric.ShortcutSpace Ω` is not metric doubling and admits no bi-Lipschitz embedding into any
finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`. We also verify the sharpness of both
hypotheses ($n \ge 2$ and $\overline{\Omega} \neq \mathbb{R}^n$) via the doubling models
$\Omega = (-1, 1) \subset \mathbb{R}$ (bi-Lipschitz equivalent to the Euclidean unit circle) and
$\Omega = \mathbb{R}^n \setminus \{0\}$ (isometric to $\mathbb{R}^n$).

## Main declarations

- `Papers.«arxiv-2212.01280».exists_equidistant_shortcutSpace`: for $n \ge 2$ and nonempty open
  $\Omega \subseteq \mathbb{R}^n$ with $\overline{\Omega} \neq \mathbb{R}^n$, any $N \in \mathbb{N}$
  and sufficiently small $\varepsilon > 0$ admit $y : \mathrm{Fin}\,N \to \Omega$ with
  $\delta(y_i, y_j) = \varepsilon$ for all $i \neq j$.
- `Papers.«arxiv-2212.01280».not_exists_equidistant_of_isDoubling`: a doubling pseudometric space
  cannot contain arbitrarily large $\varepsilon$-equidistant finite configurations.
- `Papers.«arxiv-2212.01280».not_isDoubling_shortcutSpace`: `Metric.ShortcutSpace Ω` is not
  doubling.
- `Papers.«arxiv-2212.01280».not_exists_isBiLipschitzDistortion_euclidean_shortcutSpace` and
  `Papers.«arxiv-2212.01280».not_exists_biLipschitzWith_euclidean_shortcutSpace`:
  `Metric.ShortcutSpace Ω` admits no bi-Lipschitz embedding into `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2212.01280».isDoubling_shortcutSpace_punctured`,
  `Papers.«arxiv-2212.01280».closure_compl_singleton_zero_euclidean`,
  `Papers.«arxiv-2212.01280».not_exists_equidistant_shortcutSpace_punctured`: sharpness for
  punctured Euclidean space $\mathbb{R}^n \setminus \{0\}$.
- `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv`,
  `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv_apply`,
  `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv_ofMem`,
  `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv_boundary`,
  `Papers.«arxiv-2212.01280».dist_shortcutIooCircleEquiv_eq`,
  `Papers.«arxiv-2212.01280».isBiLipschitzDistortion_shortcutIooCircleEquiv`,
  `Papers.«arxiv-2212.01280».biLipschitzWith_shortcutIooCircleEquiv`,
  `Papers.«arxiv-2212.01280».exists_biLipschitz_euclidean_shortcutSpace_Ioo`,
  `Papers.«arxiv-2212.01280».isDoubling_shortcutSpace_Ioo`,
  `Papers.«arxiv-2212.01280».not_exists_equidistant_shortcutSpace_Ioo`: explicit bi-Lipschitz
  equivalence between `Metric.ShortcutSpace (Set.Ioo (-1 : ℝ) 1)` and the Euclidean unit circle in
  $\mathbb{R}^2$, Euclidean bi-Lipschitz embedding, doubling property, and failure of equidistant
  configurations.

## Source correspondence

- Source: `shortcut-almgren.tex` (Section 3.1, lines 396–437).
- `\label{non-doubling}`: `Papers.«arxiv-2212.01280».exists_equidistant_shortcutSpace`,
  `Papers.«arxiv-2212.01280».not_isDoubling_shortcutSpace`.
- `\label{not-embed-euclidean}`:
  `Papers.«arxiv-2212.01280».not_exists_isBiLipschitzDistortion_euclidean_shortcutSpace`,
  `Papers.«arxiv-2212.01280».not_exists_biLipschitzWith_euclidean_shortcutSpace`.
- Sharpness remark after `\label{non-doubling}`:
  `Papers.«arxiv-2212.01280».isDoubling_shortcutSpace_punctured`,
  `Papers.«arxiv-2212.01280».closure_compl_singleton_zero_euclidean`,
  `Papers.«arxiv-2212.01280».not_exists_equidistant_shortcutSpace_punctured`,
  `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv`,
  `Papers.«arxiv-2212.01280».isBiLipschitzDistortion_shortcutIooCircleEquiv`,
  `Papers.«arxiv-2212.01280».biLipschitzWith_shortcutIooCircleEquiv`,
  `Papers.«arxiv-2212.01280».exists_biLipschitz_euclidean_shortcutSpace_Ioo`,
  `Papers.«arxiv-2212.01280».isDoubling_shortcutSpace_Ioo`,
  `Papers.«arxiv-2212.01280».not_exists_equidistant_shortcutSpace_Ioo`.

## Formalization Notes

In the proof of Lemma 3.8 (`\label{non-doubling}`) in `shortcut-almgren.tex`, lines 409 and 418
reuse the
symbol $y_1, \ldots, y_N$ for both the initial auxiliary points on the circle around $x$ and the
final equidistant points $z_1, \ldots, z_N$, and refer to the open ball $B(y_1, \epsilon)$ (whereas
$\delta(z_j, z_1) = \epsilon$ places $z_j$ in the closed ball $\overline{B}(z_1, \epsilon)$, which
still cannot be covered by fewer than $N$ balls of radius $\epsilon / 4$). Our proof works directly
with the closed ball `Metric.closedBall (ShortcutSpace.ofMem (y 0)) ε` and the $2$-step dyadic
doubling cover.
-/

@[expose] public section

namespace Papers.arxiv_2212_01280

open Metric Set
open scoped NNReal RealInnerProductSpace

/-! ### 1. Euclidean Ray Geometry and Equidistant Configurations -/

section Equidistant

/-- In `EuclideanSpace ℝ (Fin n)` with `n ≥ 2`, any unit vector `u` admits an orthogonal unit
vector `v`. -/
private lemma exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp [i₀, i₁] at hval
  have he₀_norm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have he₁_norm : ‖b i₁‖ = 1 := b.orthonormal.1 i₁
  have he_orth : ⟪b i₀, b i₁⟫ = 0 := b.orthonormal.2 hi_ne
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  let w₀ : EuclideanSpace ℝ (Fin n) := b i₀ - ⟪b i₀, u⟫ • u
  let w₁ : EuclideanSpace ℝ (Fin n) := b i₁ - ⟪b i₁, u⟫ • u
  have hw₀_orth : ⟪w₀, u⟫ = 0 := by
    dsimp [w₀]
    rw [inner_sub_left, real_inner_smul_left, huu, mul_one, sub_self]
  have hw₁_orth : ⟪w₁, u⟫ = 0 := by
    dsimp [w₁]
    rw [inner_sub_left, real_inner_smul_left, huu, mul_one, sub_self]
  have hne : w₀ ≠ 0 ∨ w₁ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : b i₀ = ⟪b i₀, u⟫ • u := sub_eq_zero.mp hboth.1
    have h1 : b i₁ = ⟪b i₁, u⟫ • u := sub_eq_zero.mp hboth.2
    have hc0 : ⟪b i₀, u⟫ ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at h0
      rw [h0, norm_zero] at he₀_norm
      linarith
    have hc1 : ⟪b i₁, u⟫ ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at h1
      rw [h1, norm_zero] at he₁_norm
      linarith
    have hprod : ⟪b i₀, u⟫ * ⟪b i₁, u⟫ = 0 := by
      have hinner : ⟪b i₀, b i₁⟫ = ⟪b i₀, u⟫ * ⟪b i₁, u⟫ := by
        conv_lhs => rw [h0, h1]
        rw [inner_smul_left, inner_smul_right, huu, mul_one]
        simp
      linarith [he_orth, hinner]
    exact mul_ne_zero hc0 hc1 hprod
  have hpick : ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ⟪w, u⟫ = 0 := by
    rcases hne with h0 | h1
    · exact ⟨w₀, h0, hw₀_orth⟩
    · exact ⟨w₁, h1, hw₁_orth⟩
  rcases hpick with ⟨w, hw_ne, hw_orth⟩
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · rw [inner_smul_right, real_inner_comm, hw_orth, mul_zero]

/-- Unit-circle parameterization from an orthonormal pair `{u, v}` always has norm `1`. -/
private lemma norm_cos_smul_add_sin_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    ‖Real.cos θ • u + Real.sin θ • v‖ = 1 := by
  have hsq : ‖Real.cos θ • u + Real.sin θ • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hv, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huv]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • v)]

/-- Chord length on a unit circle spanned by an orthonormal pair `{u, v}`. -/
private lemma norm_cos_sin_sub_cos_sin_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (α β : ℝ) :
    ‖(Real.cos α • u + Real.sin α • v) - (Real.cos β • u + Real.sin β • v)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  have hrew :
      (Real.cos α • u + Real.sin α • v) - (Real.cos β • u + Real.sin β • v) =
        (Real.cos α - Real.cos β) • u + (Real.sin α - Real.sin β) • v := by
    module
  have hsq :
      ‖(Real.cos α • u + Real.sin α • v) - (Real.cos β • u + Real.sin β • v)‖ ^ 2 =
        (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [hrew, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hv, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huv]
    have htrig :
        (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
          2 - 2 * Real.cos (α - β) := by
      have h1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      have h2 : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
      rw [Real.cos_sub]
      linarith [h1, h2]
    have hhalf : Real.sin ((α - β) / 2) ^ 2 = (1 - Real.cos (α - β)) / 2 := by
      rw [Real.sin_sq_eq_half_sub ((α - β) / 2), mul_div_cancel₀ _ two_ne_zero]
      ring
    calc
      (Real.cos α - Real.cos β) ^ 2 +
          2 * ((Real.cos α - Real.cos β) * ((Real.sin α - Real.sin β) * 0)) +
          (Real.sin α - Real.sin β) ^ 2
        = (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 := by ring
      _ = 2 - 2 * Real.cos (α - β) := htrig
      _ = 4 * ((1 - Real.cos (α - β)) / 2) := by ring
      _ = 4 * Real.sin ((α - β) / 2) ^ 2 := by rw [hhalf]
      _ = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
        rw [mul_pow, sq_abs]
        norm_num
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- Points at radii `t₁, t₂ ≥ r₀` along separated unit rays `w₁, w₂` stay separated by at least
`r₀ * c₀`. -/
private lemma dist_ray_ge_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x w₁ w₂ : E} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) {r₀ c₀ t₁ t₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hc₀ : 0 ≤ c₀) (ht₁ : r₀ ≤ t₁) (ht₂ : r₀ ≤ t₂) (hw_sep : c₀ ≤ ‖w₁ - w₂‖) :
    r₀ * c₀ ≤ dist (x + t₁ • w₁) (x + t₂ • w₂) := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub]
  have hinner_w : 2 * ⟪w₁, w₂⟫ = 2 - ‖w₁ - w₂‖ ^ 2 := by
    have hnorm := norm_sub_sq_real w₁ w₂
    rw [hw₁, hw₂, one_pow] at hnorm
    linarith
  have hnorm_sq :
      ‖t₁ • w₁ - t₂ • w₂‖ ^ 2 = (t₁ - t₂) ^ 2 + t₁ * t₂ * ‖w₁ - w₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hw₁, hw₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    have hrew : 2 * (t₁ * (t₂ * ⟪w₁, w₂⟫)) = t₁ * t₂ * (2 * ⟪w₁, w₂⟫) := by ring
    rw [hrew, hinner_w]
    ring
  have hsq_le : (r₀ * c₀) ^ 2 ≤ ‖t₁ • w₁ - t₂ • w₂‖ ^ 2 := by
    rw [hnorm_sq]
    have ht_prod : r₀ ^ 2 ≤ t₁ * t₂ := by
      rw [sq]
      exact mul_le_mul ht₁ ht₂ hr₀ (hr₀.trans ht₁)
    have hwc_sq : c₀ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := pow_le_pow_left₀ hc₀ hw_sep 2
    have hmul : r₀ ^ 2 * c₀ ^ 2 ≤ t₁ * t₂ * ‖w₁ - w₂‖ ^ 2 :=
      mul_le_mul ht_prod hwc_sq (sq_nonneg c₀) (mul_nonneg (hr₀.trans ht₁) (hr₀.trans ht₂))
    have hsq_nonneg : 0 ≤ (t₁ - t₂) ^ 2 := sq_nonneg _
    nlinarith
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-- **Equidistant Configurations in Shortcut Space**: for $n \ge 2$ and any nonempty open subset
$\Omega \subseteq \mathbb{R}^n$ with $\overline{\Omega} \neq \mathbb{R}^n$, for every
$N \in \mathbb{N}$ there exists $\varepsilon_0 > 0$ such that every
$0 < \varepsilon < \varepsilon_0$ admits $N$ points $y : \mathrm{Fin}\,N \to \Omega$ at pairwise
shortcut distance $\varepsilon$. -/
theorem exists_equidistant_shortcutSpace {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_clos : closure Ω ≠ Set.univ) (N : ℕ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ y : Fin N → Ω, ∀ i j : Fin N, i ≠ j →
        dist (ShortcutSpace.ofMem (y i)) (ShortcutSpace.ofMem (y j)) = ε := by
  cases N with
  | zero =>
    exact ⟨1, zero_lt_one, fun ε _ _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩⟩
  | succ k =>
    have hx_ex : ∃ x : EuclideanSpace ℝ (Fin n), x ∉ closure Ω := by
      by_contra h_all
      push Not at h_all
      exact hΩ_clos (Set.eq_univ_iff_forall.mpr h_all)
    obtain ⟨x, hx_ncl⟩ := hx_ex
    have hx_compl : x ∈ Ωᶜ := fun hxΩ ↦ hx_ncl (subset_closure hxΩ)
    have hΩc : Ωᶜ.Nonempty := ⟨x, hx_compl⟩
    obtain ⟨r₀, hr₀_pos, hball_compl⟩ :=
      Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx_ncl
    have hball_sub : Metric.ball x r₀ ⊆ Ωᶜ := fun z hz hzΩ ↦ hball_compl hz (subset_closure hzΩ)
    obtain ⟨y₀, hy₀⟩ := hΩ_ne
    let R : ℝ := dist y₀ x
    have hy₀_not_ball : y₀ ∉ Metric.ball x r₀ := fun hmem ↦ hball_sub hmem hy₀
    have hr₀_le_R : r₀ ≤ R := by
      simpa [R, Metric.mem_ball, not_lt] using hy₀_not_ball
    have hR_pos : 0 < R := hr₀_pos.trans_le hr₀_le_R
    obtain ⟨ρ, hρ_pos, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀
    let u : EuclideanSpace ℝ (Fin n) := R⁻¹ • (y₀ - x)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), ← dist_eq_norm,
        inv_mul_cancel₀ hR_pos.ne']
    have hxy₀ : x + R • u = y₀ := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]
    obtain ⟨v, hv_norm, huv_orth⟩ := exists_unit_orthogonal hn u hu_norm
    let α : ℝ := min 1 (ρ / (2 * R))
    have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
    have hα_le_one : α ≤ 1 := min_le_left _ _
    have hα_le_ρ : α ≤ ρ / (2 * R) := min_le_right _ _
    let θ : Fin (k + 1) → ℝ := fun i ↦ α * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hθ_nonneg : ∀ i, 0 ≤ θ i := fun i ↦ by positivity
    have hθ_lt_α : ∀ i, θ i < α := fun i ↦ by
      dsimp [θ]
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hi_lt : (i.1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
      rw [mul_div_assoc, mul_lt_iff_lt_one_right hα_pos, div_lt_one hk_pos]
      exact hi_lt
    let w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ Real.cos (θ i) • u + Real.sin (θ i) • v
    have hw_norm : ∀ i, ‖w i‖ = 1 := fun i ↦
      norm_cos_smul_add_sin_smul hu_norm hv_norm huv_orth (θ i)
    have hw_mem_Ω : ∀ i, x + R • w i ∈ Ω := by
      intro i
      refine hball_Ω ?_
      rw [Metric.mem_ball]
      have hwu : ‖w i - u‖ ≤ θ i := by
        have hcos0 : Real.cos 0 • u + Real.sin 0 • v = u := by simp
        have heq := norm_cos_sin_sub_cos_sin_eq hu_norm hv_norm huv_orth (θ i) 0
        rw [hcos0, sub_zero] at heq
        rw [heq]
        have hsin : |Real.sin (θ i / 2)| ≤ |θ i / 2| := Real.abs_sin_le_abs
        rw [abs_of_nonneg (div_nonneg (hθ_nonneg i) zero_le_two)] at hsin
        linarith
      have hdist : dist (x + R • w i) y₀ < ρ := by
        calc
          dist (x + R • w i) y₀ = ‖(x + R • w i) - (x + R • u)‖ := by rw [hxy₀, dist_eq_norm]
          _ = ‖R • (w i - u)‖ := by
            congr 1
            module
          _ = R * ‖w i - u‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
          _ ≤ R * θ i := mul_le_mul_of_nonneg_left hwu hR_pos.le
          _ < R * α := mul_lt_mul_of_pos_left (hθ_lt_α i) hR_pos
          _ ≤ R * (ρ / (2 * R)) := mul_le_mul_of_nonneg_left hα_le_ρ hR_pos.le
          _ = ρ / 2 := by field_simp
          _ < ρ := half_lt_self hρ_pos
      exact hdist
    let c₀ : ℝ := (2 / Real.pi) * (α / ((k + 1 : ℕ) : ℝ))
    have hc₀_pos : 0 < c₀ := by positivity
    have hw_sep : ∀ i j : Fin (k + 1), i ≠ j → c₀ ≤ ‖w i - w j‖ := by
      intro i j hij
      have hθi_le : θ i ≤ 1 := (hθ_lt_α i).le.trans hα_le_one
      have hθj_le : θ j ≤ 1 := (hθ_lt_α j).le.trans hα_le_one
      have hdiff_le : |(θ i - θ j) / 2| ≤ Real.pi / 2 := by
        have habs_diff : |θ i - θ j| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hθ_nonneg i, hθ_nonneg j, hθi_le, hθj_le]
        have hpi2 : (1 : ℝ) / 2 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
        calc
          |(θ i - θ j) / 2| = |θ i - θ j| / 2 := by
            rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
          _ ≤ 1 / 2 := by linarith
          _ ≤ Real.pi / 2 := hpi2
      have hjordan : 2 / Real.pi * |(θ i - θ j) / 2| ≤ |Real.sin ((θ i - θ j) / 2)| :=
        Real.mul_abs_le_abs_sin hdiff_le
      have hchord : ‖w i - w j‖ = 2 * |Real.sin ((θ i - θ j) / 2)| :=
        norm_cos_sin_sub_cos_sin_eq hu_norm hv_norm huv_orth (θ i) (θ j)
      have hij_real : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        have hne_int : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun h ↦ hij (Fin.ext (by exact_mod_cast h))
        have h1 : (1 : ℤ) ≤ |(i.1 : ℤ) - (j.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne_int)
        exact_mod_cast h1
      have hθ_sep : α / ((k + 1 : ℕ) : ℝ) ≤ |θ i - θ j| := by
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hfac :
            θ i - θ j = (α / ((k + 1 : ℕ) : ℝ)) * ((i.1 : ℝ) - (j.1 : ℝ)) := by
          dsimp [θ]
          ring
        rw [hfac, abs_mul, abs_of_pos (div_pos hα_pos hk_pos)]
        simpa using mul_le_mul_of_nonneg_left hij_real (div_pos hα_pos hk_pos).le
      calc
        c₀ = 2 / Real.pi * (α / ((k + 1 : ℕ) : ℝ)) := rfl
        _ ≤ 2 / Real.pi * |θ i - θ j| :=
          mul_le_mul_of_nonneg_left hθ_sep (by positivity)
        _ = 2 * (2 / Real.pi * |(θ i - θ j) / 2|) := by
          rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
          ring
        _ ≤ 2 * |Real.sin ((θ i - θ j) / 2)| :=
          mul_le_mul_of_nonneg_left hjordan zero_le_two
        _ = ‖w i - w j‖ := hchord.symm
    let η : ℝ := r₀ * c₀
    have hη_pos : 0 < η := mul_pos hr₀_pos hc₀_pos
    let f : Fin (k + 1) → ℝ → ℝ := fun i t ↦ infDist (x + t • w i) Ωᶜ
    have hf_cont : ∀ i, Continuous (f i) := fun i ↦
      (continuous_infDist_pt Ωᶜ).comp (continuous_const.add (continuous_id.smul continuous_const))
    have hf_zero : ∀ i, f i 0 = 0 := fun i ↦ by
      simp [f, infDist_zero_of_mem hx_compl]
    have hf_R_pos : ∀ i, 0 < f i R := fun i ↦
      (hΩ_open.isClosed_compl.notMem_iff_infDist_pos hΩc).mp (by simp [hw_mem_Ω i])
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ f i R)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf_R_pos i
    refine ⟨min η (2 * m), lt_min hη_pos (by positivity), fun ε hε_pos hε_lt ↦ ?_⟩
    have hε_η : ε < η := hε_lt.trans_le (min_le_left _ _)
    have hε_m : ε / 2 < m := by linarith [hε_lt.trans_le (min_le_right _ _)]
    have ht_ex : ∀ i : Fin (k + 1), ∃ t ∈ Set.Icc 0 R, f i t = ε / 2 := by
      intro i
      have hm_le : m ≤ f i R := Finset.inf'_le _ (Finset.mem_univ i)
      have hmem : ε / 2 ∈ Set.Icc (f i 0) (f i R) := by
        rw [hf_zero i]
        exact ⟨(half_pos hε_pos).le, (hε_m.trans_le hm_le).le⟩
      exact intermediate_value_Icc hR_pos.le (hf_cont i).continuousOn hmem
    classical
    choose t ht_mem ht_eq using ht_ex
    let z : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ x + t i • w i
    have hz_mem_Ω : ∀ i, z i ∈ Ω := by
      intro i
      by_contra hz_not
      have hzero : f i (t i) = 0 := infDist_zero_of_mem hz_not
      linarith [ht_eq i]
    have ht_ge_r₀ : ∀ i, r₀ ≤ t i := by
      intro i
      have hz_not_ball : z i ∉ Metric.ball x r₀ := fun hmem ↦ hball_sub hmem (hz_mem_Ω i)
      have hdist_ge : r₀ ≤ dist (z i) x := by
        simpa [Metric.mem_ball, not_lt] using hz_not_ball
      have hdist_eq : dist (z i) x = t i := by
        dsimp [z]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_mem i).1,
          hw_norm i, mul_one]
      linarith
    refine ⟨fun i ↦ ⟨z i, hz_mem_Ω i⟩, fun i j hij ↦ ?_⟩
    rw [ShortcutSpace.dist_ofMem_ofMem]
    have hinf_i : infDist (z i) Ωᶜ = ε / 2 := ht_eq i
    have hinf_j : infDist (z j) Ωᶜ = ε / 2 := ht_eq j
    have hdist_ge : η ≤ dist (z i) (z j) :=
      dist_ray_ge_of_le (hw_norm i) (hw_norm j) hr₀_pos.le hc₀_pos.le
        (ht_ge_r₀ i) (ht_ge_r₀ j) (hw_sep i j hij)
    rw [hinf_i, hinf_j]
    have hsum : ε / 2 + ε / 2 = ε := by ring
    rw [hsum]
    exact min_eq_right (hε_η.le.trans hdist_ge)

end Equidistant

/-! ### 2. Non-Doubling and Euclidean Non-Embeddability -/

section NonDoublingAndNonEmbed

/-- In any doubling pseudometric space, there exists `N : ℕ` such that no `N` points can be
pairwise equidistant at any positive distance `ε > 0`. -/
theorem not_exists_equidistant_of_isDoubling {X : Type*} [PseudoMetricSpace X] [IsDoubling X] :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ¬ ∃ y : Fin N → X, ∀ i j : Fin N, i ≠ j → dist (y i) (y j) = ε := by
  obtain ⟨M, hM⟩ := isDoubling_iff.mp ‹IsDoubling X›
  refine ⟨M ^ 2 + 1, fun ε hε ⟨y, hy⟩ ↦ ?_⟩
  let i₀ : Fin (M ^ 2 + 1) := ⟨0, Nat.succ_pos _⟩
  obtain ⟨s, hs_card, hs_cov⟩ := hM.exists_finset_cover_pow 2 (y i₀) hε
  have hy_ball : ∀ i : Fin (M ^ 2 + 1), y i ∈ closedBall (y i₀) ε := by
    intro i
    rw [mem_closedBall]
    by_cases hi : i = i₀
    · rw [hi, dist_self]
      exact hε.le
    · rw [hy i i₀ hi]
  have hex : ∀ i : Fin (M ^ 2 + 1), ∃ z ∈ s, y i ∈ closedBall z (ε / 2 ^ 2) := fun i ↦ by
    rcases mem_iUnion₂.mp (hs_cov (hy_ball i)) with ⟨z, hz, hyz⟩
    exact ⟨z, hz, hyz⟩
  classical
  choose φ hφ_mem hφ_ball using hex
  let ψ : Fin (M ^ 2 + 1) → s := fun i ↦ ⟨φ i, hφ_mem i⟩
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    by_contra hne
    have hφeq : φ i = φ j := congrArg Subtype.val hij
    have hi_ball : dist (y i) (φ i) ≤ ε / 2 ^ 2 := mem_closedBall.mp (hφ_ball i)
    have hj_ball : dist (y j) (φ i) ≤ ε / 2 ^ 2 := by
      rw [hφeq]
      exact mem_closedBall.mp (hφ_ball j)
    have htri : dist (y i) (y j) ≤ dist (y i) (φ i) + dist (y j) (φ i) :=
      dist_triangle_right (y i) (y j) (φ i)
    rw [hy i j hne] at htri
    linarith
  have hcard : Fintype.card (Fin (M ^ 2 + 1)) ≤ Fintype.card s :=
    Fintype.card_le_of_injective ψ hψ_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- **Non-Doubling of the Shortcut Space**: for $n \ge 2$ and any nonempty open subset
$\Omega \subseteq \mathbb{R}^n$ with $\overline{\Omega} \neq \mathbb{R}^n$, `ShortcutSpace Ω` is
not a doubling metric space. -/
theorem not_isDoubling_shortcutSpace {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_clos : closure Ω ≠ Set.univ) :
    ¬ IsDoubling (ShortcutSpace Ω) := by
  intro hDoub
  obtain ⟨N, hN⟩ := not_exists_equidistant_of_isDoubling (X := ShortcutSpace Ω)
  obtain ⟨ε₀, hε₀, hε⟩ := exists_equidistant_shortcutSpace hn hΩ_ne hΩ_open hΩ_clos N
  obtain ⟨y, hy⟩ := hε (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  exact hN (ε₀ / 2) (half_pos hε₀) ⟨fun i ↦ ShortcutSpace.ofMem (y i), hy⟩

/-- **Non-Embeddability into Euclidean Space** (scale-invariant distortion form): for $n \ge 2$ and
any nonempty open subset $\Omega \subseteq \mathbb{R}^n$ with $\overline{\Omega} \neq \mathbb{R}^n$,
`ShortcutSpace Ω` admits no map with finite bi-Lipschitz distortion into any Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
theorem not_exists_isBiLipschitzDistortion_euclidean_shortcutSpace {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_clos : closure Ω ≠ Set.univ) (d : ℕ) (D : ℝ) :
    ¬ ∃ f : ShortcutSpace Ω → EuclideanSpace ℝ (Fin d), IsBiLipschitzDistortion D f := by
  rintro ⟨f, hf⟩
  exact not_isDoubling_shortcutSpace hn hΩ_ne hΩ_open hΩ_clos hf.isDoubling

/-- **Non-Embeddability into Euclidean Space** (`BiLipschitzWith` form): for $n \ge 2$ and any
nonempty open subset $\Omega \subseteq \mathbb{R}^n$ with $\overline{\Omega} \neq \mathbb{R}^n$,
`ShortcutSpace Ω` admits no `(K₁, K₂)`-bi-Lipschitz map into any Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
theorem not_exists_biLipschitzWith_euclidean_shortcutSpace {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_clos : closure Ω ≠ Set.univ) (d : ℕ) :
    ¬ ∃ (K₁ K₂ : ℝ≥0) (f : ShortcutSpace Ω → EuclideanSpace ℝ (Fin d)),
      BiLipschitzWith K₁ K₂ f := by
  rintro ⟨K₁, K₂, f, hf⟩
  exact not_exists_isBiLipschitzDistortion_euclidean_shortcutSpace hn hΩ_ne hΩ_open hΩ_clos d
    ((K₁ * K₂ : ℝ≥0) : ℝ) ⟨f, hf.isBiLipschitzDistortion⟩

end NonDoublingAndNonEmbed

/-! ### 3. Sharpness Witnesses -/

section Sharpness

/-- Sharpness of `closure Ω ≠ Set.univ`: for every `n : ℕ`, the shortcut space of punctured
Euclidean space `ℝ^n \ {0}` is isometric to `ℝ^n` (`Metric.ShortcutSpace.puncturedEuclideanEquiv`)
and hence is a doubling metric space. -/
theorem isDoubling_shortcutSpace_punctured (n : ℕ) :
    IsDoubling (ShortcutSpace (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ)) :=
  ((ShortcutSpace.puncturedEuclideanEquiv n).isometry.isBiLipschitzDistortion).isDoubling

/-- In dimension `n ≥ 1`, the punctured Euclidean space `({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ`
has closure equal to `Set.univ`, showing why the hypothesis `closure Ω ≠ Set.univ` is sharp. -/
theorem closure_compl_singleton_zero_euclidean {n : ℕ} (hn : 1 ≤ n) :
    closure (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = Set.univ := by
  rw [eq_univ_iff_forall]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
    refine ⟨(ε / 2) • e₀, ?_, ?_⟩
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro hzero
      have hnorm : ‖(ε / 2) • e₀‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, he₀, mul_one] at hnorm
      linarith
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le, he₀, mul_one]
      exact half_lt_self hε
  · exact subset_closure hz

/-- Consequently, the equidistant-configuration property fails for the shortcut space of punctured
Euclidean space `({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ` in every dimension `n : ℕ`. -/
theorem not_exists_equidistant_shortcutSpace_punctured (n : ℕ) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ¬ ∃ y : Fin N → (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ : Set _),
        ∀ i j : Fin N, i ≠ j →
          dist (ShortcutSpace.ofMem (y i)) (ShortcutSpace.ofMem (y j)) = ε := by
  have hDoub := isDoubling_shortcutSpace_punctured n
  obtain ⟨N, hN⟩ :=
    not_exists_equidistant_of_isDoubling
      (X := ShortcutSpace (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ))
  exact ⟨N, fun ε hε ⟨y, hy⟩ ↦ hN ε hε ⟨fun i ↦ ShortcutSpace.ofMem (y i), hy⟩⟩

/-- Every point `(Real.cos θ, Real.sin θ)` lies on the Euclidean unit circle in `ℝ²`. -/
private lemma circlePt_mem_sphere (θ : ℝ) :
    !₂[Real.cos θ, Real.sin θ] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Helper angle parameter in `(-1, 1]` on `ShortcutSpace (Set.Ioo (-1 : ℝ) 1)`. -/
private def shortcutIooParam (p : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) : ℝ :=
  p.elim 1 Subtype.val

private lemma shortcutIooParam_mem_Ioc (p : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :
    shortcutIooParam p ∈ Set.Ioc (-1 : ℝ) 1 := by
  cases p with
  | boundary => simp [shortcutIooParam]
  | ofMem x =>
    simpa [shortcutIooParam] using ⟨x.2.1, x.2.2.le⟩

/-- Exact circular-arc formula for the shortcut metric on `Set.Ioo (-1 : ℝ) 1`. -/
private lemma shortcutIoo_dist_eq (p q : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :
    dist p q =
      min |shortcutIooParam p - shortcutIooParam q|
        (2 - |shortcutIooParam p - shortcutIooParam q|) := by
  cases p with
  | boundary =>
    cases q with
    | boundary =>
      simp [shortcutIooParam]
    | ofMem y =>
      have hy : y.1 ∈ Set.Ioo (-1 : ℝ) 1 := y.2
      rw [ShortcutSpace.dist_boundary_ofMem, infDist_Ioo_neg_one_one_compl hy]
      simp only [shortcutIooParam, ShortcutSpace.elim_boundary, ShortcutSpace.elim_ofMem]
      have h1y : 0 ≤ 1 - y.1 := by linarith [hy.2]
      rw [abs_of_nonneg h1y]
      have h2 : 2 - (1 - y.1) = 1 + y.1 := by ring
      rw [h2]
      rcases le_total y.1 0 with hy0 | hy0
      · rw [abs_of_nonpos hy0, min_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg hy0, min_eq_left (by linarith)]
  | ofMem x =>
    cases q with
    | boundary =>
      have hx : x.1 ∈ Set.Ioo (-1 : ℝ) 1 := x.2
      rw [ShortcutSpace.dist_ofMem_boundary, infDist_Ioo_neg_one_one_compl hx]
      simp only [shortcutIooParam, ShortcutSpace.elim_boundary, ShortcutSpace.elim_ofMem]
      have hx1 : x.1 - 1 ≤ 0 := by linarith [hx.2]
      rw [abs_of_nonpos hx1]
      have h1 : -(x.1 - 1) = 1 - x.1 := by ring
      have h2 : 2 - (1 - x.1) = 1 + x.1 := by ring
      rw [h1, h2]
      rcases le_total x.1 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0, min_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg hx0, min_eq_left (by linarith)]
    | ofMem y =>
      have hx : x.1 ∈ Set.Ioo (-1 : ℝ) 1 := x.2
      have hy : y.1 ∈ Set.Ioo (-1 : ℝ) 1 := y.2
      rw [ShortcutSpace.dist_ofMem_ofMem, infDist_Ioo_neg_one_one_compl hx,
        infDist_Ioo_neg_one_one_compl hy, Real.dist_eq]
      simp only [shortcutIooParam, ShortcutSpace.elim_ofMem]
      rcases le_total x.1 0 with hx0 | hx0 <;> rcases le_total y.1 0 with hy0 | hy0
      · rw [abs_of_nonpos hx0, abs_of_nonpos hy0]
        have hlt1 : |x.1 - y.1| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hx.1, hy.1, hx0, hy0]
        have hle2 : |x.1 - y.1| ≤ 1 - -x.1 + (1 - -y.1) := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hy.1]
        rw [min_eq_left hle2, min_eq_left (by linarith)]
      · rw [abs_of_nonpos hx0, abs_of_nonneg hy0, abs_of_nonpos (by linarith)]
        have h1 : -(x.1 - y.1) = y.1 - x.1 := by ring
        have h2 : 1 - -x.1 + (1 - y.1) = 2 - (y.1 - x.1) := by ring
        rw [h1, h2]
      · rw [abs_of_nonneg hx0, abs_of_nonpos hy0, abs_of_nonneg (by linarith)]
        have h2 : 1 - x.1 + (1 - -y.1) = 2 - (x.1 - y.1) := by ring
        rw [h2]
      · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
        have hlt1 : |x.1 - y.1| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hx.2, hy.2, hx0, hy0]
        have hle2 : |x.1 - y.1| ≤ 1 - x.1 + (1 - y.1) := by
          rw [abs_le]
          constructor <;> linarith [hx.2, hy.2]
        rw [min_eq_left hle2, min_eq_left (by linarith)]

private lemma shortcutIoo_dist_le_one (p q : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :
    dist p q ≤ 1 := by
  rw [shortcutIoo_dist_eq]
  rcases le_total |shortcutIooParam p - shortcutIooParam q| 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- Canonical bijection between `ShortcutSpace (Set.Ioo (-1 : ℝ) 1)` and the Euclidean unit
circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, mapping `ofMem x` to
`(cos (π * x), sin (π * x))` and `boundary` to `(-1, 0)`. -/
noncomputable def shortcutIooCircleEquiv :
    ShortcutSpace (Set.Ioo (-1 : ℝ) 1) ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun p :=
    ⟨!₂[Real.cos (Real.pi * p.elim 1 Subtype.val),
        Real.sin (Real.pi * p.elim 1 Subtype.val)], by
      rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
  invFun w :=
    let z : ℂ := ⟨w.1 0, w.1 1⟩
    let t : ℝ := Complex.arg z / Real.pi
    if ht : t = 1 then ShortcutSpace.boundary
    else
      ShortcutSpace.ofMem ⟨t, by
        have harg := Complex.arg_mem_Ioc z
        refine ⟨?_, ?_⟩
        · exact (lt_div_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using harg.1)
        · exact lt_of_le_of_ne ((div_le_iff₀ Real.pi_pos).mpr (by simpa using harg.2)) ht⟩
  left_inv p := by
    cases p with
    | boundary =>
      have harg_neg_one : Complex.arg ({ re := -1, im := 0 } : ℂ) = Real.pi := by
        have hneg : ({ re := -1, im := 0 } : ℂ) = -1 := by
          apply Complex.ext_iff.mpr
          simp
        rw [hneg, Complex.arg_neg_one]
      dsimp
      simp [Real.cos_pi, Real.sin_pi, harg_neg_one, Real.pi_ne_zero]
    | ofMem x =>
      have hx : Real.pi * x.1 ∈ Set.Ioc (-Real.pi) Real.pi := by
        refine ⟨?_, ?_⟩
        · nlinarith [Real.pi_pos, x.2.1]
        · nlinarith [Real.pi_pos, x.2.2]
      have hz_eq :
          (⟨Real.cos (Real.pi * x.1), Real.sin (Real.pi * x.1)⟩ : ℂ) =
            Complex.cos ↑(Real.pi * x.1) + Complex.sin ↑(Real.pi * x.1) * Complex.I := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        constructor <;> ring
      have harg :
          Complex.arg (⟨Real.cos (Real.pi * x.1), Real.sin (Real.pi * x.1)⟩ : ℂ) =
            Real.pi * x.1 := by
        rw [hz_eq]
        exact Complex.arg_cos_add_sin_mul_I hx
      have ht_ne : x.1 ≠ 1 := x.2.2.ne
      dsimp
      change (let z : ℂ := ⟨Real.cos (Real.pi * x.1), Real.sin (Real.pi * x.1)⟩
        if ht : Complex.arg z / Real.pi = 1 then ShortcutSpace.boundary
        else ShortcutSpace.ofMem ⟨Complex.arg z / Real.pi, _⟩) = ShortcutSpace.ofMem x
      have hdiv : Complex.arg (⟨Real.cos (Real.pi * x.1), Real.sin (Real.pi * x.1)⟩ : ℂ) /
          Real.pi = x.1 := by
        rw [harg, mul_div_cancel_left₀ _ Real.pi_ne_zero]
      rw [dite_eq_right_of_eq_false (eq_false (by rw [hdiv]; exact ht_ne))]
      exact congrArg ShortcutSpace.ofMem (Subtype.ext hdiv)
  right_inv w := by
    let z : ℂ := ⟨w.1 0, w.1 1⟩
    have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 := by
      have hnorm_sq : ‖(w : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp w.2, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm_sq
      exact hnorm_sq
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change √(w.1 0 ^ 2 + w.1 1 ^ 2) = 1
      rw [hw_sq, Real.sqrt_one]
    have hcos : Real.cos (Complex.arg z) = w.1 0 := by
      have hc := Complex.norm_mul_cos_arg z
      rw [hz_norm, one_mul] at hc
      exact hc
    have hsin : Real.sin (Complex.arg z) = w.1 1 := by
      have hs := Complex.norm_mul_sin_arg z
      rw [hz_norm, one_mul] at hs
      exact hs
    dsimp
    by_cases ht : Complex.arg z / Real.pi = 1
    · have harg : Complex.arg z = Real.pi := by
        rwa [div_eq_one_iff_eq Real.pi_ne_zero] at ht
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i
      · simpa [harg] using hcos
      · simpa [harg] using hsin
    · rw [dite_eq_right_of_eq_false (eq_false ht)]
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i
      · simpa [mul_div_cancel₀ _ Real.pi_ne_zero] using hcos
      · simpa [mul_div_cancel₀ _ Real.pi_ne_zero] using hsin

/-- Evaluational formula for `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv`. -/
theorem shortcutIooCircleEquiv_apply (p : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :
    (shortcutIooCircleEquiv p : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (Real.pi * p.elim 1 Subtype.val),
        Real.sin (Real.pi * p.elim 1 Subtype.val)] :=
  rfl

@[simp, grind =]
theorem shortcutIooCircleEquiv_ofMem (x : Set.Ioo (-1 : ℝ) 1) :
    (shortcutIooCircleEquiv (ShortcutSpace.ofMem x) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (Real.pi * x.1), Real.sin (Real.pi * x.1)] :=
  rfl

@[simp, grind =]
theorem shortcutIooCircleEquiv_boundary :
    (shortcutIooCircleEquiv ShortcutSpace.boundary : EuclideanSpace ℝ (Fin 2)) = !₂[-1, 0] := by
  rw [shortcutIooCircleEquiv_apply]
  simp [Real.cos_pi, Real.sin_pi]

/-- Exact chord-length formula for `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv`. -/
theorem dist_shortcutIooCircleEquiv_eq (p q : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :
    dist (shortcutIooCircleEquiv p) (shortcutIooCircleEquiv q) =
      2 * Real.sin (Real.pi * dist p q / 2) := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_two]
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_two]
  have huv : ⟪u, v⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp [u, v, Fin.sum_univ_two]
  have hpt : ∀ θ : ℝ, !₂[Real.cos θ, Real.sin θ] = Real.cos θ • u + Real.sin θ • v := by
    intro θ
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [u, v]
  let a : ℝ := shortcutIooParam p
  let b : ℝ := shortcutIooParam q
  have hdist_sub :
      dist (shortcutIooCircleEquiv p) (shortcutIooCircleEquiv q) =
        2 * |Real.sin ((Real.pi * a - Real.pi * b) / 2)| := by
    change
      dist !₂[Real.cos (Real.pi * a), Real.sin (Real.pi * a)]
          !₂[Real.cos (Real.pi * b), Real.sin (Real.pi * b)] = _
    rw [dist_eq_norm, hpt (Real.pi * a), hpt (Real.pi * b)]
    exact norm_cos_sin_sub_cos_sin_eq hu hv huv (Real.pi * a) (Real.pi * b)
  rw [hdist_sub, shortcutIoo_dist_eq]
  change 2 * |Real.sin ((Real.pi * a - Real.pi * b) / 2)| =
    2 * Real.sin (Real.pi * min |a - b| (2 - |a - b|) / 2)
  congr 1
  have hab_le_two : |a - b| ≤ 2 := by
    have ha := shortcutIooParam_mem_Ioc p
    have hb := shortcutIooParam_mem_Ioc q
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hsin_abs_arg :
      |Real.sin ((Real.pi * a - Real.pi * b) / 2)| =
        |Real.sin (Real.pi * |a - b| / 2)| := by
    have hfac : (Real.pi * a - Real.pi * b) / 2 = Real.pi * (a - b) / 2 := by ring
    rw [hfac]
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, neg_div, Real.sin_neg, abs_neg]
  rw [hsin_abs_arg]
  rcases le_total |a - b| 1 with h1 | h1
  · rw [min_eq_left (by linarith)]
    have hnonneg : 0 ≤ Real.sin (Real.pi * |a - b| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, h1])
    exact abs_of_nonneg hnonneg
  · rw [min_eq_right (by linarith)]
    have hpi_sub :
        Real.pi * |a - b| / 2 = Real.pi - Real.pi * (2 - |a - b|) / 2 := by
      ring
    rw [hpi_sub, Real.sin_pi_sub]
    have hnonneg : 0 ≤ Real.sin (Real.pi * (2 - |a - b|) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hab_le_two])
        (by nlinarith [Real.pi_pos, h1])
    exact abs_of_nonneg hnonneg

/-- Sharp two-sided distance bounds for `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv`. -/
private lemma dist_shortcutIooCircleEquiv_bounds (p q : ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :
    2 * dist p q ≤ dist (shortcutIooCircleEquiv p) (shortcutIooCircleEquiv q) ∧
      dist (shortcutIooCircleEquiv p) (shortcutIooCircleEquiv q) ≤ Real.pi * dist p q := by
  rw [dist_shortcutIooCircleEquiv_eq]
  have hd0 : 0 ≤ dist p q := dist_nonneg
  have hd1 : dist p q ≤ 1 := shortcutIoo_dist_le_one p q
  have hlo : dist p q ≤ Real.sin (Real.pi / 2 * dist p q) := Real.le_sin_mul hd0 hd1
  have hhi : Real.sin (Real.pi * dist p q / 2) ≤ Real.pi * dist p q / 2 :=
    Real.sin_le (by positivity)
  have hrew : Real.pi * dist p q / 2 = Real.pi / 2 * dist p q := by ring
  rw [hrew] at hhi ⊢
  exact ⟨by linarith, by linarith⟩

/-- `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv` has bi-Lipschitz distortion at most
`Real.pi / 2`. -/
theorem isBiLipschitzDistortion_shortcutIooCircleEquiv :
    IsBiLipschitzDistortion (Real.pi / 2) shortcutIooCircleEquiv := by
  refine ⟨2, zero_lt_two, fun p q ↦ ?_⟩
  have hrew : Real.pi / 2 * 2 = Real.pi := by ring
  rw [hrew]
  exact dist_shortcutIooCircleEquiv_bounds p q

/-- `Papers.«arxiv-2212.01280».shortcutIooCircleEquiv` is
`(2⁻¹, Real.toNNReal Real.pi)`-bi-Lipschitz. -/
theorem biLipschitzWith_shortcutIooCircleEquiv :
    BiLipschitzWith (2⁻¹) (Real.toNNReal Real.pi) shortcutIooCircleEquiv := by
  refine biLipschitzWith_iff_dist.mpr fun p q ↦ ?_
  obtain ⟨hlo, hhi⟩ := dist_shortcutIooCircleEquiv_bounds p q
  rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.coe_toNNReal _ Real.pi_nonneg]
  exact ⟨by linarith, hhi⟩

/-- Explicit bi-Lipschitz embedding of `ShortcutSpace (Set.Ioo (-1 : ℝ) 1)` into `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`). -/
theorem exists_biLipschitz_euclidean_shortcutSpace_Ioo :
    ∃ f : ShortcutSpace (Set.Ioo (-1 : ℝ) 1) → EuclideanSpace ℝ (Fin 2),
      IsBiLipschitzDistortion (Real.pi / 2) f ∧
        BiLipschitzWith (2⁻¹) (Real.toNNReal Real.pi) f := by
  let f : ShortcutSpace (Set.Ioo (-1 : ℝ) 1) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (shortcutIooCircleEquiv p : EuclideanSpace ℝ (Fin 2))
  refine ⟨f, ?_, ?_⟩
  · have hcomp :=
      isometry_subtype_coe.isBiLipschitzDistortion.comp
        isBiLipschitzDistortion_shortcutIooCircleEquiv
    rw [mul_one] at hcomp
    exact hcomp
  · have hcomp :=
      (isometry_subtype_coe
        (s := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).biLipschitzWith.comp
        biLipschitzWith_shortcutIooCircleEquiv
    rw [mul_one, one_mul] at hcomp
    exact hcomp

/-- Sharpness of `2 ≤ n`: for $\Omega = (-1, 1) \subset \mathbb{R}$, `ShortcutSpace Ω` is a
doubling metric space. -/
theorem isDoubling_shortcutSpace_Ioo :
    IsDoubling (ShortcutSpace (Set.Ioo (-1 : ℝ) 1)) :=
  isBiLipschitzDistortion_shortcutIooCircleEquiv.isDoubling

/-- Consequently, the equidistant-configuration property fails for
`ShortcutSpace (Set.Ioo (-1 : ℝ) 1)`. -/
theorem not_exists_equidistant_shortcutSpace_Ioo :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ¬ ∃ y : Fin N → Set.Ioo (-1 : ℝ) 1,
        ∀ i j : Fin N, i ≠ j →
          dist (ShortcutSpace.ofMem (y i)) (ShortcutSpace.ofMem (y j)) = ε := by
  have hDoub := isDoubling_shortcutSpace_Ioo
  obtain ⟨N, hN⟩ :=
    not_exists_equidistant_of_isDoubling (X := ShortcutSpace (Set.Ioo (-1 : ℝ) 1))
  exact ⟨N, fun ε hε ⟨y, hy⟩ ↦ hN ε hε ⟨fun i ↦ ShortcutSpace.ofMem (y i), hy⟩⟩

end Sharpness

end Papers.arxiv_2212_01280

end
