module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.DistanceAndGrowth
public import Papers.arxiv_2201_07222.RadialSubgradient

/-!
# Perspective Subgradient Bounds and Reparametrization Inequalities

This module formalizes velocity-shift triangle compatibility for distance-like functions, the
subgradient boundedness estimates on well-inside low-velocity subsets and high-velocity cones,
quantitative high-speed and low-speed reparametrization estimates, and sharpness counterexamples
from Section 4.1, Section 4.3, and Section 6 of Carlo Mariconda, *Avoidance of the Lavrentiev gap
for one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».HasVelTriangleOn`,
  `Papers.«arxiv-2201.07222».hasVelTriangleOn_euclidDistLike`,
  `Papers.«arxiv-2201.07222».hasVelTriangleOn_velDistLike`,
  `Papers.«arxiv-2201.07222».setDistLike_add_vel_ge`,
  `Papers.«arxiv-2201.07222».mem_effectiveDom_of_pos_setDistLike`,
  `Papers.«arxiv-2201.07222».wellInside_shift_mem_and_dist`:
  velocity-shift triangle compatibility for distance-like functions and stability of separation
  from `ambientDomCompl`.
* `Papers.«arxiv-2201.07222».abs_mem_perspectiveSubdiff_le_of_wellInside`,
  `Papers.«arxiv-2201.07222».bddOn_perspectiveSubdiff_of_isWellInsideDom`,
  `Papers.«arxiv-2201.07222».bddBelow_perspectiveSubdiff_of_wellInside`,
  `Papers.«arxiv-2201.07222».le_three_mul_of_mem_perspectiveSubdiff`,
  `Papers.«arxiv-2201.07222».bddAbove_perspectiveSubdiff_of_norm_ge`,
  `Papers.«arxiv-2201.07222».highSpeed_lagrangian_mul_le`,
  `Papers.«arxiv-2201.07222».lowSpeed_lagrangian_mul_le_of_wellInside`:
  subgradient bounds on well-inside low-velocity subsets and high-velocity cones together with
  quantitative high-speed and low-speed reparametrization inequalities.
* `Papers.«arxiv-2201.07222».exists_counterexample_printed_lemma_M`,
  `Papers.«arxiv-2201.07222».exists_counterexample_lemma_M_without_velTriangle`:
  counterexamples showing the necessity of `0 < lam₁ < lam` and `HasVelTriangleOn` in the
  low-velocity perspective subgradient bound.

## Source correspondence

* Section 4.1 (`\label{lemma:M}`, `\eqref{tag:MMinf}`, `\eqref{tag:MMsup}`,
  `\eqref{tag:allconvM}`–`\eqref{tag:qigiug2}`) & Section 6 (`\eqref{tag:MMinfREM}`):
  `HasVelTriangleOn`, `hasVelTriangleOn_euclidDistLike`, `hasVelTriangleOn_velDistLike`,
  `setDistLike_add_vel_ge`, `abs_mem_perspectiveSubdiff_le_of_wellInside`,
  `bddOn_perspectiveSubdiff_of_isWellInsideDom`, `bddBelow_perspectiveSubdiff_of_wellInside`,
  `le_three_mul_of_mem_perspectiveSubdiff`, `bddAbove_perspectiveSubdiff_of_norm_ge`,
  `exists_counterexample_printed_lemma_M`,
  `exists_counterexample_lemma_M_without_velTriangle`.
* Section 4.3 (`\eqref{tag:LC}`, `\eqref{tag:Lestim45}`):
  `highSpeed_lagrangian_mul_le`, `lowSpeed_lagrangian_mul_le_of_wellInside`.

## Formalization notes

In Section 4.1 (`\label{lemma:M}` i)–ii), `\eqref{tag:MMinf}`) and Section 6
(`\eqref{tag:MMinfREM}`), assuming `Λ` is bounded on well-inside subsets of `[t, T] × K × B_λ`
does not keep the perturbed velocity `(1 + δ) • v` inside `B_λ` as `‖v‖ → λ⁻`, and an arbitrary
distance-like function need not satisfy the velocity-shift triangle inequality invoked in the
proof when `ambientDomCompl` is nonempty:

* Even for `d = euclidDistLike` and a real-valued autonomous convex Lagrangian on `[0, 1]`
  bounded on `[0, 1] × K × B_1` and vanishing on `[0, 1] × K × B_{1/2}`, perspective subgradients
  on `{‖v‖ < 1}` can fail to be bounded below (`exists_counterexample_printed_lemma_M`).
  Restricting to any strictly smaller radius `0 < lam₁ < lam` keeps `(1 ± δ) • v` inside
  `B_{lam}` and restores the uniform bound (`abs_mem_perspectiveSubdiff_le_of_wellInside`,
  `bddBelow_perspectiveSubdiff_of_wellInside`).
* When `ambientDomCompl` is nonempty, `IsDistanceLikeOn` alone does not prevent `setDistLike`
  from jumping across distinct state fibers under velocity perturbations, as shown in
  `exists_counterexample_lemma_M_without_velTriangle`. Adding `HasVelTriangleOn` (satisfied by
  both `euclidDistLike` and `velDistLike`) ensures that small velocity shifts of `ρ`-well-inside
  points stay `(ρ / 2)`-well-inside `effectiveDom`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Velocity-Shift Triangle Compatibility and Subgradient Bounds -/

section SubgradientBounds

/-- Velocity-shift triangle compatibility for `d` on `[t, T] × ℝⁿ × ℝⁿ`: shifting the velocity
coordinate at fixed `(s, z)` with `s ∈ [t, T]` changes `d((s, z, ·), ω')` by at most the
Euclidean velocity increment `‖v₂ - v₁‖`. -/
def HasVelTriangleOn (t T : ℝ) {n : ℕ}
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) : Prop :=
  ∀ s ∈ Icc t T, ∀ z v₁ v₂ : EuclideanSpace ℝ (Fin n), ∀ ω', ω'.1 ∈ Icc t T →
    d (s, z, v₁) ω' ≤ ENNReal.ofReal ‖v₂ - v₁‖ + d (s, z, v₂) ω'

theorem hasVelTriangleOn_def (t T : ℝ) {n : ℕ}
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) :
    HasVelTriangleOn t T d =
      (∀ s ∈ Icc t T, ∀ z v₁ v₂ : EuclideanSpace ℝ (Fin n), ∀ ω', ω'.1 ∈ Icc t T →
        d (s, z, v₁) ω' ≤ ENNReal.ofReal ‖v₂ - v₁‖ + d (s, z, v₂) ω') := by
  rfl

@[simp, grind =]
theorem hasVelTriangleOn_iff {t T : ℝ} {n : ℕ}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} :
    HasVelTriangleOn t T d ↔
      ∀ s ∈ Icc t T, ∀ z v₁ v₂ : EuclideanSpace ℝ (Fin n), ∀ ω', ω'.1 ∈ Icc t T →
        d (s, z, v₁) ω' ≤ ENNReal.ofReal ‖v₂ - v₁‖ + d (s, z, v₂) ω' := by
  rfl

/-- `euclidDistLike` satisfies `HasVelTriangleOn` on `[t, T] × ℝⁿ × ℝⁿ`. -/
theorem hasVelTriangleOn_euclidDistLike {t T : ℝ} {n : ℕ} :
    HasVelTriangleOn t T (euclidDistLike (n := n)) := by
  rw [hasVelTriangleOn_iff]
  intro s _ z v₁ v₂ ω' _
  simp only [euclidDistLike_apply]
  set A : ℝ := (ω'.1 - s) ^ 2 + ‖ω'.2.1 - z‖ ^ 2
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  set b : ℝ := ‖v₂ - v₁‖
  set c : ℝ := ‖ω'.2.2 - v₂‖
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  rw [← ENNReal.ofReal_add hb (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri_v : ‖ω'.2.2 - v₁‖ ≤ c + b := by
    calc
      ‖ω'.2.2 - v₁‖ = ‖(ω'.2.2 - v₂) + (v₂ - v₁)‖ := by abel_nf
      _ ≤ ‖ω'.2.2 - v₂‖ + ‖v₂ - v₁‖ := norm_add_le _ _
  have hsq_v : ‖ω'.2.2 - v₁‖ ^ 2 ≤ (c + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri_v 2
  have hc_le_sqrt : c ≤ Real.sqrt (A + c ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hb (Real.sqrt_nonneg _), ?_⟩
  calc
    A + ‖ω'.2.2 - v₁‖ ^ 2 ≤ A + (c + b) ^ 2 := by linarith
    _ = b ^ 2 + 2 * b * c + (A + c ^ 2) := by ring
    _ ≤ b ^ 2 + 2 * b * Real.sqrt (A + c ^ 2) + (Real.sqrt (A + c ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
    _ = (b + Real.sqrt (A + c ^ 2)) ^ 2 := by ring

/-- `velDistLike` satisfies `HasVelTriangleOn` on `[t, T] × ℝⁿ × ℝⁿ`. -/
theorem hasVelTriangleOn_velDistLike {t T : ℝ} {n : ℕ} :
    HasVelTriangleOn t T (velDistLike (n := n)) := by
  rw [hasVelTriangleOn_iff]
  intro s _ z v₁ v₂ ω' _
  by_cases hsame : s = ω'.1 ∧ z = ω'.2.1
  · rcases hsame with ⟨hs1, hz1⟩
    simp only [velDistLike_apply, hs1, hz1, and_self, ↓reduceIte]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖ω'.2.2 - v₁‖ = ‖(v₂ - v₁) + (ω'.2.2 - v₂)‖ := by abel_nf
      _ ≤ ‖v₂ - v₁‖ + ‖ω'.2.2 - v₂‖ := norm_add_le _ _
  · simp [velDistLike_apply, hsame]

/-- Under `HasVelTriangleOn t T d`, for `s ∈ [t, T]`, shifting the velocity from `v` to `w`
satisfies `setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤
ENNReal.ofReal ‖w - v‖ + setDistLike d (s, z, w) (ambientDomCompl t T Λ)`. -/
theorem setDistLike_add_vel_ge {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {s : ℝ} {z v w : EuclideanSpace ℝ (Fin n)}
    (hd : HasVelTriangleOn t T d) (hs : s ∈ Icc t T) :
    setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤
      ENNReal.ofReal ‖w - v‖ + setDistLike d (s, z, w) (ambientDomCompl t T Λ) := by
  set c : ℝ≥0∞ := ENNReal.ofReal ‖w - v‖
  have hsub : setDistLike d (s, z, v) (ambientDomCompl t T Λ) - c ≤
      setDistLike d (s, z, w) (ambientDomCompl t T Λ) := by
    rw [setDistLike_apply d (s, z, w)]
    refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨ω', hω', rfl⟩
    have htri := hasVelTriangleOn_iff.mp hd s hs z v w ω' (mem_ambientDomCompl_iff.mp hω').1
    have hle : setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤ c + d (s, z, w) ω' := by
      rw [setDistLike_apply]
      exact (sInf_le (mem_image_of_mem (d (s, z, v)) hω')).trans htri
    exact tsub_le_iff_left.mpr hle
  calc
    setDistLike d (s, z, v) (ambientDomCompl t T Λ)
      ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) - c + c := le_tsub_add
    _ ≤ setDistLike d (s, z, w) (ambientDomCompl t T Λ) + c := by gcongr
    _ = c + setDistLike d (s, z, w) (ambientDomCompl t T Λ) := add_comm _ _

/-- Any triple `ω` with `ω.1 ∈ [t, T]` and strictly positive `d`-distance to
`ambientDomCompl t T Λ` (for a distance-like function `d`) belongs to `effectiveDom t T Λ`. -/
theorem mem_effectiveDom_of_pos_setDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hd : IsDistanceLikeOn t T d) (hs : ω.1 ∈ Icc t T)
    (hpos : 0 < setDistLike d ω (ambientDomCompl t T Λ)) :
    ω ∈ effectiveDom t T Λ := by
  rw [mem_effectiveDom_iff]
  refine ⟨hs, ?_⟩
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  have hcompl : ω ∈ ambientDomCompl t T Λ := mem_ambientDomCompl_iff.mpr ⟨hs, hnot⟩
  have hle : setDistLike d ω (ambientDomCompl t T Λ) ≤ d ω ω := by
    rw [setDistLike_apply]
    exact sInf_le (mem_image_of_mem (d ω) hcompl)
  rcases ω with ⟨s, z, v⟩
  have hzero : d (s, z, v) (s, z, v) = 0 := by
    rw [(isDistanceLikeOn_iff.mp hd).2 s hs z v v, sub_self, norm_zero, ENNReal.ofReal_zero]
  exact lt_irrefl (0 : ℝ≥0∞) (hpos.trans_le (hle.trans_eq hzero))

/-- Shifting a `ρ`-well-inside velocity `v` by at most `ρ / 2` under `IsDistanceLikeOn` and
`HasVelTriangleOn` keeps `(s, z, w)` in `effectiveDom t T Λ` and `(ρ / 2)`-well-inside. -/
theorem wellInside_shift_mem_and_dist {t T ρ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {s : ℝ} {z v w : EuclideanSpace ℝ (Fin n)}
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hρ : 0 < ρ) (hs : s ∈ Icc t T)
    (hv_dist : ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ))
    (hnorm : ‖w - v‖ ≤ ρ / 2) :
    (s, z, w) ∈ effectiveDom t T Λ ∧
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d (s, z, w) (ambientDomCompl t T Λ) := by
  have hhalf_pos : 0 < ρ / 2 := half_pos hρ
  have hsum : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) ≤
      ENNReal.ofReal (ρ / 2) + setDistLike d (s, z, w) (ambientDomCompl t T Λ) := by
    calc
      ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2)
        = ENNReal.ofReal ρ := by rw [← ENNReal.ofReal_add hhalf_pos.le hhalf_pos.le, add_halves]
      _ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) := hv_dist
      _ ≤ ENNReal.ofReal ‖w - v‖ + setDistLike d (s, z, w) (ambientDomCompl t T Λ) :=
          setDistLike_add_vel_ge htri hs
      _ ≤ ENNReal.ofReal (ρ / 2) + setDistLike d (s, z, w) (ambientDomCompl t T Λ) := by gcongr
  have hdist_w : ENNReal.ofReal (ρ / 2) ≤ setDistLike d (s, z, w) (ambientDomCompl t T Λ) :=
    (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
  exact ⟨mem_effectiveDom_of_pos_setDistLike hd hs
    ((ENNReal.ofReal_pos.mpr hhalf_pos).trans_le hdist_w), hdist_w⟩

/-- Quantitative bound on perspective subgradients on well-inside subsets of
`[t, T] × K × B_{lam₁}` (`0 < lam₁ < lam`): if `(Λ ω).toReal ≤ M` on all `(ρ / 2)`-well-inside
points of `[t, T] × K × B_{lam}`, then every `p ∈ perspectiveSubdiff Λ s z v` at a `ρ`-well-inside
point with `z ∈ K` and `‖v‖ ≤ lam₁` satisfies
`|p| ≤ M / min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))`. -/
theorem abs_mem_perspectiveSubdiff_le_of_wellInside {t T lam₁ lam ρ M s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {z v : EuclideanSpace ℝ (Fin n)} {p : ℝ}
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam) (hρ : 0 < ρ)
    (hbound : ∀ ω ∈ effectiveDom t T Λ, ω.2.1 ∈ K → ‖ω.2.2‖ ≤ lam →
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d ω (ambientDomCompl t T Λ) → (Λ ω).toReal ≤ M)
    (hv : (s, z, v) ∈ effectiveDom t T Λ) (hz : z ∈ K) (hv_norm : ‖v‖ ≤ lam₁)
    (hv_dist : ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ))
    (hp : p ∈ perspectiveSubdiff Λ s z v) :
    |p| ≤ M / min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁))) := by
  set δ : ℝ := min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hlam) hlam₁) (div_pos hρ (by positivity)))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_mul_lam : δ * lam₁ ≤ lam - lam₁ :=
    (le_div_iff₀ hlam₁).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_mul_rho : δ * lam₁ ≤ ρ / 2 := by
    have h2 : δ * (2 * lam₁) ≤ ρ :=
      (le_div_iff₀ (by positivity : 0 < 2 * lam₁)).mp ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hs : s ∈ Icc t T := (mem_effectiveDom_iff.mp hv).1
  have hq : (Λ (s, z, v)).toReal - p ∈ radialSubdiff Λ s z v :=
    mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff.mp hp
  have hL_nonneg : 0 ≤ (Λ (s, z, v)).toReal := ENNReal.toReal_nonneg
  have hw_plus_diff : ‖(1 + δ) • v - v‖ ≤ ρ / 2 := by
    have heq : (1 + δ) • v - v = δ • v := by rw [add_smul, one_smul, add_sub_cancel_left]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (mul_le_mul_of_nonneg_left hv_norm hδ_pos.le).trans hδ_mul_rho
  obtain ⟨hdom_plus, hdist_plus⟩ :=
    wellInside_shift_mem_and_dist hd htri hρ hs hv_dist hw_plus_diff
  have hnorm_plus : ‖(1 + δ) • v‖ ≤ lam := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + δ)]
    nlinarith [mul_le_mul_of_nonneg_left hv_norm (by linarith : 0 ≤ 1 + δ)]
  have hM_plus := hbound (s, z, (1 + δ) • v) hdom_plus hz hnorm_plus hdist_plus
  have hsub_plus :=
    (mem_radialSubdiff_iff.mp hq).2 (1 + δ) (by linarith) (mem_effectiveDom_iff.mp hdom_plus).2
  have h_neg_p : -p ≤ M / δ := by
    rw [le_div_iff₀ hδ_pos]
    nlinarith [mul_nonneg hL_nonneg (by linarith : 0 ≤ 1 + δ)]
  have hw_minus_diff : ‖(1 - δ) • v - v‖ ≤ ρ / 2 := by
    have heq : (1 - δ) • v - v = (-δ) • v := by
      rw [sub_smul, one_smul, sub_sub_cancel_left, ← neg_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    exact (mul_le_mul_of_nonneg_left hv_norm hδ_pos.le).trans hδ_mul_rho
  obtain ⟨hdom_minus, hdist_minus⟩ :=
    wellInside_shift_mem_and_dist hd htri hρ hs hv_dist hw_minus_diff
  have hnorm_minus : ‖(1 - δ) • v‖ ≤ lam := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - δ)]
    nlinarith [mul_le_mul (by linarith : 1 - δ ≤ 1) hv_norm (norm_nonneg v) zero_le_one]
  have hM_minus := hbound (s, z, (1 - δ) • v) hdom_minus hz hnorm_minus hdist_minus
  have hsub_minus :=
    (mem_radialSubdiff_iff.mp hq).2 (1 - δ) (by linarith) (mem_effectiveDom_iff.mp hdom_minus).2
  have h_pos_p : p ≤ M / δ := by
    rw [le_div_iff₀ hδ_pos]
    nlinarith [mul_nonneg hL_nonneg (by linarith : 0 ≤ 1 - δ)]
  exact abs_le.mpr ⟨by linarith, h_pos_p⟩

/-- Uniform boundedness of perspective subgradients on any `IsWellInsideDom` subset `A` of
`[t, T] × K × B_{lam₁}` (`0 < lam₁ < lam`) whenever `Λ` is bounded on `IsWellInsideDom` subsets
of `[t, T] × K × B_{lam}`. -/
theorem bddOn_perspectiveSubdiff_of_isWellInsideDom {t T lam₁ lam : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam)
    (hΛ_well : ∀ B, B ⊆ {ω | ω.1 ∈ Icc t T ∧ ω.2.1 ∈ K ∧ ‖ω.2.2‖ ≤ lam} →
      IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M)
    (hA_sub : A ⊆ {ω | ω.1 ∈ Icc t T ∧ ω.2.1 ∈ K ∧ ‖ω.2.2‖ ≤ lam₁})
    (hA_well : IsWellInsideDom t T Λ d A) :
    ∃ C : ℝ, ∀ ω ∈ A, ∀ p ∈ perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2, |p| ≤ C := by
  obtain ⟨hA_dom, ρ, hρ, hA_dist⟩ := isWellInsideDom_iff.mp hA_well
  set B : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {ω | ω ∈ effectiveDom t T Λ ∧ ω.2.1 ∈ K ∧ ‖ω.2.2‖ ≤ lam ∧
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d ω (ambientDomCompl t T Λ)}
  have hB_sub : B ⊆ {ω | ω.1 ∈ Icc t T ∧ ω.2.1 ∈ K ∧ ‖ω.2.2‖ ≤ lam} :=
    fun _ hω ↦ ⟨(mem_effectiveDom_iff.mp hω.1).1, hω.2.1, hω.2.2.1⟩
  have hB_well : IsWellInsideDom t T Λ d B :=
    isWellInsideDom_iff.mpr ⟨fun _ hω ↦ hω.1, ρ / 2, half_pos hρ, fun _ hω ↦ hω.2.2.2⟩
  obtain ⟨M, hM⟩ := hΛ_well B hB_sub hB_well
  refine ⟨M / min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁))), ?_⟩
  rintro ⟨s, z, v⟩ hω p hp
  have hsub := hA_sub hω
  exact abs_mem_perspectiveSubdiff_le_of_wellInside hd htri hlam₁ hlam hρ
    (fun ω hdom hz' hnorm' hdist' ↦ hM ω ⟨hdom, hz', hnorm', hdist'⟩)
    (hA_dom hω) hsub.2.1 hsub.2.2 (hA_dist (s, z, v) hω) hp

/-- Lower boundedness (`BddBelow`) of perspective subgradients on the `ρ`-well-inside slice of
`[t, T] × K × B_{lam₁}` (`0 < lam₁ < lam`). -/
theorem bddBelow_perspectiveSubdiff_of_wellInside {t T lam₁ lam ρ M : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam) (hρ : 0 < ρ)
    (hbound : ∀ ω ∈ effectiveDom t T Λ, ω.2.1 ∈ K → ‖ω.2.2‖ ≤ lam →
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d ω (ambientDomCompl t T Λ) → (Λ ω).toReal ≤ M) :
    BddBelow {p : ℝ | ∃ s z v, (s, z, v) ∈ effectiveDom t T Λ ∧ z ∈ K ∧ ‖v‖ ≤ lam₁ ∧
      ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) ∧
      p ∈ perspectiveSubdiff Λ s z v} := by
  refine ⟨-(M / min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))), ?_⟩
  rintro p ⟨s, z, v, hv, hz, hv_norm, hv_dist, hp⟩
  exact (abs_le.mp (abs_mem_perspectiveSubdiff_le_of_wellInside hd htri hlam₁ hlam hρ hbound
    hv hz hv_norm hv_dist hp)).1

/-- Upper bound on perspective subgradients on high-velocity cones: if `(Λ(s, z, w)).toReal ≤ M₀`
for `s ∈ [t, T]`, `z ∈ K`, `‖w‖ ≤ ν₀` (`ν₀ > 0`) inside `effectiveDom t T Λ`, and `Λ` has
star-shaped velocity domain, then every `p ∈ perspectiveSubdiff Λ s z v` at
`(s, z, v) ∈ effectiveDom t T Λ` with `z ∈ K` and `ν₀ ≤ ‖v‖` satisfies `p ≤ 3 * M₀`. -/
theorem le_three_mul_of_mem_perspectiveSubdiff {t T ν₀ M₀ s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {z v : EuclideanSpace ℝ (Fin n)} {p : ℝ}
    (hstar : HasStarShapedVelDom t T Λ) (hν₀ : 0 < ν₀)
    (hbound : ∀ s' ∈ Icc t T, ∀ z' ∈ K, ∀ w, ‖w‖ ≤ ν₀ →
      (s', z', w) ∈ effectiveDom t T Λ → (Λ (s', z', w)).toReal ≤ M₀)
    (hv : (s, z, v) ∈ effectiveDom t T Λ) (hz : z ∈ K) (hv_norm : ν₀ ≤ ‖v‖)
    (hp : p ∈ perspectiveSubdiff Λ s z v) :
    p ≤ 3 * M₀ := by
  obtain ⟨hs, hv_fin⟩ := mem_effectiveDom_iff.mp hv
  have hv_pos : 0 < ‖v‖ := hν₀.trans_le hv_norm
  set r₁ : ℝ := ν₀ / ‖v‖
  set r₂ : ℝ := ν₀ / (2 * ‖v‖)
  have hr₁_pos : 0 < r₁ := div_pos hν₀ hv_pos
  have hr₁_le : r₁ ≤ 1 := (div_le_one hv_pos).mpr hv_norm
  have hr₂_pos : 0 < r₂ := div_pos hν₀ (by positivity)
  have hr₂_half : r₂ ≤ 1 / 2 := by
    dsimp [r₂]; rw [div_le_div_iff₀ (by positivity : 0 < 2 * ‖v‖) zero_lt_two]; linarith
  have hfin₁ : Λ (s, z, r₁ • v) < ⊤ :=
    hasStarShapedVelDom_iff.mp hstar s hs z v r₁ hv_fin hr₁_pos hr₁_le
  have hfin₂ : Λ (s, z, r₂ • v) < ⊤ :=
    hasStarShapedVelDom_iff.mp hstar s hs z v r₂ hv_fin hr₂_pos (hr₂_half.trans (by norm_num))
  have hnorm₁ : ‖r₁ • v‖ ≤ ν₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]; dsimp [r₁]
    rw [div_mul_cancel₀ _ hv_pos.ne']
  have hnorm₂ : ‖r₂ • v‖ ≤ ν₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos]; dsimp [r₂]
    have heq : ν₀ / (2 * ‖v‖) * ‖v‖ = ν₀ / 2 := by field_simp [hv_pos.ne']
    linarith
  have hdom₁ : (s, z, r₁ • v) ∈ effectiveDom t T Λ := mem_effectiveDom_iff.mpr ⟨hs, hfin₁⟩
  have hdom₂ : (s, z, r₂ • v) ∈ effectiveDom t T Λ := mem_effectiveDom_iff.mpr ⟨hs, hfin₂⟩
  have hM₁ : (Λ (s, z, r₁ • v)).toReal ≤ M₀ := hbound s hs z hz (r₁ • v) hnorm₁ hdom₁
  have hM₀_nonneg : 0 ≤ M₀ := ENNReal.toReal_nonneg.trans hM₁
  have hM₂ : (Λ (s, z, r₂ • v)).toReal ≤ M₀ := hbound s hs z hz (r₂ • v) hnorm₂ hdom₂
  have hq : (Λ (s, z, v)).toReal - p ∈ radialSubdiff Λ s z v :=
    mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff.mp hp
  set q : ℝ := (Λ (s, z, v)).toReal - p
  have hsub₁ := (mem_radialSubdiff_iff.mp hq).2 r₁ hr₁_pos hfin₁
  have hsub₂ := (mem_radialSubdiff_iff.mp hq).2 r₂ hr₂_pos hfin₂
  have hp_eq : p = (Λ (s, z, v)).toReal - q := by dsimp [q]; ring
  have hL_nonneg : 0 ≤ (Λ (s, z, v)).toReal := ENNReal.toReal_nonneg
  have hp_le_r₁ : p ≤ M₀ + r₁ * (-q) := by linarith
  have h_neg_q_mul : (1 - r₂) * (-q) ≤ M₀ := by nlinarith
  rcases le_or_gt (-q) 0 with hnq_le | hnq_pos
  · linarith [mul_nonpos_of_nonneg_of_nonpos hr₁_pos.le hnq_le]
  · have h_half_le : (1 / 2) * (-q) ≤ (1 - r₂) * (-q) :=
      mul_le_mul_of_nonneg_right (by linarith) hnq_pos.le
    have hnq_bound : -q ≤ 2 * M₀ := by linarith
    linarith [mul_le_mul hr₁_le hnq_bound hnq_pos.le zero_le_one]

/-- Upper boundedness (`BddAbove`) of perspective subgradients on
`{(s, z, v) ∈ effectiveDom t T Λ | z ∈ K ∧ ν₀ ≤ ‖v‖}`. -/
theorem bddAbove_perspectiveSubdiff_of_norm_ge {t T ν₀ M₀ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hstar : HasStarShapedVelDom t T Λ) (hν₀ : 0 < ν₀)
    (hbound : ∀ s' ∈ Icc t T, ∀ z' ∈ K, ∀ w, ‖w‖ ≤ ν₀ →
      (s', z', w) ∈ effectiveDom t T Λ → (Λ (s', z', w)).toReal ≤ M₀) :
    BddAbove {p : ℝ | ∃ s z v, (s, z, v) ∈ effectiveDom t T Λ ∧ z ∈ K ∧
      ν₀ ≤ ‖v‖ ∧ p ∈ perspectiveSubdiff Λ s z v} :=
  ⟨3 * M₀, by
    rintro p ⟨s, z, v, hv, hz, hv_norm, hp⟩
    exact le_three_mul_of_mem_perspectiveSubdiff hstar hν₀ hbound hv hz hv_norm hp⟩

/-- High-speed reparametrization estimate: for `0 < ν₀ ≤ ν < ‖v‖` with `(s, z, v)` in
`effectiveDom t T Λ`, `z ∈ K`, radial convexity at time `s`, star-shaped velocity domain, and
`Λ ≤ M₀` on `([t, T] × K × B_{ν₀}) ∩ effectiveDom t T Λ`,
`(Λ(s, z, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν) ≤ (Λ(s, z, v)).toReal + 3 * M₀ * (‖v‖ / ν - 1)`. -/
theorem highSpeed_lagrangian_mul_le {t T ν₀ ν M₀ s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {z v : EuclideanSpace ℝ (Fin n)}
    (hstar : HasStarShapedVelDom t T Λ) (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν)
    (hbound : ∀ s' ∈ Icc t T, ∀ z' ∈ K, ∀ w, ‖w‖ ≤ ν₀ →
      (s', z', w) ∈ effectiveDom t T Λ → (Λ (s', z', w)).toReal ≤ M₀)
    (hconv : IsRadiallyConvexAtTime Λ s)
    (hv : (s, z, v) ∈ effectiveDom t T Λ) (hz : z ∈ K) (hv_norm : ν < ‖v‖) :
    (Λ (s, z, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν) ≤
      (Λ (s, z, v)).toReal + 3 * M₀ * (‖v‖ / ν - 1) := by
  obtain ⟨hs, hv_fin⟩ := mem_effectiveDom_iff.mp hv
  have hν_pos : 0 < ν := hν₀.trans_le hν
  have hv_pos : 0 < ‖v‖ := hν_pos.trans hv_norm
  set μ : ℝ := ‖v‖ / ν
  have hμ_gt : 1 < μ := (one_lt_div hν_pos).mpr hv_norm
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt
  have hμ_inv : μ⁻¹ = ν / ‖v‖ := inv_div ‖v‖ ν
  set w : EuclideanSpace ℝ (Fin n) := (ν / ‖v‖) • v
  have hw_fin : Λ (s, z, w) < ⊤ :=
    hasStarShapedVelDom_iff.mp hstar s hs z v (ν / ‖v‖) hv_fin
      (div_pos hν_pos hv_pos) ((div_le_one hv_pos).mpr hv_norm.le)
  have hw_dom : (s, z, w) ∈ effectiveDom t T Λ := mem_effectiveDom_iff.mpr ⟨hs, hw_fin⟩
  have hw_int : (1 + (μ - 1)) • w = v := by
    dsimp [w, μ]
    rw [add_sub_cancel, smul_smul, div_mul_div_cancel₀ hν_pos.ne', div_self hv_pos.ne', one_smul]
  have hw_int_fin : Λ (s, z, (1 + (μ - 1)) • w) < ⊤ := by rwa [hw_int]
  obtain ⟨p, hp⟩ := nonempty_perspectiveSubdiff_of_lt_top hs hstar hconv hw_fin
    (Or.inr ⟨μ - 1, sub_pos.mpr hμ_gt, hw_int_fin⟩)
  have hw_norm : ν₀ ≤ ‖w‖ := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hν_pos hv_pos),
      div_mul_cancel₀ _ hv_pos.ne']
    exact hν
  have hp_le : p ≤ 3 * M₀ :=
    le_three_mul_of_mem_perspectiveSubdiff hstar hν₀ hbound hw_dom hz hw_norm hp
  have hp_inv : p ∈ perspectiveSubdiff Λ s z (μ⁻¹ • v) := by rwa [hμ_inv]
  have hmain := mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul hμ_pos hv_fin hp_inv
  rw [hμ_inv] at hmain
  have hprod_le : p * (μ - 1) ≤ 3 * M₀ * (μ - 1) :=
    mul_le_mul_of_nonneg_right hp_le (sub_pos.mpr hμ_gt).le
  calc
    (Λ (s, z, (ν / ‖v‖) • v)).toReal * (‖v‖ / ν)
      = μ * (Λ (s, z, (ν / ‖v‖) • v)).toReal := mul_comm _ _
    _ ≤ (Λ (s, z, v)).toReal + p * (μ - 1) := hmain
    _ ≤ (Λ (s, z, v)).toReal + 3 * M₀ * (μ - 1) := by linarith

/-- Low-speed well-inside reparametrization estimate: for `0 < μ < 1`, `0 < lam₁ < lam`, `0 < ρ`,
if `(s, z, v) ∈ effectiveDom t T Λ`, `z ∈ K`, `‖μ⁻¹ • v‖ ≤ lam₁`, `μ⁻¹ • v` is `ρ`-well-inside
`effectiveDom t T Λ` with respect to `d`, and `(Λ ω).toReal ≤ M` on `(ρ / 2)`-well-inside points
of `[t, T] × K × B_{lam}`, then
`μ * (Λ(s, z, μ⁻¹ • v)).toReal ≤ (Λ(s, z, v)).toReal + C_low * (1 - μ)` with explicit constant
`C_low = M / min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))`. -/
theorem lowSpeed_lagrangian_mul_le_of_wellInside {t T μ lam₁ lam ρ M s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {z v : EuclideanSpace ℝ (Fin n)}
    (hstar : HasStarShapedVelDom t T Λ)
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam) (hρ : 0 < ρ)
    (hbound : ∀ ω ∈ effectiveDom t T Λ, ω.2.1 ∈ K → ‖ω.2.2‖ ≤ lam →
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d ω (ambientDomCompl t T Λ) → (Λ ω).toReal ≤ M)
    (hconv : IsRadiallyConvexAtTime Λ s)
    (hv : (s, z, v) ∈ effectiveDom t T Λ) (hz : z ∈ K)
    (hw_norm : ‖μ⁻¹ • v‖ ≤ lam₁)
    (hw_dist : ENNReal.ofReal ρ ≤ setDistLike d (s, z, μ⁻¹ • v) (ambientDomCompl t T Λ)) :
    μ * (Λ (s, z, μ⁻¹ • v)).toReal ≤
      (Λ (s, z, v)).toReal +
        (M / min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))) * (1 - μ) := by
  obtain ⟨hs, hv_fin⟩ := mem_effectiveDom_iff.mp hv
  set w : EuclideanSpace ℝ (Fin n) := μ⁻¹ • v
  have hw_dom : (s, z, w) ∈ effectiveDom t T Λ :=
    mem_effectiveDom_of_pos_setDistLike hd hs ((ENNReal.ofReal_pos.mpr hρ).trans_le hw_dist)
  set δ : ℝ := min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hlam) hlam₁) (div_pos hρ (by positivity)))
  have hδ_rho : δ ≤ ρ / (2 * lam₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hw_shift_norm : ‖(1 + δ) • w - w‖ ≤ ρ / 2 := by
    have heq : (1 + δ) • w - w = δ • w := by rw [add_smul, one_smul, add_sub_cancel_left]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have h2 : δ * (2 * lam₁) ≤ ρ := (le_div_iff₀ (by positivity : 0 < 2 * lam₁)).mp hδ_rho
    linarith [mul_le_mul_of_nonneg_left hw_norm hδ_pos.le]
  obtain ⟨hdom_shift, -⟩ := wellInside_shift_mem_and_dist hd htri hρ hs hw_dist hw_shift_norm
  obtain ⟨p, hp⟩ := nonempty_perspectiveSubdiff_of_lt_top hs hstar hconv
    (mem_effectiveDom_iff.mp hw_dom).2
    (Or.inr ⟨δ, hδ_pos, (mem_effectiveDom_iff.mp hdom_shift).2⟩)
  have habs := abs_mem_perspectiveSubdiff_le_of_wellInside hd htri hlam₁ hlam hρ hbound
    hw_dom hz hw_norm hw_dist hp
  have hmain := mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul hμ₀ hv_fin hp
  have h_neg_p : -p ≤ M / δ := by linarith [(abs_le.mp habs).1]
  have hprod : p * (μ - 1) ≤ (M / δ) * (1 - μ) := by
    calc
      p * (μ - 1) = (-p) * (1 - μ) := by ring
      _ ≤ (M / δ) * (1 - μ) := mul_le_mul_of_nonneg_right h_neg_p (sub_pos.mpr hμ₁).le
  linarith

/-! ### 2. Sharpness Counterexamples for Subgradient Lower Bounds -/

private lemma norm_single_fin1 (x : ℝ) :
    ‖(EuclideanSpace.single 0 x : EuclideanSpace ℝ (Fin 1))‖ = |x| := by
  simp

private lemma ray_convex_ofReal_max_zero {c d : ℝ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin 1))
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal (max 0 (1 + (‖(a * r₁ + b * r₂) • v‖ - c) / d)) ≤
      ENNReal.ofReal a * ENNReal.ofReal (max 0 (1 + (‖r₁ • v‖ - c) / d)) +
        ENNReal.ofReal b * ENNReal.ofReal (max 0 (1 + (‖r₂ • v‖ - c) / d)) := by
  have hr_nonneg : 0 ≤ a * r₁ + b * r₂ := by positivity
  have hnorm_comb : ‖(a * r₁ + b * r₂) • v‖ = a * ‖r₁ • v‖ + b * ‖r₂ • v‖ := by
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr_nonneg, abs_of_pos hr₁, abs_of_pos hr₂]
    ring
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))]
  refine ENNReal.ofReal_le_ofReal (max_le (by positivity) ?_)
  have haff : 1 + (‖(a * r₁ + b * r₂) • v‖ - c) / d =
      a * (1 + (‖r₁ • v‖ - c) / d) + b * (1 + (‖r₂ • v‖ - c) / d) := by
    rw [hnorm_comb]
    have hnum : d + (a * ‖r₁ • v‖ + b * ‖r₂ • v‖ - c) =
        a * (d + (‖r₁ • v‖ - c)) + b * (d + (‖r₂ • v‖ - c)) := by
      calc
        d + (a * ‖r₁ • v‖ + b * ‖r₂ • v‖ - c)
          = (a + b) * d + a * ‖r₁ • v‖ + b * ‖r₂ • v‖ - (a + b) * c := by rw [hab]; ring
        _ = a * (d + (‖r₁ • v‖ - c)) + b * (d + (‖r₂ • v‖ - c)) := by ring
    field_simp [hd.ne']
    linarith
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

private lemma subgrad_kink_ray_lt {c ε B : ℝ} (hε : 0 < ε) (hεc : ε < c)
    (hεB : 1 - c / ε < B)
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    {z : EuclideanSpace ℝ (Fin 1)}
    (hΛ : ∀ w : EuclideanSpace ℝ (Fin 1),
      Λ (0, z, w) = ENNReal.ofReal (max 0 (1 + (‖w‖ - c) / ε))) :
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (c - ε / 2)
    (perspectiveSubdiff Λ 0 z v).Nonempty ∧ ∀ p ∈ perspectiveSubdiff Λ 0 z v, p < B := by
  intro v
  have hv_pos : 0 < c - ε / 2 := by linarith
  have hv_norm : ‖v‖ = c - ε / 2 := by
    rw [norm_single_fin1, abs_of_pos hv_pos]
  have hLv : (Λ (0, z, v)).toReal = 1 / 2 := by
    rw [hΛ v, hv_norm]
    have hval : 1 + (c - ε / 2 - c) / ε = 1 / 2 := by field_simp [hε.ne']; ring
    rw [hval, max_eq_right (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hp₀_mem : 1 - c / ε ∈ perspectiveSubdiff Λ 0 z v := by
    rw [mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff, mem_radialSubdiff_iff]
    refine ⟨by rw [hΛ v]; exact ENNReal.ofReal_lt_top, fun r hr _ ↦ ?_⟩
    rw [hLv, hΛ (r • v), ENNReal.toReal_ofReal (le_max_left _ _), norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, hv_norm]
    refine (le_max_right 0 _).trans' ?_
    have hid : (1 / 2 : ℝ) + (1 / 2 - (1 - c / ε)) * (r - 1) =
        1 + (r * (c - ε / 2) - c) / ε := by
      field_simp [hε.ne']; ring
    exact hid.le
  refine ⟨⟨1 - c / ε, hp₀_mem⟩, fun p hp ↦ ?_⟩
  have hq := mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff.mp hp
  rw [mem_radialSubdiff_iff, hLv] at hq
  set r0 : ℝ := (c - 3 * ε / 4) / (c - ε / 2)
  have hr0_pos : 0 < r0 := div_pos (by linarith) hv_pos
  have hsub := hq.2 r0 hr0_pos (by rw [hΛ]; exact ENNReal.ofReal_lt_top)
  have hr_val : (Λ (0, z, r0 • v)).toReal = 1 / 4 := by
    rw [hΛ (r0 • v), norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos, hv_norm,
      div_mul_cancel₀ _ hv_pos.ne']
    have hval : 1 + (c - 3 * ε / 4 - c) / ε = 1 / 4 := by field_simp [hε.ne']; ring
    rw [hval, max_eq_right (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  rw [hr_val] at hsub
  have hmul_sub := mul_le_mul_of_nonneg_left hsub hv_pos.le
  have hr0_diff : (c - ε / 2) * (r0 - 1) = -ε / 4 := by
    dsimp [r0]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hv_pos.ne']
    ring
  have hlhs : (c - ε / 2) * (1 / 2 + (1 / 2 - p) * (r0 - 1)) =
      (c - ε / 2) / 2 - (1 / 2 - p) * (ε / 4) := by
    calc
      (c - ε / 2) * (1 / 2 + (1 / 2 - p) * (r0 - 1))
        = (c - ε / 2) * (1 / 2) + (1 / 2 - p) * ((c - ε / 2) * (r0 - 1)) := by ring
      _ = (c - ε / 2) / 2 - (1 / 2 - p) * (ε / 4) := by rw [hr0_diff]; ring
  rw [hlhs] at hmul_sub
  have hp_le : p ≤ 1 - c / ε := by
    have hpε : p * ε ≤ ε - c := by linarith
    have hdiv : p ≤ (ε - c) / ε := (le_div_iff₀ hε).mpr hpε
    have heq : (ε - c) / ε = 1 - c / ε := by field_simp [hε.ne']
    linarith
  exact hp_le.trans_lt hεB

/-- Counterexample showing the necessity of `lam₁ < lam` in well-inside perspective subgradient
bounds: on `[0, 1]` with `n = 1`, `d = euclidDistLike`, `K = ball (single 0 (1/4)) (1/4)`, and a
real-valued autonomous convex Lagrangian `Λ` (`Ψ ≡ 1`), all Basic, Condition (S), Structure, and
Condition (D) assumptions hold, `Λ ≤ 1` on `[0, 1] × K × closedBall 0 1`, and `Λ = 0` on
`[0, 1] × K × closedBall 0 (1/2)`, yet for every `ρ > 0` and `B : ℝ` there exist `z ∈ K` and
`‖v‖ < 1` with `setDistLike euclidDistLike (0, z, v) (ambientDomCompl 0 1 Λ) ≥ ρ`, nonempty
`perspectiveSubdiff Λ 0 z v`, and `p < B` for all `p ∈ perspectiveSubdiff Λ 0 z v`. -/
theorem exists_counterexample_printed_lemma_M :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (K : Set (EuclideanSpace ℝ (Fin 1))),
      Bornology.IsBounded K ∧
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      HasConditionDOn 0 1 Λ euclidDistLike ∧
      (∀ ω, Λ ω < ⊤) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ∀ v, ‖v‖ ≤ 1 → (Λ (s, z, v)).toReal ≤ 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ∀ v, ‖v‖ ≤ (1 / 2 : ℝ) → (Λ (s, z, v)).toReal ≤ 0) ∧
      ∀ ρ > (0 : ℝ), ∀ B : ℝ, ∃ z ∈ K, ∃ v : EuclideanSpace ℝ (Fin 1),
        ‖v‖ < 1 ∧
        (0, z, v) ∈ effectiveDom 0 1 Λ ∧
        ENNReal.ofReal ρ ≤ setDistLike euclidDistLike (0, z, v) (ambientDomCompl 0 1 Λ) ∧
        (perspectiveSubdiff Λ 0 z v).Nonempty ∧
        ∀ p ∈ perspectiveSubdiff Λ 0 z v, p < B := by
  let c₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4 : ℝ)
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball c₀ (1 / 4)
  let Λ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
    if 0 < p.1 0 ∧ p.1 0 < 1 / 2 then max 0 (1 + (‖p.2‖ - 1) / p.1 0) else 0
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (Λ₀ ω.2)
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  have hcoord_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      p.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
  have hΛ₀_meas : Measurable Λ₀ := by
    have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        0 < p.1 0 ∧ p.1 0 < 1 / 2} :=
      (isOpen_lt continuous_const hcoord_cont).measurableSet.inter
        (isOpen_lt hcoord_cont continuous_const).measurableSet
    have hbranch : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        max (0 : ℝ) (1 + (‖p.2‖ - 1) / p.1 0)) :=
      measurable_const.max
        (measurable_const.add
          (((continuous_norm.measurable.comp measurable_snd).sub measurable_const).div
            hcoord_cont.measurable))
    exact Measurable.ite hset hbranch measurable_const
  have hcompl_empty : ambientDomCompl 0 1 Λ = ∅ := by
    ext ω; simp [mem_ambientDomCompl_iff, Λ]
  refine ⟨Λ, Ψ, K, Metric.isBounded_ball, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFactoredLagrangianOn_iff]
    exact ⟨ENNReal.measurable_ofReal.comp (hΛ₀_meas.comp measurable_snd),
      measurable_const, fun _ _ _ _ _ _ ↦ by simp [Λ]⟩
  · exact hasConditionSOn_of_autonomous (Λ₀ := fun p ↦ ENNReal.ofReal (Λ₀ p)) fun _ _ _ ↦ rfl
  · rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
    refine ⟨fun _ _ _ _ _ _ _ _ ↦ by simp [Λ],
      Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_⟩
    dsimp [Λ, Λ₀]
    split_ifs with hz
    · exact ray_convex_ofReal_max_zero hz.1 v hr₁ hr₂ ha hb hab
    · simp
  · refine hasConditionDOn_of_pos_setDistLike fun ω _ ↦ ?_
    simp [setDistLike_apply, hcompl_empty]
  · intro ω; simp [Λ]
  · intro s _ z _ v hv
    dsimp [Λ, Λ₀]
    rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
    split_ifs with hz
    · refine max_le zero_le_one ?_
      linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : ‖v‖ - 1 ≤ 0) hz.1.le]
    · exact zero_le_one
  · intro s _ z _ v hv
    dsimp [Λ, Λ₀]
    rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
    split_ifs with hz
    · refine max_le le_rfl ?_
      have hdiv : (‖v‖ - 1) / z 0 ≤ -1 := by rw [div_le_iff₀ hz.1]; nlinarith [hz.2]
      linarith
    · exact le_rfl
  · intro ρ _ B
    set x : ℝ := min (1 / 4) (1 / (|B| + 2))
    have hx_pos : 0 < x := lt_min (by norm_num) (by positivity)
    have hx_quarter : x ≤ 1 / 4 := min_le_left _ _
    have hx_B : x ≤ 1 / (|B| + 2) := min_le_right _ _
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 x
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 - x / 2)
    have hz0 : z 0 = x := by simp [z]
    have hzK : z ∈ K := by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : z - c₀ = EuclideanSpace.single 0 (x - 1 / 4) := by
        ext i; fin_cases i; simp [z, c₀]
      rw [heq, norm_single_fin1, abs_of_nonpos (by linarith)]
      linarith
    have hv_lt_one : ‖v‖ < 1 := by
      rw [norm_single_fin1, abs_of_pos (by linarith)]
      linarith
    have hxB_lt : 1 - 1 / x < B := by
      have hinv : |B| + 2 ≤ 1 / x := by
        rw [le_div_iff₀ hx_pos]
        linarith [(le_div_iff₀ (by positivity : 0 < |B| + 2)).mp hx_B]
      linarith [neg_le_abs B]
    have hx_half : x < 1 / 2 := by linarith
    have hΛ_at_z : ∀ w, Λ (0, z, w) = ENNReal.ofReal (max 0 (1 + (‖w‖ - 1) / x)) := by
      intro w
      dsimp [Λ, Λ₀]
      rw [hz0]
      simp only [hx_pos, hx_half, and_self, ↓reduceIte]
    obtain ⟨hne, hltB⟩ := subgrad_kink_ray_lt hx_pos (by linarith) hxB_lt hΛ_at_z
    exact ⟨z, hzK, v, hv_lt_one, mem_effectiveDom_iff.mpr ⟨by norm_num, by simp [Λ]⟩,
      by simp [setDistLike_apply, hcompl_empty], hne, hltB⟩

private noncomputable def jumpVelDist
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then
    ENNReal.ofReal ‖ω₂.2.2 - ω₁.2.2‖
  else if (‖ω₁.2.1‖ < 1 ∧ ‖ω₁.2.2‖ ≤ 1 / 2) ∨ (‖ω₂.2.1‖ < 1 ∧ ‖ω₂.2.2‖ ≤ 1 / 2) then
    1
  else
    ENNReal.ofReal ‖ω₂.2.1 - ω₁.2.1‖

private lemma isDistanceLikeOn_jumpVelDist : IsDistanceLikeOn 0 1 jumpVelDist := by
  rw [isDistanceLikeOn_iff]
  refine ⟨fun ω₁ ω₂ _ _ ↦ ?_, fun s _ z v₁ v₂ ↦ by simp [jumpVelDist]⟩
  dsimp [jumpVelDist]
  by_cases hsame : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
  · rcases hsame with ⟨h1, h2⟩
    simp [h1, h2, norm_sub_rev]
  · have hsame' : ¬ (ω₂.1 = ω₁.1 ∧ ω₂.2.1 = ω₁.2.1) := by tauto
    simp only [hsame, hsame', ↓reduceIte, norm_sub_rev ω₁.2.1 ω₂.2.1]
    split_ifs <;> tauto

private lemma jumpVelDist_of_norm_lt_of_norm_ge (s : ℝ) (z v : EuclideanSpace ℝ (Fin 1))
    (ω' : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (hz : ‖z‖ < 1) (hω'z : 1 ≤ ‖ω'.2.1‖) :
    jumpVelDist (s, z, v) ω' = if ‖v‖ ≤ 1 / 2 then 1 else ENNReal.ofReal ‖ω'.2.1 - z‖ := by
  have hnot_same : ¬ (s = ω'.1 ∧ z = ω'.2.1) := fun h ↦ (hz.trans_le (h.2 ▸ hω'z)).false
  have hnot_ω' : ¬ ‖ω'.2.1‖ < 1 := not_lt.mpr hω'z
  dsimp [jumpVelDist]
  by_cases hv : ‖v‖ ≤ 1 / 2
  · simp only [hnot_same, ↓reduceIte, hz, hv, and_self, true_or]
  · simp only [hnot_same, ↓reduceIte, hz, hv, hnot_ω', and_false, false_and, or_self]

private lemma not_hasVelTriangleOn_jumpVelDist : ¬ HasVelTriangleOn 0 1 jumpVelDist := by
  rw [hasVelTriangleOn_iff]
  push Not
  let z₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4 : ℝ)
  let v₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let v₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 / 8 : ℝ)
  let z₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨0, by norm_num, z₁, v₁, v₂, (0, z₂, 0), by norm_num, ?_⟩
  have hz₁ : ‖z₁‖ < 1 := by rw [norm_single_fin1]; norm_num
  have hz₂ : 1 ≤ ‖(0, z₂, (0 : EuclideanSpace ℝ (Fin 1))).2.1‖ := by
    dsimp; rw [norm_single_fin1]; norm_num
  have hv₁ : ‖v₁‖ ≤ 1 / 2 := by rw [norm_single_fin1]; norm_num
  have hv₂ : ¬ ‖v₂‖ ≤ 1 / 2 := by rw [norm_single_fin1]; norm_num
  have hv_diff : ‖v₂ - v₁‖ = 1 / 8 := by
    have heq : v₂ - v₁ = EuclideanSpace.single 0 (1 / 8 : ℝ) := by
      ext i; fin_cases i; simp [v₁, v₂]; ring
    rw [heq, norm_single_fin1]; norm_num
  have hz_diff : ‖z₂ - z₁‖ = 1 / 4 := by
    have heq : z₂ - z₁ = EuclideanSpace.single 0 (1 / 4 : ℝ) := by
      ext i; fin_cases i; simp [z₁, z₂]; ring
    rw [heq, norm_single_fin1]; norm_num
  have hd₁ : jumpVelDist (0, z₁, v₁) (0, z₂, 0) = 1 := by
    rw [jumpVelDist_of_norm_lt_of_norm_ge 0 z₁ v₁ (0, z₂, 0) hz₁ hz₂]
    simp only [hv₁, ↓reduceIte]
  have hd₂ : jumpVelDist (0, z₁, v₂) (0, z₂, 0) = ENNReal.ofReal (1 / 4) := by
    rw [jumpVelDist_of_norm_lt_of_norm_ge 0 z₁ v₂ (0, z₂, 0) hz₁ hz₂]
    simp only [hv₂, ↓reduceIte, hz_diff]
  rw [hd₁, hd₂, hv_diff, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Counterexample showing the necessity of `HasVelTriangleOn` when `ambientDomCompl` is nonempty:
even on a strictly smaller velocity ball `‖v‖ ≤ 1 / 2 < 1`, there exist a distance-like function
`d` (satisfying `IsDistanceLikeOn` and `HasConditionDOn`, but not `HasVelTriangleOn`) and a
state-constrained autonomous convex Lagrangian `Λ` on `[0, 1]` satisfying all Basic, Condition
(S), and Structure assumptions, bounded on all `d`-well-inside subsets of `[0, 1] × closedBall 0 1
× closedBall 0 1` and bounded by `1` on `([0, 1] × closedBall 0 1 × closedBall 0 (1/2)) ∩
effectiveDom 0 1 Λ`, whose perspective subgradients on `1`-well-inside points with `‖v‖ < 1 / 2`
are unbounded below. -/
theorem exists_counterexample_lemma_M_without_velTriangle :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (d : (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞),
      let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
      IsDistanceLikeOn 0 1 d ∧
      ¬ HasVelTriangleOn 0 1 d ∧
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      HasConditionDOn 0 1 Λ d ∧
      (∀ B, B ⊆ {ω | ω.1 ∈ Icc (0 : ℝ) 1 ∧ ω.2.1 ∈ K ∧ ‖ω.2.2‖ ≤ 1} →
        IsWellInsideDom 0 1 Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ∀ v, ‖v‖ ≤ (1 / 2 : ℝ) →
        (s, z, v) ∈ effectiveDom 0 1 Λ → (Λ (s, z, v)).toReal ≤ 1) ∧
      ∀ B : ℝ, ∃ z ∈ K, ∃ v : EuclideanSpace ℝ (Fin 1),
        ‖v‖ < 1 / 2 ∧
        (0, z, v) ∈ effectiveDom 0 1 Λ ∧
        ENNReal.ofReal 1 ≤ setDistLike d (0, z, v) (ambientDomCompl 0 1 Λ) ∧
        (perspectiveSubdiff Λ 0 z v).Nonempty ∧
        ∀ p ∈ perspectiveSubdiff Λ 0 z v, p < B := by
  let Λ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun p ↦
    if ‖p.1‖ < 1 then ENNReal.ofReal (max 0 (1 + (‖p.2‖ - 1 / 2) / (1 - ‖p.1‖))) else ⊤
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun ω ↦ Λ₀ ω.2
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  have hdom_iff : ∀ s z v, (s, z, v) ∈ effectiveDom 0 1 Λ ↔ s ∈ Icc (0 : ℝ) 1 ∧ ‖z‖ < 1 := by
    intro s z v
    rw [mem_effectiveDom_iff]
    refine and_congr_right fun _ ↦ ?_
    dsimp [Λ, Λ₀]; split_ifs with hz <;> simp [hz]
  have hcompl_iff : ∀ ω, ω ∈ ambientDomCompl 0 1 Λ ↔ ω.1 ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ ‖ω.2.1‖ := by
    intro ω
    rw [mem_ambientDomCompl_iff]
    refine and_congr_right fun _ ↦ ?_
    dsimp [Λ, Λ₀]
    split_ifs with hz
    · simp [not_le.mpr hz]
    · simp [not_lt.mp hz]
  have hd_on_compl : ∀ s z v ω', ‖z‖ < 1 → ω' ∈ ambientDomCompl 0 1 Λ →
      jumpVelDist (s, z, v) ω' = if ‖v‖ ≤ 1 / 2 then 1 else ENNReal.ofReal ‖ω'.2.1 - z‖ :=
    fun s z v ω' hz hω' ↦
      jumpVelDist_of_norm_lt_of_norm_ge s z v ω' hz ((hcompl_iff ω').mp hω').2
  refine ⟨Λ, Ψ, jumpVelDist, ?_⟩
  intro K
  refine ⟨isDistanceLikeOn_jumpVelDist, not_hasVelTriangleOn_jumpVelDist, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [isFactoredLagrangianOn_iff]
    have hΛ₀_meas : Measurable Λ₀ := by
      have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          ‖p.1‖ < 1} :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).measurableSet
      have hbranch : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (max 0 (1 + (‖p.2‖ - 1 / 2) / (1 - ‖p.1‖)))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.max
            (measurable_const.add
              (((continuous_norm.measurable.comp measurable_snd).sub measurable_const).div
                (measurable_const.sub (continuous_norm.measurable.comp measurable_fst)))))
      exact Measurable.ite hset hbranch measurable_const
    exact ⟨hΛ₀_meas.comp measurable_snd, measurable_const, fun _ _ _ _ _ _ ↦ by simp [Λ]⟩
  · exact hasConditionSOn_of_autonomous (Λ₀ := Λ₀) fun _ _ _ ↦ rfl
  · rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
    refine ⟨fun s _ z v r hv _ _ ↦ ?_,
      Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_⟩
    · dsimp [Λ, Λ₀] at hv ⊢
      split_ifs at hv with hz
      · simp [hz]
      · exact (lt_irrefl ⊤ hv).elim
    · dsimp [Λ, Λ₀]
      split_ifs with hz
      · exact ray_convex_ofReal_max_zero (sub_pos.mpr hz) v hr₁ hr₂ ha hb hab
      · rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simp [hb1]
        · simp [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']
  · rw [hasConditionDOn_iff]
    intro s z v hdom
    obtain ⟨hs, hz⟩ := (hdom_iff s z v).mp hdom
    refine ⟨0, by simp, (hdom_iff s z 0).mpr ⟨hs, hz⟩, ?_⟩
    rw [setDistLike_apply]
    refine (zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le (le_sInf fun x hx ↦ ?_)
    rcases hx with ⟨ω', hω', rfl⟩
    rw [hd_on_compl s z 0 ω' hz hω']
    simp
  · intro B hB_sub hB_well
    obtain ⟨hB_dom, ρ, hρ, hB_dist⟩ := isWellInsideDom_iff.mp hB_well
    refine ⟨1 + 1 / (2 * ρ), fun ω hω ↦ ?_⟩
    rcases ω with ⟨s, z, v⟩
    have hz : ‖z‖ < 1 := (hdom_iff s z v).mp (hB_dom hω) |>.2
    have hv1 : ‖v‖ ≤ 1 := (hB_sub hω).2.2
    dsimp [Λ, Λ₀]
    simp only [hz, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (le_max_left _ _)]
    refine max_le (by positivity) ?_
    by_cases hv_half : ‖v‖ ≤ 1 / 2
    · have hnonpos :=
        div_nonpos_of_nonpos_of_nonneg (by linarith : ‖v‖ - 1 / 2 ≤ 0) (sub_pos.mpr hz).le
      have hpos_div : 0 ≤ 1 / (2 * ρ) := by positivity
      linarith
    · let z' : EuclideanSpace ℝ (Fin 1) :=
        if 0 ≤ z 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
      have hz'_norm : ‖z'‖ = 1 := by
        dsimp [z']; split_ifs <;> simp
      have hω'_compl : (0, z', (0 : EuclideanSpace ℝ (Fin 1))) ∈ ambientDomCompl 0 1 Λ :=
        (hcompl_iff _).mpr ⟨by norm_num, hz'_norm.ge⟩
      have hz_eq : z = EuclideanSpace.single 0 (z 0) := by ext i; fin_cases i; simp
      have hz_norm_val : ‖z‖ = |z 0| := by
        conv_lhs => rw [hz_eq]
        exact norm_single_fin1 (z 0)
      have hz_abs_lt : |z 0| < 1 := hz_norm_val ▸ hz
      have hz_diff : ‖z' - z‖ = 1 - ‖z‖ := by
        rw [hz_norm_val]
        by_cases hsign : 0 ≤ z 0
        · have heq : z' - z = EuclideanSpace.single 0 (1 - z 0) := by
            ext i; fin_cases i; simp [z', hsign]
          have hlt1 : z 0 < 1 := by linarith [abs_of_nonneg hsign]
          rw [abs_of_nonneg hsign, heq, norm_single_fin1, abs_of_pos (by linarith)]
        · push Not at hsign
          have heq : z' - z = EuclideanSpace.single 0 (-1 - z 0) := by
            ext i; fin_cases i; simp [z', not_le.mpr hsign]
          have hgt1 : -1 < z 0 := by linarith [abs_of_neg hsign]
          rw [abs_of_neg hsign, heq, norm_single_fin1, abs_of_neg (by linarith)]
          ring
      have hle_d : ENNReal.ofReal ρ ≤ jumpVelDist (s, z, v) (0, z', 0) := by
        have h1 := hB_dist (s, z, v) hω
        rw [setDistLike_apply] at h1
        exact h1.trans (sInf_le (mem_image_of_mem (jumpVelDist (s, z, v)) hω'_compl))
      rw [hd_on_compl s z v (0, z', 0) hz hω'_compl] at hle_d
      simp only [hv_half, ↓reduceIte, hz_diff] at hle_d
      have hρ_le : ρ ≤ 1 - ‖z‖ := (ENNReal.ofReal_le_ofReal_iff (sub_pos.mpr hz).le).mp hle_d
      have hfrac : (‖v‖ - 1 / 2) / (1 - ‖z‖) ≤ (1 / 2) / ρ := by
        calc
          (‖v‖ - 1 / 2) / (1 - ‖z‖) ≤ (1 / 2) / (1 - ‖z‖) := by gcongr; linarith
          _ ≤ (1 / 2) / ρ := div_le_div_of_nonneg_left (by norm_num) hρ hρ_le
      have heq_div : (1 / 2 : ℝ) / ρ = 1 / (2 * ρ) := by ring
      linarith
  · intro s _ z _ v hv hdom
    have hz : ‖z‖ < 1 := (hdom_iff s z v).mp hdom |>.2
    dsimp [Λ, Λ₀]
    simp only [hz, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (le_max_left _ _)]
    refine max_le zero_le_one ?_
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : ‖v‖ - 1 / 2 ≤ 0) (sub_pos.mpr hz).le]
  · intro B
    set ε : ℝ := min (1 / 4) (1 / (2 * (|B| + 2)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
    have hε_B : ε ≤ 1 / (2 * (|B| + 2)) := min_le_right _ _
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 - ε)
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 - ε / 2)
    have hz_norm : ‖z‖ = 1 - ε := by
      rw [norm_single_fin1, abs_of_pos (by linarith : 0 < 1 - ε)]
    have hz_lt_one : ‖z‖ < 1 := by linarith
    have hzK : z ∈ K := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hv_lt_half : ‖v‖ < 1 / 2 := by
      rw [norm_single_fin1, abs_of_pos (by linarith : 0 < 1 / 2 - ε / 2)]
      linarith
    have hdom : (0, z, v) ∈ effectiveDom 0 1 Λ := (hdom_iff 0 z v).mpr ⟨by norm_num, hz_lt_one⟩
    have hdist_one :
        ENNReal.ofReal 1 ≤ setDistLike jumpVelDist (0, z, v) (ambientDomCompl 0 1 Λ) := by
      rw [ENNReal.ofReal_one, setDistLike_apply]
      refine le_sInf fun x hx ↦ ?_
      rcases hx with ⟨ω', hω', rfl⟩
      rw [hd_on_compl 0 z v ω' hz_lt_one hω']
      simp only [hv_lt_half.le, ↓reduceIte, le_rfl]
    have hεB_lt : 1 - (1 / 2 : ℝ) / ε < B := by
      have hinv : |B| + 2 ≤ (1 / 2 : ℝ) / ε := by
        rw [le_div_iff₀ hε_pos]
        have h := (le_div_iff₀ (by positivity : 0 < 2 * (|B| + 2))).mp hε_B
        linarith
      linarith [neg_le_abs B]
    have h1z : 1 - ‖z‖ = ε := by linarith
    have hΛ_at_z : ∀ w, Λ (0, z, w) = ENNReal.ofReal (max 0 (1 + (‖w‖ - 1 / 2) / ε)) := by
      intro w
      dsimp [Λ, Λ₀]
      simp only [hz_lt_one, ↓reduceIte, h1z]
    obtain ⟨hne, hltB⟩ := subgrad_kink_ray_lt hε_pos (by linarith) hεB_lt hΛ_at_z
    exact ⟨z, hzK, v, hv_lt_half, hdom, hdist_one, hne, hltB⟩

end SubgradientBounds

end Papers.arxiv_2201_07222
