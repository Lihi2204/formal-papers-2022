module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06385.SimplestCubic
public import Papers.arxiv_2207_06385.PerfectForms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Perfect Unary Forms in Simplest Cubic Fields (Theorem 3)

Formalizes Section 4 (`thm3`) and the Appendix of `main.tex`
(`arXiv:2207.06385`) under standard Lean axioms:
- `simplestCubicV1`, `unaryMin_rayR1`/`S1`, `minimalVectors_rayR1`/`S1`,
  `minimalVectors_rays_subset_units`: minima, minimal vectors, unitness (`𝓞 K = ℤ[θ]`, `-1 ≤ t`).
- `isPerfectUnary_rayR1`/`rayS1`/`rays`, `norm_rayR1`/`rayS1`, `homothetyInvariant_rayR1`/`rayS1`,
  `not_unaryHomothetyEquiv_rayR1_rayS1`: perfection, norms, invariants, and inequivalence.
- `facetPsi1`..`facetPsi5`, `appendix_facetPsi_traces`, `appendix_voronoi_neighbours`:
  Voronoï facet vectors `ψ₁..ψ₅` and neighbour identities.
- `thm3_perfectUnaryClassCount_eq_two`, `thm3_perfectUnaryClassCount_eq_two_of_nonneg`,
  `appendix_corollary_minimalVectors_subset_units`: `perfectUnaryClassCount K = 2` and unitness of
  minimal vectors of totally positive forms (`𝓞 K = ℤ[θ]`, all `t : ℤ`).

## Source correspondence & errata
- `main.tex`: Section 1 (`\label{thm3}`, lines 109–111), Section 4
  (line 767), and Appendix (lines 800–986).
- Theorem 3 (`main.tex:109-111`): monogenicity fails (`b = 11`, `t = 5088 ≥ 0`, `n_K ≥ 3`); holds
  under `Algebra.adjoin ℤ {θ} = ⊤`, generalized to all `t : ℤ`.
- Appendix Corollary (`main.tex:982-986`): omits `𝓞 K = ℤ[θ]` (fails at `t = 3`), repaired here.
- Appendix (`main.tex:809-980`): prose swaps `v₁, v₂, v₃` in `ψ₁, ψ₃, ψ₄` and writes `v₁²` in
  `Tr(ψ₅ v₂²) > 0`; coordinate formulas give exact traces in `appendix_facetPsi_traces`.
-/

public section

open NumberField InfinitePlace Polynomial Module
open scoped NumberField

namespace Papers.arxiv_2207_06385

private theorem coe_unit_inv {K : Type*} [Field K] (w : (𝓞 K)ˣ) :
    (((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (((w : 𝓞 K) : K))⁻¹ := eq_inv_of_mul_eq_one_left (by
  rw [← map_mul (algebraMap (𝓞 K) K), ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])

private theorem unaryTrace_coe_neg {K : Type*} [Field K] [NumberField K] (a : K) (y : 𝓞 K) :
    unaryTrace a ((-y : 𝓞 K) : K) = unaryTrace a (y : K) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
    unaryTrace_neg_right]

private theorem mem_minimalVectors_algEquiv_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) (a : K) (y : 𝓞 L) : y ∈ minimalVectors (e a) ↔
      (RingOfIntegers.mapRingEquiv e.toRingEquiv).symm y ∈ minimalVectors a := by
  have htr : unaryTrace (e a) (y : L) = unaryTrace a (e.symm (y : L)) := by
    rw [← unaryTrace_algEquiv e a (e.symm (y : L)), e.apply_symm_apply]
  rw [mem_minimalVectors_iff, mem_minimalVectors_iff, unaryMin_algEquiv, htr]; rfl

variable {K : Type*} [Field K] [NumberField K] {t : ℤ} {θ : 𝓞 K}

-- ## Minimal vectors and extreme rays

/-- The third minimal vector `v₁ = -(t + 1) + θ + σ₂(θ)` in `𝓞 K` for `r₁`. -/
def simplestCubicV1 (t : ℤ) (θ : 𝓞 K) : 𝓞 K :=
  -((t + 1 : ℤ) : 𝓞 K) + θ + simplestCubicConjGen t θ

omit [NumberField K] in
/-- Definitional unfolding lemma for `simplestCubicV1`. -/
theorem simplestCubicV1_def (t : ℤ) (θ : 𝓞 K) :
    simplestCubicV1 t θ = -((t + 1 : ℤ) : 𝓞 K) + θ + simplestCubicConjGen t θ := (rfl)

omit [NumberField K] in
/-- `simplestCubicV1 t θ` equals `(((simplestCubicConjUnit hroot)⁻¹ : (𝓞 K)ˣ) : 𝓞 K)`. -/
theorem simplestCubicV1_eq_conjUnit_inv (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    simplestCubicV1 t θ = (((simplestCubicConjUnit hroot)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
  have hmul : (simplestCubicConjUnit hroot : 𝓞 K) * simplestCubicV1 t θ = 1 := by
    apply RingOfIntegers.coe_injective
    rw [coe_simplestCubicConjUnit, simplestCubicV1_def, simplestCubicConjGen_def]
    simp only [map_mul, map_add, map_neg, map_pow, map_intCast, map_one,
      ← RingOfIntegers.coe_eq_algebraMap]; push_cast
    linear_combination ((θ : K) - (t : K) - 1) * (simplestCubicPoly_aeval_eq_zero_iff.mp hroot)
  rw [← one_mul (simplestCubicV1 t θ), ← Units.val_one,
    ← inv_mul_cancel (simplestCubicConjUnit hroot), Units.val_mul, mul_assoc, hmul, mul_one]

omit [NumberField K] in
/-- `simplestCubicV1 t θ` is a unit in `𝓞 K`. -/
theorem isUnit_simplestCubicV1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    IsUnit (simplestCubicV1 t θ) :=
  simplestCubicV1_eq_conjUnit_inv hroot ▸ Units.isUnit _

/-- Coercion of `simplestCubicV1 t θ` to `K` in cyclic coordinates. -/
theorem coe_simplestCubicV1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (simplestCubicV1 t θ : K) = simplestCubicCoord hroot hgen (-((t : ℚ) + 1)) 1 1 := by
  rw [simplestCubicV1_def, simplestCubicCoord_def]
  simp only [map_add, map_neg, map_intCast, ← RingOfIntegers.coe_eq_algebraMap,
    coe_simplestCubicConjGen hroot hgen]; push_cast; ring

private theorem coe_one_add_gen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ((1 + θ : 𝓞 K) : K) = simplestCubicCoord hroot hgen 1 1 0 := by
  rw [simplestCubicCoord_def, RingOfIntegers.coe_eq_algebraMap, map_add, map_one,
    ← RingOfIntegers.coe_eq_algebraMap]; push_cast; ring

private theorem unaryTrace_coord_one (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (b₀ b₁ b₂ : ℚ) :
    unaryTrace (simplestCubicCoord hroot hgen b₀ b₁ b₂) (1 : K) =
      3 * b₀ + (t : ℚ) * b₁ + (t : ℚ) * b₂ :=
  (unaryTrace_one_right _).trans (trace_simplestCubicCoord hroot hgen b₀ b₁ b₂)

private theorem unaryTrace_coord_gen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (b₀ b₁ b₂ : ℚ) :
    unaryTrace (simplestCubicCoord hroot hgen b₀ b₁ b₂) (θ : K) =
      ((t : ℚ) ^ 2 + 2 * t + 6) * b₀ + ((t : ℚ) ^ 3 + 3 * t ^ 2 + 9 * t + 3) * b₁ -
        ((t : ℚ) ^ 2 + 3 * t + 6) * b₂ := by
  rw [unaryTrace_def, show (θ : K) = simplestCubicCoord hroot hgen 0 1 0 by
    simp [simplestCubicCoord_def], sq, simplestCubicCoord_mul, simplestCubicCoord_mul,
    trace_simplestCubicCoord]; ring

private theorem unaryTrace_coord_v1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (b₀ b₁ b₂ : ℚ) :
    unaryTrace (simplestCubicCoord hroot hgen b₀ b₁ b₂) (simplestCubicV1 t θ : K) =
      ((t : ℚ) ^ 2 + 4 * t + 9) * b₀ - ((t : ℚ) ^ 2 + 4 * t + 12) * b₁ - ((t : ℚ) + 3) * b₂ := by
  rw [unaryTrace_def, coe_simplestCubicV1 hroot hgen, sq, simplestCubicCoord_mul,
    simplestCubicCoord_mul, trace_simplestCubicCoord]; ring

private theorem unaryTrace_coord_one_add_gen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (b₀ b₁ b₂ : ℚ) :
    unaryTrace (simplestCubicCoord hroot hgen b₀ b₁ b₂) ((1 + θ : 𝓞 K) : K) =
      ((t : ℚ) ^ 2 + 4 * t + 9) * b₀ + ((t : ℚ) ^ 3 + 5 * t ^ 2 + 14 * t + 15) * b₁ -
        ((t : ℚ) ^ 2 + 4 * t + 12) * b₂ := by
  rw [unaryTrace_def, coe_one_add_gen hroot hgen, sq, simplestCubicCoord_mul,
    simplestCubicCoord_mul, trace_simplestCubicCoord]; ring

private theorem coord_eq_zero_of_unaryTrace_rayR1_vecs
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {d₀ d₁ d₂ : ℚ} (h1 : unaryTrace (simplestCubicCoord hroot hgen d₀ d₁ d₂) (1 : K) = 0)
    (hθ : unaryTrace (simplestCubicCoord hroot hgen d₀ d₁ d₂) (θ : K) = 0)
    (hv1 : unaryTrace (simplestCubicCoord hroot hgen d₀ d₁ d₂) (simplestCubicV1 t θ : K) = 0) :
    d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 := by
  rw [unaryTrace_coord_one] at h1; rw [unaryTrace_coord_gen] at hθ
  rw [unaryTrace_coord_v1] at hv1
  have hL : ∀ x : ℚ, (((t : ℚ) ^ 2 + 3 * t + 3) * ((t : ℚ) ^ 2 + 3 * t + 9)) * x = 0 →
      x = 0 := fun x hx ↦ (mul_eq_zero.mp hx).resolve_left (mul_pos
    (by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)])
    (by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)])).ne'
  refine ⟨hL d₀ (by linear_combination (2 * (t : ℚ) ^ 2 + 7 * t + 9) * h1 + (t : ℚ) * hθ +
      ((t : ℚ) ^ 2 + t) * hv1),
    hL d₁ (by linear_combination ((t : ℚ) ^ 2 + 3 * t + 4) * h1 + ((t : ℚ) + 1) * hθ -
      ((t : ℚ) + 2) * hv1),
    hL d₂ (by linear_combination ((t : ℚ) ^ 3 + 5 * t ^ 2 + 12 * t + 11) * h1 -
      ((t : ℚ) + 4) * hθ - (2 * (t : ℚ) + 1) * hv1)⟩

private theorem eq_zero_of_unaryTrace_rayR1_vecs (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {d : K} (h1 : unaryTrace d (1 : K) = 0)
    (hθ : unaryTrace d (θ : K) = 0) (hv1 : unaryTrace d (simplestCubicV1 t θ : K) = 0) :
    d = 0 := by
  obtain ⟨d₀, d₁, d₂, rfl⟩ := exists_simplestCubicCoord hroot hgen d
  obtain ⟨rfl, rfl, rfl⟩ := coord_eq_zero_of_unaryTrace_rayR1_vecs hroot hgen h1 hθ hv1
  simp [simplestCubicCoord_def]

private theorem eq_zero_of_unaryTrace_rayS1_vecs (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {d : K} (h1 : unaryTrace d (1 : K) = 0)
    (hθ : unaryTrace d (θ : K) = 0) (hv4 : unaryTrace d ((1 + θ : 𝓞 K) : K) = 0) :
    d = 0 := by
  obtain ⟨d₀, d₁, d₂, rfl⟩ := exists_simplestCubicCoord hroot hgen d
  rw [unaryTrace_coord_one] at h1; rw [unaryTrace_coord_gen] at hθ
  rw [unaryTrace_coord_one_add_gen] at hv4
  have hL : ∀ x : ℚ, (2 * ((t : ℚ) ^ 2 + 3 * t + 9)) * x = 0 → x = 0 := fun x hx ↦
    (mul_eq_zero.mp hx).resolve_left (by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)])
  rw [hL d₀ (by linear_combination ((t : ℚ) ^ 2 - t + 6) * h1 + ((t : ℚ) ^ 2 + 3 * t) * hθ -
      ((t : ℚ) ^ 2 + t) * hv4),
    hL d₁ (by linear_combination (-(t : ℚ) + 2) * h1 - ((t : ℚ) + 4) * hθ + ((t : ℚ) + 2) * hv4),
    hL d₂ (by linear_combination 7 * h1 - (2 * (t : ℚ) + 5) * hθ + (2 * (t : ℚ) + 1) * hv4),
    simplestCubicCoord_def]; simp

private theorem simplestCubicCoord_injective (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a₀ a₁ a₂ b₀ b₁ b₂ : ℚ}
    (heq : simplestCubicCoord hroot hgen a₀ a₁ a₂ = simplestCubicCoord hroot hgen b₀ b₁ b₂) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have hsub : simplestCubicCoord hroot hgen (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) = 0 := by
    simp only [simplestCubicCoord_def] at heq ⊢; push_cast; linear_combination heq
  obtain ⟨hc0, hc1, hc2⟩ := coord_eq_zero_of_unaryTrace_rayR1_vecs hroot hgen
    (d₀ := a₀ - b₀) (d₁ := a₁ - b₁) (d₂ := a₂ - b₂) (by rw [hsub, unaryTrace_zero_left])
    (by rw [hsub, unaryTrace_zero_left]) (by rw [hsub, unaryTrace_zero_left])
  exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hc1, sub_eq_zero.mp hc2⟩

private theorem rayR1_eq_coord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayR1 hroot hgen = simplestCubicCoord hroot hgen 3 1 ((t : ℚ) + 2) := by
  refine (sub_eq_zero.mp (eq_zero_of_unaryTrace_rayR1_vecs hroot hgen ?_ ?_ ?_)).symm <;>
    simp only [unaryTrace_sub_left, unaryTrace_coord_one, unaryTrace_coord_gen,
      unaryTrace_coord_v1]
  · rw [show (1 : K) = simplestCubicCoord hroot hgen 1 0 0 by simp [simplestCubicCoord_def],
      unaryTrace_rayR1_eq_sos]; ring
  · rw [show (θ : K) = simplestCubicCoord hroot hgen 0 1 0 by simp [simplestCubicCoord_def],
      unaryTrace_rayR1_eq_sos]; ring
  · rw [coe_simplestCubicV1 hroot hgen, unaryTrace_rayR1_eq_sos]; ring

private theorem rayS1_eq_coord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayS1 hroot hgen = simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + t + 6) (-t) 3 := by
  refine (sub_eq_zero.mp (eq_zero_of_unaryTrace_rayS1_vecs hroot hgen ?_ ?_ ?_)).symm <;>
    simp only [unaryTrace_sub_left, unaryTrace_coord_one, unaryTrace_coord_gen,
      unaryTrace_coord_one_add_gen]
  · rw [show (1 : K) = simplestCubicCoord hroot hgen 1 0 0 by simp [simplestCubicCoord_def],
      unaryTrace_rayS1_eq_sos]; ring
  · rw [show (θ : K) = simplestCubicCoord hroot hgen 0 1 0 by simp [simplestCubicCoord_def],
      unaryTrace_rayS1_eq_sos]; ring
  · rw [coe_one_add_gen hroot hgen, unaryTrace_rayS1_eq_sos]; ring

private theorem sigma_simplestCubicCoord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ : ℚ) :
    simplestCubicAut hroot hgen (simplestCubicCoord hroot hgen a₀ a₁ a₂) =
      simplestCubicCoord hroot hgen (a₀ + (t : ℚ) * a₂) (-a₂) (a₁ - a₂) := by
  have h2 : simplestCubicAut hroot hgen (simplestCubicAut hroot hgen (θ : K)) =
      (t : K) - (θ : K) - simplestCubicAut hroot hgen (θ : K) := by
    change (simplestCubicAut hroot hgen ^ 2) (θ : K) = _
    linear_combination (simplestCubicAut_sum_and_prod_gen hroot hgen).1
  simp only [simplestCubicCoord_def, map_add, map_mul, map_ratCast, h2]; push_cast; ring

private theorem rayR2_eq_coord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : rayR2 hroot hgen = simplestCubicCoord hroot hgen
      ((t : ℚ) ^ 2 + 2 * t + 3) (-((t : ℚ) + 2)) (-((t : ℚ) + 1)) := by
  rw [← (rays_galois_and_unit_orbits hroot hgen).1, rayR1_eq_coord, sigma_simplestCubicCoord]
  congr 1 <;> ring

private theorem rayR3_eq_coord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayR3 hroot hgen = simplestCubicCoord hroot hgen ((t : ℚ) + 3) ((t : ℚ) + 1) (-1) := by
  rw [← (rays_galois_and_unit_orbits hroot hgen).2.1, rayR2_eq_coord, sigma_simplestCubicCoord]
  congr 1 <;> ring

private theorem rayS3_eq_coord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayS3 hroot hgen = simplestCubicCoord hroot hgen ((t : ℚ) + 6) ((t : ℚ) + 3) t := by
  have h := rays_galois_and_unit_orbits hroot hgen
  rw [← h.2.2.2.2.1, ← h.2.2.2.1, rayS1_eq_coord, sigma_simplestCubicCoord,
    sigma_simplestCubicCoord]; congr 1 <;> ring

private theorem int_sq_le_two_cases {z : ℤ} (hz : z ^ 2 ≤ 2) : z = 0 ∨ z = 1 ∨ z = -1 := by
  by_contra h; have h2 : 2 ≤ |z| := by rcases abs_cases z with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  nlinarith [sq_abs z]

private theorem unaryMin_eq_trace_of_le (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {r : K} (hr : IsTotallyPositive r)
    (hle : ∀ x : 𝓞 K, x ≠ 0 → Algebra.trace ℚ K r ≤ unaryTrace r (x : K)) :
    unaryMin r = Algebra.trace ℚ K r :=
  let _ := isTotallyReal_of_simplestCubic hroot hgen
  (unaryMin_isLeast hr).unique ⟨⟨1, one_ne_zero, by simp⟩, fun _ ⟨x, hx, hq⟩ ↦ hq ▸ hle x hx⟩

/-- Exact minimum `unaryMin (rayR1 hroot _) = t^2 + 3t + 9` when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem unaryMin_rayR1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    unaryMin (rayR1 hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)) =
      (t : ℚ) ^ 2 + 3 * t + 9 := by
  let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  rw [unaryMin_eq_trace_of_le hroot hgen (rays_isTotallyPositive hroot hgen).1
    (fun _ hx ↦ (rays_trace_le_of_mem_adjoin hroot hgen ht (hint ▸ Algebra.mem_top) hx).1)]
  exact (trace_rays_of_simplestCubic hroot hgen).1

private theorem coe_eq_coord_cases (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {x : 𝓞 K} {a₀ a₁ : ℤ}
    (hx : (x : K) = simplestCubicCoord hroot hgen a₀ a₁ ((0 : ℤ) : ℚ)) :
    (a₀ = 1 → a₁ = 0 → x = 1) ∧ (a₀ = -1 → a₁ = 0 → x = -1) ∧
      (a₀ = 0 → a₁ = 1 → x = θ) ∧ (a₀ = 0 → a₁ = -1 → x = -θ) ∧
      (a₀ = 1 → a₁ = 1 → x = 1 + θ) ∧ (a₀ = -1 → a₁ = -1 → x = -(1 + θ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl rfl <;> apply RingOfIntegers.coe_injective <;>
    simp only [← RingOfIntegers.coe_eq_algebraMap] <;>
    rw [hx, simplestCubicCoord_def] <;> push_cast <;> ring

/-- Exact minimal vectors of `rayR1` when `𝓞 K = ℤ[θ]` and `-1 ≤ t`:
`{1, -1, θ, -θ, (σ₂(θ))⁻¹, -(σ₂(θ))⁻¹}`. -/
theorem minimalVectors_rayR1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) {x : 𝓞 K} :
    x ∈ minimalVectors (rayR1 hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)) ↔
      x ∈ ({1, -1, θ, -θ, (((simplestCubicConjUnit hroot)⁻¹ : (𝓞 K)ˣ) : 𝓞 K),
        -(((simplestCubicConjUnit hroot)⁻¹ : (𝓞 K)ˣ) : 𝓞 K)} : Set (𝓞 K)) := by
  let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  rw [mem_minimalVectors_iff, unaryMin_rayR1 hroot hint ht]
  have hDpos : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hx
    obtain ⟨x₀, x₁, x₂, hxeq⟩ :=
      exists_int_simplestCubicCoord_of_mem_adjoin hroot hgen (hint ▸ Algebra.mem_top : x ∈ _)
    rw [hxeq, unaryTrace_rayR1_eq_sos] at hx
    have hsos : (x₀ + (t + 1) * x₂) ^ 2 + (x₁ - x₂) ^ 2 + x₂ ^ 2 = 1 := by
      exact_mod_cast (mul_left_cancel₀ hDpos.ne' (by push_cast; linarith) :
        (((x₀ + (t + 1) * x₂) ^ 2 + (x₁ - x₂) ^ 2 + x₂ ^ 2 : ℤ) : ℚ) = 1)
    rcases int_sq_le_two_cases (z := x₂)
        (by nlinarith [sq_nonneg (x₀ + (t + 1) * x₂), sq_nonneg (x₁ - x₂)]) with rfl | rfl | rfl
    · simp only [mul_zero, add_zero, sub_zero] at hsos
      rcases int_sq_le_two_cases (z := x₀) (by nlinarith [sq_nonneg x₁]) with rfl | rfl | rfl <;>
        rcases int_sq_le_two_cases (z := x₁) (by nlinarith) with rfl | rfl | rfl <;>
        first
        | (norm_num at hsos; done)
        | simp [(coe_eq_coord_cases hroot hgen hxeq).1 rfl rfl]
        | simp [(coe_eq_coord_cases hroot hgen hxeq).2.1 rfl rfl]
        | simp [(coe_eq_coord_cases hroot hgen hxeq).2.2.1 rfl rfl]
        | simp [(coe_eq_coord_cases hroot hgen hxeq).2.2.2.1 rfl rfl]
    · have : x₀ = -(t + 1) ∧ x₁ = 1 := by
        constructor <;> nlinarith [sq_nonneg (x₀ + t + 1), sq_nonneg (x₁ - 1)]
      rw [← simplestCubicV1_eq_conjUnit_inv hroot, show x = simplestCubicV1 t θ from
        RingOfIntegers.coe_injective (by
          simp only [← RingOfIntegers.coe_eq_algebraMap]
          rw [coe_simplestCubicV1 hroot hgen, hxeq, this.1, this.2]; push_cast; rfl)]; simp
    · have : x₀ = t + 1 ∧ x₁ = -1 := by
        constructor <;> nlinarith [sq_nonneg (x₀ - t - 1), sq_nonneg (x₁ + 1)]
      rw [← simplestCubicV1_eq_conjUnit_inv hroot, show x = -simplestCubicV1 t θ from
        RingOfIntegers.coe_injective (by
          simp only [map_neg, ← RingOfIntegers.coe_eq_algebraMap]
          rw [hxeq, coe_simplestCubicV1 hroot hgen, this.1, this.2, simplestCubicCoord_def,
            simplestCubicCoord_def]; push_cast; ring)]; simp
  · rintro (h | h | h | h | h | h) <;> rw [h] <;>
      (try rw [← simplestCubicV1_eq_conjUnit_inv hroot]) <;> (try rw [unaryTrace_coe_neg]) <;>
      first
      | simpa [unaryTrace_one_right] using (trace_rays_of_simplestCubic hroot hgen).1
      | (rw [show (θ : K) = simplestCubicCoord hroot hgen 0 1 0 by
          simp [simplestCubicCoord_def], unaryTrace_rayR1_eq_sos]; ring)
      | (rw [coe_simplestCubicV1 hroot hgen, unaryTrace_rayR1_eq_sos]; ring)

/-- Exact minimum `unaryMin (rayS1 hroot _) = 2 * (t^2 + 3t + 9)` when `𝓞 K = ℤ[θ]` and
`-1 ≤ t`. -/
theorem unaryMin_rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    unaryMin (rayS1 hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)) =
      2 * ((t : ℚ) ^ 2 + 3 * t + 9) := by
  let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  rw [unaryMin_eq_trace_of_le hroot hgen (rays_isTotallyPositive hroot hgen).2.2.2.1 (fun _ hx ↦
    (rays_trace_le_of_mem_adjoin hroot hgen ht (hint ▸ Algebra.mem_top) hx).2.2.2.1)]
  exact (trace_rays_of_simplestCubic hroot hgen).2.2.2.1

/-- Exact minimal vectors of `rayS1` when `𝓞 K = ℤ[θ]` and `-1 ≤ t`:
`{1, -1, θ, -θ, 1 + θ, -(1 + θ)}`. -/
theorem minimalVectors_rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) {x : 𝓞 K} :
    x ∈ minimalVectors (rayS1 hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)) ↔
      x ∈ ({1, -1, θ, -θ, 1 + θ, -(1 + θ)} : Set (𝓞 K)) := by
  let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  rw [mem_minimalVectors_iff, unaryMin_rayS1 hroot hint ht]
  have hDpos : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hx
    obtain ⟨x₀, x₁, x₂, hxeq⟩ :=
      exists_int_simplestCubicCoord_of_mem_adjoin hroot hgen (hint ▸ Algebra.mem_top : x ∈ _)
    rw [hxeq, unaryTrace_rayS1_eq_sos] at hx
    have hsos : (x₀ - x₁ + x₂) ^ 2 + (x₀ + (t + 1) * x₂) ^ 2 + x₁ ^ 2 + (t + 3) * x₂ ^ 2 = 2 := by
      exact_mod_cast (mul_left_cancel₀ hDpos.ne' (by push_cast; linarith) :
        (((x₀ - x₁ + x₂) ^ 2 + (x₀ + (t + 1) * x₂) ^ 2 + x₁ ^ 2 + (t + 3) * x₂ ^ 2 : ℤ) : ℚ) = 2)
    have hx2_zero : x₂ = 0 := by
      by_contra hx2ne
      have hx2_sq : 1 ≤ x₂ ^ 2 := by nlinarith [Int.one_le_abs hx2ne, sq_abs x₂]
      rcases eq_or_lt_of_le (by omega : 2 ≤ t + 3) with ht3eq | _
      · have ht1 : t = -1 := by omega
        subst ht1
        have : x₀ = 0 ∧ x₁ = 0 := ⟨by nlinarith [sq_nonneg (x₀ - x₁ + x₂), sq_nonneg x₁],
          by nlinarith [sq_nonneg (x₀ - x₁ + x₂), sq_nonneg x₀]⟩
        rcases this with ⟨rfl, rfl⟩; nlinarith [sq_nonneg x₂]
      · nlinarith [sq_nonneg (x₀ - x₁ + x₂), sq_nonneg (x₀ + (t + 1) * x₂), sq_nonneg x₁]
    subst hx2_zero; simp only [mul_zero, add_zero, zero_pow two_ne_zero] at hsos
    rcases int_sq_le_two_cases (z := x₀)
        (by nlinarith [sq_nonneg (x₀ - x₁), sq_nonneg x₁]) with rfl | rfl | rfl <;>
      rcases int_sq_le_two_cases (z := x₁) (by nlinarith [sq_nonneg x₁]) with rfl | rfl | rfl <;>
      first
      | (norm_num at hsos; done)
      | simp [(coe_eq_coord_cases hroot hgen hxeq).1 rfl rfl]
      | simp [(coe_eq_coord_cases hroot hgen hxeq).2.1 rfl rfl]
      | simp [(coe_eq_coord_cases hroot hgen hxeq).2.2.1 rfl rfl]
      | simp [(coe_eq_coord_cases hroot hgen hxeq).2.2.2.1 rfl rfl]
      | simp [(coe_eq_coord_cases hroot hgen hxeq).2.2.2.2.1 rfl rfl]
      | simp [(coe_eq_coord_cases hroot hgen hxeq).2.2.2.2.2 rfl rfl]
  · rintro (h | h | h | h | h | h) <;> rw [h] <;> (try rw [unaryTrace_coe_neg]) <;>
      first
      | simpa [unaryTrace_one_right] using (trace_rays_of_simplestCubic hroot hgen).2.2.2.1
      | (rw [show (θ : K) = simplestCubicCoord hroot hgen 0 1 0 by
          simp [simplestCubicCoord_def], unaryTrace_rayS1_eq_sos]; ring)
      | (rw [coe_one_add_gen hroot hgen, unaryTrace_rayS1_eq_sos]; ring)

/-- When `𝓞 K = ℤ[θ]` and `-1 ≤ t`, every minimal vector of any of the six extreme rays
`r₁, r₂, r₃, s₁, s₂, s₃` is a unit in `𝓞 K`. -/
theorem minimalVectors_rays_subset_units (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    (∀ x ∈ minimalVectors (rayR1 hroot hgen), IsUnit x) ∧
      (∀ x ∈ minimalVectors (rayR2 hroot hgen), IsUnit x) ∧
      (∀ x ∈ minimalVectors (rayR3 hroot hgen), IsUnit x) ∧
      (∀ x ∈ minimalVectors (rayS1 hroot hgen), IsUnit x) ∧
      (∀ x ∈ minimalVectors (rayS2 hroot hgen), IsUnit x) ∧
      (∀ x ∈ minimalVectors (rayS3 hroot hgen), IsUnit x) := by
  intro hgen
  have hr1 : ∀ x ∈ minimalVectors (rayR1 hroot hgen), IsUnit x := fun x hx ↦ by
    rcases (minimalVectors_rayR1 hroot hint ht).mp hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try apply IsUnit.neg) <;>
      first | exact isUnit_one | exact isUnit_of_simplestCubicPoly hroot | exact Units.isUnit _
  have hs1 : ∀ x ∈ minimalVectors (rayS1 hroot hgen), IsUnit x := fun x hx ↦ by
    rcases (minimalVectors_rayS1 hroot hint ht).mp hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try apply IsUnit.neg) <;>
      first | exact isUnit_one | exact isUnit_of_simplestCubicPoly hroot |
        exact isUnit_one_add_of_simplestCubicPoly hroot
  let σ := simplestCubicAut hroot hgen; let oe := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  obtain ⟨hr12, hr23, _, hs12, hs23, _⟩ := rays_galois_and_unit_orbits hroot hgen
  have hstep : ∀ {a b : K}, σ a = b → (∀ x ∈ minimalVectors a, IsUnit x) →
      ∀ y ∈ minimalVectors b, IsUnit y := fun hab ha y hy ↦ by
    rw [← hab, mem_minimalVectors_algEquiv_iff] at hy; simpa [oe] using (ha _ hy).map oe
  have hr2 := hstep hr12 hr1; have hs2 := hstep hs12 hs1
  exact ⟨hr1, hr2, hstep hr23 hr2, hs1, hs2, hstep hs23 hs2⟩

-- ## Perfection, norms, and homothety invariants

/-- The extreme ray `rayR1` defines a perfect unary form when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem isPerfectUnary_rayR1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    IsPerfectUnary (rayR1 hroot hgen) := by
  intro hgen; have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  rw [isPerfectUnary_iff_forall_trace_eq]
  refine ⟨(rays_isTotallyPositive hroot hgen).1, fun b hb ↦ sub_eq_zero.mp ?_⟩
  have hsub : ∀ {y : 𝓞 K}, y ∈ minimalVectors (rayR1 hroot hgen) →
      unaryTrace (b - rayR1 hroot hgen) (y : K) = 0 := fun hy ↦ by
    rw [unaryTrace_sub_left, hb _ hy, (mem_minimalVectors_iff _ _).mp hy, sub_self]
  refine eq_zero_of_unaryTrace_rayR1_vecs hroot hgen
    (by simpa using hsub (y := 1) ((minimalVectors_rayR1 hroot hint ht).mpr (by simp)))
    (hsub (y := θ) ((minimalVectors_rayR1 hroot hint ht).mpr (by simp)))
    (hsub ((minimalVectors_rayR1 hroot hint ht).mpr
      (by simp [simplestCubicV1_eq_conjUnit_inv hroot])))

/-- The extreme ray `rayS1` defines a perfect unary form when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem isPerfectUnary_rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    IsPerfectUnary (rayS1 hroot hgen) := by
  intro hgen; have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  rw [isPerfectUnary_iff_forall_trace_eq]
  refine ⟨(rays_isTotallyPositive hroot hgen).2.2.2.1, fun b hb ↦ sub_eq_zero.mp ?_⟩
  have hsub : ∀ {y : 𝓞 K}, y ∈ minimalVectors (rayS1 hroot hgen) →
      unaryTrace (b - rayS1 hroot hgen) (y : K) = 0 := fun hy ↦ by
    rw [unaryTrace_sub_left, hb _ hy, (mem_minimalVectors_iff _ _).mp hy, sub_self]
  exact eq_zero_of_unaryTrace_rayS1_vecs hroot hgen
    (by simpa using hsub (y := 1) ((minimalVectors_rayS1 hroot hint ht).mpr (by simp)))
    (hsub (y := θ) ((minimalVectors_rayS1 hroot hint ht).mpr (by simp)))
    (hsub (y := 1 + θ) ((minimalVectors_rayS1 hroot hint ht).mpr (by simp)))

/-- All six extreme rays `r₁..s₃` are perfect unary forms when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem isPerfectUnary_rays (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    IsPerfectUnary (rayR1 hroot hgen) ∧ IsPerfectUnary (rayR2 hroot hgen) ∧
      IsPerfectUnary (rayR3 hroot hgen) ∧ IsPerfectUnary (rayS1 hroot hgen) ∧
      IsPerfectUnary (rayS2 hroot hgen) ∧ IsPerfectUnary (rayS3 hroot hgen) := by
  intro hgen; let σ := simplestCubicAut hroot hgen
  obtain ⟨hr12, hr23, _, hs12, hs23, _⟩ := rays_galois_and_unit_orbits hroot hgen
  have hr2 := hr12 ▸ isPerfectUnary_map_algEquiv σ (isPerfectUnary_rayR1 hroot hint ht)
  have hs2 := hs12 ▸ isPerfectUnary_map_algEquiv σ (isPerfectUnary_rayS1 hroot hint ht)
  exact ⟨isPerfectUnary_rayR1 hroot hint ht, hr2, hr23 ▸ isPerfectUnary_map_algEquiv σ hr2,
    isPerfectUnary_rayS1 hroot hint ht, hs2, hs23 ▸ isPerfectUnary_map_algEquiv σ hs2⟩

private theorem norm_eq_of_galois_prod (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {x : K} {q : ℚ}
    (hq : x * simplestCubicAut hroot hgen x * (simplestCubicAut hroot hgen ^ 2) x = (q : K)) :
    Algebra.norm ℚ x = q := by
  classical
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  obtain ⟨h01, h12, h02, hcov⟩ := realEmbeddings_eq_orbit_of_simplestCubic hroot hgen σ₀
  let σ := simplestCubicAut hroot hgen
  let σ₁ := σ₀.comp σ.toRingHom; let σ₂ := σ₀.comp (σ ^ 2).toRingHom
  have huniv : (Finset.univ : Finset (K →+* ℝ)) = {σ₀, σ₁, σ₂} := by
    ext τ; simpa [σ₁, σ₂, σ] using hcov τ
  have hnot0 : σ₀ ∉ ({σ₁, σ₂} : Finset (K →+* ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  have hprod := prod_ringHom_real_eq_norm x
  rw [huniv, Finset.prod_insert hnot0, Finset.prod_pair h12] at hprod
  exact Rat.cast_injective (α := ℝ) (hprod.trans (by
    simpa [σ₁, σ₂, mul_assoc] using congrArg σ₀ hq))

/-- Exact field norm `Algebra.norm ℚ (rayR1 hroot hgen) = t^2 + 3t + 9` for all `t : ℤ`. -/
theorem norm_rayR1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.norm ℚ (rayR1 hroot hgen) = (t : ℚ) ^ 2 + 3 * t + 9 := by
  refine norm_eq_of_galois_prod hroot hgen ?_
  obtain ⟨hr12, hr23, _⟩ := rays_galois_and_unit_orbits hroot hgen
  rw [hr12, sq, AlgEquiv.mul_apply, hr12, hr23, rayR1_eq_coord, rayR2_eq_coord, rayR3_eq_coord,
    simplestCubicCoord_mul, simplestCubicCoord_mul, simplestCubicCoord_def]; push_cast; ring

/-- Exact field norm `Algebra.norm ℚ (rayS1 hroot hgen) = (t^2 + 3t + 9)^2` for all `t : ℤ`. -/
theorem norm_rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.norm ℚ (rayS1 hroot hgen) = ((t : ℚ) ^ 2 + 3 * t + 9) ^ 2 := by
  have hs1 : rayS1 hroot hgen = rayR1 hroot hgen * rayR2 hroot hgen := by
    rw [rayS1_eq_coord, rayR1_eq_coord, rayR2_eq_coord, simplestCubicCoord_mul]; congr 1 <;> ring
  have hnr2 : Algebra.norm ℚ (rayR2 hroot hgen) = Algebra.norm ℚ (rayR1 hroot hgen) := by
    rw [← (rays_galois_and_unit_orbits hroot hgen).1, Algebra.norm_eq_of_algEquiv]
  rw [hs1, map_mul, hnr2, norm_rayR1]; ring

/-- Homothety invariant of `rayR1`: `(t^2 + 3t + 9)^2` when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem homothetyInvariant_rayR1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    homothetyInvariant (rayR1 hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)) =
      ((t : ℚ) ^ 2 + 3 * t + 9) ^ 2 := by
  have hDpos : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]
  rw [homothetyInvariant_def, unaryMin_rayR1 hroot hint ht, norm_rayR1,
    finrank_eq_three_of_simplestCubic hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)]
  field_simp [hDpos.ne']

/-- Homothety invariant of `rayS1`: `8 * (t^2 + 3t + 9)` when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem homothetyInvariant_rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    homothetyInvariant (rayS1 hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)) =
      8 * ((t : ℚ) ^ 2 + 3 * t + 9) := by
  have hDpos : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]
  rw [homothetyInvariant_def, unaryMin_rayS1 hroot hint ht, norm_rayS1,
    finrank_eq_three_of_simplestCubic hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)]
  field_simp [hDpos.ne']; ring

/-- `rayR1` and `rayS1` are never homothety-equivalent when `𝓞 K = ℤ[θ]` and `-1 ≤ t`. -/
theorem not_unaryHomothetyEquiv_rayR1_rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    ¬ UnaryHomothetyEquiv (rayR1 hroot hgen) (rayS1 hroot hgen) := by
  intro hgen heqv
  have hinv := homothetyInvariant_eq_of_unaryHomothetyEquiv heqv
  rw [homothetyInvariant_rayR1 hroot hint ht, homothetyInvariant_rayS1 hroot hint ht] at hinv
  have hDpos : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]
  have hD8 : (t : ℚ) ^ 2 + 3 * t + 9 = 8 := mul_right_cancel₀ hDpos.ne' (by linarith)
  have hz : (2 * t + 3) ^ 2 = 5 := by exact_mod_cast (by linarith : (2 * (t : ℚ) + 3) ^ 2 = 5)
  rcases (by omega : t = -1 ∨ 0 ≤ t) with rfl | _ <;> nlinarith

-- ## Appendix Voronoï facets and neighbours

/-- Appendix facet vector `ψ₁` along `L(v₁, v₃) ∩ Π_{r₁}`. -/
noncomputable def facetPsi1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K := simplestCubicCoord hroot hgen
  (2 * (t : ℚ) ^ 2 + 7 * t + 9) ((t : ℚ) ^ 2 + 3 * t + 4) ((t : ℚ) ^ 3 + 5 * t ^ 2 + 12 * t + 11)

/-- Definitional unfolding lemma for `facetPsi1`. -/
theorem facetPsi1_def (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : facetPsi1 hroot hgen = simplestCubicCoord hroot hgen
      (2 * (t : ℚ) ^ 2 + 7 * t + 9) ((t : ℚ) ^ 2 + 3 * t + 4)
      ((t : ℚ) ^ 3 + 5 * t ^ 2 + 12 * t + 11) := (rfl)

/-- Appendix facet vector `ψ₂` along `L(v₁, v₂) ∩ Π_{r₁}`. -/
noncomputable def facetPsi2 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen t ((t : ℚ) + 1) (-((t : ℚ) + 4))

/-- Definitional unfolding lemma for `facetPsi2`. -/
theorem facetPsi2_def (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : facetPsi2 hroot hgen =
      simplestCubicCoord hroot hgen t ((t : ℚ) + 1) (-((t : ℚ) + 4)) := (rfl)

/-- Appendix facet vector `ψ₃` along `L(v₂, v₃) ∩ Π_{r₁}`. -/
noncomputable def facetPsi3 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + t) (-((t : ℚ) + 2)) (-(2 * (t : ℚ) + 1))

/-- Definitional unfolding lemma for `facetPsi3`. -/
theorem facetPsi3_def (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : facetPsi3 hroot hgen =
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + t) (-((t : ℚ) + 2)) (-(2 * (t : ℚ) + 1)) := (rfl)

/-- Appendix facet vector `ψ₄` along `L(v₂, v₄) ∩ Π_{s₁}`. -/
noncomputable def facetPsi4 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + 3 * t) (-((t : ℚ) + 4)) (-(2 * (t : ℚ) + 5))

/-- Definitional unfolding lemma for `facetPsi4`. -/
theorem facetPsi4_def (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : facetPsi4 hroot hgen =
      simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + 3 * t) (-((t : ℚ) + 4))
        (-(2 * (t : ℚ) + 5)) := (rfl)

/-- Appendix facet vector `ψ₅` along `L(v₃, v₄) ∩ Π_{s₁}`. -/
noncomputable def facetPsi5 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 - t + 6) (-(t : ℚ) + 2) 7

/-- Definitional unfolding lemma for `facetPsi5`. -/
theorem facetPsi5_def (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : facetPsi5 hroot hgen =
      simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 - t + 6) (-(t : ℚ) + 2) 7 := (rfl)

/-- Exact facet trace equations and strict positivity inequalities for `facetPsi1` .. `facetPsi5`
at `v₁ = simplestCubicV1 t θ`, `1`, `θ`, and `1 + θ`. -/
theorem appendix_facetPsi_traces (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let v1 := (simplestCubicV1 t θ : K); let v4 := ((1 + θ : 𝓞 K) : K)
    let L := ((t : ℚ) ^ 2 + 3 * t + 3) * ((t : ℚ) ^ 2 + 3 * t + 9)
    let D := (t : ℚ) ^ 2 + 3 * t + 9
    (unaryTrace (facetPsi1 hroot hgen) v1 = 0 ∧ unaryTrace (facetPsi1 hroot hgen) (θ : K) = 0 ∧
        unaryTrace (facetPsi1 hroot hgen) (1 : K) = L ∧
        0 < unaryTrace (facetPsi1 hroot hgen) (1 : K)) ∧
      (unaryTrace (facetPsi2 hroot hgen) v1 = 0 ∧ unaryTrace (facetPsi2 hroot hgen) (1 : K) = 0 ∧
        unaryTrace (facetPsi2 hroot hgen) (θ : K) = L ∧
        0 < unaryTrace (facetPsi2 hroot hgen) (θ : K)) ∧
      (unaryTrace (facetPsi3 hroot hgen) (1 : K) = 0 ∧
        unaryTrace (facetPsi3 hroot hgen) (θ : K) = 0 ∧
        unaryTrace (facetPsi3 hroot hgen) v1 = L ∧ 0 < unaryTrace (facetPsi3 hroot hgen) v1) ∧
      (unaryTrace (facetPsi4 hroot hgen) (1 : K) = 0 ∧ unaryTrace (facetPsi4 hroot hgen) v4 = 0 ∧
        unaryTrace (facetPsi4 hroot hgen) (θ : K) = 2 * D ∧
        0 < unaryTrace (facetPsi4 hroot hgen) (θ : K)) ∧
      (unaryTrace (facetPsi5 hroot hgen) (θ : K) = 0 ∧ unaryTrace (facetPsi5 hroot hgen) v4 = 0 ∧
        unaryTrace (facetPsi5 hroot hgen) (1 : K) = 2 * D ∧
        0 < unaryTrace (facetPsi5 hroot hgen) (1 : K)) := by
  have hD : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]
  have hL : (0 : ℚ) < ((t : ℚ) ^ 2 + 3 * t + 3) * ((t : ℚ) ^ 2 + 3 * t + 9) :=
    mul_pos (by nlinarith [sq_nonneg ((t : ℚ) + 3 / 2)]) hD
  ring_nf at hD hL
  simp only [facetPsi1_def, facetPsi2_def, facetPsi3_def, facetPsi4_def, facetPsi5_def,
    unaryTrace_coord_v1, unaryTrace_coord_gen, unaryTrace_coord_one, unaryTrace_coord_one_add_gen]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨by ring, by ring, by ring, by ring_nf; linarith⟩

/-- The five Appendix Voronoï neighbour identities (`N₁` .. `N₅`) for `rayR1` and `rayS1`. -/
theorem appendix_voronoi_neighbours (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let σ := simplestCubicAut hroot hgen
    rayR1 hroot hgen + (1 / 2 : K) * facetPsi1 hroot hgen =
        (1 / 2 : K) * rayS1 hroot hgen * σ (θ : K) ^ 2 ∧
      rayR1 hroot hgen + (1 / 2 : K) * facetPsi2 hroot hgen = (1 / 2 : K) * rayS3 hroot hgen ∧
      rayR1 hroot hgen + (1 / 2 : K) * facetPsi3 hroot hgen = (1 / 2 : K) * rayS1 hroot hgen ∧
      rayS1 hroot hgen + facetPsi4 hroot hgen = 2 * rayR1 hroot hgen * (σ (θ : K))⁻¹ ^ 2 ∧
      rayS1 hroot hgen + facetPsi5 hroot hgen =
        2 * rayR1 hroot hgen * (θ : K)⁻¹ ^ 2 * (σ (θ : K))⁻¹ ^ 2 := by
  intro σ
  have hσ2 : σ (θ : K) ^ 2 =
      simplestCubicCoord hroot hgen 0 0 1 * simplestCubicCoord hroot hgen 0 0 1 := by
    rw [sq]; simp [simplestCubicCoord_def, σ]
  have hσinv : (σ (θ : K))⁻¹ = simplestCubicCoord hroot hgen (-((t : ℚ) + 1)) 1 1 := by
    rw [← coe_simplestCubicConjGen hroot hgen, ← coe_simplestCubicConjUnit hroot, ← coe_unit_inv,
      ← simplestCubicV1_eq_conjUnit_inv, coe_simplestCubicV1]
  have hθinv : (θ : K)⁻¹ = simplestCubicCoord hroot hgen (-1) 0 (-1) :=
    inv_eq_of_mul_eq_one_right (by
      rw [show (θ : K) = simplestCubicCoord hroot hgen 0 1 0 by simp [simplestCubicCoord_def],
        simplestCubicCoord_mul, simplestCubicCoord_def]; push_cast; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rayR1_eq_coord, facetPsi1_def, rayS1_eq_coord, hσ2, simplestCubicCoord_mul,
      mul_assoc (1 / 2 : K), simplestCubicCoord_mul]; simp only [simplestCubicCoord_def]
    push_cast; ring
  · rw [rayR1_eq_coord, facetPsi2_def, rayS3_eq_coord]; simp only [simplestCubicCoord_def]
    push_cast; ring
  · rw [rayR1_eq_coord, facetPsi3_def, rayS1_eq_coord]; simp only [simplestCubicCoord_def]
    push_cast; ring
  · rw [rayS1_eq_coord, facetPsi4_def, rayR1_eq_coord, sq ((σ (θ : K))⁻¹), hσinv,
      simplestCubicCoord_mul, mul_assoc (2 : K), simplestCubicCoord_mul]
    simp only [simplestCubicCoord_def]; push_cast; ring
  · rw [rayS1_eq_coord, facetPsi5_def, rayR1_eq_coord, sq ((θ : K)⁻¹), sq ((σ (θ : K))⁻¹),
      hθinv, hσinv, simplestCubicCoord_mul, simplestCubicCoord_mul, mul_assoc (2 : K),
      simplestCubicCoord_mul, mul_assoc (2 : K), simplestCubicCoord_mul]
    simp only [simplestCubicCoord_def]; push_cast; ring

-- ## Theorem 3 and Appendix Corollary

private noncomputable def rayList (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Fin 6 → K :=
  ![rayR1 hroot hgen, rayR2 hroot hgen, rayR3 hroot hgen,
    rayS1 hroot hgen, rayS2 hroot hgen, rayS3 hroot hgen]

private noncomputable def minRayVec (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    Fin 7 → 𝓞 K := ![1, θ, simplestCubicConjGen t θ, θ ^ 2 - ((t + 1 : ℤ) : 𝓞 K) * θ - 2,
  θ ^ 2 - (t : 𝓞 K) * θ - (t : 𝓞 K) - 3, ((simplestCubicConjUnit hroot)⁻¹ : (𝓞 K)ˣ), -(1 + θ)]

private def mvC0 : Fin 7 → ℤ := ![1, 0, 0, 0, -1, -1, -1]
private def mvCt : Fin 7 → ℤ := ![0, 0, 0, 1, 0, -1, 0]
private def mvC12 : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1), (-1, -1), (0, -1), (1, 1), (-1, 0)]

private theorem coe_minRayVec (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : Fin 7) :
    (minRayVec hroot k : K) = simplestCubicCoord hroot hgen
      ((mvC0 k : ℚ) + (t : ℚ) * mvCt k) (mvC12 k).1 (mvC12 k).2 := by
  fin_cases k <;> dsimp [minRayVec, mvC0, mvCt, mvC12] <;> first
    | (simp [simplestCubicCoord_def]; done)
    | (simp [simplestCubicCoord_def, coe_simplestCubicConjGen hroot hgen]; done)
    | (rw [RingOfIntegers.coe_eq_algebraMap]; simp only [map_sub, map_pow, map_mul, map_intCast,
        map_ofNat, ← RingOfIntegers.coe_eq_algebraMap, simplestCubicCoord_def,
        simplestCubicAut_apply_gen_poly hroot hgen]; push_cast; ring; done)
    | (rw [← simplestCubicV1_eq_conjUnit_inv hroot, coe_simplestCubicV1 hroot hgen]
       congr 1; ring)

private theorem minRayVec_ne_pm (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∀ m n : Fin 7, m ≠ n → minRayVec hroot m ≠ minRayVec hroot n ∧
      minRayVec hroot m ≠ -minRayVec hroot n := by
  have hneg : ∀ m : Fin 7, ((-minRayVec hroot m : 𝓞 K) : K) = simplestCubicCoord hroot hgen
      (-((mvC0 m : ℚ) + (t : ℚ) * mvCt m)) (-(mvC12 m).1 : ℤ) (-(mvC12 m).2 : ℤ) := fun m ↦ by
    rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
      coe_minRayVec hroot hgen m, simplestCubicCoord_def, simplestCubicCoord_def]; push_cast; ring
  have hne12 : ∀ m n : Fin 7, m ≠ n → mvC12 m ≠ mvC12 n := by decide
  have hneg_ok : ∀ m n : Fin 7, (mvC12 m).1 = -(mvC12 n).1 → (mvC12 m).2 = -(mvC12 n).2 →
      mvCt m = -mvCt n ∧ mvC0 m ≠ -mvC0 n := by decide
  intro m n hmn; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hK : (minRayVec hroot m : K) = (minRayVec hroot n : K) := congrArg Subtype.val h
    rw [coe_minRayVec hroot hgen m, coe_minRayVec hroot hgen n] at hK
    have ⟨_, h1, h2⟩ := simplestCubicCoord_injective hroot hgen hK
    exact hne12 m n hmn (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  · have hK : (minRayVec hroot m : K) = ((-minRayVec hroot n : 𝓞 K) : K) :=
      congrArg Subtype.val h
    rw [coe_minRayVec hroot hgen m, hneg n] at hK
    have ⟨h0, h1, h2⟩ := simplestCubicCoord_injective hroot hgen hK
    have ⟨hct, hc0⟩ := hneg_ok m n (by exact_mod_cast h1) (by exact_mod_cast h2)
    exact hc0 (by exact_mod_cast (by linear_combination h0 - (t : ℚ) * (by exact_mod_cast hct :
      (mvCt m : ℚ) = -(mvCt n : ℚ)) : (mvC0 m : ℚ) = -(mvC0 n : ℚ)))

private theorem oe_minRayVec (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : Fin 7) :
    let oe := RingOfIntegers.mapRingEquiv (simplestCubicAut hroot hgen).toRingEquiv
    oe (minRayVec hroot k) = minRayVec hroot ((![0, 2, 3, 1, 5, 6, 4] : Fin 7 → Fin 7) k) := by
  intro oe; apply RingOfIntegers.coe_injective
  change simplestCubicAut hroot hgen (minRayVec hroot k : K) =
    (minRayVec hroot ((![0, 2, 3, 1, 5, 6, 4] : Fin 7 → Fin 7) k) : K)
  rw [coe_minRayVec hroot hgen k, sigma_simplestCubicCoord, coe_minRayVec hroot hgen]
  fin_cases k <;> dsimp [mvC0, mvCt, mvC12] <;> congr 1 <;> ring

private theorem mem_minimalVectors_rayList_subset
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) (i : Fin 6) {x : 𝓞 K}
    (hx : x ∈ minimalVectors (rayList hroot (adjoin_rat_eq_top_of_adjoin_int_eq_top hint) i)) :
    let idx : Fin 6 → Fin 7 × Fin 7 := ![(1, 5), (2, 6), (3, 4), (1, 6), (2, 4), (3, 5)]
    ∃ k : Fin 7, (k = 0 ∨ k = (idx i).1 ∨ k = (idx i).2) ∧
      (x = minRayVec hroot k ∨ x = -minRayVec hroot k) := by
  intro idx; let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  let P (p₁ p₂ : Fin 7) (y : 𝓞 K) := ∃ k : Fin 7, (k = 0 ∨ k = p₁ ∨ k = p₂) ∧
    (y = minRayVec hroot k ∨ y = -minRayVec hroot k)
  have hr1 : ∀ y : 𝓞 K, y ∈ minimalVectors (rayR1 hroot hgen) → P 1 5 y := fun y hy ↦ by
    rcases (minimalVectors_rayR1 hroot hint ht).mp hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (refine ⟨0, ?_⟩; simp [minRayVec]; done) |
        (refine ⟨1, ?_⟩; simp [minRayVec]; done) | (refine ⟨5, ?_⟩; simp [minRayVec])
  have hs1 : ∀ y : 𝓞 K, y ∈ minimalVectors (rayS1 hroot hgen) → P 1 6 y := fun y hy ↦ by
    rcases (minimalVectors_rayS1 hroot hint ht).mp hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (refine ⟨0, ?_⟩; simp [minRayVec]; done) |
        (refine ⟨1, ?_⟩; simp [minRayVec]; done) | (refine ⟨6, ?_⟩; simp [minRayVec])
  let σ := simplestCubicAut hroot hgen; let oe := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let rot : Fin 7 → Fin 7 := ![0, 2, 3, 1, 5, 6, 4]
  have hstep : ∀ {a b : K} {p₁ p₂ q₁ q₂ : Fin 7}, σ a = b → rot p₁ = q₁ → rot p₂ = q₂ →
      (∀ y, y ∈ minimalVectors a → P p₁ p₂ y) → ∀ y, y ∈ minimalVectors b → P q₁ q₂ y := by
    intro a b p₁ p₂ q₁ q₂ hab hq1 hq2 ha y hy
    rw [← hab, mem_minimalVectors_algEquiv_iff] at hy; obtain ⟨k, hk, hxk⟩ := ha _ hy
    have hmk : y = minRayVec hroot (rot k) ∨ y = -minRayVec hroot (rot k) := by
      rw [← oe_minRayVec hroot hgen k, ← map_neg oe]
      rcases hxk with h | h <;> [left; right] <;> exact oe.symm_apply_eq.mp h
    rcases hk with rfl | rfl | rfl; exacts [⟨0, Or.inl rfl, hmk⟩,
      ⟨q₁, Or.inr (Or.inl rfl), hq1 ▸ hmk⟩, ⟨q₂, Or.inr (Or.inr rfl), hq2 ▸ hmk⟩]
  obtain ⟨hr12, hr23, _, hs12, hs23, _⟩ := rays_galois_and_unit_orbits hroot hgen
  have hr2 := hstep hr12 rfl rfl hr1; have hs2 := hstep hs12 rfl rfl hs1
  fin_cases i <;> [exact hr1 x hx; exact hr2 x hx; exact hstep hr23 rfl rfl hr2 x hx;
    exact hs1 x hx; exact hs2 x hx; exact hstep hs23 rfl rfl hs2 x hx]

private theorem minimalVectors_rays_inter_subset_pair
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) {i j : Fin 6} (hij : i ≠ j) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    ∃ w : 𝓞 K, minimalVectors (rayList hroot hgen i) ∩ minimalVectors (rayList hroot hgen j) ⊆
      {1, -1, w, -w} := by
  intro hgen; have hne := minRayVec_ne_pm hroot hgen
  have hmatch : ∀ {m n : Fin 7} {x : 𝓞 K}, (x = minRayVec hroot m ∨ x = -minRayVec hroot m) →
      (x = minRayVec hroot n ∨ x = -minRayVec hroot n) → m = n := fun {m n _} hm hn ↦
    by_contra fun hmn ↦ by rcases hne m n hmn with ⟨h1, h2⟩; rcases hm with rfl | rfl <;>
      rcases hn with h | h; exacts [h1 h, h2 h, h2 (neg_eq_iff_eq_neg.mp h), h1 (neg_inj.mp h)]
  let idx : Fin 6 → Fin 7 × Fin 7 := ![(1, 5), (2, 6), (3, 4), (1, 6), (2, 4), (3, 5)]
  let common : Fin 6 → Fin 6 → Fin 7 := fun a b ↦
    if (idx a).1 = (idx b).1 ∨ (idx a).1 = (idx b).2 then (idx a).1
    else if (idx a).2 = (idx b).1 ∨ (idx a).2 = (idx b).2 then (idx a).2 else 0
  have hcomm : ∀ a b : Fin 6, a ≠ b → ∀ k : Fin 7, (k = (idx a).1 ∨ k = (idx a).2) →
      (k = (idx b).1 ∨ k = (idx b).2) → k = common a b := by decide
  refine ⟨minRayVec hroot (common i j), fun x ⟨hxi, hxj⟩ ↦ ?_⟩
  obtain ⟨k₁, hk₁, hxk₁⟩ := mem_minimalVectors_rayList_subset hroot hint ht i hxi
  obtain ⟨k₂, hk₂, hxk₂⟩ := mem_minimalVectors_rayList_subset hroot hint ht j hxj
  have hk : k₁ = k₂ := hmatch hxk₁ hxk₂; subst hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hk₁ with rfl | h1; · rcases hxk₁ with rfl | rfl <;> simp [minRayVec]
  rcases hk₂ with rfl | h2; · rcases hxk₂ with rfl | rfl <;> simp [minRayVec]
  have hkw := hcomm i j hij k₁ h1 h2; subst hkw; rcases hxk₁ with rfl | rfl <;> simp

private theorem not_isPerfectUnary_of_minimalVectors_subset_pair
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a : K} {w : 𝓞 K}
    (hsub : minimalVectors a ⊆ {1, -1, w, -w}) : ¬ IsPerfectUnary a := by
  classical
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  rw [isPerfectUnary_iff_span_sq_eq_top]; rintro ⟨_, hspan⟩
  let S : Submodule ℚ K := Submodule.span ℚ {(1 : K), (w : K) ^ 2}
  have hle : Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors a) ≤ S :=
    Submodule.span_le.mpr fun _ ⟨x, hx, hxq⟩ ↦ hxq ▸ by
      rcases hsub hx with rfl | rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
  have hrank : Module.finrank ℚ ↥S ≤ 2 := (finrank_span_le_card _).trans (by
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp))
  have := finrank_eq_three_of_simplestCubic hroot hgen
  have := (finrank_top ℚ K).symm.trans_le (hspan ▸ (Submodule.finrank_mono hle).trans hrank)
  omega

private theorem rayList_pos_and_trace_le (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) (i : Fin 6) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    IsTotallyPositive (rayList hroot hgen i) ∧ ∀ {x : 𝓞 K}, x ≠ 0 →
      Algebra.trace ℚ K (rayList hroot hgen i) ≤ unaryTrace (rayList hroot hgen i) (x : K) := by
  intro hgen; refine ⟨by have := rays_isTotallyPositive hroot hgen; fin_cases i <;> tauto,
    fun hxne ↦ by have := rays_trace_le_of_mem_adjoin hroot hgen ht (hint ▸ Algebra.mem_top) hxne
                  fin_cases i <;> tauto⟩

private theorem rayList_min_and_reduced_decomp (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) {b : K} (hb : IsReducedUnary b) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    ∃ (c : Fin 6 → ℚ), (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧
      b = ∑ i : Fin 6, (c i : K) * rayList hroot hgen i ∧
      ∀ i : Fin 6, 0 < c i → minimalVectors b ⊆ minimalVectors (rayList hroot hgen i) := by
  intro hgen; have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  have hb_tp : IsTotallyPositive b := ((isReducedUnary_iff b).mp hb).1
  have hb_min : unaryMin b = Algebra.trace ℚ K b :=
    (isUnitReducible_iff_isReducedUnary.mp (isUnitReducible_of_adjoin_eq_top hroot hint)) b
      ((mem_reductionDomain_iff b).mpr hb)
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, hc₀, hc₁, hc₂, hc₃, hc₄, hc₅, hbeq⟩ :=
    conic_decomposition_of_six_trace_inequalities hroot hgen
      ((isReducedUnary_iff_simplestCubic hroot hint ht hb_tp).mp hb)
  let c : Fin 6 → ℚ := ![c₀, c₁, c₂, c₃, c₄, c₅]
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i <;> assumption
  have hsum_b : b = ∑ i : Fin 6, (c i : K) * rayList hroot hgen i := by
    rw [Fin.sum_univ_six]; simp [c, rayList, hbeq]
  have hpos_i : ∃ i, 0 < c i := by
    by_contra hno; push Not at hno; obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
    exact hb_tp.ne_zero_of_ringHom_real σ₀ (by
      simp [hsum_b, fun i ↦ le_antisymm (hno i) (hc_nonneg i)])
  refine ⟨c, hc_nonneg, hpos_i, hsum_b, fun i hci x hxb ↦ ?_⟩
  have hxne : x ≠ 0 := ne_zero_of_mem_minimalVectors hb_tp hxb
  have hx_eq : unaryTrace b (x : K) = Algebra.trace ℚ K b :=
    ((mem_minimalVectors_iff b x).mp hxb).trans hb_min
  have hlin : ∀ y : K,
      unaryTrace b y = ∑ j : Fin 6, c j * unaryTrace (rayList hroot hgen j) y := fun y ↦ by
    rw [hsum_b, unaryTrace_def, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← unaryTrace_def, unaryTrace_ratCast_mul_left]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hc_nonneg j)
    (sub_nonneg.mpr ((rayList_pos_and_trace_le hroot hint ht j).2 hxne)))).mp (by
      have h1 := hlin 1; simp only [unaryTrace_one_right] at h1
      simp only [mul_sub, Finset.sum_sub_distrib, ← hlin, ← h1, hx_eq, sub_self])
    i (Finset.mem_univ i)
  rw [mem_minimalVectors_iff, unaryMin_eq_trace_of_le hroot hgen
      (rayList_pos_and_trace_le hroot hint ht i).1
      (fun _ hx ↦ (rayList_pos_and_trace_le hroot hint ht i).2 hx),
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hci.ne')]

private theorem exists_simplestCubic_neg_one_le (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (hlt : t < -1) : ∃ (t' : ℤ) (θ' : 𝓞 K), -1 ≤ t' ∧
      aeval (θ' : K) (simplestCubicPoly t') = 0 ∧ Algebra.adjoin ℤ {θ'} = ⊤ := by
  let θ' : 𝓞 K := ((simplestCubicUnit hroot)⁻¹ : (𝓞 K)ˣ)
  have hθ'K : (θ' : K) = (θ : K)⁻¹ := by dsimp only [θ']; rw [coe_unit_inv, coe_simplestCubicUnit]
  have hroot' : aeval (θ' : K) (simplestCubicPoly (-(t + 3))) = 0 :=
    hθ'K ▸ simplestCubicPoly_aeval_reciprocal hroot
  refine ⟨-(t + 3), θ', by omega, hroot', ?_⟩
  rw [eq_top_iff, ← hint, Algebra.adjoin_le_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
  have hθ_eq : θ = θ' ^ 2 - ((-(t + 3) : ℤ) : 𝓞 K) * θ' - ((-(t + 3) + 3 : ℤ) : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    have hinv' := (simplestCubicPoly_aeval_inv hroot').2; rw [hθ'K, inv_inv] at hinv'
    simp only [map_sub, map_pow, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap, hθ'K]
    exact hinv'.trans (by push_cast; ring)
  have hθ'm : θ' ∈ Algebra.adjoin ℤ {θ'} := Algebra.self_mem_adjoin_singleton ℤ θ'
  rw [hθ_eq]; exact Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hθ'm 2)
    (Subalgebra.mul_mem _ (intCast_mem _ _) hθ'm)) (intCast_mem _ _)

private theorem thm3_perfectUnaryClassCount_eq_two_of_neg_one_le
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) : perfectUnaryClassCount K = 2 := by
  let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  refine perfectUnaryClassCount_eq_two_of_forall (isPerfectUnary_rayR1 hroot hint ht)
    (isPerfectUnary_rayS1 hroot hint ht) (not_unaryHomothetyEquiv_rayR1_rayS1 hroot hint ht)
    fun p hp ↦ ?_
  obtain ⟨u, ha_red⟩ := exists_unit_mul_sq_isReducedUnary ((isPerfectUnary_iff p).mp hp).1
  let a : K := p * ((u : 𝓞 K) : K) ^ 2
  have hpa : UnaryHomothetyEquiv p a := (unaryHomothetyEquiv_iff _ _).mpr ⟨1, u, one_pos, by ring⟩
  obtain ⟨c, hc_nonneg, ⟨i, hci⟩, hsum_a, hsub_a⟩ :=
    rayList_min_and_reduced_decomp hroot hint ht ha_red
  have huniq : ∀ j : Fin 6, j ≠ i → c j = 0 := fun j hji ↦ by
    by_contra hcj_ne; obtain ⟨w, hw⟩ := minimalVectors_rays_inter_subset_pair hroot hint ht hji
    exact not_isPerfectUnary_of_minimalVectors_subset_pair hroot hgen ((Set.subset_inter
      (hsub_a j (lt_of_le_of_ne (hc_nonneg j) (Ne.symm hcj_ne))) (hsub_a i hci)).trans hw)
      (hp.mul_unit_sq u)
  have har : UnaryHomothetyEquiv a (rayList hroot hgen i) :=
    unaryHomothetyEquiv_symm ((unaryHomothetyEquiv_iff _ _).mpr ⟨c i, 1, hci, by
      dsimp only [a]; rw [hsum_a, Finset.sum_eq_single i (fun j _ hji ↦ by rw [huniq j hji]; simp)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp⟩)
  obtain ⟨_, _, _, _, _, _, hr2, hr3, hs2, hs3⟩ := rays_galois_and_unit_orbits hroot hgen
  have hu : ∀ {y : K} (v : (𝓞 K)ˣ), rayList hroot hgen i = y * ((v : 𝓞 K) : K) ^ 2 →
      UnaryHomothetyEquiv p y := fun v hv ↦ unaryHomothetyEquiv_trans hpa
    (unaryHomothetyEquiv_trans har (unaryHomothetyEquiv_symm
      ((unaryHomothetyEquiv_iff _ _).mpr ⟨1, v, one_pos, by simpa using hv⟩)))
  fin_cases i
  · exact Or.inl (hu 1 (by simp [rayList]))
  · exact Or.inl (hu (simplestCubicConjUnit hroot)⁻¹ (by
      simp [rayList, hr2, coe_simplestCubicConjUnit, coe_simplestCubicConjGen hroot hgen]))
  · exact Or.inl (hu (simplestCubicUnit hroot) (by simp [rayList, hr3, coe_simplestCubicUnit]))
  · exact Or.inr (hu 1 (by simp [rayList]))
  · exact Or.inr (hu (simplestCubicUnit hroot) (by simp [rayList, hs2, coe_simplestCubicUnit]))
  · exact Or.inr (hu (simplestCubicUnit hroot * simplestCubicConjUnit hroot) (by
      dsimp [rayList]; rw [hs3, mul_assoc]; congr 1
      simp [RingOfIntegers.coe_eq_algebraMap, coe_simplestCubicConjGen hroot hgen, mul_pow]))

/-- **Theorem 3** (repaired, generalized to all `t : ℤ`): every simplest cubic field `K` with
`𝓞 K = ℤ[θ]` (`Algebra.adjoin ℤ {θ} = ⊤`) has exactly two homothety classes of perfect unary
forms (`perfectUnaryClassCount K = 2`). -/
theorem thm3_perfectUnaryClassCount_eq_two (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) : perfectUnaryClassCount K = 2 := by
  rcases le_or_gt (-1) t with ht | hlt
  · exact thm3_perfectUnaryClassCount_eq_two_of_neg_one_le hroot hint ht
  · obtain ⟨_, _, ht', hroot', hint'⟩ := exists_simplestCubic_neg_one_le hroot hint hlt
    exact thm3_perfectUnaryClassCount_eq_two_of_neg_one_le hroot' hint' ht'

/-- **Theorem 3** (`t ≥ 0` specialization): every simplest cubic field with `t ≥ 0` and
`𝓞 K = ℤ[θ]` satisfies `perfectUnaryClassCount K = 2`. -/
theorem thm3_perfectUnaryClassCount_eq_two_of_nonneg
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) (hint : Algebra.adjoin ℤ {θ} = ⊤)
    (ht : 0 ≤ t) : perfectUnaryClassCount K = 2 :=
  thm3_perfectUnaryClassCount_eq_two_of_neg_one_le hroot hint (by omega)

private theorem appendix_corollary_of_neg_one_le (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) {a : K} (ha : IsTotallyPositive a)
    {x : 𝓞 K} (hx : x ∈ minimalVectors a) : IsUnit x := by
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot
    (adjoin_rat_eq_top_of_adjoin_int_eq_top hint)
  obtain ⟨u, hb_red⟩ := exists_unit_mul_sq_isReducedUnary ha
  have hx' : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x ∈ minimalVectors (a * ((u : 𝓞 K) : K) ^ 2) := by
    rwa [mem_minimalVectors_mul_unit_sq_iff, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  obtain ⟨c, -, ⟨i, hci⟩, -, hsub_b⟩ := rayList_min_and_reduced_decomp hroot hint ht hb_red
  have hmul : IsUnit ((u : 𝓞 K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x)) := (Units.isUnit u).mul (by
    have := hsub_b i hci hx'; have hu := minimalVectors_rays_subset_units hroot hint ht
    fin_cases i <;> tauto)
  rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hmul

/-- **Repaired Appendix Corollary**: in any simplest cubic field `K` with `𝓞 K = ℤ[θ]`
(`Algebra.adjoin ℤ {θ} = ⊤`, for any `t : ℤ`), every minimal vector of every totally positive
unary form is a unit in `𝓞 K`. -/
theorem appendix_corollary_minimalVectors_subset_units
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) (hint : Algebra.adjoin ℤ {θ} = ⊤)
    {a : K} (ha : IsTotallyPositive a) {x : 𝓞 K} (hx : x ∈ minimalVectors a) : IsUnit x := by
  rcases le_or_gt (-1) t with ht | hlt
  · exact appendix_corollary_of_neg_one_le hroot hint ht ha hx
  · obtain ⟨_, _, ht', hroot', hint'⟩ := exists_simplestCubic_neg_one_le hroot hint hlt
    exact appendix_corollary_of_neg_one_le hroot' hint' ht' ha hx

end Papers.arxiv_2207_06385
