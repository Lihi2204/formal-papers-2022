module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalEnergy
public import Papers.arxiv_2212_04594.MainTheorems

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Immediate Consequences: Regular Polygons and Regular Simplices

Formalization of the regular-polygon and regular-simplex parts of Section 5 (Lemma 5.1 and
Table 4, Rows 1–3) of Sergiy Borodachov, *Absolute Minima of Potentials of a Certain Class of
Spherical Designs* (`arXiv:2212.04594`), under standard Lean axioms:

1. **Regular $N$-gon $\omega_N^*$ and midpoint $N$-gon $\widetilde{\omega}_N$ on $S^1$**:
   construction of `regularPolygon` and `dualRegularPolygon`, spherical $(N - 1)$-design proof via
   Chebyshev polynomials and complex roots of unity, Lemma 5.1 (`dualConfig_regularPolygon_even`),
   $m$-stiffness of $\omega_{2m}^*$, strong $m$-sharpness of $\omega_{2m+1}^*$, and Table 4,
   Rows 1–2.
2. **Regular $d$-simplex $\omega_{d+1}^*$ on $S^{d-1}$ ($d \ge 2$)**:
   `simplexConfig` on the canonical carrier `InnerProductGeometry.IsRegularSphericalSimplex`,
   spherical $2$-design and strong $1$-sharpness proofs, and Table 4, Row 3.

## Main declarations

* `Papers.arxiv_2212_04594.regularPolygonPoint`, `Papers.arxiv_2212_04594.regularPolygon`,
  `Papers.arxiv_2212_04594.dualRegularPolygonPoint`,
  `Papers.arxiv_2212_04594.dualRegularPolygon`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_regularPolygon`,
  `Papers.arxiv_2212_04594.dualConfig_regularPolygon_even`,
  `Papers.arxiv_2212_04594.isStiffConfig_regularPolygon_even`,
  `Papers.arxiv_2212_04594.antipodalConfig_regularPolygon_odd`,
  `Papers.arxiv_2212_04594.isStronglySharpConfig_regularPolygon_odd`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_regularPolygon_even`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_dualRegularPolygon_even`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_regularPolygon_even`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_regularPolygon_odd`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_antipodal_regularPolygon_odd`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_regularPolygon_odd`.
* `Papers.arxiv_2212_04594.simplexConfig`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_simplexConfig`,
  `Papers.arxiv_2212_04594.isStronglySharpConfig_simplexConfig`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_simplexConfig`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_antipodal_simplexConfig`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_simplexConfig`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`, Section 5 ):
  - Lemma 5.1: `dualConfig_regularPolygon_even`.
  - Table 4, Rows 1–3: `sphericalPotential_le_regularPolygon_even`,
    `eq_minPotential_iff_mem_dualRegularPolygon_even`, `isUniversalMinimum_regularPolygon_even`,
    `sphericalPotential_le_regularPolygon_odd`,
    `eq_minPotential_iff_mem_antipodal_regularPolygon_odd`,
    `isUniversalMinimum_regularPolygon_odd`, `sphericalPotential_le_simplexConfig`,
    `eq_minPotential_iff_mem_antipodal_simplexConfig`, `isUniversalMinimum_simplexConfig`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Metric Polynomial Set
open scoped InnerProductSpace

/-! ### Shared Dimension-Transfer and Arithmetic Helpers -/

private lemma stronglySharp_le_of_dim_ge_two {d m : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere d)} (hω : IsStronglySharpConfig m ω)
    {y : EuclideanSphere d} (hy : y ∈ antipodalConfig ω) (x : EuclideanSphere d) :
    sphericalPotential f ω y ≤ sphericalPotential f ω x := by
  rcases d with _ | d'
  · omega
  · exact sphericalPotential_le_of_isStronglySharpConfig (by omega) hf hf_diff hf_conc hω hy x

private lemma stronglySharp_eq_min_iff_of_dim_ge_two {d m : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere d)} (hω : IsStronglySharpConfig m ω) (z : EuclideanSphere d) :
    sphericalPotential f ω z = minPotential f ω ↔ z ∈ antipodalConfig ω := by
  rcases d with _ | d'
  · omega
  · exact eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig (by omega)
      hf hf_diff hf_sconc hω z

private lemma stronglySharp_universal_of_dim_ge_two {d m : ℕ} (hd : 2 ≤ d)
    {ω : Finset (EuclideanSphere d)} (hω : IsStronglySharpConfig m ω)
    {y : EuclideanSphere d} (hy : y ∈ antipodalConfig ω) : IsUniversalMinimum ω y := by
  rcases d with _ | d'
  · omega
  · exact isUniversalMinimum_of_isStronglySharpConfig (by omega) hω hy

private lemma norm_sq_eq_one_imp_mem_sphere {D : ℕ} {v : EuclideanSpace ℝ (Fin D)}
    (hsq : ‖v‖ ^ 2 = 1) : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg v]

private lemma int_mod_nat_decomp {N : ℕ} (hN : 1 ≤ N) (q : ℤ) :
    ∃ r : ℕ, r < N ∧ (r : ℤ) = q % (N : ℤ) ∧
      (q : ℝ) = (r : ℝ) + (N : ℝ) * ((q / (N : ℤ) : ℤ) : ℝ) := by
  have hN_pos : (0 : ℤ) < (N : ℤ) := by omega
  let r : ℕ := (q % (N : ℤ)).toNat
  have h1 := Int.emod_nonneg q hN_pos.ne'
  have h2 := Int.emod_lt_of_pos q hN_pos
  have hr_eq : (r : ℤ) = q % (N : ℤ) := Int.toNat_of_nonneg h1
  refine ⟨r, by omega, hr_eq, ?_⟩
  have hz : q = (r : ℤ) + (N : ℤ) * (q / (N : ℤ)) := by
    rw [hr_eq, Int.emod_add_mul_ediv]
  exact_mod_cast hz

/-! ### 1. Regular $N$-gon $\omega_N^*$ and Midpoint $N$-gon $\widetilde{\omega}_N$ on $S^1$ -/

private def circlePoint (θ : ℝ) : EuclideanSphere 2 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], norm_sq_eq_one_imp_mem_sphere <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]⟩

private lemma inner_circlePoint (θ₁ θ₂ : ℝ) :
    ⟪(circlePoint θ₁ : EuclideanSpace ℝ (Fin 2)),
      (circlePoint θ₂ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp [circlePoint, mul_comm]

private lemma circlePoint_eq_iff (θ₁ θ₂ : ℝ) :
    circlePoint θ₁ = circlePoint θ₂ ↔ ∃ k : ℤ, θ₁ = θ₂ + 2 * Real.pi * (k : ℝ) := by
  have hexp : circlePoint θ₁ = circlePoint θ₂ ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [Subtype.ext_iff, Complex.ext_iff]
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    constructor
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simpa [circlePoint] using And.intro h0 h1
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · simpa [circlePoint] using h0
      · simpa [circlePoint] using h1
  rw [hexp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at him
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

private lemma exists_angle_circlePoint (z : EuclideanSphere 2) :
    ∃ θ : ℝ, z = circlePoint θ := by
  let w : ℂ := ⟨z.1 0, z.1 1⟩
  have hnormSq : Complex.normSq w = 1 := by
    have hsq : ‖(z : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Complex.normSq_apply, w, Real.norm_eq_abs, sq_abs] at hsq ⊢
    linarith
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  have hexp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I w
  refine ⟨Complex.arg w, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · have hre := congrArg Complex.re hexp
    simpa [circlePoint, w, Complex.exp_ofReal_mul_I_re] using hre.symm
  · have him := congrArg Complex.im hexp
    simpa [circlePoint, w, Complex.exp_ofReal_mul_I_im] using him.symm

private lemma antipodalPoint_circlePoint (θ : ℝ) :
    antipodalPoint (circlePoint θ) = circlePoint (θ + Real.pi) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [antipodalPoint_def, circlePoint, Real.cos_add_pi, Real.sin_add_pi]

/-- The $j$-th vertex $(\cos(2\pi j / N), \sin(2\pi j / N))$ of the regular $N$-gon $\omega_N^*$
inscribed in $S^1 = \mathrm{EuclideanSphere}\,2$. -/
def regularPolygonPoint (N : ℕ) (j : Fin N) : EuclideanSphere 2 :=
  circlePoint (2 * Real.pi * (j : ℝ) / (N : ℝ))

/-- Coordinate representation of `regularPolygonPoint N j`. -/
theorem coe_regularPolygonPoint (N : ℕ) (j : Fin N) :
    (regularPolygonPoint N j : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)),
        Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ))] := by rfl

/-- The regular $N$-gon $\omega_N^* \subset S^1$. -/
def regularPolygon (N : ℕ) : Finset (EuclideanSphere 2) :=
  Finset.univ.image (regularPolygonPoint N)

/-- Definitional unfolding of `regularPolygon`. -/
theorem regularPolygon_def (N : ℕ) :
    regularPolygon N = Finset.univ.image (regularPolygonPoint N) := by rfl

/-- The $j$-th vertex $(\cos((2j + 1)\pi / N), \sin((2j + 1)\pi / N))$ of the rotated midpoint
regular $N$-gon $\widetilde{\omega}_N$ inscribed in $S^1$. -/
def dualRegularPolygonPoint (N : ℕ) (j : Fin N) : EuclideanSphere 2 :=
  circlePoint ((2 * (j : ℝ) + 1) * Real.pi / (N : ℝ))

/-- Coordinate representation of `dualRegularPolygonPoint N j`. -/
theorem coe_dualRegularPolygonPoint (N : ℕ) (j : Fin N) :
    (dualRegularPolygonPoint N j : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (N : ℝ)),
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (N : ℝ))] := by rfl

/-- The rotated midpoint regular $N$-gon $\widetilde{\omega}_N \subset S^1$. -/
def dualRegularPolygon (N : ℕ) : Finset (EuclideanSphere 2) :=
  Finset.univ.image (dualRegularPolygonPoint N)

/-- Definitional unfolding of `dualRegularPolygon`. -/
theorem dualRegularPolygon_def (N : ℕ) :
    dualRegularPolygon N = Finset.univ.image (dualRegularPolygonPoint N) := by rfl

private lemma fin_eq_of_angle_diff_two_pi {N : ℕ} {i j : Fin N} {k : ℤ}
    (h : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ) = 2 * Real.pi * (k : ℝ)) : i = j := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : ((i : ℝ) - (j : ℝ)) / (N : ℝ) = (k : ℝ) := by
    apply mul_left_cancel₀ h2pi
    rw [← mul_div_assoc]
    exact h
  have hmul : (i : ℝ) - (j : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hN_pos.ne').mp hdiv
  have hi_lt : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr i.2
  have hj_lt : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.2
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hmul
  exact Fin.ext (by exact_mod_cast hmul)

/-- `regularPolygonPoint N` is injective for every `N`. -/
theorem regularPolygonPoint_injective (N : ℕ) : Function.Injective (regularPolygonPoint N) := by
  intro i j hij
  obtain ⟨k, hk⟩ := (circlePoint_eq_iff _ _).mp hij
  refine fin_eq_of_angle_diff_two_pi (k := k) ?_
  have hdiff : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ) =
      2 * Real.pi * (i : ℝ) / (N : ℝ) - 2 * Real.pi * (j : ℝ) / (N : ℝ) := by ring
  linarith

/-- `dualRegularPolygonPoint N` is injective for every `N`. -/
theorem dualRegularPolygonPoint_injective (N : ℕ) :
    Function.Injective (dualRegularPolygonPoint N) := by
  intro i j hij
  obtain ⟨k, hk⟩ := (circlePoint_eq_iff _ _).mp hij
  refine fin_eq_of_angle_diff_two_pi (k := k) ?_
  have hdiff : (2 * (i : ℝ) + 1) * Real.pi / (N : ℝ) - (2 * (j : ℝ) + 1) * Real.pi / (N : ℝ) =
      2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ) := by ring
  linarith

/-- The regular $N$-gon has cardinality `N`. -/
@[simp]
theorem card_regularPolygon (N : ℕ) : (regularPolygon N).card = N := by
  rw [regularPolygon_def, Finset.card_image_of_injective _ (regularPolygonPoint_injective N),
    Finset.card_univ, Fintype.card_fin]

/-- The dual regular $N$-gon has cardinality `N`. -/
@[simp]
theorem card_dualRegularPolygon (N : ℕ) : (dualRegularPolygon N).card = N := by
  rw [dualRegularPolygon_def,
    Finset.card_image_of_injective _ (dualRegularPolygonPoint_injective N),
    Finset.card_univ, Fintype.card_fin]

private lemma circlePoint_two_pi_int_mem_regularPolygon {N : ℕ} (hN : 1 ≤ N) (q : ℤ) :
    circlePoint (2 * Real.pi * (q : ℝ) / (N : ℝ)) ∈ regularPolygon N := by
  obtain ⟨r, hr_lt, _, hdecomp⟩ := int_mod_nat_decomp hN q
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [regularPolygon_def, Finset.mem_image]
  refine ⟨⟨r, hr_lt⟩, Finset.mem_univ _, ?_⟩
  symm
  rw [regularPolygonPoint, circlePoint_eq_iff]
  refine ⟨q / (N : ℤ), ?_⟩
  rw [hdecomp]
  field_simp [hN_ne]

private lemma circlePoint_odd_pi_int_mem_dualRegularPolygon {N : ℕ} (hN : 1 ≤ N) (q : ℤ) :
    circlePoint ((2 * (q : ℝ) + 1) * Real.pi / (N : ℝ)) ∈ dualRegularPolygon N := by
  obtain ⟨r, hr_lt, _, hdecomp⟩ := int_mod_nat_decomp hN q
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dualRegularPolygon_def, Finset.mem_image]
  refine ⟨⟨r, hr_lt⟩, Finset.mem_univ _, ?_⟩
  symm
  rw [dualRegularPolygonPoint, circlePoint_eq_iff]
  refine ⟨q / (N : ℤ), ?_⟩
  rw [hdecomp]
  field_simp [hN_ne]
  ring

/-- For every $N \ge 2$, the regular $N$-gon $\omega_N^* \subset S^1$ is a spherical
$(N - 1)$-design. -/
theorem isSphericalDesignSet_regularPolygon {N : ℕ} (hN : 2 ≤ N) :
    IsSphericalDesignSet (N - 1) (regularPolygon N) := by
  have hne : (regularPolygon N).Nonempty := Finset.card_pos.mp (by rw [card_regularPolygon]; omega)
  refine (isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := 1) (by omega) hne).mpr
    fun k hk1 hkN ↦ ?_
  rw [Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT, regularPolygon_def,
    Finset.sum_image (fun a _ b _ h ↦ regularPolygonPoint_injective N h)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_image (fun a _ b _ h ↦ regularPolygonPoint_injective N h)]
  have hrew : ∀ j : Fin N,
      (Polynomial.Chebyshev.T ℝ k).eval
          ⟪(regularPolygonPoint N i : EuclideanSpace ℝ (Fin 2)),
            (regularPolygonPoint N j : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
        Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (N : ℝ) -
          2 * Real.pi * (j : ℝ) / (N : ℝ))) := fun j ↦ by
    rw [regularPolygonPoint, regularPolygonPoint, inner_circlePoint,
      Polynomial.Chebyshev.T_real_cos]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hrew j]
  set ζ : ℂ := Complex.exp (((-(2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.zero_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hkn : -(k : ℝ) = (n : ℝ) * (N : ℝ) := by
      have hdiv : -(k : ℝ) / (N : ℝ) = (n : ℝ) := by
        apply mul_left_cancel₀ h2pi.ne'
        linarith [show 2 * Real.pi * (-(k : ℝ) / (N : ℝ)) =
          -(2 * Real.pi * (k : ℝ) / (N : ℝ)) by ring]
      exact (div_eq_iff hN_pos.ne').mp hdiv
    have hn_lt : (n : ℝ) < 0 := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by
      have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith
    have h1 : n < 0 := by exact_mod_cast hn_lt
    have h2 : (-1 : ℤ) < n := by exact_mod_cast hn_gt
    omega
  have hζ_pow : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : (N : ℂ) * (((-(2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hN_ne]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hsum_re : ∑ j : Fin N,
      Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (N : ℝ) -
        2 * Real.pi * (j : ℝ) / (N : ℝ))) =
      (Complex.exp ((((k : ℝ) * (2 * Real.pi * (i : ℝ) / (N : ℝ))) : ℝ) * Complex.I) *
        ∑ j ∈ Finset.range N, ζ ^ j).re := by
    rw [Finset.mul_sum, Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : ((((k : ℝ) * (2 * Real.pi * (i : ℝ) / (N : ℝ))) : ℝ) : ℂ) * Complex.I +
        (j : ℂ) * (((-(2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((k : ℝ) * (2 * Real.pi * (i : ℝ) / (N : ℝ) -
          2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hsum_re, hgeom, mul_zero, Complex.zero_re]

private lemma dualRegularPolygon_even_subset_dualConfig {m : ℕ} (hm : 1 ≤ m) :
    (dualRegularPolygon (2 * m) : Set (EuclideanSphere 2)) ⊆
      dualConfig m (regularPolygon (2 * m)) := by
  intro z hz
  rw [Finset.mem_coe, dualRegularPolygon_def, Finset.mem_image] at hz
  obtain ⟨r, _, rfl⟩ := hz
  rw [mem_dualConfig]
  let S : Finset ℝ := Finset.univ.image fun k : Fin m ↦
    Real.cos ((2 * (k : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ))
  have hsub : dotProductSet (dualRegularPolygonPoint (2 * m) r) (regularPolygon (2 * m)) ⊆ S := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
    rw [regularPolygon_def, Finset.mem_image] at hy
    obtain ⟨j, _, rfl⟩ := hy
    rw [dualRegularPolygonPoint, regularPolygonPoint, inner_circlePoint]
    let n : ℤ := (r : ℤ) - (j : ℤ)
    obtain ⟨u, hu_lt, _, hn_eq⟩ := int_mod_nat_decomp (N := 2 * m) (by omega) n
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcos_u : Real.cos ((2 * (r : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) -
        2 * Real.pi * (j : ℝ) / ((2 * m : ℕ) : ℝ)) =
        Real.cos ((2 * (u : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ)) := by
      have harg : (2 * (r : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) -
          2 * Real.pi * (j : ℝ) / ((2 * m : ℕ) : ℝ) =
          (2 * (u : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) +
            ((n / ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hnr : (r : ℝ) - (j : ℝ) = (n : ℝ) := by dsimp only [n]; push_cast; ring
        have h1 : (2 * (r : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) -
            2 * Real.pi * (j : ℝ) / ((2 * m : ℕ) : ℝ) =
            (2 * (n : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) := by
          rw [← hnr]; ring
        rw [h1, hn_eq]
        field_simp [h2m_ne]
        ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hcos_u, Finset.mem_image]
    by_cases hum : u < m
    · exact ⟨⟨u, hum⟩, Finset.mem_univ _, rfl⟩
    · refine ⟨⟨2 * m - 1 - u, by omega⟩, Finset.mem_univ _, ?_⟩
      have hcast : ((2 * m - 1 - u : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) - 1 - (u : ℝ) := by
        have hle : 1 + u ≤ 2 * m := by omega
        rw [show 2 * m - 1 - u = 2 * m - (1 + u) by omega, Nat.cast_sub hle]
        push_cast; ring
      have harg : (2 * ((2 * m - 1 - u : ℕ) : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) =
          2 * Real.pi - (2 * (u : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) := by
        rw [hcast]
        field_simp [h2m_ne]
        ring
      rw [harg, Real.cos_two_pi_sub]
  calc (dotProductSet (dualRegularPolygonPoint (2 * m) r) (regularPolygon (2 * m))).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

/-- For every $m \ge 1$, the regular $2m$-gon $\omega_{2m}^* \subset S^1$ is $m$-stiff. -/
theorem isStiffConfig_regularPolygon_even {m : ℕ} (hm : 1 ≤ m) :
    IsStiffConfig m (regularPolygon (2 * m)) := by
  refine (isStiffConfig_iff m (regularPolygon (2 * m))).mpr
    ⟨hm, isSphericalDesignSet_regularPolygon (by omega), ?_⟩
  refine ⟨dualRegularPolygonPoint (2 * m) ⟨0, by omega⟩,
    dualRegularPolygon_even_subset_dualConfig hm ?_⟩
  rw [Finset.mem_coe, dualRegularPolygon_def]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- For $N = 2m$ ($m \ge 1$), the dual configuration $\mathcal{D}_m(\omega_{2m}^*)$ of the regular
$2m$-gon is precisely the rotated midpoint $2m$-gon $\widetilde{\omega}_{2m}$. -/
theorem dualConfig_regularPolygon_even {m : ℕ} (hm : 1 ≤ m) :
    dualConfig m (regularPolygon (2 * m)) =
      (dualRegularPolygon (2 * m) : Set (EuclideanSphere 2)) := by
  refine Set.Subset.antisymm ?_ (dualRegularPolygon_even_subset_dualConfig hm)
  intro z hz
  by_contra hnot
  have hnot_reg : z ∉ regularPolygon (2 * m) := fun hmem ↦
    not_mem_dualConfig_of_mem_of_isStiffConfig (d := 1) (by omega)
      (isStiffConfig_regularPolygon_even hm) hmem hz
  obtain ⟨θ, rfl⟩ := exists_angle_circlePoint z
  let f : Fin (2 * m) → ℝ := fun j ↦
    ⟪(circlePoint θ : EuclideanSpace ℝ (Fin 2)),
      (regularPolygonPoint (2 * m) j : EuclideanSpace ℝ (Fin 2))⟫_ℝ
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    have hcos : Real.cos (θ - 2 * Real.pi * (i : ℝ) / ((2 * m : ℕ) : ℝ)) =
        Real.cos (θ - 2 * Real.pi * (j : ℝ) / ((2 * m : ℕ) : ℝ)) := by
      simpa only [f, regularPolygonPoint, inner_circlePoint] using hij
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
    · refine fin_eq_of_angle_diff_two_pi (k := k) ?_
      have hdiff : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / ((2 * m : ℕ) : ℝ) =
          2 * Real.pi * (i : ℝ) / ((2 * m : ℕ) : ℝ) -
            2 * Real.pi * (j : ℝ) / ((2 * m : ℕ) : ℝ) := by ring
      have h2k : 2 * (k : ℝ) * Real.pi = 2 * Real.pi * (k : ℝ) := by ring
      linarith
    · exfalso
      let p : ℤ := (i : ℤ) + (j : ℤ) + ((2 * m : ℕ) : ℤ) * k
      have hθ : θ = (p : ℝ) * Real.pi / ((2 * m : ℕ) : ℝ) := by
        have hp : (p : ℝ) = (i : ℝ) + (j : ℝ) + ((2 * m : ℕ) : ℝ) * (k : ℝ) := by
          dsimp only [p]; push_cast; ring
        have h2θ : 2 * θ = 2 * ((p : ℝ) * Real.pi / ((2 * m : ℕ) : ℝ)) := by
          rw [hp]
          have h2m_ne := h2m_pos.ne'
          field_simp [h2m_ne] at hk ⊢
          linarith
        linarith
      rcases Int.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq_eq : θ = 2 * Real.pi * (q : ℝ) / ((2 * m : ℕ) : ℝ) := by
          rw [hθ, hq]; push_cast; ring
        rw [hq_eq] at hnot_reg
        exact hnot_reg (circlePoint_two_pi_int_mem_regularPolygon (by omega) q)
      · have hq_eq : θ = (2 * (q : ℝ) + 1) * Real.pi / ((2 * m : ℕ) : ℝ) := by
          rw [hθ, hq]; push_cast; ring
        rw [hq_eq] at hnot
        exact hnot (circlePoint_odd_pi_int_mem_dualRegularPolygon (by omega) q)
  have hcard : (dotProductSet (circlePoint θ) (regularPolygon (2 * m))).card = 2 * m := by
    have heq : dotProductSet (circlePoint θ) (regularPolygon (2 * m)) = Finset.univ.image f := by
      rw [dotProductSet_def, regularPolygon_def, Finset.image_image]
      rfl
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle : (dotProductSet (circlePoint θ) (regularPolygon (2 * m))).card ≤ m :=
    mem_dualConfig.mp hz
  omega

/-- For $m \ge 1$ and any potential function $f$ with convex $f^{(2m - 2)}$ on $(0, 4)$, the
potential of the regular $2m$-gon $\omega_{2m}^*$ attains its absolute minimum on $S^1$ at every
point of $\widetilde{\omega}_{2m}$. -/
theorem sphericalPotential_le_regularPolygon_even {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 2} (hy : y ∈ dualRegularPolygon (2 * m)) (x : EuclideanSphere 2) :
    sphericalPotential f (regularPolygon (2 * m)) y ≤
      sphericalPotential f (regularPolygon (2 * m)) x :=
  sphericalPotential_le_of_isStiffConfig (d := 1) (by omega) hf hf_diff hf_conv
    (isStiffConfig_regularPolygon_even hm)
    (by rwa [dualConfig_regularPolygon_even hm]) x

/-- When $f^{(2m - 2)}$ is strictly convex on $(0, 4)$, the global minimizers of
$p_f(\cdot, \omega_{2m}^*)$ on $S^1$ are precisely the points of $\widetilde{\omega}_{2m}$. -/
theorem eq_minPotential_iff_mem_dualRegularPolygon_even {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 2) :
    sphericalPotential f (regularPolygon (2 * m)) z =
        minPotential f (regularPolygon (2 * m)) ↔
      z ∈ dualRegularPolygon (2 * m) := by
  rw [eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := 1) (by omega) hf hf_diff hf_sconv
    (isStiffConfig_regularPolygon_even hm), dualConfig_regularPolygon_even hm, Finset.mem_coe]

/-- Every point of $\widetilde{\omega}_{2m}$ is a universal minimum of the regular $2m$-gon
$\omega_{2m}^*$. -/
theorem isUniversalMinimum_regularPolygon_even {m : ℕ} (hm : 1 ≤ m)
    {y : EuclideanSphere 2} (hy : y ∈ dualRegularPolygon (2 * m)) :
    IsUniversalMinimum (regularPolygon (2 * m)) y :=
  isUniversalMinimum_of_isStiffConfig (d := 1) (by omega)
    (isStiffConfig_regularPolygon_even hm) (by rwa [dualConfig_regularPolygon_even hm])

/-- The antipodal configuration $-\omega_{2m+1}^*$ of the regular $(2m + 1)$-gon coincides with
its rotated midpoint $(2m + 1)$-gon $\widetilde{\omega}_{2m+1}$. -/
theorem antipodalConfig_regularPolygon_odd (m : ℕ) :
    antipodalConfig (regularPolygon (2 * m + 1)) = dualRegularPolygon (2 * m + 1) := by
  have hsub : antipodalConfig (regularPolygon (2 * m + 1)) ⊆ dualRegularPolygon (2 * m + 1) := by
    intro z hz
    rw [mem_antipodalConfig, regularPolygon_def, Finset.mem_image] at hz
    obtain ⟨j, _, hj⟩ := hz
    have hz_eq : z = antipodalPoint (regularPolygonPoint (2 * m + 1) j) := by
      rw [hj, antipodalPoint_antipodalPoint]
    rw [hz_eq, regularPolygonPoint, antipodalPoint_circlePoint]
    have harg : 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) + Real.pi =
        (2 * (((j : ℤ) + (m : ℤ) : ℤ) : ℝ) + 1) * Real.pi / ((2 * m + 1 : ℕ) : ℝ) := by
      have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hne]
      ring
    rw [harg]
    exact circlePoint_odd_pi_int_mem_dualRegularPolygon (by omega) ((j : ℤ) + (m : ℤ))
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

/-- For every $m \ge 1$, the regular $(2m + 1)$-gon $\omega_{2m+1}^* \subset S^1$ is strongly
$m$-sharp. -/
theorem isStronglySharpConfig_regularPolygon_odd {m : ℕ} (hm : 1 ≤ m) :
    IsStronglySharpConfig m (regularPolygon (2 * m + 1)) := by
  have hdes2m : IsSphericalDesignSet (2 * m) (regularPolygon (2 * m + 1)) := by
    simpa using isSphericalDesignSet_regularPolygon (N := 2 * m + 1) (by omega)
  refine (isStronglySharpConfig_iff m _).mpr
    ⟨(isSharpConfig_iff m _).mpr ⟨hm, hdes2m.mono (by omega), ?_⟩, hdes2m⟩
  let g : Fin m → ℝ := fun k ↦
    Real.cos (2 * Real.pi * ((k : ℕ) + 1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
  have hN_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg_inj : Function.Injective g := by
    intro a b hab
    have ha_mem : 2 * Real.pi * ((a : ℕ) + 1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      have ha1 : ((a : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast a.2
      refine ⟨by positivity, (div_le_iff₀ hN_pos).mpr ?_⟩
      push_cast; nlinarith
    have hb_mem : 2 * Real.pi * ((b : ℕ) + 1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      have hb1 : ((b : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast b.2
      refine ⟨by positivity, (div_le_iff₀ hN_pos).mpr ?_⟩
      push_cast; nlinarith
    have heq := Real.strictAntiOn_cos.injOn ha_mem hb_mem hab
    have hmul : 2 * Real.pi * ((a : ℕ) + 1 : ℝ) = 2 * Real.pi * ((b : ℕ) + 1 : ℝ) :=
      (div_left_inj₀ hN_pos.ne').mp heq
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcast : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := mul_left_cancel₀ h2pi hmul
    exact Fin.ext (by exact_mod_cast add_right_cancel hcast)
  have hoff : offDiagDotProducts (regularPolygon (2 * m + 1)) = Finset.univ.image g := by
    ext t
    rw [mem_offDiagDotProducts, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rw [regularPolygon_def, Finset.mem_image] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
      rw [regularPolygonPoint, regularPolygonPoint, inner_circlePoint]
      let n : ℤ := (i : ℤ) - (j : ℤ)
      obtain ⟨u, hu_lt, hu_eq, hn_eq⟩ := int_mod_nat_decomp (N := 2 * m + 1) (by omega) n
      have hu_pos : 0 < u := by
        have hne0 : n % ((2 * m + 1 : ℕ) : ℤ) ≠ 0 := by
          intro h0
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
          dsimp only [n] at hq
          push_cast at hq
          have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
          have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
          have hi : (i : ℤ) < 2 * (m : ℤ) + 1 := by omega
          have hj : (j : ℤ) < 2 * (m : ℤ) + 1 := by omega
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          exact hij (Fin.ext (by omega))
        omega
      have hcos_u : Real.cos (2 * Real.pi * (i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) -
          2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * (u : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by
        have harg : 2 * Real.pi * (i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) -
            2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
            2 * Real.pi * (u : ℝ) / ((2 * m + 1 : ℕ) : ℝ) +
              ((n / ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          have hnr : (i : ℝ) - (j : ℝ) = (n : ℝ) := by dsimp only [n]; push_cast; ring
          have h1 : 2 * Real.pi * (i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) -
              2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
              2 * Real.pi * (n : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by rw [← hnr]; ring
          rw [h1, hn_eq]
          field_simp [hN_pos.ne']
        rw [harg, Real.cos_add_int_mul_two_pi]
      rw [hcos_u]
      by_cases hum : u ≤ m
      · refine ⟨⟨u - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [g]
        rw [show ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]; ring]
      · refine ⟨⟨2 * m - u, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [g]
        have hcast : ((2 * m - u : ℕ) : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) - (u : ℝ) := by
          rw [Nat.cast_sub (by omega : u ≤ 2 * m)]; push_cast; ring
        have harg : 2 * Real.pi * (((2 * m - u : ℕ) : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ) =
            2 * Real.pi - 2 * Real.pi * (u : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
          rw [hcast]; field_simp [hN_pos.ne']
        rw [harg, Real.cos_two_pi_sub]
    · rintro ⟨k, _, rfl⟩
      let i : Fin (2 * m + 1) := ⟨(k : ℕ) + 1, by omega⟩
      let j : Fin (2 * m + 1) := ⟨0, by omega⟩
      refine ⟨regularPolygonPoint (2 * m + 1) i,
        by rw [regularPolygon_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        regularPolygonPoint (2 * m + 1) j,
        by rw [regularPolygon_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun h ↦ by have := regularPolygonPoint_injective _ h; simp [i, j, Fin.ext_iff] at this,
        ?_⟩
      rw [regularPolygonPoint, regularPolygonPoint, inner_circlePoint]
      simp [i, j, g]
  rw [hoff, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]

/-- For $m \ge 1$ and any potential function $f$ with concave $f^{(2m - 1)}$ on $(0, 4)$, the
potential of the regular $(2m + 1)$-gon $\omega_{2m+1}^*$ attains its absolute minimum on $S^1$ at
every point of $-\omega_{2m+1}^* = \widetilde{\omega}_{2m+1}$. -/
theorem sphericalPotential_le_regularPolygon_odd {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2 * m - 1,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 2} (hy : y ∈ antipodalConfig (regularPolygon (2 * m + 1)))
    (x : EuclideanSphere 2) :
    sphericalPotential f (regularPolygon (2 * m + 1)) y ≤
      sphericalPotential f (regularPolygon (2 * m + 1)) x :=
  sphericalPotential_le_of_isStronglySharpConfig (d := 1) (by omega) hf
    (fun k hk ↦ hf_diff k (by omega)) hf_conc (isStronglySharpConfig_regularPolygon_odd hm) hy x

/-- When $f^{(2m - 1)}$ is strictly concave on $(0, 4)$, the global minimizers of
$p_f(\cdot, \omega_{2m+1}^*)$ on $S^1$ are precisely the points of $-\omega_{2m+1}^*$. -/
theorem eq_minPotential_iff_mem_antipodal_regularPolygon_odd {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2 * m - 1,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 2) :
    sphericalPotential f (regularPolygon (2 * m + 1)) z =
        minPotential f (regularPolygon (2 * m + 1)) ↔
      z ∈ antipodalConfig (regularPolygon (2 * m + 1)) :=
  eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig (d := 1) (by omega) hf
    (fun k hk ↦ hf_diff k (by omega)) hf_sconc (isStronglySharpConfig_regularPolygon_odd hm) z

/-- Every point of $-\omega_{2m+1}^*$ is a universal minimum of the regular $(2m + 1)$-gon
$\omega_{2m+1}^*$. -/
theorem isUniversalMinimum_regularPolygon_odd {m : ℕ} (hm : 1 ≤ m)
    {y : EuclideanSphere 2} (hy : y ∈ antipodalConfig (regularPolygon (2 * m + 1))) :
    IsUniversalMinimum (regularPolygon (2 * m + 1)) y :=
  isUniversalMinimum_of_isStronglySharpConfig (d := 1) (by omega)
    (isStronglySharpConfig_regularPolygon_odd hm) hy

/-! ### 2. Regular $d$-Simplex $\omega_{d+1}^*$ on $S^{d-1}$ ($d \ge 2$) -/

/-- The finite configuration $\omega_{d+1}^* \subset S^{d-1} = \mathrm{EuclideanSphere}\,d$
associated to a regular spherical simplex
`hx : InnerProductGeometry.IsRegularSphericalSimplex x`. -/
def simplexConfig {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x) : Finset (EuclideanSphere d) :=
  Finset.univ.image fun i : Fin (d + 1) ↦ ⟨x i, mem_sphere_zero_iff_norm.mpr (hx.1 i)⟩

/-- Definitional unfolding of `simplexConfig`. -/
theorem simplexConfig_def {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x) :
    simplexConfig hx =
      Finset.univ.image fun i : Fin (d + 1) ↦ ⟨x i, mem_sphere_zero_iff_norm.mpr (hx.1 i)⟩ := by
  rfl

/-- A regular $d$-simplex on $S^{d-1}$ has cardinality `d + 1`. -/
@[simp]
theorem card_simplexConfig {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x) :
    (simplexConfig hx).card = d + 1 := by
  rw [simplexConfig_def, Finset.card_image_of_injective _ fun i j h ↦
    hx.injective (congrArg Subtype.val h), Finset.card_univ, Fintype.card_fin]

private lemma simplex_inner_offDiag {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪x i, x j⟫_ℝ = -1 / (d : ℝ) := by
  simpa [Fintype.card_fin] using hx.2 i j hij

/-- For every $d \ge 2$, the regular $d$-simplex $\omega_{d+1}^* \subset S^{d-1}$ is a spherical
$2$-design. -/
theorem isSphericalDesignSet_simplexConfig {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x) :
    IsSphericalDesignSet 2 (simplexConfig hx) := by
  rcases d with _ | d'
  · omega
  have hne : (simplexConfig hx).Nonempty := Finset.card_pos.mp (by rw [card_simplexConfig]; omega)
  refine (isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := d') (by omega) hne).mpr
    fun k hk1 hk2 ↦ ?_
  have hinj : Function.Injective
      (fun i : Fin (d' + 1 + 1) ↦ (⟨x i, mem_sphere_zero_iff_norm.mpr (hx.1 i)⟩ :
        EuclideanSphere (d' + 1))) := fun i j h ↦ hx.injective (congrArg Subtype.val h)
  rw [simplexConfig_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ⟪x i, x i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx.1 i, one_pow]
  have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : ((d' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · simp only [Polynomial.sphericalGegenbauerPoly_one, Polynomial.eval_X, hdiag]
    rw [Finset.sum_congr rfl fun j hj ↦ simplex_inner_offDiag hx (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hd1_ne]; ring
  · simp only [eval_sphericalGegenbauerPoly_two (d := d') (by omega), hdiag]
    rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [simplex_inner_offDiag hx (Finset.ne_of_mem_erase hj).symm],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast at hd1_ne ⊢
    field_simp [hd'_ne, hd1_ne]; ring

/-- For every $d \ge 2$, the regular $d$-simplex $\omega_{d+1}^* \subset S^{d-1}$ is strongly
$1$-sharp. -/
theorem isStronglySharpConfig_simplexConfig {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x) :
    IsStronglySharpConfig 1 (simplexConfig hx) := by
  have hdes2 := isSphericalDesignSet_simplexConfig hd hx
  refine (isStronglySharpConfig_iff 1 _).mpr
    ⟨(isSharpConfig_iff 1 _).mpr ⟨le_rfl, hdes2.mono (by omega), ?_⟩, hdes2⟩
  have hoff : offDiagDotProducts (simplexConfig hx) = {-1 / (d : ℝ)} := by
    ext t
    rw [mem_offDiagDotProducts, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, huv, rfl⟩
      rw [simplexConfig_def, Finset.mem_image] at hu hv
      obtain ⟨i, _, rfl⟩ := hu
      obtain ⟨j, _, rfl⟩ := hv
      exact simplex_inner_offDiag hx fun h ↦ huv (by subst h; rfl)
    · rintro rfl
      let i0 : Fin (d + 1) := ⟨0, by omega⟩
      let i1 : Fin (d + 1) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      refine ⟨⟨x i0, mem_sphere_zero_iff_norm.mpr (hx.1 i0)⟩,
        by rw [simplexConfig_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        ⟨x i1, mem_sphere_zero_iff_norm.mpr (hx.1 i1)⟩,
        by rw [simplexConfig_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun h ↦ h01 (hx.injective (congrArg Subtype.val h)),
        simplex_inner_offDiag hx h01⟩
  rw [hoff, Finset.card_singleton]

/-- For $d \ge 2$ and any potential function $f$ differentiable on $(0, 4)$ with concave $f'$ on
$(0, 4)$, the potential of the regular $d$-simplex $\omega_{d+1}^*$ attains its absolute minimum on
$S^{d-1}$ at every point of $-\omega_{d+1}^*$. -/
theorem sphericalPotential_le_simplexConfig {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : DifferentiableOn ℝ (fun u ↦ (f u).toReal) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (deriv (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere d} (hy : y ∈ antipodalConfig (simplexConfig hx))
    (z : EuclideanSphere d) :
    sphericalPotential f (simplexConfig hx) y ≤ sphericalPotential f (simplexConfig hx) z :=
  stronglySharp_le_of_dim_ge_two hd hf
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; simpa using hf_diff)
    (by simpa [iteratedDeriv_one] using hf_conc)
    (isStronglySharpConfig_simplexConfig hd hx) hy z

/-- When $f'$ is strictly concave on $(0, 4)$, the global minimizers of
$p_f(\cdot, \omega_{d+1}^*)$ on $S^{d-1}$ are precisely the points of $-\omega_{d+1}^*$. -/
theorem eq_minPotential_iff_mem_antipodal_simplexConfig {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : DifferentiableOn ℝ (fun u ↦ (f u).toReal) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (deriv (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere d) :
    sphericalPotential f (simplexConfig hx) z = minPotential f (simplexConfig hx) ↔
      z ∈ antipodalConfig (simplexConfig hx) :=
  stronglySharp_eq_min_iff_of_dim_ge_two hd hf
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; simpa using hf_diff)
    (by simpa [iteratedDeriv_one] using hf_sconc)
    (isStronglySharpConfig_simplexConfig hd hx) z

/-- Every point of $-\omega_{d+1}^*$ is a universal minimum of the regular $d$-simplex
$\omega_{d+1}^*$. -/
theorem isUniversalMinimum_simplexConfig {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : InnerProductGeometry.IsRegularSphericalSimplex x)
    {y : EuclideanSphere d} (hy : y ∈ antipodalConfig (simplexConfig hx)) :
    IsUniversalMinimum (simplexConfig hx) y :=
  stronglySharp_universal_of_dim_ge_two hd (isStronglySharpConfig_simplexConfig hd hx) hy

end Papers.arxiv_2212_04594

end
