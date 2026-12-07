module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v2), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2205_01585.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kirchhoff–Lamb Normal Modes and Dispersion Monotonicity

Kirchhoff–Lamb symmetric, antisymmetric, and lowest normal modes, existence/uniqueness and
asymptotics of dimensionless wavenumber roots, and Proposition 2.2 dispersion-frequency monotonicity
for Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v2`),
§2.5.

## Main declarations

- `Papers.arxiv_2205_01585.symMode`, `Papers.arxiv_2205_01585.antisymMode`,
  `Papers.arxiv_2205_01585.lowestMode`.
- `Papers.arxiv_2205_01585.existsUnique_evenScaledWavenumber`,
  `Papers.arxiv_2205_01585.existsUnique_oddScaledWavenumber`,
  `Papers.arxiv_2205_01585.scaledWavenumber`, `Papers.arxiv_2205_01585.modeWavenumber`.
- `Papers.arxiv_2205_01585.dispersionFreqSq`, `Papers.arxiv_2205_01585.dispersionFreq`,
  `Papers.arxiv_2205_01585.dispersionFreqSq_strictMonoOn`,
  `Papers.arxiv_2205_01585.proposition_2_2_dispersionFreq_strictMono`.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.5 (, ,
  , , Proposition 2.2 ,
  lines 657--838).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_01585
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Real InnerProductSpace Topology
open Real hiding pi
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_pos)
/-! ### Coordinate derivative helpers and time-harmonic linearized ansatz -/
private lemma partialX_of_slice {u : Plane → ℝ} {r : Plane} {d : ℝ} (hu : DifferentiableAt ℝ u r)
    (hd : HasDerivAt (fun s ↦ u (point2 s (r 1))) d (r 0)) : partialX u r = d := by
  simpa using (hasDerivAt_slice_x (by simpa using hu : DifferentiableAt ℝ u (point2 _ _))).unique hd
private lemma partialY_of_slice {u : Plane → ℝ} {r : Plane} {d : ℝ} (hu : DifferentiableAt ℝ u r)
    (hd : HasDerivAt (fun s ↦ u (point2 (r 0) s)) d (r 1)) : partialY u r = d := by
  simpa using (hasDerivAt_slice_y (by simpa using hu : DifferentiableAt ℝ u (point2 _ _))).unique hd
private lemma partialY_of_symm {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (hsym : ∀ x y, u (point2 x y) = u (point2 y x)) (r : Plane) :
    partialY u r = partialX u (point2 (r 1) (r 0)) :=
  partialY_of_slice (hu r) (by simp_rw [hsym]; exact hasDerivAt_slice_x (hu _))
private lemma harmonicOnNhd_of_symm {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hsym : ∀ x y, u (point2 x y) = u (point2 y x))
    (hadd : ∀ r, partialXX u r + partialXX u (point2 (r 1) (r 0)) = 0) : HarmonicOnNhd u univ := by
  refine harmonicOnNhd_univ_of_partialXX_add_partialYY_eq_zero hu fun r ↦ ?_
  have hc1 := (hu.of_le one_le_two).differentiable one_ne_zero
  have hdx := (contDiff_partialX (n := 1) hu).differentiable one_ne_zero
  have hdy := (contDiff_partialY (n := 1) hu).differentiable one_ne_zero
  have hyy : partialYY u r = partialXX u (point2 (r 1) (r 0)) := by
    rw [partialYY_def, partialXX_def]
    exact partialY_of_slice (hdy r) (by
      simp_rw [partialY_of_symm hc1 hsym, point2_zero_apply, point2_one_apply]
      exact hasDerivAt_slice_x (hdx _))
  rw [hyy, hadd r]
private lemma isWedgePotential_of_symm {u : Plane → ℝ} (hu : ContDiff ℝ 1 u)
    (hh : HarmonicOnNhd u univ) (hsym : ∀ x y, u (point2 x y) = u (point2 y x))
    (hleft : ∀ y, partialX u (point2 (-y) y) = -partialX u (point2 y (-y))) :
    IsWedgePotential u := by
  have hd := hu.differentiable one_ne_zero
  refine (isWedgePotential_def u).mpr ⟨hh.mono (subset_univ _),
    (satisfiesWallNeumann_iff u).mpr ⟨fun y _ ↦ ?_, fun y _ ↦ ?_⟩⟩
  · rw [partialY_of_symm hd hsym]; simp
  · rw [partialY_of_symm hd hsym, point2_zero_apply, point2_one_apply, hleft y]
private lemma hasDerivAt_mul_left {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (α x : ℝ) :
    HasDerivAt (fun s ↦ f (α * s)) (α * f' (α * x)) x := by
  simpa [Function.comp_def, mul_comm] using (hf (α * x)).comp x ((hasDerivAt_id' x).const_mul α)
private lemma satisfiesLinearizedEvolution_mul_time {B g ωSq : ℝ} {ψ : Plane → ℝ} {f : ℝ → ℝ}
    (hψ : IsNormalModeEigenpair B g ψ ωSq) (hf : ∀ t : ℝ, deriv (deriv f) t = -ωSq * f t) :
    SatisfiesLinearizedEvolution (fun r t ↦ ψ r * f t) B g := by
  obtain ⟨hpot, heig⟩ := (isNormalModeEigenpair_def B g ψ ωSq).mp hψ
  have hmc (c : ℝ) : (fun r ↦ ψ r * c) = fun r ↦ c * ψ r := funext fun _ ↦ mul_comm _ _
  refine (satisfiesLinearizedEvolution_def _ B g).mpr
    ⟨fun t ↦ (hmc (f t)).symm ▸ isWedgePotential_const_mul hpot (f t), fun t s hs ↦ ?_⟩
  have hd := hpot.differentiableAt (by simp [abs_le, hs.1, hs.2] : point2 s B ∈ wedgeDomain)
  rw [show deriv (fun τ ↦ ψ (point2 s B) * f τ) = fun τ ↦ ψ (point2 s B) * deriv f τ from
    funext fun _ ↦ deriv_const_mul_field _, deriv_const_mul_field, hf t, hmc (f t),
    partialY_const_mul _ hd]
  linarith [congr_arg (· * f t) (heig s hs)]
theorem satisfiesLinearizedEvolution_cos_ansatz {B g ω : ℝ} {ψ : Plane → ℝ}
    (hψ : IsNormalModeEigenpair B g ψ (ω ^ 2)) :
    SatisfiesLinearizedEvolution (fun r t ↦ ψ r * cos (ω * t)) B g := by
  refine satisfiesLinearizedEvolution_mul_time hψ fun t ↦ ?_
  rw [funext fun τ ↦ (hasDerivAt_mul_left hasDerivAt_cos ω τ).deriv,
    show (fun τ ↦ ω * -sin (ω * τ)) = fun τ ↦ -ω * sin (ω * τ) from funext fun _ ↦ by ring,
    deriv_const_mul_field, (hasDerivAt_mul_left hasDerivAt_sin ω t).deriv]; ring
theorem satisfiesLinearizedEvolution_sin_ansatz {B g ω : ℝ} {ψ : Plane → ℝ}
    (hψ : IsNormalModeEigenpair B g ψ (ω ^ 2)) :
    SatisfiesLinearizedEvolution (fun r t ↦ ψ r * sin (ω * t)) B g := by
  refine satisfiesLinearizedEvolution_mul_time hψ fun t ↦ ?_
  rw [funext fun τ ↦ (hasDerivAt_mul_left hasDerivAt_sin ω τ).deriv, deriv_const_mul_field,
    (hasDerivAt_mul_left hasDerivAt_cos ω t).deriv]; ring

/-! ### Kirchhoff–Lamb symmetric, antisymmetric, and lowest modes (§2.5) -/
private def kirchhoffMode (H T : ℝ → ℝ) (α c : ℝ) (r : Plane) : ℝ :=
  c * (H (α * r 0) * T (α * r 1) + T (α * r 0) * H (α * r 1))
private lemma kirchhoffMode_symm (H T : ℝ → ℝ) (α c x y : ℝ) :
    kirchhoffMode H T α c (point2 x y) = kirchhoffMode H T α c (point2 y x) := by
  simp only [kirchhoffMode, point2_zero_apply, point2_one_apply]; ring
private lemma contDiff_kirchhoffMode {n : WithTop ℕ∞} {H T : ℝ → ℝ} (hH : ContDiff ℝ n H)
    (hT : ContDiff ℝ n T) (α c : ℝ) : ContDiff ℝ n (kirchhoffMode H T α c) :=
  contDiff_const.mul (((hH.comp (contDiff_const.mul contDiff_coord0)).mul
    (hT.comp (contDiff_const.mul contDiff_coord1))).add
    ((hT.comp (contDiff_const.mul contDiff_coord0)).mul
    (hH.comp (contDiff_const.mul contDiff_coord1))))
private lemma partialX_kirchhoffMode {H H' T T' : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hT : ContDiff ℝ 1 T) (hdH : ∀ t, HasDerivAt H (H' t) t) (hdT : ∀ t, HasDerivAt T (T' t) t)
    (α c : ℝ) (r : Plane) : partialX (kirchhoffMode H T α c) r =
      c * α * (H' (α * r 0) * T (α * r 1) + T' (α * r 0) * H (α * r 1)) := by
  refine partialX_of_slice ((contDiff_kirchhoffMode hH hT α c).differentiable one_ne_zero r) ?_
  simp only [kirchhoffMode, point2_zero_apply, point2_one_apply]
  convert ((((hasDerivAt_mul_left hdH α (r 0)).mul_const (T (α * r 1))).add
    ((hasDerivAt_mul_left hdT α (r 0)).mul_const (H (α * r 1)))).const_mul c) using 1; ring
private lemma partialY_kirchhoffMode {H H' T T' : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hT : ContDiff ℝ 1 T) (hdH : ∀ t, HasDerivAt H (H' t) t) (hdT : ∀ t, HasDerivAt T (T' t) t)
    (α c : ℝ) (r : Plane) : partialY (kirchhoffMode H T α c) r =
      c * α * (H (α * r 0) * T' (α * r 1) + T (α * r 0) * H' (α * r 1)) := by
  rw [partialY_of_symm ((contDiff_kirchhoffMode hH hT α c).differentiable one_ne_zero)
    (kirchhoffMode_symm H T α c), partialX_kirchhoffMode hH hT hdH hdT]
  simp only [point2_zero_apply, point2_one_apply]; ring
private lemma harmonicOnNhd_kirchhoffMode {H H' T T' : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (hT : ContDiff ℝ 2 T) (hdH : ∀ t, HasDerivAt H (H' t) t) (hdH' : ∀ t, HasDerivAt H' (H t) t)
    (hdT : ∀ t, HasDerivAt T (T' t) t) (hdT' : ∀ t, HasDerivAt T' (-T t) t) (α c : ℝ) :
    HarmonicOnNhd (kirchhoffMode H T α c) univ := by
  have hc2 := contDiff_kirchhoffMode hH hT α c
  have hxx (r : Plane) : partialXX (kirchhoffMode H T α c) r =
      c * α ^ 2 * (H (α * r 0) * T (α * r 1) - T (α * r 0) * H (α * r 1)) := by
    rw [partialXX_def]
    refine partialX_of_slice ((contDiff_partialX (n := 1) hc2).differentiable one_ne_zero r) ?_
    simp only [partialX_kirchhoffMode (hH.of_le one_le_two) (hT.of_le one_le_two) hdH hdT,
      point2_zero_apply, point2_one_apply]
    convert ((((hasDerivAt_mul_left hdH' α (r 0)).mul_const (T (α * r 1))).add
      ((hasDerivAt_mul_left hdT' α (r 0)).mul_const (H (α * r 1)))).const_mul (c * α)) using 1
    ring
  exact harmonicOnNhd_of_symm hc2 (kirchhoffMode_symm H T α c) fun r ↦ by
    simp only [hxx, point2_zero_apply, point2_one_apply]; ring
private lemma isWedgePotential_kirchhoffMode {H H' T T' : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (hT : ContDiff ℝ 2 T) (hdH : ∀ t, HasDerivAt H (H' t) t) (hdH' : ∀ t, HasDerivAt H' (H t) t)
    (hdT : ∀ t, HasDerivAt T (T' t) t) (hdT' : ∀ t, HasDerivAt T' (-T t) t)
    (hpar : ∀ t, H' (-t) * T t + T' (-t) * H t = -(H' t * T (-t) + T' t * H (-t))) (α c : ℝ) :
    IsWedgePotential (kirchhoffMode H T α c) :=
  isWedgePotential_of_symm (contDiff_kirchhoffMode (hH.of_le one_le_two) (hT.of_le one_le_two) α c)
    (harmonicOnNhd_kirchhoffMode hH hT hdH hdH' hdT hdT' α c) (kirchhoffMode_symm H T α c) fun y ↦
      by simp only [partialX_kirchhoffMode (hH.of_le one_le_two) (hT.of_le one_le_two) hdH hdT,
        point2_zero_apply, point2_one_apply, mul_neg, hpar (α * y), mul_neg]
/-- Symmetric Kirchhoff–Lamb mode $\Psi_S(x, y; \alpha)$. -/
def symMode (α c : ℝ) (r : Plane) : ℝ :=
  c * (cosh (α * r 0) * cos (α * r 1) + cos (α * r 0) * cosh (α * r 1))
theorem symMode_def (α c : ℝ) (r : Plane) :
    symMode α c r = c * (cosh (α * r 0) * cos (α * r 1) + cos (α * r 0) * cosh (α * r 1)) := by rfl
theorem contDiff_symMode {n : WithTop ℕ∞} (α c : ℝ) : ContDiff ℝ n (symMode α c) :=
  contDiff_kirchhoffMode contDiff_cosh contDiff_cos α c
theorem symMode_neg_x (α c x y : ℝ) : symMode α c (point2 (-x) y) = symMode α c (point2 x y) := by
  simp [symMode_def, mul_neg]
private lemma partialY_symMode (α c : ℝ) (r : Plane) :
    partialY (symMode α c) r = c * α * (-cosh (α * r 0) * sin (α * r 1) +
      cos (α * r 0) * sinh (α * r 1)) := by
  change partialY (kirchhoffMode cosh cos α c) r = _
  simpa [neg_mul] using
    partialY_kirchhoffMode contDiff_cosh contDiff_cos hasDerivAt_cosh hasDerivAt_cos α c r
theorem harmonicOnNhd_symMode (α c : ℝ) : HarmonicOnNhd (symMode α c) univ :=
  harmonicOnNhd_kirchhoffMode contDiff_cosh contDiff_cos hasDerivAt_cosh hasDerivAt_sinh
    hasDerivAt_cos (fun t ↦ (hasDerivAt_sin t).neg) α c
theorem isWedgePotential_symMode (α c : ℝ) : IsWedgePotential (symMode α c) :=
  isWedgePotential_kirchhoffMode contDiff_cosh contDiff_cos hasDerivAt_cosh hasDerivAt_sinh
    hasDerivAt_cos (fun t ↦ (hasDerivAt_sin t).neg) (fun _ ↦ by simp; ring) α c
/-- Surface eigenvalue identity for the symmetric Kirchhoff–Lamb mode. -/
theorem symMode_surface_eigen_all {B g α c : ℝ} (hcos : cos (α * B) ≠ 0)
    (htan : tanh (α * B) = -tan (α * B)) (s : ℝ) :
    (g * α * tanh (α * B)) * symMode α c (point2 s B) =
      g * partialY (symMode α c) (point2 s B) := by
  have hsin : sin (α * B) = -tanh (α * B) * cos (α * B) :=
    (div_eq_iff hcos).mp (tan_eq_sin_div_cos (α * B) ▸ by linarith)
  rw [symMode_def, partialY_symMode, point2_zero_apply, point2_one_apply, hsin, show sinh (α * B) =
    tanh (α * B) * cosh (α * B) by rw [tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (cosh_pos _).ne']]
  ring
theorem isNormalModeEigenpair_symMode {B g α c : ℝ} (hcos : cos (α * B) ≠ 0)
    (htan : tanh (α * B) = -tan (α * B)) :
    IsNormalModeEigenpair B g (symMode α c) (g * α * tanh (α * B)) :=
  (isNormalModeEigenpair_def _ _ _ _).mpr
    ⟨isWedgePotential_symMode α c, fun s _ ↦ symMode_surface_eigen_all hcos htan s⟩
/-- Antisymmetric Kirchhoff–Lamb mode $\Psi_A(x, y; \alpha)$. -/
def antisymMode (α c : ℝ) (r : Plane) : ℝ :=
  c * (sinh (α * r 0) * sin (α * r 1) + sin (α * r 0) * sinh (α * r 1))
theorem antisymMode_def (α c : ℝ) (r : Plane) :
    antisymMode α c r = c * (sinh (α * r 0) * sin (α * r 1) + sin (α * r 0) * sinh (α * r 1)) := by
  rfl
theorem contDiff_antisymMode {n : WithTop ℕ∞} (α c : ℝ) : ContDiff ℝ n (antisymMode α c) :=
  contDiff_kirchhoffMode contDiff_sinh contDiff_sin α c
theorem antisymMode_neg_x (α c x y : ℝ) :
    antisymMode α c (point2 (-x) y) = -antisymMode α c (point2 x y) := by
  simp [antisymMode_def, mul_neg]; ring
private lemma partialY_antisymMode (α c : ℝ) (r : Plane) :
    partialY (antisymMode α c) r = c * α * (sinh (α * r 0) * cos (α * r 1) +
      sin (α * r 0) * cosh (α * r 1)) :=
  partialY_kirchhoffMode contDiff_sinh contDiff_sin hasDerivAt_sinh hasDerivAt_sin α c r
theorem harmonicOnNhd_antisymMode (α c : ℝ) : HarmonicOnNhd (antisymMode α c) univ :=
  harmonicOnNhd_kirchhoffMode contDiff_sinh contDiff_sin hasDerivAt_sinh hasDerivAt_cosh
    hasDerivAt_sin hasDerivAt_cos α c
theorem isWedgePotential_antisymMode (α c : ℝ) : IsWedgePotential (antisymMode α c) :=
  isWedgePotential_kirchhoffMode contDiff_sinh contDiff_sin hasDerivAt_sinh hasDerivAt_cosh
    hasDerivAt_sin hasDerivAt_cos (fun _ ↦ by simp; ring) α c
/-- Surface eigenvalue identity for the antisymmetric Kirchhoff–Lamb mode. -/
theorem antisymMode_surface_eigen_all {B g α c : ℝ} (hαB : α * B ≠ 0)
    (htan : tanh (α * B) = tan (α * B)) (s : ℝ) :
    (g * α * coth (α * B)) * antisymMode α c (point2 s B) =
      g * partialY (antisymMode α c) (point2 s B) := by
  have hsh : sinh (α * B) ≠ 0 := sinh_ne_zero.mpr hαB
  have hsin : sin (α * B) ≠ 0 := fun hs0 ↦ div_ne_zero hsh (cosh_pos _).ne' <| by
    rw [← tanh_eq_sinh_div_cosh, htan, tan_eq_sin_div_cos, hs0, zero_div]
  rw [antisymMode_def, partialY_antisymMode, point2_zero_apply, point2_one_apply,
    show cos (α * B) = coth (α * B) * sin (α * B) by
      rw [coth_eq_inv_tanh, htan, tan_eq_sin_div_cos, inv_div, div_mul_cancel₀ _ hsin],
    show cosh (α * B) = coth (α * B) * sinh (α * B) by rw [coth_def, div_mul_cancel₀ _ hsh]]; ring
theorem isNormalModeEigenpair_antisymMode {B g α c : ℝ} (hαB : α * B ≠ 0)
    (htan : tanh (α * B) = tan (α * B)) :
    IsNormalModeEigenpair B g (antisymMode α c) (g * α * coth (α * B)) :=
  (isNormalModeEigenpair_def _ _ _ _).mpr
    ⟨isWedgePotential_antisymMode α c, fun s _ ↦ antisymMode_surface_eigen_all hαB htan s⟩
/-- Lowest antisymmetric mode $\Phi_1(x, y) = \sqrt{3 / (2 B^5)}\,x y$. -/
def lowestMode (B : ℝ) (r : Plane) : ℝ := sqrt (3 / (2 * B ^ 5)) * r 0 * r 1
theorem lowestMode_def (B : ℝ) (r : Plane) : lowestMode B r = sqrt (3 / (2 * B ^ 5)) * r 0 * r 1 :=
  by rfl
theorem lowestMode_pi (r : Plane) : lowestMode π r = sqrt (3 / (2 * π ^ 5)) * r 0 * r 1 := by rfl
theorem contDiff_lowestMode {n : WithTop ℕ∞} (B : ℝ) : ContDiff ℝ n (lowestMode B) :=
  (contDiff_const.mul contDiff_coord0).mul contDiff_coord1
theorem lowestMode_neg_x (B x y : ℝ) :
    lowestMode B (point2 (-x) y) = -lowestMode B (point2 x y) := by simp [lowestMode_def]
private lemma lowestMode_symm (B x y : ℝ) : lowestMode B (point2 x y) = lowestMode B (point2 y x) :=
  by simp only [lowestMode_def, point2_zero_apply, point2_one_apply]; ring
private lemma partialX_lowestMode (B : ℝ) (r : Plane) :
    partialX (lowestMode B) r = sqrt (3 / (2 * B ^ 5)) * r 1 :=
  partialX_of_slice ((contDiff_lowestMode (n := 1) B).differentiable one_ne_zero r) (by
    simp only [lowestMode_def, point2_zero_apply, point2_one_apply]
    convert (((hasDerivAt_id' (r 0)).const_mul (sqrt (3 / (2 * B ^ 5)))).mul_const (r 1)) using 1
    ring)
/-- Vertical partial derivative of the lowest antisymmetric mode. -/
theorem partialY_lowestMode (B : ℝ) (r : Plane) :
    partialY (lowestMode B) r = sqrt (3 / (2 * B ^ 5)) * r 0 := by
  rw [partialY_of_symm ((contDiff_lowestMode (n := 1) B).differentiable one_ne_zero)
    (lowestMode_symm B), partialX_lowestMode, point2_one_apply]
theorem harmonicOnNhd_lowestMode (B : ℝ) : HarmonicOnNhd (lowestMode B) univ :=
  harmonicOnNhd_of_symm (contDiff_lowestMode B) (lowestMode_symm B) fun r ↦ by
    have h0 (p : Plane) : partialXX (lowestMode B) p = 0 := by
      rw [partialXX_def, funext (partialX_lowestMode B)]
      exact partialX_of_slice ((contDiff_const.mul (contDiff_coord1 (n := 1))).differentiable
        one_ne_zero p) (by simp only [point2_one_apply]; exact hasDerivAt_const (p 0) _)
    simp [h0]
theorem isWedgePotential_lowestMode (B : ℝ) : IsWedgePotential (lowestMode B) :=
  isWedgePotential_of_symm (contDiff_lowestMode B) (harmonicOnNhd_lowestMode B) (lowestMode_symm B)
    fun _ ↦ by simp [partialX_lowestMode]
theorem isNormalModeEigenpair_lowestMode {B g : ℝ} (hB : B ≠ 0) :
    IsNormalModeEigenpair B g (lowestMode B) (g / B) :=
  (isNormalModeEigenpair_def _ _ _ _).mpr ⟨isWedgePotential_lowestMode B, fun s _ ↦ by
    rw [lowestMode_def, partialY_lowestMode, point2_zero_apply, point2_one_apply]; field_simp [hB]⟩
/-- Unit $L^2([-B, B])$ normalization of the lowest antisymmetric mode at the rest surface. -/
theorem integral_sq_lowestMode_surface {B : ℝ} (hB : 0 < B) :
    (∫ s in (-B)..B, lowestMode B (point2 s B) ^ 2) = 1 := by
  rw [show (fun s : ℝ ↦ lowestMode B (point2 s B) ^ 2) = fun s ↦ (3 / (2 * B ^ 3)) * s ^ 2 from
      funext fun s ↦ by rw [lowestMode_def, point2_zero_apply, point2_one_apply, mul_pow, mul_pow,
        sq_sqrt (by positivity)]; field_simp [hB.ne'],
    intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 3 / 3)
      (fun s _ ↦ by convert (hasDerivAt_pow 3 s).div_const 3 using 1; ring)
      ((continuous_pow 2).intervalIntegrable _ _)]
  field_simp [hB.ne']; ring

/-! ### Wavenumber roots, enclosures, asymptotics, and Proposition 2.2 -/
private lemma even_or_odd_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (∃ j, n = 2 * j + 2) ∨ ∃ k ≥ 1, n = 2 * k + 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · exact .inl ⟨m - 1, by omega⟩
  · exact .inr ⟨k, by omega, rfl⟩
private lemma strictMonoOn_Ici_of_lt_succ {k : ℕ} {f : ℕ → ℝ} (h : ∀ n ≥ k, f n < f (n + 1)) :
    StrictMonoOn f (Ici k) := by
  rintro a ha b - hab
  induction b, hab using Nat.le_induction with
  | base => exact h a ha
  | succ m hm ih => exact lt_trans ih (h m (by simp only [mem_Ici] at ha; omega))
private lemma strictMonoOn_of_hasDerivAt_pos {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hp : ∀ x ∈ interior s, 0 < f' x) : StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [(hd x (interior_subset hx)).deriv]; exact hp x hx
private lemma exists_Ioo_eq_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hfa : f a < 0) (hfb : 0 < f b) : ∃ u ∈ Ioo a b, f u = 0 := by
  obtain ⟨u, hm, hu⟩ := intermediate_value_Icc hab.le hc ⟨hfa.le, hfb.le⟩
  exact ⟨u, ⟨hm.1.lt_of_ne fun h ↦ by linarith [h ▸ hu],
    hm.2.lt_of_ne fun h ↦ by linarith [h ▸ hu]⟩, hu⟩
private lemma cos_ne_zero_even_branch (j : ℕ) {u : ℝ} (hu : u ∈ Ioc (π / 2 + j * π) (π + j * π)) :
    cos u ≠ 0 := by
  have hsin := sin_pos_of_pos_of_lt_pi (x := u - j * π - π / 2) (by linarith [hu.1])
    (by linarith [hu.2, pi_pos])
  rw [show u = (u - j * π - π / 2 + π / 2) + j * π by ring, cos_add_nat_mul_pi, cos_add_pi_div_two]
  exact mul_ne_zero (pow_ne_zero j (by norm_num)) (by linarith)
private lemma strictMonoOn_even_branch (j : ℕ) :
    StrictMonoOn (fun u ↦ tanh u + tan u) (Ioc (π / 2 + j * π) (π + j * π)) :=
  strictMonoOn_of_hasDerivAt_pos (convex_Ioc _ _) (fun x hx ↦ (hasDerivAt_tanh x).add
    (hasDerivAt_tan (cos_ne_zero_even_branch j hx))) fun x hx ↦ add_pos
    (div_pos one_pos (sq_pos_of_pos (cosh_pos x)))
    (div_pos one_pos (sq_pos_of_ne_zero (cos_ne_zero_even_branch j (interior_subset hx))))
private lemma exists_evenScaledWavenumber_tight (j : ℕ) :
    ∃ u ∈ Ioo (j * π + 3 * π / 4) (j * π + π), tanh u + tan u = 0 := by
  refine exists_Ioo_eq_zero (by linarith [pi_pos]) (fun x hx ↦ (continuous_tanh.continuousAt.add
    (continuousAt_tan.mpr (cos_ne_zero_even_branch j
      ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩))).continuousWithinAt) ?_ ?_
  · rw [show (j : ℝ) * π + 3 * π / 4 = (π - π / 4) + j * π by ring,
      tan_add_nat_mul_pi, tan_pi_sub, tan_pi_div_four]
    linarith [tanh_lt_one ((π - π / 4) + j * π)]
  · have hth : 0 < tanh ((j : ℝ) * π + π) := by
      simpa using tanh_lt_tanh_iff.mpr (by positivity : 0 < (j : ℝ) * π + π)
    rw [show tan ((j : ℝ) * π + π) = 0 by rw [add_comm, tan_add_nat_mul_pi, tan_pi]]; linarith
/-- Existence and uniqueness of the $j$-th symmetric dimensionless wavenumber root. -/
theorem existsUnique_evenScaledWavenumber (j : ℕ) :
    ∃! u : ℝ, u ∈ Ioo (π / 2 + j * π) (π + j * π) ∧ tanh u + tan u = 0 := by
  obtain ⟨u, hu, heq⟩ := exists_evenScaledWavenumber_tight j
  have hu' : u ∈ Ioo (π / 2 + j * π) (π + j * π) := ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩
  exact ⟨u, ⟨hu', heq⟩, fun v ⟨hv, hveq⟩ ↦ (strictMonoOn_even_branch j).injOn ⟨hv.1, hv.2.le⟩
    ⟨hu'.1, hu'.2.le⟩ (hveq.trans heq.symm)⟩
theorem tanh_lt_tan_on_Ioo_zero_pi_div_two : ∀ u ∈ Ioo 0 (π / 2), tanh u < tan u := fun u hu ↦ by
  have hmono : StrictMonoOn (fun t ↦ tan t - tanh t) (Icc 0 u) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Icc 0 u) (fun t ht ↦ (hasDerivAt_tan
      (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], lt_of_le_of_lt ht.2 hu.2⟩).ne').sub
      (hasDerivAt_tanh t)) fun t ht ↦ by
        rw [interior_Icc] at ht
        exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos (cos_pos_of_mem_Ioo
          ⟨by linarith [ht.1, pi_pos], lt_trans ht.2 hu.2⟩))
          (by nlinarith [neg_one_le_cos t, cos_le_one t, one_lt_cosh.mpr ht.1.ne']))
  simpa using hmono (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le) hu.1
private lemma cos_ne_zero_odd_branch (k : ℕ) {u : ℝ} (hu : u ∈ Ico ((k : ℝ) * π) (π / 2 + k * π)) :
    cos u ≠ 0 := by
  rw [show u = (u - k * π) + k * π by ring, cos_add_nat_mul_pi]
  exact mul_ne_zero (pow_ne_zero k (by norm_num))
    (cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩).ne'
private lemma strictMonoOn_odd_branch {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun u ↦ tan u - tanh u) (Ico ((k : ℝ) * π) (π / 2 + k * π)) :=
  strictMonoOn_of_hasDerivAt_pos (convex_Ico _ _) (fun x hx ↦
    (hasDerivAt_tan (cos_ne_zero_odd_branch k hx)).sub (hasDerivAt_tanh x)) fun x hx ↦ by
      have hxs := interior_subset hx
      have hxpos : 0 < x := by nlinarith [hxs.1, pi_pos, (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)]
      exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_ne_zero (cos_ne_zero_odd_branch k hxs))
        (by nlinarith [neg_one_le_cos x, cos_le_one x, one_lt_cosh.mpr hxpos.ne']))
private lemma exists_oddScaledWavenumber_tight {k : ℕ} (hk : 1 ≤ k) :
    ∃ u ∈ Ioo ((k : ℝ) * π) (k * π + π / 4), tanh u = tan u := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  obtain ⟨u, hm, heq⟩ := exists_Ioo_eq_zero (a := (k : ℝ) * π) (b := k * π + π / 4)
    (f := fun u ↦ tan u - tanh u) (by linarith [pi_pos])
    (fun x hx ↦ ((continuousAt_tan.mpr
      (cos_ne_zero_odd_branch k ⟨hx.1, by linarith [hx.2, pi_pos]⟩)).sub
      continuous_tanh.continuousAt).continuousWithinAt)
    (by
      have hth : 0 < tanh ((k : ℝ) * π) := by
        simpa using tanh_lt_tanh_iff.mpr (by positivity : 0 < (k : ℝ) * π)
      rw [show tan ((k : ℝ) * π) = 0 by
        rw [show (k : ℝ) * π = 0 + k * π by ring, tan_add_nat_mul_pi, tan_zero]]; linarith)
    (by
      rw [show tan ((k : ℝ) * π + π / 4) = 1 by rw [add_comm, tan_add_nat_mul_pi, tan_pi_div_four]]
      linarith [tanh_lt_one ((k : ℝ) * π + π / 4)])
  exact ⟨u, hm, by linarith⟩
/-- Existence and uniqueness of the $k$-th antisymmetric dimensionless wavenumber root. -/
theorem existsUnique_oddScaledWavenumber {k : ℕ} (hk : 1 ≤ k) :
    ∃! u : ℝ, u ∈ Ioo ((k : ℝ) * π) (π / 2 + k * π) ∧ tanh u = tan u := by
  obtain ⟨u, hu, heq⟩ := exists_oddScaledWavenumber_tight hk
  have hu' : u ∈ Ioo ((k : ℝ) * π) (π / 2 + k * π) := ⟨hu.1, by linarith [hu.2, pi_pos]⟩
  exact ⟨u, ⟨hu', heq⟩, fun v ⟨hv, hveq⟩ ↦
    (strictMonoOn_odd_branch hk).injOn ⟨hv.1.le, hv.2⟩ ⟨hu'.1.le, hu'.2⟩ (by linarith)⟩
private lemma choose_oddScaledWavenumber_congr {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) :
    (existsUnique_oddScaledWavenumber hk₁).choose = (existsUnique_oddScaledWavenumber hk₂).choose :=
  by subst h; rfl
/-- Dimensionless scaled wavenumber $u_n = \alpha_n B$ for mode $n \in \mathbb{N}$. -/
def scaledWavenumber (n : ℕ) : ℝ :=
  if n ≤ 1 then 0
  else if Even n then (existsUnique_evenScaledWavenumber (n / 2 - 1)).choose
  else (existsUnique_oddScaledWavenumber (Nat.le_max_left 1 ((n - 1) / 2))).choose
theorem scaledWavenumber_def (n : ℕ) : scaledWavenumber n =
    if n ≤ 1 then 0 else if Even n then (existsUnique_evenScaledWavenumber (n / 2 - 1)).choose
    else (existsUnique_oddScaledWavenumber (Nat.le_max_left 1 ((n - 1) / 2))).choose := by rfl
/-- Physical wavenumber $\alpha_n = u_n / B$ for rest depth $B$. -/
def modeWavenumber (B : ℝ) (n : ℕ) : ℝ := scaledWavenumber n / B
theorem modeWavenumber_def (B : ℝ) (n : ℕ) : modeWavenumber B n = scaledWavenumber n / B := by rfl
@[simp] theorem scaledWavenumber_zero : scaledWavenumber 0 = 0 := by simp [scaledWavenumber_def]
@[simp] theorem scaledWavenumber_one : scaledWavenumber 1 = 0 := by simp [scaledWavenumber_def]
theorem modeWavenumber_mul_self {B : ℝ} (hB : B ≠ 0) (n : ℕ) :
    modeWavenumber B n * B = scaledWavenumber n := div_mul_cancel₀ _ hB
theorem scaledWavenumber_even_spec (j : ℕ) :
    scaledWavenumber (2 * j + 2) ∈ Ioo (π / 2 + j * π) (π + j * π) ∧
      tanh (scaledWavenumber (2 * j + 2)) + tan (scaledWavenumber (2 * j + 2)) = 0 := by
  have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
  simpa [scaledWavenumber_def, show ¬ (2 * j + 2 ≤ 1) by omega, hev,
    show (2 * j + 2) / 2 - 1 = j by omega] using (existsUnique_evenScaledWavenumber j).choose_spec.1
theorem scaledWavenumber_odd_spec {k : ℕ} (hk : 1 ≤ k) :
    scaledWavenumber (2 * k + 1) ∈ Ioo ((k : ℝ) * π) (π / 2 + k * π) ∧
      tanh (scaledWavenumber (2 * k + 1)) = tan (scaledWavenumber (2 * k + 1)) := by
  have hval : scaledWavenumber (2 * k + 1) = (existsUnique_oddScaledWavenumber hk).choose := by
    simp only [scaledWavenumber_def, show ¬ (2 * k + 1 ≤ 1) by omega,
      show ¬ Even (2 * k + 1) by simp, ↓reduceIte]
    exact choose_oddScaledWavenumber_congr (by omega) (Nat.le_max_left 1 _) hk
  rw [hval]; exact (existsUnique_oddScaledWavenumber hk).choose_spec.1
theorem scaledWavenumber_even_mem (j : ℕ) :
    scaledWavenumber (2 * j + 2) ∈ Ioo (j * π + 3 * π / 4) (j * π + π) := by
  obtain ⟨u, hu, heq⟩ := exists_evenScaledWavenumber_tight j
  rwa [(existsUnique_evenScaledWavenumber j).unique (scaledWavenumber_even_spec j)
    ⟨⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩, heq⟩]
theorem scaledWavenumber_odd_mem {k : ℕ} (hk : 1 ≤ k) :
    scaledWavenumber (2 * k + 1) ∈ Ioo ((k : ℝ) * π) (k * π + π / 4) := by
  obtain ⟨u, hu, heq⟩ := exists_oddScaledWavenumber_tight hk
  rwa [(existsUnique_oddScaledWavenumber hk).unique (scaledWavenumber_odd_spec hk)
    ⟨⟨hu.1, by linarith [hu.2, pi_pos]⟩, heq⟩]
theorem scaledWavenumber_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scaledWavenumber n := by
  rcases even_or_odd_of_two_le hn with ⟨j, rfl⟩ | ⟨k, hk, rfl⟩
  · linarith [(scaledWavenumber_even_mem j).1, pi_pos, show (0 : ℝ) ≤ j * π by positivity]
  · nlinarith [(scaledWavenumber_odd_mem hk).1, pi_pos, (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)]
theorem cos_scaledWavenumber_ne_zero {n : ℕ} (hn : 2 ≤ n) : cos (scaledWavenumber n) ≠ 0 := by
  rcases even_or_odd_of_two_le hn with ⟨j, rfl⟩ | ⟨k, hk, rfl⟩
  · exact cos_ne_zero_even_branch j
      ⟨(scaledWavenumber_even_spec j).1.1, (scaledWavenumber_even_spec j).1.2.le⟩
  · exact cos_ne_zero_odd_branch k
      ⟨(scaledWavenumber_odd_spec hk).1.1.le, (scaledWavenumber_odd_spec hk).1.2⟩
/-- Strict monotonicity of the dimensionless scaled wavenumber sequence $u_n$ for $n \ge 2$. -/
theorem scaledWavenumber_strictMonoOn : StrictMonoOn scaledWavenumber (Ici 2) :=
  strictMonoOn_Ici_of_lt_succ fun n hn ↦ by
    rcases even_or_odd_of_two_le hn with ⟨j, rfl⟩ | ⟨k, hk, rfl⟩
    · have h2 := (scaledWavenumber_odd_mem (k := j + 1) (by omega)).1
      rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]; push_cast at h2
      linarith [(scaledWavenumber_even_mem j).2]
    · linarith [(scaledWavenumber_odd_mem hk).2, (scaledWavenumber_even_mem k).1, pi_pos]
private lemma tendsto_arctan_tanh {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n ↦ arctan (tanh (u n))) atTop (𝓝 (π / 4)) := by
  simpa [Function.comp_def, arctan_one] using
    continuous_arctan.continuousAt.tendsto.comp (tendsto_tanh_atTop.comp hu)
/-- Asymptotic limit $u_{2j+2} - (j\pi + 3\pi/4) \to 0$ as $j \to \infty$. -/
theorem tendsto_scaledWavenumber_even_sub :
    Tendsto (fun j : ℕ ↦ scaledWavenumber (2 * j + 2) - (j * π + 3 * π / 4)) atTop (𝓝 0) := by
  have h1 := tendsto_arctan_tanh (tendsto_atTop_mono (fun j ↦ (scaledWavenumber_even_mem j).1.le)
    ((Tendsto.atTop_mul_const pi_pos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds))
  refine (by simpa using (tendsto_const_nhds (x := π / 4)).sub h1 :
    Tendsto (fun j ↦ π / 4 - arctan (tanh (scaledWavenumber (2 * j + 2)))) atTop (𝓝 0)).congr
    fun j ↦ ?_
  set u := scaledWavenumber (2 * j + 2)
  have ht := tan_add_nat_mul_pi (u - (j + 1 : ℕ) * π) (j + 1)
  rw [show u - (j + 1 : ℕ) * π + (j + 1 : ℕ) * π = u by ring] at ht
  have harc := arctan_tan (x := u - (j + 1 : ℕ) * π)
    (by push_cast; linarith [(scaledWavenumber_even_mem j).1, pi_pos])
    (by push_cast; linarith [(scaledWavenumber_even_mem j).2, pi_pos])
  rw [show tan (u - (j + 1 : ℕ) * π) = -tanh u by linarith [(scaledWavenumber_even_spec j).2],
    arctan_neg] at harc
  push_cast at harc; linarith
/-- Asymptotic limit $u_{2k+1} - (k\pi + \pi/4) \to 0$ as $k \to \infty$. -/
theorem tendsto_scaledWavenumber_odd_sub :
    Tendsto (fun k : ℕ ↦ scaledWavenumber (2 * k + 1) - (k * π + π / 4)) atTop (𝓝 0) := by
  have hu : Tendsto (fun k : ℕ ↦ scaledWavenumber (2 * k + 1)) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 1] with k hk using
      (scaledWavenumber_odd_mem hk).1.le)
      (Tendsto.atTop_mul_const pi_pos tendsto_natCast_atTop_atTop)
  refine (by simpa using (tendsto_arctan_tanh hu).sub (tendsto_const_nhds (x := π / 4)) :
    Tendsto (fun k ↦ arctan (tanh (scaledWavenumber (2 * k + 1))) - π / 4) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  set u := scaledWavenumber (2 * k + 1); have ht := tan_add_nat_mul_pi (u - k * π) k
  rw [show u - k * π + k * π = u by ring] at ht
  have harc := arctan_tan (x := u - k * π) (by linarith [(scaledWavenumber_odd_mem hk).1, pi_pos])
    (by linarith [(scaledWavenumber_odd_mem hk).2, pi_pos])
  rw [show tan (u - k * π) = tanh u by linarith [(scaledWavenumber_odd_spec hk).2]] at harc
  linarith
/-- Squared linear dispersion frequency $\omega_n^2$. -/
def dispersionFreqSq (B g : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then g / B
  else if Even n then g * modeWavenumber B n * tanh (scaledWavenumber n)
  else g * modeWavenumber B n * coth (scaledWavenumber n)
theorem dispersionFreqSq_def (B g : ℝ) (n : ℕ) : dispersionFreqSq B g n =
    if n = 0 then 0 else if n = 1 then g / B
    else if Even n then g * modeWavenumber B n * tanh (scaledWavenumber n)
    else g * modeWavenumber B n * coth (scaledWavenumber n) := by rfl
/-- Linear dispersion frequency $\omega_n = \sqrt{\omega_n^2}$. -/
def dispersionFreq (B g : ℝ) (n : ℕ) : ℝ := sqrt (dispersionFreqSq B g n)
theorem dispersionFreq_def (B g : ℝ) (n : ℕ) : dispersionFreq B g n = sqrt (dispersionFreqSq B g n)
  := by rfl
@[simp] theorem dispersionFreqSq_zero (B g : ℝ) : dispersionFreqSq B g 0 = 0 := by
  simp [dispersionFreqSq_def]
@[simp] theorem dispersionFreqSq_one (B g : ℝ) : dispersionFreqSq B g 1 = g / B := by
  simp [dispersionFreqSq_def]
theorem dispersionFreqSq_eq_mul_one (B g : ℝ) (n : ℕ) :
    dispersionFreqSq B g n = g * dispersionFreqSq B 1 n := by
  rw [dispersionFreqSq_def, dispersionFreqSq_def]; split_ifs <;> ring
private lemma dispersionFreqSq_of_two_le (B g : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    dispersionFreqSq B g n = g / B * (scaledWavenumber n *
      if Even n then tanh (scaledWavenumber n) else coth (scaledWavenumber n)) := by
  simp only [dispersionFreqSq_def, modeWavenumber_def, show n ≠ 0 by omega, show n ≠ 1 by omega,
    ↓reduceIte]
  split_ifs <;> ring
theorem dispersionFreqSq_pos {B g : ℝ} {n : ℕ} (hB : 0 < B) (hg : 0 < g) (hn : 1 ≤ n) :
    0 < dispersionFreqSq B g n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [div_pos hg hB]
  · have hu := scaledWavenumber_pos hn2
    rw [dispersionFreqSq_of_two_le B g hn2]; split_ifs
    · exact mul_pos (div_pos hg hB) (mul_pos hu (by simpa using tanh_lt_tanh_iff.mpr hu))
    · exact mul_pos (div_pos hg hB) (mul_pos hu (coth_pos_of_pos hu))
theorem dispersionFreq_pos {B g : ℝ} {n : ℕ} (hB : 0 < B) (hg : 0 < g) (hn : 1 ≤ n) :
    0 < dispersionFreq B g n := sqrt_pos.mpr (dispersionFreqSq_pos hB hg hn)
/-- Asymptotic dispersion relation $\sqrt{B / g}\,\omega_n - \sqrt{u_n} \to 0$. -/
theorem tendsto_scaled_dispersionFreq_sub_sqrt {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    Tendsto (fun n : ℕ ↦ sqrt (B / g) * dispersionFreq B g n - sqrt (scaledWavenumber n))
      atTop (𝓝 0) := by
  have hu_top : Tendsto scaledWavenumber atTop atTop := Filter.tendsto_atTop.mpr fun M ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (M / π)
    filter_upwards [eventually_ge_atTop (2 * k + 2)] with n hn
    linarith [scaledWavenumber_strictMonoOn.monotoneOn (by simp : 2 ≤ 2 * k + 2) (by omega : 2 ≤ n)
      hn, (scaledWavenumber_even_mem k).1, (div_lt_iff₀ pi_pos).mp hk, pi_pos]
  refine squeeze_zero_norm' ?_ (tendsto_mulCoth_sub_abs_atTop.comp hu_top)
  filter_upwards [eventually_ge_atTop 2] with n hn
  set u := scaledWavenumber n
  have hu2 : 9 / 4 < u := by
    linarith [scaledWavenumber_strictMonoOn.monotoneOn (by simp : 2 ≤ 2) hn hn,
      (scaledWavenumber_even_mem 0).1, pi_gt_three]
  have hu_pos : 0 < u := by linarith
  have hsu : 1 ≤ sqrt u := sqrt_one ▸ sqrt_le_sqrt (by linarith)
  set A := (B / g) * dispersionFreqSq B g n
  have hAn : 0 ≤ A := mul_nonneg (div_nonneg hB.le hg.le) (dispersionFreqSq_pos hB hg (by omega)).le
  rw [dispersionFreq_def, ← sqrt_mul (div_nonneg hB.le hg.le),
    show sqrt A - sqrt u = (A - u) / (sqrt A + sqrt u) by
      rw [eq_div_iff (by positivity)]; nlinarith [sq_sqrt hAn, sq_sqrt hu_pos.le],
    Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [sqrt_nonneg A] : 0 < sqrt A + sqrt u)]
  refine le_trans (div_le_self (abs_nonneg _) (by linarith [sqrt_nonneg A])) ?_
  change |A - u| ≤ mulCoth u - |u|
  have hAv : A = u * if Even n then tanh u else coth u := by
    dsimp [A, u]; rw [dispersionFreqSq_of_two_le B g hn]; field_simp [hB.ne', hg.ne']
  rw [mulCoth_of_ne_zero hu_pos.ne', abs_of_pos hu_pos, hAv]; split_ifs
  · have hsp : 0 < u - u * tanh u := by nlinarith [tanh_lt_one u]
    have hth : 0 < tanh u := by simpa using tanh_lt_tanh_iff.mpr hu_pos
    have hm : (u - u * tanh u) * coth u = u * coth u - u := by
      rw [coth_eq_inv_tanh]; field_simp [hth.ne']
    rw [abs_sub_comm, abs_of_nonneg hsp.le]
    linarith [mul_lt_mul_of_pos_left (one_lt_coth_of_pos hu_pos) hsp]
  · rw [abs_of_nonneg (by nlinarith [one_lt_coth_of_pos hu_pos])]
private lemma coth_eq_one_add_two_div {u : ℝ} (hu : 0 < u) : coth u = 1 + 2 / (exp (2 * u) - 1) :=
  by
  have h1 : exp (2 * u) - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))).ne'
  rw [coth_def, one_add_div h1, div_eq_div_iff (sinh_ne_zero.mpr hu.ne') h1, cosh_eq, sinh_eq,
    show 2 * u = u + u by ring, exp_add, exp_neg]
  field_simp [exp_ne_zero u]; ring
private lemma cubic_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith
private lemma coth_lt_of_three_mul_lt {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 3 * (k : ℝ) < u) :
    coth u < 1 + 2 / (63 * (k : ℝ) ^ 6) := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk6 : 64 * (k : ℝ) ^ 6 < exp (2 * u) := by
    have h1 := pow_lt_pow_left₀ (by nlinarith [cubic_le_exp (x := k) (by positivity)] :
      2 * (k : ℝ) < exp k) (by positivity) (by norm_num : 6 ≠ 0)
    rw [← exp_nat_mul, Nat.cast_ofNat] at h1
    exact lt_trans (by linarith [show (2 * (k : ℝ)) ^ 6 = 64 * (k : ℝ) ^ 6 by ring])
      (exp_lt_exp.mpr (by linarith))
  rw [coth_eq_one_add_two_div (by linarith)]
  linarith [div_lt_div_of_pos_left two_pos (by positivity : 0 < 63 * (k : ℝ) ^ 6)
    (by linarith [(one_le_pow₀ hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 6)] : 63 * (k : ℝ) ^ 6 < exp (2 * u) - 1)]
theorem scaledWavenumber_ratio_gt {k : ℕ} (hk : 1 ≤ k) :
    (4 * (k : ℝ) + 3) / (4 * k + 1) < scaledWavenumber (2 * k + 2) / scaledWavenumber (2 * k + 1) :=
  by
  have ho := scaledWavenumber_odd_mem hk; have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith [ho.1, pi_pos])]
  nlinarith [(scaledWavenumber_even_mem k).1, ho.2, pi_pos]
theorem coth_scaledWavenumber_mul_lt {k : ℕ} (hk : 1 ≤ k) :
    coth (scaledWavenumber (2 * k + 2)) * coth (scaledWavenumber (2 * k + 1)) <
      1 + 3 / (8 * (k : ℝ) ^ 6) := by
  have hk6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (Nat.one_le_cast.mpr hk)
  have hu₁ : 3 * (k : ℝ) < scaledWavenumber (2 * k + 1) := by
    nlinarith [(scaledWavenumber_odd_mem hk).1, pi_gt_three]
  have hu₂ := scaledWavenumber_strictMonoOn (by omega : 2 ≤ 2 * k + 1) (by omega : 2 ≤ 2 * k + 2)
    (by omega)
  refine lt_of_lt_of_le (mul_lt_mul'' (coth_lt_of_three_mul_lt hk (lt_trans hu₁ hu₂))
    (coth_lt_of_three_mul_lt hk hu₁) (coth_pos_of_pos (by linarith)).le
    (coth_pos_of_pos (by linarith)).le) ?_
  rw [show (1 + 2 / (63 * (k : ℝ) ^ 6)) * (1 + 2 / (63 * (k : ℝ) ^ 6)) =
    1 + (252 * (k : ℝ) ^ 6 + 4) / (3969 * (k : ℝ) ^ 12) by field_simp; ring]
  suffices h : (252 * (k : ℝ) ^ 6 + 4) / (3969 * (k : ℝ) ^ 12) ≤ 3 / (8 * (k : ℝ) ^ 6) by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 12 by nlinarith]
theorem coth_scaledWavenumber_mul_lt_ratio {k : ℕ} (hk : 1 ≤ k) :
    coth (scaledWavenumber (2 * k + 2)) * coth (scaledWavenumber (2 * k + 1)) <
      scaledWavenumber (2 * k + 2) / scaledWavenumber (2 * k + 1) := by
  refine lt_trans (coth_scaledWavenumber_mul_lt hk) (lt_trans ?_ (scaledWavenumber_ratio_gt hk))
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk6 : (k : ℝ) ≤ (k : ℝ) ^ 6 := le_self_pow₀ hk1 (by norm_num)
  rw [show (4 * (k : ℝ) + 3) / (4 * k + 1) = 1 + 2 / (4 * k + 1) by field_simp; ring]
  suffices h : 3 / (8 * (k : ℝ) ^ 6) < 2 / (4 * (k : ℝ) + 1) by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
theorem one_lt_scaledWavenumber_two_mul_tanh : 1 < scaledWavenumber 2 * tanh (scaledWavenumber 2) :=
  by
  set u := scaledWavenumber 2
  have hu : 9 / 4 < u := by linarith [(scaledWavenumber_even_mem 0).1, pi_gt_three]
  have hc : coth u < u := by
    rw [coth_eq_one_add_two_div (by linarith)]
    linarith [div_lt_div_of_pos_left two_pos (by norm_num : (0 : ℝ) < 16)
      (by nlinarith [cubic_le_exp (x := 2 * u) (by linarith)] : 16 < exp (2 * u) - 1)]
  have hth : 0 < tanh u := by simpa using tanh_lt_tanh_iff.mpr (by linarith : 0 < u)
  rwa [coth_eq_inv_tanh, inv_lt_iff_one_lt_mul₀ hth] at hc
theorem dispersionFreqSq_strictMonoOn {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    StrictMonoOn (dispersionFreqSq B g) (Ici 1) :=
  strictMonoOn_Ici_of_lt_succ fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [dispersionFreqSq_one, dispersionFreqSq_of_two_le B g le_rfl]
      simp only [even_two, ↓reduceIte]
      exact lt_mul_of_one_lt_right (div_pos hg hB) one_lt_scaledWavenumber_two_mul_tanh
    · rw [dispersionFreqSq_of_two_le B g hn2, dispersionFreqSq_of_two_le B g (by omega)]
      refine mul_lt_mul_of_pos_left ?_ (div_pos hg hB)
      rcases even_or_odd_of_two_le hn2 with ⟨j, rfl⟩ | ⟨k, hk, rfl⟩
      · have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
        have hnot : ¬ Even (2 * j + 2 + 1) := by
          rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]; simp
        simp only [hev, hnot, ↓reduceIte]
        have hlt := scaledWavenumber_strictMonoOn (show 2 ≤ 2 * j + 2 by omega)
          (show 2 ≤ 2 * j + 2 + 1 by omega) (lt_add_one _)
        nlinarith [hlt, tanh_lt_one (scaledWavenumber (2 * j + 2)), scaledWavenumber_pos hn2,
          one_lt_coth_of_pos (scaledWavenumber_pos (n := 2 * j + 2 + 1) (by omega))]
      · have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
        simp only [show ¬ Even (2 * k + 1) by simp, hev, ↓reduceIte]
        have hc2 := coth_pos_of_pos (scaledWavenumber_pos (n := 2 * k + 2) (by omega))
        have hrat := (lt_div_iff₀ (scaledWavenumber_pos hn2)).mp
          (coth_scaledWavenumber_mul_lt_ratio hk)
        rw [show tanh (scaledWavenumber (2 * k + 2)) = (coth (scaledWavenumber (2 * k + 2)))⁻¹ by
          rw [coth_eq_inv_tanh, inv_inv], ← div_eq_mul_inv, lt_div_iff₀' hc2]; linarith
/-- Strict monotonicity of the linear dispersion frequencies $\omega_n$ for $n \ge 1$. -/
theorem proposition_2_2_dispersionFreq_strictMono {B g : ℝ} (hB : 0 < B) (hg : 0 < g) :
    StrictMonoOn (dispersionFreq B g) (Ici 1) := fun _ ha _ hb hab ↦
  sqrt_lt_sqrt (dispersionFreqSq_pos hB hg ha).le (dispersionFreqSq_strictMonoOn hB hg ha hb hab)


end Papers.arxiv_2205_01585
