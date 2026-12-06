module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Bohr.SchwarzPick
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Harmonic Mappings on the Unit Disk and the Refined Bohr–Rogosinski Functional

Foundational definitions and analytic tools for normalized planar harmonic mappings
$f = h + \overline{g}$ on the open unit disk
$\mathbb{D} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$, the classes $\mathcal{H}$ and
$\mathcal{H}_0$, the boundary distance $d(f(0), \partial f(\mathbb{D}))$, the refined
Bohr–Rogosinski sum $S^f_{\mu,\lambda,m,N}(z, r)$, and unique root existence on $(0, 1)$.

## Main declarations

* `Papers.arxiv_2212_05710.harmonicMap`: planar harmonic mapping
  $z \mapsto h(z) + \overline{g(z)}$.
* `Papers.arxiv_2212_05710.IsNormalizedHarmonic`,
  `Papers.arxiv_2212_05710.IsNormalizedHarmonicZero`: normalized harmonic classes $\mathcal{H}$
  and $\mathcal{H}_0$ on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2212_05710.boundaryDistAtZero`: radial boundary distance
  $d(f(0), \partial f(\mathbb{D})) = \liminf_{r \to 1^-} \inf_{|z| = r} |f(z) - f(0)|$
  (eq. (2.1)).
* `Papers.arxiv_2212_05710.topologicalBoundaryDistAtZero`: true topological Euclidean boundary
  distance $\mathrm{dist}(f(0), \partial(f(\mathbb{D})))$ via `Metric.infDist` and
  `frontier`.
* `Papers.arxiv_2212_05710.refinedBohrRogosinskiSum`: refined Bohr–Rogosinski functional
  $S^f_{\mu,\lambda,m,N}(z, r)$.
* `Papers.arxiv_2212_05710.existsUnique_root_Ioo_of_strictMono`: intermediate-value existence and
  uniqueness of roots in $(0, 1)$ for strictly increasing continuous functions with negative value
  at $0$ and $+\infty$ limit as $r \to 1^-$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.05710v1`):
* Section 1 (eq. (1.3)): `harmonicMap`, `IsNormalizedHarmonic`,
  `IsNormalizedHarmonicZero`, `harmonicOnNhd_harmonicMap`, `eqOn_of_harmonicMap_eqOn`.
* Section 2 (eq. (2.1)): `boundaryDistAtZero`, `topologicalBoundaryDistAtZero`,
  `ge_boundaryDistAtZero_of_forall_sphere`, `boundaryDistAtZero_eq_of_sphere_inf_eq`,
  `boundaryDistAtZero_le_topologicalBoundaryDistAtZero`,
  `boundaryDistAtZero_eq_topologicalBoundaryDistAtZero`.
* Section 2 (unlabelled display before Theorem 2.1): `refinedBohrRogosinskiSum`.
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

/-! ### Planar Harmonic Mappings $f = h + \overline{g}$ on the Open Unit Disk -/

section HarmonicClasses

/-- The planar harmonic mapping $f(z) = h(z) + \overline{g(z)}$ associated with a pair of complex
functions `h, g : ℂ → ℂ`. -/
@[expose] def harmonicMap (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z + starRingEnd ℂ (g z)

/-- Definitional expansion of `harmonicMap`. -/
theorem harmonicMap_def (h g : ℂ → ℂ) :
    harmonicMap h g = fun z ↦ h z + starRingEnd ℂ (g z) := rfl

/-- Evaluation of `harmonicMap` at a point `z`. -/
@[simp, grind =]
theorem harmonicMap_apply (h g : ℂ → ℂ) (z : ℂ) :
    harmonicMap h g z = h z + starRingEnd ℂ (g z) := rfl

/-- If `h` and `g` are complex-differentiable on `Metric.ball (0 : ℂ) 1`, then `harmonicMap h g` is
harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_harmonicMap {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    HarmonicOnNhd (harmonicMap h g) (ball (0 : ℂ) 1) := by
  intro z hz
  have hha : AnalyticAt ℂ h z := hh.analyticAt (isOpen_ball.mem_nhds hz)
  have hga : AnalyticAt ℂ g z := hg.analyticAt (isOpen_ball.mem_nhds hz)
  exact hha.harmonicAt.add hga.harmonicAt_conj

private lemma deriv_ofReal_eq_zero {φ : ℂ → ℝ} {z : ℂ}
    (hd : DifferentiableAt ℂ (fun w ↦ (φ w : ℂ)) z) :
    deriv (fun w ↦ (φ w : ℂ)) z = 0 := by
  have hd0 : HasDerivAt (fun w ↦ (φ w : ℂ)) (deriv (fun w ↦ (φ w : ℂ)) z) z := hd.hasDerivAt
  have hdir : ∀ a : ℂ, (a * deriv (fun w ↦ (φ w : ℂ)) z).im = 0 := by
    intro a
    have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * a) a 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const a).const_add z
    have hd0' : HasDerivAt (fun w ↦ (φ w : ℂ)) (deriv (fun w ↦ (φ w : ℂ)) z) (z + (0 : ℝ) * a) := by
      simpa using hd0
    have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd0'.scomp (0 : ℝ) hline)
    have hzero : HasDerivAt (Complex.imCLM ∘ fun t : ℝ ↦ ((φ (z + (t : ℂ) * a) : ℂ))) 0 0 := by
      have heq : (Complex.imCLM ∘ fun t : ℝ ↦ ((φ (z + (t : ℂ) * a) : ℂ))) =
          fun _ : ℝ ↦ (0 : ℝ) := by
        ext t; simp
      rw [heq]; exact hasDerivAt_const (0 : ℝ) 0
    have huniq := hcomp.unique hzero
    simpa [Complex.imCLM_apply, smul_eq_mul] using huniq
  have h1 := hdir 1
  have h2 := hdir Complex.I
  simp only [one_mul, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, zero_add] at h1 h2
  exact Complex.ext h2 h1

private lemma eqOn_zero_of_differentiableOn_ball_of_deriv_eq_zero {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w (ball (0 : ℂ) 1)) (hw0 : w 0 = 0)
    (hderiv : ∀ z ∈ ball (0 : ℂ) 1, deriv w z = 0) :
    EqOn w 0 (ball (0 : ℂ) 1) := by
  intro z hz
  apply (convex_ball (0 : ℂ) 1).eqOn_of_fderivWithin_eq (𝕜 := ℝ) (x := (0 : ℂ))
  · exact hw.restrictScalars ℝ
  · exact differentiableOn_const (0 : ℂ)
  · exact isOpen_ball.uniqueDiffOn
  · intro y hy
    have hdy := hw.differentiableAt (isOpen_ball.mem_nhds hy)
    rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hy) (hdy.restrictScalars ℝ),
      fderivWithin_zero, (hdy.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv, hderiv y hy]
    ext a
    simp
  · exact mem_ball_self zero_lt_one
  · simpa using hw0
  · exact hz

/-- Uniqueness of the canonical decomposition $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1`
under `h 0 = 0` and `g 0 = 0`: if `h₁ + \overline{g₁} = h₂ + \overline{g₂}` on the open unit
disk, then `h₁ = h₂` and `g₁ = g₂` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_of_harmonicMap_eqOn {h₁ g₁ h₂ g₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1))
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1))
    (hh₂ : DifferentiableOn ℂ h₂ (ball (0 : ℂ) 1))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1))
    (hh0 : h₁ 0 = h₂ 0) (hg0 : g₁ 0 = g₂ 0)
    (heq : EqOn (harmonicMap h₁ g₁) (harmonicMap h₂ g₂) (ball (0 : ℂ) 1)) :
    EqOn h₁ h₂ (ball (0 : ℂ) 1) ∧ EqOn g₁ g₂ (ball (0 : ℂ) 1) := by
  let u : ℂ → ℂ := fun z ↦ h₁ z - h₂ z
  let v : ℂ → ℂ := fun z ↦ g₁ z - g₂ z
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := hh₁.sub hh₂
  have hv_diff : DifferentiableOn ℂ v (ball (0 : ℂ) 1) := hg₁.sub hg₂
  have huv : ∀ z ∈ ball (0 : ℂ) 1, u z = -starRingEnd ℂ (v z) := by
    intro z hz
    have hz_eq := heq hz
    simp only [harmonicMap_apply] at hz_eq
    have hconj : starRingEnd ℂ (v z) = starRingEnd ℂ (g₁ z) - starRingEnd ℂ (g₂ z) :=
      map_sub _ _ _
    dsimp only [u]
    linear_combination hz_eq + hconj
  have hderivs : ∀ z ∈ ball (0 : ℂ) 1, deriv u z = 0 ∧ deriv v z = 0 := by
    intro z hz
    have hdu : DifferentiableAt ℂ u z := hu_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdv : DifferentiableAt ℂ v z := hv_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hev : u =ᶠ[𝓝 z] fun w ↦ -starRingEnd ℂ (v w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) huv
    have hv_conj : DifferentiableAt ℂ (fun w ↦ starRingEnd ℂ (v w)) z := by
      simpa using (hdu.congr_of_eventuallyEq hev.symm).neg
    have hre : DifferentiableAt ℂ (fun w ↦ ((v w).re : ℂ)) z := by
      have hform : (fun w ↦ ((v w).re : ℂ)) =
          fun w ↦ (1 / 2 : ℂ) * (v w + starRingEnd ℂ (v w)) := by
        ext w; simp [Complex.add_conj]
      rw [hform]
      exact (hdv.add hv_conj).const_mul _
    have him : DifferentiableAt ℂ (fun w ↦ ((v w).im : ℂ)) z := by
      have hform : (fun w ↦ ((v w).im : ℂ)) =
          fun w ↦ (1 / (2 * Complex.I)) * (v w - starRingEnd ℂ (v w)) := by
        ext w
        rw [Complex.sub_conj]
        have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
        push_cast
        field_simp [hI]
      rw [hform]
      exact (hdv.sub hv_conj).const_mul _
    have hdv_zero : deriv v z = 0 := by
      have h1 := hre.hasDerivAt
      have h2 := him.hasDerivAt.mul_const Complex.I
      rw [deriv_ofReal_eq_zero hre] at h1
      rw [deriv_ofReal_eq_zero him] at h2
      have hsum := h1.add h2
      have hfn : ((fun w ↦ ((v w).re : ℂ)) + fun w ↦ ((v w).im : ℂ) * Complex.I) = v := by
        ext w; exact Complex.re_add_im (v w)
      rw [hfn] at hsum
      simpa using hsum.deriv
    have hu_ev : u =ᶠ[𝓝 z] fun w ↦ v w - 2 * ((v w).re : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have h2re : (2 : ℂ) * ((v w).re : ℂ) = v w + starRingEnd ℂ (v w) := by
        rw [Complex.add_conj]; push_cast; ring
      calc u w = -starRingEnd ℂ (v w) := huv w hw
        _ = v w - 2 * ((v w).re : ℂ) := by dsimp only [u, v] at h2re ⊢; linear_combination h2re
    have hdu_zero : deriv u z = 0 := by
      have hud : HasDerivAt (fun w ↦ v w - 2 * ((v w).re : ℂ)) (0 - 2 * 0) z := by
        have h1 := hdv.hasDerivAt
        have h2 := hre.hasDerivAt.const_mul (2 : ℂ)
        rw [hdv_zero] at h1
        rw [deriv_ofReal_eq_zero hre] at h2
        exact h1.sub h2
      rw [hu_ev.deriv_eq]
      simpa using hud.deriv
    exact ⟨hdu_zero, hdv_zero⟩
  have hu0 : EqOn u 0 (ball (0 : ℂ) 1) :=
    eqOn_zero_of_differentiableOn_ball_of_deriv_eq_zero hu_diff (sub_eq_zero.mpr hh0)
      fun z hz ↦ (hderivs z hz).1
  have hv0 : EqOn v 0 (ball (0 : ℂ) 1) :=
    eqOn_zero_of_differentiableOn_ball_of_deriv_eq_zero hv_diff (sub_eq_zero.mpr hg0)
      fun z hz ↦ (hderivs z hz).2
  exact ⟨fun z hz ↦ sub_eq_zero.mp (hu0 hz), fun z hz ↦ sub_eq_zero.mp (hv0 hz)⟩

/-- The normalized class $\mathcal{H}$ of complex-valued harmonic mappings $f = h + \overline{g}$
on `Metric.ball (0 : ℂ) 1` with `h 0 = 0`, `deriv h 0 = 1`, and `g 0 = 0`. -/
@[expose] def IsNormalizedHarmonic (h g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
    DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
    h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0

/-- Definitional characterization of `IsNormalizedHarmonic`. -/
@[grind =]
theorem isNormalizedHarmonic_iff {h g : ℂ → ℂ} :
    IsNormalizedHarmonic h g ↔
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 := by rfl

/-- The normalized subclass $\mathcal{H}_0 = \{f = h + \overline{g} \in \mathcal{H} : g'(0) = 0\}$
on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsNormalizedHarmonicZero (h g : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic h g ∧ deriv g 0 = 0

/-- Definitional characterization of `IsNormalizedHarmonicZero`. -/
@[grind =]
theorem isNormalizedHarmonicZero_iff {h g : ℂ → ℂ} :
    IsNormalizedHarmonicZero h g ↔ IsNormalizedHarmonic h g ∧ deriv g 0 = 0 := by rfl

/-- Any mapping in $\mathcal{H}_0$ vanishes at the origin: `harmonicMap h g 0 = 0`. -/
theorem IsNormalizedHarmonicZero.harmonicMap_zero {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero h g) : harmonicMap h g 0 = 0 := by
  simp [harmonicMap, hf.1.2.2.1, hf.1.2.2.2.2]

/-- The `0`-th Maclaurin coefficient of `h` vanishes for `(h, g) ∈ ℋ₀`. -/
theorem IsNormalizedHarmonicZero.taylorCoeffZero_fst_zero {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero h g) : Complex.taylorCoeffZero h 0 = 0 := by
  simp [hf.1.2.2.1]

/-- The `1`-st Maclaurin coefficient of `h` is `1` for `(h, g) ∈ ℋ₀`. -/
theorem IsNormalizedHarmonicZero.taylorCoeffZero_fst_one {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero h g) : Complex.taylorCoeffZero h 1 = 1 := by
  simp [hf.1.2.2.2.1]

/-- The `0`-th Maclaurin coefficient of `g` vanishes for `(h, g) ∈ ℋ₀`. -/
theorem IsNormalizedHarmonicZero.taylorCoeffZero_snd_zero {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero h g) : Complex.taylorCoeffZero g 0 = 0 := by
  simp [hf.1.2.2.2.2]

/-- The `1`-st Maclaurin coefficient of `g` vanishes for `(h, g) ∈ ℋ₀`. -/
theorem IsNormalizedHarmonicZero.taylorCoeffZero_snd_one {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero h g) : Complex.taylorCoeffZero g 1 = 0 := by
  simp [hf.2]

end HarmonicClasses

/-! ### Radial Boundary Distance $d(f(0), \partial f(\mathbb{D}))$ -/

section BoundaryDistance

/-- The radial boundary distance (eq. (2.1) of `arXiv:2212.05710v1`):
$\liminf_{r \to 1^-} \inf_{|z| = r} \|f(z) - f(0)\|$.
This agrees with the topological Euclidean boundary distance `topologicalBoundaryDistAtZero f`
on univalent open maps whose image has nonempty frontier, while on non-univalent maps (such as
$f_M$ for $\frac{1}{2\log 2} < M < \frac{1}{2(\log 4 - 1)}$) it can strictly underestimate
`topologicalBoundaryDistAtZero f`. -/
@[expose] noncomputable def boundaryDistAtZero (f : ℂ → ℂ) : ℝ :=
  liminf (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r))
    (nhdsWithin 1 (Iio 1))

/-- Definitional expansion of `boundaryDistAtZero`. -/
theorem boundaryDistAtZero_def (f : ℂ → ℂ) :
    boundaryDistAtZero f =
      liminf (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r))
        (nhdsWithin 1 (Iio 1)) := rfl

/-- The true topological Euclidean distance $\mathrm{dist}(f(0), \partial(f(\mathbb{D})))$
from $f(0)$ to the topological frontier of `f '' Metric.ball 0 1`. -/
@[expose] noncomputable def topologicalBoundaryDistAtZero (f : ℂ → ℂ) : ℝ :=
  Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1))

/-- Definitional expansion of `topologicalBoundaryDistAtZero`. -/
theorem topologicalBoundaryDistAtZero_def (f : ℂ → ℂ) :
    topologicalBoundaryDistAtZero f =
      Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := rfl

/-- Lower bound for `boundaryDistAtZero f` from a radial lower bound `L(r)` converging to `L` as
`r → 1⁻`, assuming `inf_{|z| = r} ‖f z - f 0‖` is eventually bounded above near `1⁻`. -/
theorem ge_boundaryDistAtZero_of_forall_sphere {f : ℂ → ℂ} {L_fn : ℝ → ℝ} {L : ℝ}
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r, L_fn r ≤ ‖f z - f 0‖)
    (hub : ∃ M : ℝ, ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) ≤ M)
    (htend : Tendsto L_fn (nhdsWithin 1 (Iio 1)) (𝓝 L)) :
    L ≤ boundaryDistAtZero f := by
  have hev_le : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      L_fn r ≤ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hne : ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r).Nonempty := by
      refine ⟨‖f (r : ℂ) - f 0‖, (r : ℂ), ?_, rfl⟩
      simp [Real.norm_of_nonneg hr.1.le]
    exact le_csInf hne fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hbound r hr z hz
  obtain ⟨M, hM⟩ := hub
  have hcobdd : IsCoboundedUnder (· ≥ ·) (nhdsWithin (1 : ℝ) (Iio 1))
      (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r)) := by
    refine ⟨M, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨r, hge, hle⟩ := (ha.and hM).exists
    exact hge.trans hle
  rw [boundaryDistAtZero_def, ← htend.liminf_eq]
  exact liminf_le_liminf hev_le htend.isBoundedUnder_ge hcobdd

/-- Exact evaluation of `boundaryDistAtZero f` when `inf_{|z| = r} ‖f z - f 0‖ = L(r)` for
`r ∈ (0, 1)` and `L(r) → L` as `r → 1⁻`. -/
theorem boundaryDistAtZero_eq_of_sphere_inf_eq {f : ℂ → ℂ} {L_fn : ℝ → ℝ} {L : ℝ}
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1,
      sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) = L_fn r)
    (htend : Tendsto L_fn (nhdsWithin 1 (Iio 1)) (𝓝 L)) :
    boundaryDistAtZero f = L := by
  have hev : (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r))
      =ᶠ[nhdsWithin 1 (Iio 1)] L_fn := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact heq r hr
  rw [boundaryDistAtZero_def, liminf_congr hev, htend.liminf_eq]

private lemma summable_inv_nat_add_two_sq :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2) := by
  have htel : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ ?_]
    · have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [sub_nonneg, div_le_div_iff₀ hk2 hk1]
      linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) htel.summable
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp [hk1.ne', hk2.ne']
    ring
  rw [hdiff]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

private lemma tsum_inv_nat_add_two_sq_le_one :
    ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 := by
  have htel : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ ?_]
    · have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [sub_nonneg, div_le_div_iff₀ hk2 hk1]
      linarith
  calc ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 2
      ≤ ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) summable_inv_nat_add_two_sq htel.summable
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
            1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          field_simp [hk1.ne', hk2.ne']
          ring
        rw [hdiff]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    _ = 1 := htel.tsum_eq

/-- Lower bound for `boundaryDistAtZero (harmonicMap h g)` for `(h, g) ∈ ℋ₀` satisfying a
`C / n` coefficient decay bound `|a_n| + |b_n| ≤ C / n` (`n ≥ 2`) and a radial lower bound
`L_fn r ≤ ‖harmonicMap h g z‖` on `|z| = r` with `L_fn r → L` as `r → 1⁻`. -/
theorem ge_boundaryDistAtZero_of_harmonicMap_coeff_bound {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero h g) {C : ℝ}
    (hcoeff : ∀ n : ℕ, 2 ≤ n →
      ‖Complex.taylorCoeffZero h n‖ + ‖Complex.taylorCoeffZero g n‖ ≤ C / (n : ℝ))
    {L_fn : ℝ → ℝ} {L : ℝ}
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r, L_fn r ≤ ‖harmonicMap h g z‖)
    (htend : Tendsto L_fn (nhdsWithin 1 (Iio 1)) (𝓝 L)) :
    L ≤ boundaryDistAtZero (harmonicMap h g) := by
  refine ge_boundaryDistAtZero_of_forall_sphere
    (fun r hr z hz ↦ by rw [hf.harmonicMap_zero, sub_zero]; exact hbound r hr z hz)
    ⟨2 + 4 * C ^ 2 + 1, ?_⟩ htend
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  let m : ℝ := sInf ((fun z : ℂ ↦ ‖harmonicMap h g z - harmonicMap h g 0‖) '' sphere (0 : ℂ) r)
  have hm_nonneg : 0 ≤ m := by
    refine Real.sInf_nonneg fun _ hmem ↦ ?_
    obtain ⟨_, _, rfl⟩ := hmem
    exact norm_nonneg _
  have hm_le_cm : ∀ θ : ℝ, m ≤ ‖harmonicMap h g (circleMap 0 r θ)‖ := by
    intro θ
    have hcm_mem : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
      simp [norm_circleMap_zero, abs_of_nonneg hr.1.le]
    have hbdd :
        BddBelow ((fun z : ℂ ↦ ‖harmonicMap h g z - harmonicMap h g 0‖) '' sphere (0 : ℂ) r) := by
      refine ⟨0, fun _ hmem ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := hmem
      exact norm_nonneg _
    have hle := csInf_le hbdd ⟨circleMap 0 r θ, hcm_mem, rfl⟩
    dsimp only at hle
    have h0 : ‖harmonicMap h g (circleMap 0 r θ) - harmonicMap h g 0‖ =
        ‖harmonicMap h g (circleMap 0 r θ)‖ := by
      rw [hf.harmonicMap_zero, sub_zero]
    exact hle.trans_eq h0
  have hm_sq_le_avg : m ^ 2 ≤
      2 * Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 r +
        2 * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcm_maps : MapsTo (circleMap 0 r) (Icc (0 : ℝ) (2 * Real.pi)) (ball (0 : ℂ) 1) := by
      intro θ _
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1.le]
      exact hr.2
    have hcont_h : ContinuousOn (fun θ : ℝ ↦ ‖h (circleMap 0 r θ)‖ ^ 2) (Icc 0 (2 * Real.pi)) :=
      (hf.1.1.continuousOn.norm.pow 2).comp (continuous_circleMap 0 r).continuousOn hcm_maps
    have hcont_g : ContinuousOn (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ 2) (Icc 0 (2 * Real.pi)) :=
      (hf.1.2.1.continuousOn.norm.pow 2).comp (continuous_circleMap 0 r).continuousOn hcm_maps
    have hcont_2h :
        ContinuousOn (fun θ : ℝ ↦ 2 * ‖h (circleMap 0 r θ)‖ ^ 2) (uIcc 0 (2 * Real.pi)) := by
      rw [uIcc_of_le (by positivity)]; exact continuousOn_const.mul hcont_h
    have hcont_2g :
        ContinuousOn (fun θ : ℝ ↦ 2 * ‖g (circleMap 0 r θ)‖ ^ 2) (uIcc 0 (2 * Real.pi)) := by
      rw [uIcc_of_le (by positivity)]; exact continuousOn_const.mul hcont_g
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), m ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * ‖h (circleMap 0 r θ)‖ ^ 2 + 2 * ‖g (circleMap 0 r θ)‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
        (hcont_2h.add hcont_2g).intervalIntegrable fun θ _ ↦ ?_
      have h1 := hm_le_cm θ
      have h2 : ‖harmonicMap h g (circleMap 0 r θ)‖ ≤
          ‖h (circleMap 0 r θ)‖ + ‖g (circleMap 0 r θ)‖ := by
        simpa [harmonicMap] using norm_add_le (h (circleMap 0 r θ))
          (starRingEnd ℂ (g (circleMap 0 r θ)))
      have h3 : m ≤ ‖h (circleMap 0 r θ)‖ + ‖g (circleMap 0 r θ)‖ := h1.trans h2
      nlinarith [norm_nonneg (h (circleMap 0 r θ)), norm_nonneg (g (circleMap 0 r θ)),
        sq_nonneg (‖h (circleMap 0 r θ)‖ - ‖g (circleMap 0 r θ)‖)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hcont_2h.intervalIntegrable hcont_2g.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← le_div_iff₀' h2pi_pos, div_eq_inv_mul] at hint_le
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    linarith
  have havg_h : Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 r ≤ 1 + C ^ 2 := by
    rw [← Complex.tsum_norm_taylorCoeffZero_sq_mul_pow_eq_circleAverage hf.1.1 hr.1.le hr.2]
    have hs := Complex.summable_norm_taylorCoeffZero_sq_mul_pow hf.1.1 hr.1.le hr.2
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hf.taylorCoeffZero_fst_zero, hf.taylorCoeffZero_fst_one, norm_zero, norm_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, one_mul]
    have hmaj : Summable (fun k : ℕ ↦ C ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)) :=
      summable_inv_nat_add_two_sq.mul_left (C ^ 2)
    have htail : ∑' k : ℕ, ‖Complex.taylorCoeffZero h (k + 2)‖ ^ 2 * r ^ (2 * (k + 2)) ≤
        ∑' k : ℕ, C ^ 2 * (1 / ((k : ℝ) + 2) ^ 2) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 2).mpr hs) hmaj
      have hc := hcoeff (k + 2) (by omega)
      push_cast at hc
      have ha_le : ‖Complex.taylorCoeffZero h (k + 2)‖ ≤ C / ((k : ℝ) + 2) := by
        linarith [norm_nonneg (Complex.taylorCoeffZero g (k + 2))]
      have hr_pow : r ^ (2 * (k + 2)) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      calc ‖Complex.taylorCoeffZero h (k + 2)‖ ^ 2 * r ^ (2 * (k + 2))
          ≤ (C / ((k : ℝ) + 2)) ^ 2 * 1 := by
            gcongr
            exact pow_nonneg hr.1.le _
        _ = C ^ 2 * (1 / ((k : ℝ) + 2) ^ 2) := by rw [div_pow]; ring
    rw [tsum_mul_left] at htail
    have hr2 : r ^ (2 * 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    nlinarith [tsum_inv_nat_add_two_sq_le_one, sq_nonneg C]
  have havg_g : Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r ≤ C ^ 2 := by
    rw [← Complex.tsum_norm_taylorCoeffZero_sq_mul_pow_eq_circleAverage hf.1.2.1 hr.1.le hr.2]
    have hs := Complex.summable_norm_taylorCoeffZero_sq_mul_pow hf.1.2.1 hr.1.le hr.2
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hf.taylorCoeffZero_snd_zero, hf.taylorCoeffZero_snd_one, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    have hmaj : Summable (fun k : ℕ ↦ C ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)) :=
      summable_inv_nat_add_two_sq.mul_left (C ^ 2)
    have htail : ∑' k : ℕ, ‖Complex.taylorCoeffZero g (k + 2)‖ ^ 2 * r ^ (2 * (k + 2)) ≤
        ∑' k : ℕ, C ^ 2 * (1 / ((k : ℝ) + 2) ^ 2) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 2).mpr hs) hmaj
      have hc := hcoeff (k + 2) (by omega)
      push_cast at hc
      have hb_le : ‖Complex.taylorCoeffZero g (k + 2)‖ ≤ C / ((k : ℝ) + 2) := by
        linarith [norm_nonneg (Complex.taylorCoeffZero h (k + 2))]
      have hr_pow : r ^ (2 * (k + 2)) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      calc ‖Complex.taylorCoeffZero g (k + 2)‖ ^ 2 * r ^ (2 * (k + 2))
          ≤ (C / ((k : ℝ) + 2)) ^ 2 * 1 := by
            gcongr
            exact pow_nonneg hr.1.le _
        _ = C ^ 2 * (1 / ((k : ℝ) + 2) ^ 2) := by rw [div_pow]; ring
    rw [tsum_mul_left] at htail
    nlinarith [tsum_inv_nat_add_two_sq_le_one, sq_nonneg C]
  nlinarith [sq_nonneg C]

/-- Any nonempty bounded subset of `ℂ` has a nonempty topological frontier. -/
theorem frontier_nonempty_of_isBounded {S : Set ℂ} (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) : (frontier S).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hcl : IsClosed S := closure_subset_iff_isClosed.mp fun x hx ↦
    interior_subset (by_contra fun hx' ↦ by
      have : x ∈ frontier S := ⟨hx, hx'⟩
      simp [h] at this)
  have hop : IsOpen S := interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset fun x hx ↦
    by_contra fun hx' ↦ by
      have : x ∈ frontier S := ⟨subset_closure hx, hx'⟩
      simp [h] at this)
  rcases isClopen_iff.mp ⟨hcl, hop⟩ with rfl | h_univ
  · exact hne.ne_empty rfl
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
    have hmem : ((‖R‖ + 1 : ℝ) : ℂ) ∈ S := h_univ.symm ▸ Set.mem_univ _
    have hle := mem_closedBall_zero_iff.mp (hR hmem)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    rw [Real.norm_eq_abs] at hle
    linarith [le_abs_self R]

/-- If `f` is continuous on `ball 0 1`, maps `ball 0 1` to an open set, and
`frontier (f '' ball 0 1)` is nonempty, then the radial liminf `boundaryDistAtZero f` is at most
`topologicalBoundaryDistAtZero f`. -/
theorem boundaryDistAtZero_le_topologicalBoundaryDistAtZero {f : ℂ → ℂ}
    (hcont : ContinuousOn f (ball (0 : ℂ) 1))
    (hopen : IsOpen (f '' ball (0 : ℂ) 1))
    (hne : (frontier (f '' ball (0 : ℂ) 1)).Nonempty) :
    boundaryDistAtZero f ≤ topologicalBoundaryDistAtZero f := by
  rw [topologicalBoundaryDistAtZero_def]
  refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
  rw [dist_comm, Complex.dist_eq]
  have hw_cl : w ∈ closure (f '' ball (0 : ℂ) 1) := hw.1
  have hw_not_mem : w ∉ f '' ball (0 : ℂ) 1 := by
    simpa [hopen.interior_eq] using hw.2
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hw_cl
  choose z hz_ball hfz using hu_mem
  have hz_tend : Tendsto (fun n : ℕ ↦ ‖z n‖) atTop (nhdsWithin 1 (Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ mem_ball_zero_iff.mp (hz_ball n)⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra! hnot
    have hfreq : ∃ᶠ n in atTop, z n ∈ closedBall (0 : ℂ) (1 - min (ε / 2) (1 / 2)) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hle⟩ := hnot N
      refine ⟨n, hn, ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 : 1 - min (ε / 2) (1 / 2) > 1 - ε := by
        have := min_le_left (ε / 2) (1 / 2)
        linarith
      have hdist : dist ‖z n‖ 1 < ε ↔ 1 - ε < ‖z n‖ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [mem_ball_zero_iff.mp (hz_ball n)])]
        constructor <;> intro h <;> linarith
      have hge : ‖z n‖ ≤ 1 - ε := by
        by_contra hlt
        exact absurd (hdist.mpr (not_le.mp hlt)) (not_lt.mpr hle)
      linarith
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨z₀, hz₀_cb, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 - min (ε / 2) (1 / 2))).tendsto_subseq hφ_mem
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have hz₀_le := mem_closedBall_zero_iff.mp hz₀_cb
      have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      linarith
    have hf_lim : Tendsto (fun k ↦ f (z (φ (ψ k)))) atTop (𝓝 (f z₀)) :=
      (hcont z₀ hz₀_ball).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_tend
          (Eventually.of_forall fun k ↦ hz_ball (φ (ψ k))))
    have hu_lim : Tendsto (fun k ↦ f (z (φ (ψ k)))) atTop (𝓝 w) := by
      have hcomp : Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 w) :=
        hu_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      simpa only [hfz] using hcomp
    have hw_eq : w = f z₀ := tendsto_nhds_unique hu_lim hf_lim
    exact hw_not_mem ⟨z₀, hz₀_ball, hw_eq.symm⟩
  by_contra! hlt
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  have hbd_ge : IsBoundedUnder (· ≥ ·) (nhdsWithin (1 : ℝ) (Iio 1))
      (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r)) :=
    ⟨(0 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun r ↦
      Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _)⟩
  have hev_a : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      a < sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) :=
    eventually_lt_of_lt_liminf ha2 hbd_ge
  have hev_n : ∀ᶠ n in atTop,
      a < sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) ‖z n‖) :=
    hz_tend.eventually hev_a
  have hlim_norm : Tendsto (fun n ↦ ‖f (z n) - f 0‖) atTop (𝓝 ‖w - f 0‖) := by
    have := (hu_tend.sub_const (f 0)).norm
    simpa only [hfz] using this
  have hev_lt : ∀ᶠ n in atTop, ‖f (z n) - f 0‖ < a :=
    (tendsto_order.mp hlim_norm).2 a ha1
  obtain ⟨n, hn1, hn2⟩ := (hev_n.and hev_lt).exists
  have hle_n : sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) ‖z n‖) ≤ ‖f (z n) - f 0‖ := by
    refine csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _⟩ ?_
    exact ⟨z n, mem_sphere_zero_iff_norm.mpr rfl, rfl⟩
  linarith

/-- If `f` is injective and open on `ball 0 1`, and `inf_{|z|=r} ‖f z - f 0‖` is eventually bounded
above as `r → 1⁻`, then `topologicalBoundaryDistAtZero f ≤ boundaryDistAtZero f`. -/
theorem topologicalBoundaryDistAtZero_le_boundaryDistAtZero_of_injOn {f : ℂ → ℂ}
    (hinj : Set.InjOn f (ball (0 : ℂ) 1))
    (hopen : ∀ U ⊆ ball (0 : ℂ) 1, IsOpen U → IsOpen (f '' U))
    (hub : ∃ M : ℝ, ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) ≤ M) :
    topologicalBoundaryDistAtZero f ≤ boundaryDistAtZero f := by
  set L : ℝ := boundaryDistAtZero f
  obtain ⟨M, hM⟩ := hub
  have hcob_ge : IsCoboundedUnder (· ≥ ·) (nhdsWithin (1 : ℝ) (Iio 1))
      (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r)) := by
    refine ⟨M, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨r, ha_le, hr_le⟩ := (ha.and hM).exists
    exact ha_le.trans hr_le
  have hfreq : ∀ k : ℕ, ∃ r ∈ Ioo (1 - 1 / ((k : ℝ) + 2)) 1,
      sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) < L + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : liminf (fun r : ℝ ↦ sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r))
        (nhdsWithin 1 (Iio 1)) < L + 1 / ((k : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      dsimp only [L, boundaryDistAtZero]
      linarith
    have hfreq_r := frequently_lt_of_liminf_lt hcob_ge hlt
    have hmem : Ioo (1 - 1 / ((k : ℝ) + 2)) 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) :=
      Ioo_mem_nhdsLT (sub_lt_self 1 (by positivity))
    obtain ⟨r, hr_lt_r, hr_mem⟩ := (hfreq_r.and_eventually hmem).exists
    exact ⟨r, hr_mem, hr_lt_r⟩
  choose r hr_Ioo hr_lt using hfreq
  have hz_ex : ∀ k : ℕ, ∃ z ∈ sphere (0 : ℂ) (r k),
      ‖f z - f 0‖ < L + 1 / ((k : ℝ) + 1) := by
    intro k
    have hr_pos : 0 < r k := by
      have hle : (1 : ℝ) / 2 ≤ 1 - 1 / ((k : ℝ) + 2) := by
        have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
        linarith
      linarith [(hr_Ioo k).1]
    have hne : ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) (r k)).Nonempty := by
      refine ⟨‖f (r k : ℂ) - f 0‖, (r k : ℂ), ?_, rfl⟩
      simp [Real.norm_of_nonneg hr_pos.le]
    obtain ⟨y, ⟨z, hz_sph, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne (hr_lt k)
    exact ⟨z, hz_sph, hy_lt⟩
  choose z hz_sph hz_lt using hz_ex
  have hfz_bdd : ∀ k : ℕ, f (z k) ∈ closedBall (f 0) (L + 1) := by
    intro k
    rw [mem_closedBall_iff_norm]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hz_lt k]
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (f 0) (L + 1)).tendsto_subseq hfz_bdd
  have hw_cl : w ∈ closure (f '' ball (0 : ℂ) 1) := by
    refine mem_closure_of_tendsto hφ_tend (Eventually.of_forall fun k ↦ ?_)
    refine ⟨z (φ k), ?_, rfl⟩
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp (hz_sph (φ k))]
    exact (hr_Ioo (φ k)).2
  have hw_not_int : w ∉ interior (f '' ball (0 : ℂ) 1) := by
    intro hw_int
    obtain ⟨z₀, hz₀_ball, hfz₀⟩ := interior_subset hw_int
    set δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ : 0 < δ := by
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
      dsimp [δ]; linarith
    have hU_sub : ball z₀ δ ⊆ ball (0 : ℂ) 1 := by
      intro y hy
      rw [mem_ball_zero_iff]
      have hy' := mem_ball_iff_norm.mp hy
      have hz₀' := mem_ball_zero_iff.mp hz₀_ball
      calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ < δ + ‖z₀‖ := by linarith
        _ = (1 + ‖z₀‖) / 2 := by dsimp [δ]; ring
        _ < 1 := by linarith
    have hopen_U : IsOpen (f '' ball z₀ δ) := hopen _ hU_sub isOpen_ball
    have hw_mem_U : w ∈ f '' ball z₀ δ := ⟨z₀, mem_ball_self hδ, hfz₀⟩
    have hev_in := hφ_tend.eventually (hopen_U.mem_nhds hw_mem_U)
    have hr_lim : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k ↦ (hr_Ioo (φ k)).1.le) (fun k ↦ (hr_Ioo (φ k)).2.le)
      have hzero : Tendsto (fun k : ℕ ↦ 1 - 1 / (((φ k : ℝ) + 2))) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using hzero
    have hlt_one : (1 + ‖z₀‖) / 2 < 1 := by linarith [mem_ball_zero_iff.mp hz₀_ball]
    have hev_gt : ∀ᶠ k in atTop, (1 + ‖z₀‖) / 2 < r (φ k) :=
      (tendsto_order.mp hr_lim).1 ((1 + ‖z₀‖) / 2) hlt_one
    obtain ⟨k, ⟨y, hy_ball, hy_eq⟩, hk_gt⟩ := (hev_in.and hev_gt).exists
    have hz_ball : z (φ k) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp (hz_sph (φ k))]
      exact (hr_Ioo (φ k)).2
    have hzy : z (φ k) = y := hinj hz_ball (hU_sub hy_ball) (by simpa using hy_eq.symm)
    have hnorm_y : ‖y‖ < (1 + ‖z₀‖) / 2 := by
      calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ < δ + ‖z₀‖ := by linarith [mem_ball_iff_norm.mp hy_ball]
        _ = (1 + ‖z₀‖) / 2 := by dsimp [δ]; ring
    rw [← hzy, mem_sphere_zero_iff_norm.mp (hz_sph (φ k))] at hnorm_y
    linarith
  have hw_fr : w ∈ frontier (f '' ball (0 : ℂ) 1) := ⟨hw_cl, hw_not_int⟩
  have hnorm_w : ‖w - f 0‖ ≤ L := by
    have h1 : Tendsto (fun k ↦ ‖f (z (φ k)) - f 0‖) atTop (𝓝 ‖w - f 0‖) := by
      simpa only [Function.comp_apply] using (hφ_tend.sub_const (f 0)).norm
    have h2 : Tendsto (fun k ↦ L + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (L + 0)) := by
      refine tendsto_const_nhds.add ?_
      exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ (hz_lt (φ k)).le)
  calc topologicalBoundaryDistAtZero f
      = Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := rfl
    _ ≤ dist (f 0) w := Metric.infDist_le_dist_of_mem hw_fr
    _ = ‖w - f 0‖ := by rw [dist_comm, Complex.dist_eq]
    _ ≤ L := hnorm_w

/-- On univalent open maps whose image has nonempty frontier and bounded radial infimum near `1⁻`,
the eq. (2.1) radial liminf `boundaryDistAtZero f` equals the topological boundary distance
`topologicalBoundaryDistAtZero f`. -/
theorem boundaryDistAtZero_eq_topologicalBoundaryDistAtZero {f : ℂ → ℂ}
    (hcont : ContinuousOn f (ball (0 : ℂ) 1))
    (hinj : Set.InjOn f (ball (0 : ℂ) 1))
    (hopen : ∀ U ⊆ ball (0 : ℂ) 1, IsOpen U → IsOpen (f '' U))
    (hne : (frontier (f '' ball (0 : ℂ) 1)).Nonempty)
    (hub : ∃ M : ℝ, ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      sInf ((fun z : ℂ ↦ ‖f z - f 0‖) '' sphere (0 : ℂ) r) ≤ M) :
    boundaryDistAtZero f = topologicalBoundaryDistAtZero f :=
  le_antisymm
    (boundaryDistAtZero_le_topologicalBoundaryDistAtZero hcont
      (hopen _ Subset.rfl isOpen_ball) hne)
    (topologicalBoundaryDistAtZero_le_boundaryDistAtZero_of_injOn hinj hopen hub)

/-- Local openness of a planar harmonic mapping `harmonicMap h g` on any neighborhood `U` of
`z ∈ ball 0 1` where `‖deriv g z‖ < ‖deriv h z‖`, via the Inverse Function Theorem. -/
theorem harmonicMap_image_mem_nhds_of_norm_deriv_lt {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hjac : ‖deriv g z‖ < ‖deriv h z‖)
    {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    harmonicMap h g '' U ∈ 𝓝 (harmonicMap h g z) := by
  have hh_st : HasStrictDerivAt h (deriv h z) z :=
    (hh.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have hg_st : HasStrictDerivAt g (deriv g z) z :=
    (hg.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have hh_fd :
      HasStrictFDerivAt h ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ)
        z :=
    hh_st.hasStrictFDerivAt.restrictScalars ℝ
  have hg_fd :
      HasStrictFDerivAt g ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ)
        z :=
    hg_st.hasStrictFDerivAt.restrictScalars ℝ
  let L : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ +
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ)
  have hf_fd : HasStrictFDerivAt (harmonicMap h g) L z :=
    hh_fd.add (Complex.conjCLE.hasStrictFDerivAt.comp z hg_fd)
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have hLw : (‖deriv h z‖ - ‖deriv g z‖) * ‖w‖ ≤ ‖L w‖ := by
      have h1 : ‖L w‖ = ‖w * deriv h z + starRingEnd ℂ (w * deriv g z)‖ := rfl
      rw [h1]
      have hsub := norm_sub_norm_le (w * deriv h z) (-starRingEnd ℂ (w * deriv g z))
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_conj, norm_mul] at hsub
      linarith
    have hpos : 0 < (‖deriv h z‖ - ‖deriv g z‖) * ‖w‖ :=
      mul_pos (sub_pos.mpr hjac) (norm_pos_iff.mpr hw0)
    rw [hw, norm_zero] at hLw
    linarith
  have hL_bij : Function.Bijective L :=
    L.toLinearMap.injective_iff_surjective.mp hL_inj |> fun hsurj ↦ ⟨hL_inj, hsurj⟩
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hf_e : HasStrictFDerivAt (harmonicMap h g) (e : ℂ →L[ℝ] ℂ) z := hf_fd
  let loc := hf_e.toOpenPartialHomeomorph (harmonicMap h g)
  have hmap : Filter.map (harmonicMap h g) (𝓝 z) = 𝓝 (harmonicMap h g z) := by
    simpa [loc, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
      loc.map_nhds_eq (hf_e.mem_toOpenPartialHomeomorph_source)
  rw [← hmap]
  exact Filter.image_mem_map hU

/-- Local openness of a planar harmonic mapping `harmonicMap h g` at any point `z ∈ ball 0 1`
where `‖deriv g z‖ < ‖deriv h z‖`, via the Inverse Function Theorem. -/
theorem harmonicMap_mem_interior_of_norm_deriv_lt {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hjac : ‖deriv g z‖ < ‖deriv h z‖) :
    harmonicMap h g z ∈ interior (harmonicMap h g '' ball (0 : ℂ) 1) :=
  mem_interior_iff_mem_nhds.mpr
    (harmonicMap_image_mem_nhds_of_norm_deriv_lt hh hg hz hjac (isOpen_ball.mem_nhds hz))

end BoundaryDistance

/-! ### Refined Bohr–Rogosinski Functional $S^f_{\mu,\lambda,m,N}(z, r)$ -/

section RefinedFunctional

/-- The refined Bohr–Rogosinski functional
$$S^f_{\mu,\lambda,m,N}(z, r) = |f(z)|^m + \sum_{n=N}^\infty (|a_n| + |b_n|) r^n
  + \mu\,\mathrm{sgn}(t) \sum_{n=1}^t (|a_n| + |b_n|)^2 \frac{r^N}{1-r}
  + \lambda\left(1 + \frac{r}{1-r}\right) \sum_{n=t+1}^\infty (|a_n| + |b_n|)^2 r^{2n}$$
where $t = \lfloor (N - 1)/2 \rfloor$, $a_n = \mathrm{taylorCoeffZero}\ h\ n$, and
$b_n = \mathrm{taylorCoeffZero}\ g\ n$. -/
@[expose] noncomputable def refinedBohrRogosinskiSum (h g : ℂ → ℂ) (μ lam : ℝ) (m N : ℕ)
    (z : ℂ) (r : ℝ) : ℝ :=
  let t : ℕ := (N - 1) / 2
  let sgnT : ℝ := if t = 0 then 0 else 1
  ‖harmonicMap h g z‖ ^ m +
    (∑' k : ℕ, (‖Complex.taylorCoeffZero h (k + N)‖ +
      ‖Complex.taylorCoeffZero g (k + N)‖) * r ^ (k + N)) +
    μ * sgnT * (∑ n ∈ Finset.Icc 1 t,
      (‖Complex.taylorCoeffZero h n‖ + ‖Complex.taylorCoeffZero g n‖) ^ 2) * (r ^ N / (1 - r)) +
    lam * (1 + r / (1 - r)) *
      (∑' k : ℕ, (‖Complex.taylorCoeffZero h (k + t + 1)‖ +
        ‖Complex.taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)))

/-- Definitional expansion of `refinedBohrRogosinskiSum`. -/
theorem refinedBohrRogosinskiSum_def (h g : ℂ → ℂ) (μ lam : ℝ) (m N : ℕ)
    (z : ℂ) (r : ℝ) :
    refinedBohrRogosinskiSum h g μ lam m N z r =
      let t : ℕ := (N - 1) / 2
      let sgnT : ℝ := if t = 0 then 0 else 1
      ‖harmonicMap h g z‖ ^ m +
        (∑' k : ℕ, (‖Complex.taylorCoeffZero h (k + N)‖ +
          ‖Complex.taylorCoeffZero g (k + N)‖) * r ^ (k + N)) +
        μ * sgnT * (∑ n ∈ Finset.Icc 1 t,
          (‖Complex.taylorCoeffZero h n‖ + ‖Complex.taylorCoeffZero g n‖) ^ 2) *
          (r ^ N / (1 - r)) +
        lam * (1 + r / (1 - r)) *
          (∑' k : ℕ, (‖Complex.taylorCoeffZero h (k + t + 1)‖ +
            ‖Complex.taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) := rfl

end RefinedFunctional

/-! ### Existence and Uniqueness of Roots in $(0, 1)$ -/

section RootUniqueness

/-- Any continuous, strictly increasing function `Φ : ℝ → ℝ` on `[0, 1)` with `Φ 0 < 0` and
`Φ r → +∞` as `r → 1⁻` has a unique root `R ∈ (0, 1)`, and satisfies `Φ r ≤ 0 ↔ r ≤ R` and
`0 < Φ r ↔ R < r` on `[0, 1)`. -/
theorem existsUnique_root_Ioo_of_strictMono {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Ico 0 1))
    (hmono : StrictMonoOn Φ (Ico 0 1))
    (hzero : Φ 0 < 0)
    (htend : Tendsto Φ (nhdsWithin 1 (Iio 1)) atTop) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ Φ R = 0 := by
  obtain ⟨b, hb_mem, hb_pos⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, 0 < Φ b := by
    have hev := (tendsto_atTop.mp htend 1).and (Ioo_mem_nhdsLT zero_lt_one)
    obtain ⟨b, hb1, hb2⟩ := hev.exists
    exact ⟨b, hb2, by linarith⟩
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb_mem.2⟩
  have hivt : (0 : ℝ) ∈ Icc (Φ 0) (Φ b) := ⟨hzero.le, hb_pos.le⟩
  obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc hb_mem.1.le (hcont.mono hsub) hivt
  have hR_pos : 0 < R := by
    rcases hR_mem.1.eq_or_lt with h0 | hpos
    · rw [← h0] at hR_eq
      exact absurd hR_eq hzero.ne
    · exact hpos
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 := ⟨hR_pos, hR_mem.2.trans_lt hb_mem.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · exact absurd (hmono ⟨hR'_Ioo.1.le, hR'_Ioo.2⟩ ⟨hR_Ioo.1.le, hR_Ioo.2⟩ hlt)
      (by rw [hR'_eq, hR_eq]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hmono ⟨hR_Ioo.1.le, hR_Ioo.2⟩ ⟨hR'_Ioo.1.le, hR'_Ioo.2⟩ hgt)
      (by rw [hR'_eq, hR_eq]; exact lt_irrefl 0)

/-- If `Φ` is strictly increasing on `[0, 1)` and `Φ R = 0` for `R ∈ (0, 1)`, then `Φ r ≤ 0` for
all `r ∈ [0, R]` and `0 < Φ r` for all `r ∈ (R, 1)`. -/
theorem nonpos_and_pos_of_strictMono_root {Φ : ℝ → ℝ}
    (hmono : StrictMonoOn Φ (Ico 0 1))
    {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) (hΦR : Φ R = 0) :
    (∀ r ∈ Icc (0 : ℝ) R, Φ r ≤ 0) ∧ (∀ r ∈ Ioo R 1, 0 < Φ r) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases hr.2.eq_or_lt with rfl | hlt
    · exact hΦR.le
    · exact (hmono ⟨hr.1, hr.2.trans_lt hR.2⟩ ⟨hR.1.le, hR.2⟩ hlt).le.trans hΦR.le
  · rw [← hΦR]
    exact hmono ⟨hR.1.le, hR.2⟩ ⟨(hR.1.trans hr.1).le, hr.2⟩ hr.1

end RootUniqueness

end Papers.arxiv_2212_05710
