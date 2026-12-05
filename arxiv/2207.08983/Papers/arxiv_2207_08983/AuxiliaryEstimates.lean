module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, "Uniform entropy
   and energy bounds for fully non-linear equations", arXiv:2207.08983 (v1),
   https://arxiv.org/abs/2207.08983. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.TianAlpha
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejYau
public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldHarnack
public import Papers.arxiv_2207_08983.Operator

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPoisson
import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Auxiliary Analytic Estimates for Uniform Entropy and Energy Bounds

Analytic tools supporting the proofs of Theorems 1–3 in Bin Guo and Duong H. Phong,
*Uniform entropy and energy bounds for fully non-linear equations* (`arXiv:2207.08983v1`):

1. **Smooth density approximation (`exists_contMDiff_approx_continuous`,
   `exists_smooth_pos_density_approx`)**: uniform Stone–Weierstrass approximation of continuous
   functions on compact Hausdorff smooth manifolds and strictly positive smooth approximations
   $f_k > h$ converging dominatedly to $h \ge 0$ for solving the auxiliary Monge–Ampère
   equations.
2. **Uniform Tian $\alpha$-invariant (`exists_uniform_tian_alpha_of_le_smul`)**: uniform
   exponential integrability $\int_X e^{-\alpha \psi} \omega_X^n \le C_X$ for all smooth Kähler
   potentials $\psi \in \omega.\mathrm{kahlerPotentials}$ with $\sup_X \psi = 0$ whenever
   $\omega \le \kappa \omega_X$.
3. **Elementary Hölder–Young inequality (`holderYoung_rpow_exp`, `holderYoung_rpow_exp_scaled`)**:
   pointwise bound $u^p e^v \le 2^p e^v (1 + |v|^p) + C_p e^{2u}$ for $u \ge 0$, $v \in \mathbb{R}$,
   and $p > 0$.
4. **Lemma 1 (`lemma1_integral_abs_le`)**: uniform $L^1(X, \omega_X^n)$ bound
   $\int_X |\varphi| \omega_X^n \le C_0(n, \kappa, \omega_X)$ for $C^2$ solutions of
   `\label{eqn:main}` with $\sup_X \varphi = 0$ and $\omega \le \kappa \omega_X$.
5. **Lemma 2 (`lemma2_sublevel_decay`)**: logarithmic sublevel decay
   $\phi(s) = \int_{\{-\varphi - s > 0\}} e^{nF} \omega_X^n \le C_1 (\log s)^{-p}$ for $s > 1$.
6. **De Giorgi superlevel iteration (`deGiorgi_superlevel_vanish`)**: finite-time vanishing
   $\phi(s) = 0$ for $s \ge s_0 + (1 - 2^{-\beta})^{-1}$ from
   $t \phi(s + t) \le B \phi(s)^{1+\beta}$.

## Main declarations

* `Papers.arxiv_2207_08983.exists_contMDiff_approx_continuous`,
  `Papers.arxiv_2207_08983.exists_smooth_pos_density_approx`.
* `Papers.arxiv_2207_08983.exists_uniform_tian_alpha_of_le_smul`.
* `Papers.arxiv_2207_08983.holderYoung_rpow_exp`,
  `Papers.arxiv_2207_08983.holderYoung_rpow_exp_scaled`.
* `Papers.arxiv_2207_08983.lemma1_integral_abs_le`.
* `Papers.arxiv_2207_08983.lemma2_sublevel_decay`.
* `Papers.arxiv_2207_08983.deGiorgi_superlevel_vanish`.

## Source correspondence

* `main.tex`: Section 3 (Lemma 1, Lemma 2), Section 4 (`\label{eqn:3.9}`, De Giorgi iteration in
  Lemma 3).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2207_08983

/-! ### Part 1: Smooth Density Approximation on Compact Manifolds -/

section SmoothApproximation

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- Extending a compactly supported smooth function `χ : E → ℝ` with `tsupport χ ⊆ (extChartAt
𝓘(ℂ, E) x₀).target` by zero outside `(extChartAt 𝓘(ℂ, E) x₀).source` yields a globally smooth
function on `X`. -/
private def extendChartSmooth (x₀ : X) (χ : E → ℝ) (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x₀).target) :
    C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯ := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let e := extChartAt 𝓘(ℝ, E) x₀
  refine ⟨e.source.indicator (fun x ↦ χ (e x)), fun x ↦ ?_⟩
  by_cases hx : x ∈ e.source
  · have hx' : x ∈ (chartAt E x₀).source := by rwa [extChartAt_source] at hx
    exact ((hχ_sm.contMDiff.contMDiffAt).comp x
      (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) hx')).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx)
          fun y hy ↦ indicator_of_mem hy _)
  · let K : Set X := e.symm '' tsupport χ
    have hK_c : IsCompact K :=
      hχ_cpt.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hχ_supp)
    have hK_s : K ⊆ e.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact e.map_target (hχ_supp hz)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      (hK_c.isClosed.isOpen_compl.mem_nhds (fun h ↦ hx (hK_s h))) fun y hy ↦ ?_)
    by_cases hys : y ∈ e.source
    · rw [indicator_of_mem hys]
      by_contra hne
      exact hy ⟨e y, subset_tsupport _ hne, e.left_inv hys⟩
    · exact indicator_of_notMem hys _

omit [CompactSpace X] in
private theorem extendChartSmooth_apply_mem (x₀ : X) (χ : E → ℝ) (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).target)
    {x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    extendChartSmooth x₀ χ hχ_sm hχ_cpt hχ_supp x = χ (extChartAt 𝓘(ℝ, E) x₀ x) :=
  indicator_of_mem hx (fun y ↦ χ (extChartAt 𝓘(ℝ, E) x₀ y))

omit [CompactSpace X] in
private theorem extendChartSmooth_apply_notMem (x₀ : X) (χ : E → ℝ) (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).target)
    {x : X} (hx : x ∉ (extChartAt 𝓘(ℝ, E) x₀).source) :
    extendChartSmooth x₀ χ hχ_sm hχ_cpt hχ_supp x = 0 :=
  indicator_of_notMem hx (fun y ↦ χ (extChartAt 𝓘(ℝ, E) x₀ y))

/-- **Stone–Weierstrass smooth approximation on a compact Hausdorff complex manifold**: every
continuous function `g : X → ℝ` is uniformly approximated within `ε > 0` by a globally smooth
function `g_sm : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯`. -/
theorem exists_contMDiff_approx_continuous {g : X → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ g_sm : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x : X, |g_sm x - g x| < ε := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let A : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {f : C(X, ℝ) | ∃ φ : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x, φ x = f x}
      mul_mem' := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁ * φ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
      one_mem' := ⟨ContMDiffMap.const 1, fun _ ↦ rfl⟩
      add_mem' := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁ + φ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
      zero_mem' := ⟨0, fun _ ↦ rfl⟩
      algebraMap_mem' := fun c ↦ ⟨ContMDiffMap.const c, fun _ ↦ rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let e := extChartAt 𝓘(ℝ, E) x
    by_cases hy : y ∈ e.source
    · have hex_ne : e x ≠ e y := fun h ↦ hxy (e.injOn (mem_extChartAt_source x) hy h)
      let b := Module.Free.chooseBasis ℝ E
      have hne : ∃ i, b.repr (e x) i ≠ b.repr (e y) i := by
        by_contra! h
        exact hex_ne (b.repr.injective (Finsupp.ext h))
      obtain ⟨i, hL_ne⟩ := hne
      let L : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
      let K : Set E := {e x, e y}
      have hK_cpt : IsCompact K := (isCompact_singleton (x := e y)).insert (e x)
      have hK_sub : K ⊆ e.target := by
        intro z hz
        rcases hz with rfl | rfl
        · exact mem_extChartAt_target x
        · exact e.map_source hy
      obtain ⟨χ, hχ_sm, hχ_cpt, hχ_supp, _, hχ_eq⟩ :=
        L.contDiff.contDiffOn.exists_contDiff_eventuallyEq_on_isCompact hK_cpt
          (isOpen_extChartAt_target x) hK_sub
      let φ := extendChartSmooth x χ hχ_sm hχ_cpt hχ_supp
      refine ⟨⇑φ, ⟨⟨φ, φ.contMDiff.continuous⟩, ⟨φ, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
      rw [extendChartSmooth_apply_mem x χ hχ_sm hχ_cpt hχ_supp (mem_extChartAt_source x),
        extendChartSmooth_apply_mem x χ hχ_sm hχ_cpt hχ_supp hy,
        (hχ_eq (e x) (by simp [K])).self_of_nhds,
        (hχ_eq (e y) (by simp [K])).self_of_nhds]
      exact hL_ne
    · obtain ⟨χ, hχ_sm, hχ_cpt, hχ_supp, _, hχ_eq⟩ :=
        (contDiffOn_const (c := (1 : ℝ)) (s := e.target)).exists_contDiff_eventuallyEq_on_isCompact
          isCompact_singleton (isOpen_extChartAt_target x)
          (Set.singleton_subset_iff.mpr (mem_extChartAt_target x))
      let φ := extendChartSmooth x χ hχ_sm hχ_cpt hχ_supp
      refine ⟨⇑φ, ⟨⟨φ, φ.contMDiff.continuous⟩, ⟨φ, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
      rw [extendChartSmooth_apply_mem x χ hχ_sm hχ_cpt hχ_supp (mem_extChartAt_source x),
        extendChartSmooth_apply_notMem x χ hχ_sm hχ_cpt hχ_supp hy,
        (hχ_eq (e x) (Set.mem_singleton _)).self_of_nhds]
      exact one_ne_zero
  obtain ⟨⟨f, ⟨φ, hφ⟩⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep g hg ε hε
  refine ⟨φ, fun x ↦ ?_⟩
  rw [hφ x]
  simpa [Real.norm_eq_abs] using happrox x

/-- **Strictly positive smooth density approximation**: given any continuous `h : X → ℝ` with
`0 ≤ h x` for all `x` and `k : ℕ`, produces a globally smooth `f_k : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯`
satisfying `0 < f_k x` and `h x < f_k x ≤ h x + (2 : ℝ)⁻¹ ^ (k + 1)` everywhere on `X`. -/
theorem exists_smooth_pos_density_approx {h : X → ℝ} (hh_cont : Continuous h)
    (hh_nn : ∀ x : X, 0 ≤ h x) (k : ℕ) :
    ∃ f_k : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : X, 0 < f_k x) ∧
      (∀ x : X, h x < f_k x) ∧
      (∀ x : X, f_k x ≤ h x + (2 : ℝ)⁻¹ ^ (k + 1)) := by
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (k + 3)
  have hδ : 0 < δ := by positivity
  obtain ⟨f_k, hf_approx⟩ :=
    exists_contMDiff_approx_continuous (E := E) (hg := hh_cont.add continuous_const)
      (g := fun x ↦ h x + 3 * δ) hδ
  refine ⟨f_k, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 := (abs_lt.mp (hf_approx x)).1
    linarith [hh_nn x]
  · have h1 := (abs_lt.mp (hf_approx x)).1
    linarith
  · have h2 := (abs_lt.mp (hf_approx x)).2
    have h4δ : 4 * δ = (2 : ℝ)⁻¹ ^ (k + 1) := by
      dsimp only [δ]
      rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
      ring
    linarith

end SmoothApproximation

/-! ### Part 2: Uniform Tian $\alpha$-Invariant for $\omega \le \kappa \omega_X$ -/

section UniformTianAlpha

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

/-- **Uniform Tian $\alpha$-invariant**: for any Kähler form $\omega_X$ and
$\kappa > 0$, there exist uniform constants $\beta > 0$ and $C_X > 0$ depending only on
$(X, \omega_X, \kappa, n)$ such that for EVERY Kähler form $\omega \le \kappa \omega_X$ and EVERY
smooth Kähler potential $\psi \in \omega.\mathrm{kahlerPotentials}$ with
$\sup_X \psi = 0$,
$$\int_X e^{-\beta \psi} \, \omega_X^n \le C_X.$$ -/
theorem exists_uniform_tian_alpha_of_le_smul
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ β CX : ℝ, 0 < β ∧ 0 < CX ∧
      ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X}, ω₀.IsKahler E →
        (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
          ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
            κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
        ∀ {ψ : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯}, ψ ∈ ω₀.kahlerPotentials →
          sSup (Set.range ψ) = 0 →
          ∫ x : X, Real.exp (-β * ψ x) ∂hωX.kahlerVolMeasure ≤ CX := by
  let σ : SmoothTwoForm 𝓘(ℝ, E) X := κ • ωX
  have hσ : σ.IsKahler E := hωX.smul_of_pos hκ
  obtain ⟨β, Cσ, hβ, hCσ, hbound⟩ := BandoMabuchi.exists_tian_alpha_invariant hσ
  have hκn_pos : 0 < κ ^ n := pow_pos hκ n
  refine ⟨β, (κ ^ n)⁻¹ * Cσ, hβ, mul_pos (inv_pos.mpr hκn_pos) hCσ, ?_⟩
  intro ω₀ hω hω_le ψ hψ hψ_sup
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  have hψ_σ : ψ ∈ σ.kahlerPotentials := by
    rw [← hσ.isKahler_perturbedForm_iff ψ, SmoothTwoForm.isKahler_iff]
    refine ⟨hσ.isClosed.perturbedForm ψ, hσ.invariant.perturbedForm ψ,
      SmoothTwoForm.tames_iff.mpr fun x v hv ↦ ?_⟩
    rw [SmoothBundleForm.eval₂_apply]
    have hω_pos : 0 < (ω₀.perturbedForm ψ).1 x ![v, J x v] := by
      simpa only [SmoothBundleForm.eval₂_apply] using
        (SmoothTwoForm.tames_iff.mp (hω.isKahler_perturbedForm_of_mem hψ).tames) x v hv
    have hle1 : ω₀.1 x ![v, J x v] ≤ κ * ωX.1 x ![v, J x v] := hω_le x v
    have hσ_eq : (σ.perturbedForm ψ).1 x ![v, J x v] =
        κ * ωX.1 x ![v, J x v] + (realIDelDelBar E ψ).1 x ![v, J x v] := by
      simp [σ, SmoothTwoForm.perturbedForm_def]
    have hω_eq : (ω₀.perturbedForm ψ).1 x ![v, J x v] =
        ω₀.1 x ![v, J x v] + (realIDelDelBar E ψ).1 x ![v, J x v] := by
      simp [SmoothTwoForm.perturbedForm_def]
    linarith
  have hσ_int : ∫ x : X, Real.exp (-β * ψ x) ∂hσ.kahlerVolMeasure ≤ Cσ := by
    have hmap : ∫ x : X, Real.exp (-β * ψ x) ∂hσ.kahlerVolMeasure =
        ∫ x : BandoMabuchi.KahlerSpace hσ,
          Real.exp (-β * (ψ x.ofWithMetric - sSup (Set.range ψ)))
            ∂BandoMabuchi.kahlerVolume hσ := by
      have hmeas : Measurable (WithMetric.ofWithMetric :
          BandoMabuchi.KahlerSpace hσ → X) :=
        WithMetric.continuous_ofWithMetric.measurable
      have haes : AEStronglyMeasurable (fun x : X ↦ Real.exp (-β * ψ x))
          hσ.kahlerVolMeasure :=
        (Real.continuous_exp.comp
          (continuous_const.mul ψ.contMDiff.continuous)).aestronglyMeasurable
      change ∫ x : X, Real.exp (-β * ψ x) ∂Measure.map WithMetric.ofWithMetric
        (BandoMabuchi.kahlerVolume hσ) = _
      rw [MeasureTheory.integral_map hmeas.aemeasurable haes]
      simp [hψ_sup]
    rw [hmap]
    exact hbound ψ hψ_σ
  have hma_eq : ∀ x : X, hωX.maRatio σ hn x = κ ^ n := fun x ↦ by
    refine hωX.maRatio_eq_of_wedgePow_eq hn (f := fun _ ↦ κ ^ n) (fun y ↦ ?_) x
    ext u
    simp [σ, SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_smul]
  have hmeas_eq : hσ.kahlerVolMeasure =
      hωX.kahlerVolMeasure.withDensity (fun _ ↦ ENNReal.ofReal (κ ^ n)) := by
    rw [hωX.kahlerVolMeasure_eq_withDensity_maRatio hσ hn]
    simp_rw [hma_eq]
  have hrel : ∫ x : X, Real.exp (-β * ψ x) ∂hσ.kahlerVolMeasure =
      κ ^ n * ∫ x : X, Real.exp (-β * ψ x) ∂hωX.kahlerVolMeasure := by
    rw [hmeas_eq, withDensity_const (c := ENNReal.ofReal (κ ^ n)), integral_smul_measure,
      ENNReal.toReal_ofReal hκn_pos.le, smul_eq_mul]
  rw [hrel] at hσ_int
  calc ∫ x : X, Real.exp (-β * ψ x) ∂hωX.kahlerVolMeasure
      = (κ ^ n)⁻¹ * (κ ^ n * ∫ x : X, Real.exp (-β * ψ x) ∂hωX.kahlerVolMeasure) := by
          rw [← mul_assoc, inv_mul_cancel₀ hκn_pos.ne', one_mul]
    _ ≤ (κ ^ n)⁻¹ * Cσ := mul_le_mul_of_nonneg_left hσ_int (inv_nonneg.mpr hκn_pos.le)

end UniformTianAlpha

/-! ### Part 3: Elementary Hölder–Young Inequality -/

section HolderYoung

/-- **Elementary Hölder–Young inequality**: for any $p > 0$, there exists a
constant $C_p > 0$ depending only on $p$ such that for all $u \ge 0$ and all $v \in \mathbb{R}$,
$$u^p e^v \le 2^p e^v (1 + |v|^p) + C_p e^{2u}.$$ -/
theorem holderYoung_rpow_exp {p : ℝ} (hp : 0 < p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {u v : ℝ}, 0 ≤ u →
      u ^ p * Real.exp v ≤ (2 : ℝ) ^ p * Real.exp v * (1 + |v| ^ p) + Cp * Real.exp (2 * u) := by
  obtain ⟨k, hk⟩ := exists_nat_gt p
  let Cp : ℝ := max (1 : ℝ) (Nat.factorial k : ℝ)
  have hCp : 0 < Cp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Cp, hCp, fun {u v} hu ↦ ?_⟩
  by_cases huv : u ≤ 1 + |v|
  · have h1v_pos : 0 < 1 + |v| := by linarith [abs_nonneg v]
    have hup : u ^ p ≤ (1 + |v|) ^ p := Real.rpow_le_rpow hu huv hp.le
    have hmax : 1 + |v| ≤ 2 * max 1 |v| := by
      linarith [le_max_left (1 : ℝ) |v|, le_max_right (1 : ℝ) |v|]
    have hpow2 : (1 + |v|) ^ p ≤ (2 : ℝ) ^ p * (1 + |v| ^ p) := by
      calc (1 + |v|) ^ p ≤ (2 * max 1 |v|) ^ p :=
            Real.rpow_le_rpow h1v_pos.le hmax hp.le
        _ = (2 : ℝ) ^ p * (max 1 |v|) ^ p :=
            Real.mul_rpow zero_le_two (le_trans zero_le_one (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ p * (1 + |v| ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 |v| with h1 | h1
            · rw [max_eq_right h1]
              linarith [Real.rpow_nonneg (abs_nonneg v) p]
            · rw [max_eq_left h1, Real.one_rpow]
              linarith [Real.rpow_nonneg (abs_nonneg v) p]
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have hterm1 : u ^ p * Real.exp v ≤ (2 : ℝ) ^ p * Real.exp v * (1 + |v| ^ p) := by
      calc u ^ p * Real.exp v ≤ ((2 : ℝ) ^ p * (1 + |v| ^ p)) * Real.exp v :=
            mul_le_mul_of_nonneg_right (hup.trans hpow2) hexp_pos.le
        _ = (2 : ℝ) ^ p * Real.exp v * (1 + |v| ^ p) := by ring
    linarith [mul_pos hCp (Real.exp_pos (2 * u))]
  · push Not at huv
    have hu_ge1 : 1 ≤ u := by linarith [abs_nonneg v]
    have hv_le_u : v ≤ u := by linarith [le_abs_self v]
    have hexp_vu : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr hv_le_u
    have hup_uk : u ^ p ≤ u ^ k := by
      rw [← Real.rpow_natCast u k]
      exact Real.rpow_le_rpow_of_exponent_le hu_ge1 hk.le
    have huk_exp : u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
      have hterm := Finset.single_le_sum (f := fun i ↦ u ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hle : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u := hterm.trans hsum
      have hfac : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (div_le_iff₀ hfac).mp hle |>.trans_eq (mul_comm _ _)
    have hterm2 : u ^ p * Real.exp v ≤ Cp * Real.exp (2 * u) := by
      calc u ^ p * Real.exp v
          ≤ (Cp * Real.exp u) * Real.exp u := by
            refine mul_le_mul ?_ hexp_vu (Real.exp_pos v).le (by positivity)
            exact hup_uk.trans (huk_exp.trans (mul_le_mul_of_nonneg_right
              (le_max_right _ _) (Real.exp_pos u).le))
        _ = Cp * (Real.exp u * Real.exp u) := by ring
        _ = Cp * Real.exp (2 * u) := by rw [← Real.exp_add]; ring_nf
    linarith [show 0 ≤ (2 : ℝ) ^ p * Real.exp v * (1 + |v| ^ p) by positivity]

/-- Rescaled Hölder–Young inequality for any $\eta > 0$ and $w \ge 0$:
$((\eta / 2) w)^p e^v \le 2^p e^v (1 + |v|^p) + C_p e^{\eta w}$. -/
theorem holderYoung_rpow_exp_scaled {p : ℝ} (hp : 0 < p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {η w v : ℝ}, 0 < η → 0 ≤ w →
      ((η / 2) * w) ^ p * Real.exp v ≤
        (2 : ℝ) ^ p * Real.exp v * (1 + |v| ^ p) + Cp * Real.exp (η * w) := by
  obtain ⟨Cp, hCp, hhy⟩ := holderYoung_rpow_exp hp
  refine ⟨Cp, hCp, fun {η w v} hη hw ↦ ?_⟩
  have h := hhy (u := (η / 2) * w) (v := v) (by positivity)
  have h2u : 2 * ((η / 2) * w) = η * w := by ring
  rwa [h2u] at h

end HolderYoung

/-! ### Part 4: Lemma 1 (Uniform $L^1$ Bound) and Lemma 2 (Logarithmic Sublevel Decay) -/

section Lemma1AndLemma2

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [CompactSpace X]

/-- **Lemma 1** (`main.tex` Section 3): if $\varphi \in C^2(X)$ satisfies $\sup_X \varphi = 0$ and
$\lambda[h_\varphi](x) \in \Gamma \subseteq \Gamma_1$ everywhere on $X$, and if $\omega \le \kappa
\omega_X$ for some $\kappa > 0$, then
$$\int_X |\varphi| \, \omega_X^n \le C_0$$
for a uniform constant $C_0 > 0$ depending only on $(n, \kappa, \omega_X)$. -/
theorem lemma1_integral_abs_le [BorelSpace X] [T2Space X] [ConnectedSpace X]
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
        (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
          ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
            κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
        ∀ {φ : X → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
          sSup (Set.range φ) = 0 →
          (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
            (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ GardingCone n 1) →
          ∫ x : X, |φ x| ∂hωX.kahlerVolMeasure ≤ C0 := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hdimR : 1 ≤ Module.finrank ℝ E := by
    have hR : Module.finrank ℝ E = 2 * n :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
    omega
  let gX := hωX.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) :=
    kahlerRiemannianBundle hωX
  let _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle gX
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hωX.toContMDiffRiemannianMetric
  obtain ⟨CH, hCH_pos, hHarnack⟩ :=
    Manifold.exists_integral_neg_le_of_laplaceBeltrami_ge (I := 𝓘(ℝ, E)) (M := X) hdimR
  let K : ℝ := 2 * (n : ℝ) * κ + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨CH * K, mul_pos hCH_pos hK_pos, ?_⟩
  intro ω₀ hω hω_le φ hφ_c2 hφ_sup hlam_cone
  let hH := fun x u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  -- Since `φ` is continuous on compact nonempty `X` and `sSup (Set.range φ) = 0`, `φ ≤ 0` and
  -- `φ x₀ = 0` at a global maximizer `x₀`.
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hφ_c2.continuous.continuousOn
  have hφ_le_x₀ : ∀ x : X, φ x ≤ φ x₀ := fun x ↦ isMaxOn_iff.1 hx₀_max x (mem_univ x)
  have hsup_eq : sSup (Set.range φ) = φ x₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty φ) ?_
      rintro _ ⟨x, rfl⟩; exact hφ_le_x₀ x
    · exact le_csSup ⟨φ x₀, by rintro _ ⟨x, rfl⟩; exact hφ_le_x₀ x⟩ (Set.mem_range_self x₀)
  have hx₀_zero : φ x₀ = 0 := hsup_eq.symm.trans hφ_sup
  have hφ_np : ∀ x : X, φ x ≤ 0 := fun x ↦ hx₀_zero ▸ hφ_le_x₀ x
  -- Lower bound `-K ≤ laplaceBeltrami 𝓘(ℝ, E) φ x` using `λ[h_φ](x) ∈ Γ_1`.
  have hlap_ge : ∀ x : X, -K ≤ Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x := by
    intro x
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
    let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
    have hnT : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
      have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) =
          Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
        simpa [Complex.finrank_real_complex] using
          Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
      have hR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := by
        change Module.finrank ℝ E = 2 * n
        exact (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
      omega
    let A := c2PerturbedFormAt E ω₀ φ x
    let hsymm := relEndo_isSymmetric hωX x A (hH x)
    let e := hsymm.eigenvectorBasis hnT
    let lam := relEigenvalues hωX hn x A (hH x)
    have htr_pos : 0 < ∑ i : Fin n, lam i := by
      simpa only [esymm_one] using hlam_cone x 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have hlam_eq (i : Fin n) : A ![e i, J x (e i)] = lam i := by
      rw [← relEndo_inner_real hωX x A (hH x) (e i) (e i)]
      have heig := hsymm.apply_eigenvectorBasis hnT i
      dsimp only [e, lam] at heig ⊢
      change relEndo hωX x A (hH x) (hsymm.eigenvectorBasis hnT i) =
        (hsymm.eigenvalues hnT i : ℂ) • (hsymm.eigenvectorBasis hnT i) at heig
      rw [heig, ← Complex.coe_algebraMap, algebraMap_smul, real_inner_smul_left,
        real_inner_self_eq_norm_sq, (hsymm.eigenvectorBasis hnT).orthonormal.1 i]
      change (hsymm.eigenvalues hnT i : ℝ) * (1 : ℝ) ^ 2 = relEigenvalues hωX hn x A (hH x) i
      rw [one_pow, mul_one]
      rfl
    have hω_ei (i : Fin n) : ω₀.1 x ![e i, J x (e i)] ≤ κ := by
      have h1 := hω_le x (e i)
      have h2 : ωX.1 x ![e i, J x (e i)] = 1 := by
        have hin : inner ℝ (e i) (e i) = ωX.1 x ![e i, J x (e i)] := by
          change hωX.toContMDiffRiemannianMetric.inner x (e i) (e i) = _
          rw [hωX.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply]
        rw [← hin, real_inner_self_eq_norm_sq, e.orthonormal.1 i]
        ring
      dsimp only [J] at h1 h2 ⊢
      rw [h2, mul_one] at h1
      exact h1
    have hsum_ω : ∑ i : Fin n, ω₀.1 x ![e i, J x (e i)] ≤ (n : ℝ) * κ := by
      calc ∑ i : Fin n, ω₀.1 x ![e i, J x (e i)]
          ≤ ∑ _i : Fin n, κ := Finset.sum_le_sum fun i _ ↦ hω_ei i
        _ = (n : ℝ) * κ := by simp [Finset.card_univ, Fintype.card_fin]
    have hlap_eq : Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x =
        2 * ∑ i : Fin n, c2IDelDelBarAt E φ x ![e i, J x (e i)] := by
      -- Approximate `φ` at `x` by its 2-jet Taylor polynomial `φ_sm : C^∞(X, ℝ)` in chart `x`.
      let eC := extChartAt 𝓘(ℝ, E) x
      let z₀ : E := eC x
      let g : E → ℝ := φ ∘ eC.symm
      have hg_c2 : ContDiffAt ℝ 2 g z₀ := by
        have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 g eC.target :=
          hφ_c2.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
        exact ((contMDiffOn_iff_contDiffOn.mp hsm) z₀ (mem_extChartAt_target x)).contDiffAt
          ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      let B : E →L[ℝ] E →L[ℝ] ℝ := (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ g) z₀
      let DF_P : E → E →L[ℝ] ℝ := fun z ↦
        fderiv ℝ g z₀ + (B (z - z₀)).comp (ContinuousLinearMap.id ℝ E) + B.flip (z - z₀)
      let P : E → ℝ := fun z ↦ g z₀ + fderiv ℝ g z₀ (z - z₀) + B (z - z₀) (z - z₀)
      have hP_fd : ∀ z : E, HasFDerivAt P (DF_P z) z := fun z ↦ by
        have hsub : HasFDerivAt (fun w : E ↦ w - z₀) (ContinuousLinearMap.id ℝ E) z :=
          (hasFDerivAt_id z).sub_const z₀
        have hlin : HasFDerivAt (fun w : E ↦ g z₀ + fderiv ℝ g z₀ (w - z₀))
            (fderiv ℝ g z₀) z := by
          simpa using ((fderiv ℝ g z₀).hasFDerivAt.comp z hsub).const_add (g z₀)
        have hquad : HasFDerivAt (fun w : E ↦ B (w - z₀) (w - z₀))
            ((B (z - z₀)).comp (ContinuousLinearMap.id ℝ E) + B.flip (z - z₀)) z :=
          (B.hasFDerivAt.comp z hsub).clm_apply hsub
        convert hlin.add hquad using 1
        ext v; simp [DF_P]; ring
      have hP_fderiv_eq : fderiv ℝ P = DF_P := funext fun z ↦ (hP_fd z).fderiv
      have hDF_P_fd : HasFDerivAt DF_P
          (B.comp (ContinuousLinearMap.id ℝ E) + B.flip.comp (ContinuousLinearMap.id ℝ E)) z₀ := by
        have hsub : HasFDerivAt (fun w : E ↦ w - z₀) (ContinuousLinearMap.id ℝ E) z₀ :=
          (hasFDerivAt_id z₀).sub_const z₀
        have h1 : HasFDerivAt (fun w : E ↦ (B (w - z₀)).comp (ContinuousLinearMap.id ℝ E))
            (B.comp (ContinuousLinearMap.id ℝ E)) z₀ :=
          B.hasFDerivAt.comp z₀ hsub
        have h2 : HasFDerivAt (fun w : E ↦ B.flip (w - z₀))
            (B.flip.comp (ContinuousLinearMap.id ℝ E)) z₀ :=
          B.flip.hasFDerivAt.comp z₀ hsub
        convert ((hasFDerivAt_const (fderiv ℝ g z₀) z₀).add h1).add h2 using 1
        ext v w; simp
      have hP_sm : ContDiff ℝ ∞ P := by
        have hsub : ContDiff ℝ ∞ (fun w : E ↦ w - z₀) := contDiff_id.sub contDiff_const
        exact (contDiff_const.add ((fderiv ℝ g z₀).contDiff.comp hsub)).add
          ((B.isBoundedBilinearMap.contDiff).comp (hsub.prodMk hsub))
      obtain ⟨χ, hχ_sm, hχ_cpt, hχ_supp, _, hχ_eq⟩ :=
        hP_sm.contDiffOn.exists_contDiff_eventuallyEq_on_isCompact isCompact_singleton
          (isOpen_extChartAt_target x)
          (Set.singleton_subset_iff.mpr (mem_extChartAt_target (I := 𝓘(ℝ, E)) x))
      let φ_sm : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯ :=
        extendChartSmooth (E := E) x χ hχ_sm hχ_cpt hχ_supp
      have hgerms : (φ_sm ∘ eC.symm) =ᶠ[𝓝 z₀] P := by
        filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x),
          hχ_eq z₀ (Set.mem_singleton z₀)] with z hz1 hz2
        change extendChartSmooth x χ hχ_sm hχ_cpt hχ_supp (eC.symm z) = P z
        rw [extendChartSmooth_apply_mem x χ hχ_sm hχ_cpt hχ_supp (eC.map_target hz1),
          eC.right_inv hz1, hz2]
      have hfd1_eq : fderiv ℝ (φ_sm ∘ eC.symm) z₀ = fderiv ℝ g z₀ := by
        rw [hgerms.fderiv_eq, hP_fderiv_eq]
        ext v; simp [DF_P]
      have hfd2_eq : fderiv ℝ (fderiv ℝ (φ_sm ∘ eC.symm)) z₀ = fderiv ℝ (fderiv ℝ g) z₀ := by
        have hgerms2 : fderiv ℝ (φ_sm ∘ eC.symm) =ᶠ[𝓝 z₀] DF_P := by
          rw [← hP_fderiv_eq]; exact hgerms.fderiv
        rw [hgerms2.fderiv_eq, hDF_P_fd.fderiv]
        ext v w
        have hsym2 : fderiv ℝ (fderiv ℝ g) z₀ w v = fderiv ℝ (fderiv ℝ g) z₀ v w :=
          (hg_c2.isSymmSndFDerivAt (by norm_num)).eq w v
        simp [B, hsym2]; ring
      have hdd_eq : c2IDelDelBarAt E φ x = (realIDelDelBar E φ_sm).1 x := by
        rw [← c2IDelDelBarAt_eq_realIDelDelBar]
        ext v
        have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
        rw [hv]
        change (leviForm g z₀ (v 0 : E) (v 1 : E)).im -
            (leviForm g z₀ (v 1 : E) (v 0 : E)).im =
          (leviForm (φ_sm ∘ eC.symm) z₀ (v 0 : E) (v 1 : E)).im -
            (leviForm (φ_sm ∘ eC.symm) z₀ (v 1 : E) (v 0 : E)).im
        rw [leviForm_def, leviForm_def, hfd2_eq]
      have hlap_same : Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x =
          Manifold.laplaceBeltrami 𝓘(ℝ, E) φ_sm x := by
        let bE := Manifold.finBasisToEuclidean E
        let y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := bE z₀
        let Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := bE.symm ⁻¹' eC.target
        have hΩ_open : IsOpen Ω := (isOpen_extChartAt_target x).preimage bE.symm.continuous
        have hy₀ : y₀ ∈ Ω := by simp [Ω, y₀, z₀, eC]
        have hx_eq : Manifold.chartInv (I := 𝓘(ℝ, E)) x y₀ = x := by
          rw [Manifold.chartInv_apply]
          simp only [y₀, z₀, bE, ContinuousLinearEquiv.symm_apply_apply]
          exact eC.left_inv (mem_extChartAt_source x)
        rw [← hx_eq,
          Manifold.laplaceBeltrami_comp_chartInv (I := 𝓘(ℝ, E)) x hΩ_open (fun _ h ↦ h) hφ_c2 hy₀,
          Manifold.laplaceBeltrami_comp_chartInv (I := 𝓘(ℝ, E)) x hΩ_open (fun _ h ↦ h)
            (φ_sm.contMDiff.of_le (by simp)) hy₀]
        have hc1 : fderiv ℝ (φ ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) y₀ =
            fderiv ℝ (φ_sm ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) y₀ := by
          have heq1 : (φ ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) = g ∘ bE.symm :=
            funext fun w ↦ congrArg φ (Manifold.chartInv_apply x w)
          have heq2 : (φ_sm ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) =
              (φ_sm ∘ eC.symm) ∘ bE.symm :=
            funext fun w ↦ congrArg φ_sm (Manifold.chartInv_apply x w)
          rw [heq1, heq2, bE.symm.comp_right_fderiv, bE.symm.comp_right_fderiv,
            show bE.symm y₀ = z₀ by simp [y₀], hfd1_eq]
        have hc2 : fderiv ℝ (fderiv ℝ (φ ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x)) y₀ =
            fderiv ℝ (fderiv ℝ (φ_sm ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x)) y₀ := by
          have heq1 : fderiv ℝ (φ ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) =
              fun y ↦ (fderiv ℝ g (bE.symm y)).comp (bE.symm.toContinuousLinearMap) := by
            funext y
            have h1 : (φ ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) = g ∘ bE.symm :=
              funext fun w ↦ congrArg φ (Manifold.chartInv_apply x w)
            rw [h1, bE.symm.comp_right_fderiv]
          have heq2 : fderiv ℝ (φ_sm ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) =
              fun y ↦ (fderiv ℝ (φ_sm ∘ eC.symm) (bE.symm y)).comp
                (bE.symm.toContinuousLinearMap) := by
            funext y
            have h2 : (φ_sm ∘ Manifold.chartInv (I := 𝓘(ℝ, E)) x) =
                (φ_sm ∘ eC.symm) ∘ bE.symm :=
              funext fun w ↦ congrArg φ_sm (Manifold.chartInv_apply x w)
            rw [h2, bE.symm.comp_right_fderiv]
          let Lpost : (E →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ) :=
            ContinuousLinearMap.precomp ℝ (bE.symm.toContinuousLinearMap)
          have hsm2 : ContDiffAt ℝ 2 (φ_sm ∘ eC.symm) z₀ := by
            have hsm_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (φ_sm ∘ eC.symm) eC.target :=
              (φ_sm.contMDiff.of_le (by simp)).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
            exact ((contMDiffOn_iff_contDiffOn.mp hsm_on) z₀ (mem_extChartAt_target x)).contDiffAt
              ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
          have hL1 := (Lpost.hasFDerivAt.comp z₀
            ((hg_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt
              (by norm_num)).hasFDerivAt).fderiv
          have hL2 := (Lpost.hasFDerivAt.comp z₀
            ((hsm2.fderiv_right (m := 1) (by norm_num)).differentiableAt
              (by norm_num)).hasFDerivAt).fderiv
          rw [heq1, heq2]
          change fderiv ℝ ((Lpost ∘ fderiv ℝ g) ∘ bE.symm) y₀ =
            fderiv ℝ ((Lpost ∘ fderiv ℝ (φ_sm ∘ eC.symm)) ∘ bE.symm) y₀
          rw [bE.symm.comp_right_fderiv, bE.symm.comp_right_fderiv,
            show bE.symm y₀ = z₀ by simp [y₀], hL1, hL2, hfd2_eq]
        rw [hc1, hc2]
      have htr := kahlerTrace_realIDelDelBar hωX φ_sm x
      have hsum_tr := kahlerTrace_eq_sum_unitary hωX (invariant_realIDelDelBar φ_sm) x
        (realOrthonormalBasisOfUnitary hωX hn x e) (fun i ↦ by
          rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one])
      rw [hlap_same, hdd_eq]
      have hterm_eq (i : Fin n) :
          (realIDelDelBar E φ_sm).1 x ![e i, J x (e i)] =
            (realIDelDelBar E φ_sm).eval₂ x
              (realOrthonormalBasisOfUnitary hωX hn x e (i, 0))
              (realOrthonormalBasisOfUnitary hωX hn x e (i, 1)) := by
        rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one,
          SmoothBundleForm.eval₂_apply]
      simp_rw [hterm_eq, ← hsum_tr]
      linarith
    have hsum_split : ∑ i : Fin n, lam i =
        (∑ i : Fin n, ω₀.1 x ![e i, J x (e i)]) +
          ∑ i : Fin n, c2IDelDelBarAt E φ x ![e i, J x (e i)] := by
      simp_rw [← hlam_eq]
      rw [← Finset.sum_add_distrib]
      rfl
    dsimp only [K]
    linarith
  have hmeas : hωX.kahlerVolMeasure = riemannianVolume 𝓘(ℝ, E) X :=
    hωX.kahlerVolMeasure_eq_riemannianVolume
  have habs_eq : (fun x : X ↦ |φ x|) = fun x : X ↦ -φ x := by
    funext x; exact abs_of_nonpos (hφ_np x)
  rw [hmeas, habs_eq]
  exact hHarnack K hK_pos φ hφ_c2 hφ_np ⟨x₀, hx₀_zero⟩ hlap_ge

/-- **Lemma 2**: let $p > 0$, $K > 0$, $C_0 > 0$, and $V_X > 0$. There
exists a constant $C_1 > 0$ depending only on $(n, p, K, C_0, V_X)$ such that for any continuous
$\varphi \le 0$ with $\int_X |\varphi| \omega_X^n \le C_0$ and any continuous $F : X \to \mathbb{R}$
with $\int_X e^{nF} \omega_X^n \le V_X$ and $\int_X e^{nF} |F|^p \omega_X^n \le K$, the sublevel
measure $\phi(s) = \int_{\{-\varphi - s > 0\}} e^{nF} \omega_X^n$ satisfies
$$\phi(s) \le \frac{C_1}{(\log s)^p} \quad \text{for all } s > 1.$$ -/
theorem lemma2_sublevel_decay [BorelSpace X]
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ}
    {p K C0 VX : ℝ} (hp : 0 < p) (hK : 0 < K) (hC0 : 0 < C0) (hVX : 0 < VX) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ {φ F : X → ℝ}, Continuous φ → Continuous F →
        (∀ x : X, φ x ≤ 0) →
        ∫ x : X, |φ x| ∂hωX.kahlerVolMeasure ≤ C0 →
        ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ VX →
        ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K →
        ∀ {s : ℝ}, 1 < s →
          ∫ x in {z : X | 0 < -φ z - s},
            Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ C1 / Real.log s ^ p := by
  obtain ⟨Cp, hCp, hhy⟩ := holderYoung_rpow_exp hp
  let C1 : ℝ := (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * C0)
  have hC1_pos : 0 < C1 := by positivity
  refine ⟨C1, hC1_pos, ?_⟩
  intro φ F hφ_cont hF_cont hφ_np hφ_L1 hvol_le hEnt_le s hs
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs
  let Ωs : Set X := {z : X | 0 < -φ z - s}
  have hΩs_open : IsOpen Ωs := isOpen_lt continuous_const (hφ_cont.neg.sub continuous_const)
  have hpt : ∀ x ∈ Ωs,
      Real.log s ^ p * Real.exp ((n : ℝ) * F x) ≤
        (2 : ℝ) ^ p * ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) *
          (1 + (n : ℝ) ^ p * |F x| ^ p) + Cp * |φ x|) := by
    intro x hx
    have hx_gt : s < -φ x := by
      have : 0 < -φ x - s := hx; linarith
    have hx_pos : 0 < -φ x := lt_trans zero_lt_one (lt_trans hs hx_gt)
    have hlog_le : Real.log s ≤ Real.log (-φ x) :=
      Real.log_le_log (lt_trans zero_lt_one hs) hx_gt.le
    have hu_nn : 0 ≤ (2 : ℝ)⁻¹ * Real.log (-φ x) :=
      (mul_nonneg (by positivity) hlogs_pos.le).trans
        (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hpow_le : Real.log s ^ p ≤ (2 : ℝ) ^ p * ((2 : ℝ)⁻¹ * Real.log (-φ x)) ^ p := by
      have h1 : Real.log s = 2 * ((2 : ℝ)⁻¹ * Real.log s) := by ring
      rw [h1, Real.mul_rpow zero_le_two (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hp.le)
        (by positivity)
    have hhy_x := hhy (u := (2 : ℝ)⁻¹ * Real.log (-φ x)) (v := (n : ℝ) * F x) hu_nn
    have hexp_2u : Real.exp (2 * ((2 : ℝ)⁻¹ * Real.log (-φ x))) = |φ x| := by
      have h2u : 2 * ((2 : ℝ)⁻¹ * Real.log (-φ x)) = Real.log (-φ x) := by ring
      rw [h2u, Real.exp_log hx_pos, abs_of_nonpos (hφ_np x)]
    have habs_nF : |(n : ℝ) * F x| ^ p = (n : ℝ) ^ p * |F x| ^ p := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
        Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _)]
    rw [hexp_2u, habs_nF] at hhy_x
    calc Real.log s ^ p * Real.exp ((n : ℝ) * F x)
        ≤ ((2 : ℝ) ^ p * ((2 : ℝ)⁻¹ * Real.log (-φ x)) ^ p) * Real.exp ((n : ℝ) * F x) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (2 : ℝ) ^ p * (((2 : ℝ)⁻¹ * Real.log (-φ x)) ^ p * Real.exp ((n : ℝ) * F x)) := by ring
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) *
            (1 + (n : ℝ) ^ p * |F x| ^ p) + Cp * |φ x|) :=
          mul_le_mul_of_nonneg_left hhy_x (by positivity)
  let rhs : X → ℝ := fun x ↦
    (2 : ℝ) ^ p * ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) *
      (1 + (n : ℝ) ^ p * |F x| ^ p) + Cp * |φ x|)
  have hrhs_cont : Continuous rhs := by
    refine continuous_const.mul ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul hF_cont)) |>.mul
      (continuous_const.add (continuous_const.mul
        ((continuous_abs.comp hF_cont).rpow_const fun _ ↦ Or.inr hp.le)))).add
      (continuous_const.mul (continuous_abs.comp hφ_cont)))
  have hlhs_cont : Continuous (fun x : X ↦ Real.log s ^ p * Real.exp ((n : ℝ) * F x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hF_cont))
  have hlhs_int : Integrable (fun x : X ↦ Real.log s ^ p * Real.exp ((n : ℝ) * F x))
      hωX.kahlerVolMeasure :=
    hlhs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs_int : Integrable rhs hωX.kahlerVolMeasure :=
    hrhs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Ωs : ∫ x in Ωs, Real.log s ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
      ∫ x : X, rhs x ∂hωX.kahlerVolMeasure := by
    calc ∫ x in Ωs, Real.log s ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
        ≤ ∫ x in Ωs, rhs x ∂hωX.kahlerVolMeasure :=
          setIntegral_mono_on hlhs_int.integrableOn hrhs_int.integrableOn hΩs_open.measurableSet hpt
      _ ≤ ∫ x : X, rhs x ∂hωX.kahlerVolMeasure :=
          setIntegral_le_integral hrhs_int (Eventually.of_forall fun x ↦ by
            dsimp only [rhs]; positivity)
  have hint_rhs : ∫ x : X, rhs x ∂hωX.kahlerVolMeasure ≤ C1 := by
    have h1 : Integrable (fun x : X ↦ Real.exp ((n : ℝ) * F x)) hωX.kahlerVolMeasure :=
      (Real.continuous_exp.comp (continuous_const.mul hF_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ p)
        hωX.kahlerVolMeasure :=
      ((Real.continuous_exp.comp (continuous_const.mul hF_cont)).mul
        ((continuous_abs.comp hF_cont).rpow_const fun _ ↦
          Or.inr hp.le)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun x : X ↦ |φ x|) hωX.kahlerVolMeasure :=
      (continuous_abs.comp hφ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrhs_eq : rhs = fun x ↦
        ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * Real.exp ((n : ℝ) * F x) +
          ((2 : ℝ) ^ p * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
            (Real.exp ((n : ℝ) * F x) * |F x| ^ p) +
          ((2 : ℝ) ^ p * Cp) * |φ x| := by
      funext x; dsimp only [rhs]; ring
    rw [hrhs_eq]
    dsimp only
    rw [integral_add (f := fun x ↦ ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * Real.exp ((n : ℝ) * F x) +
          ((2 : ℝ) ^ p * (2 : ℝ) ^ p * (n : ℝ) ^ p) * (Real.exp ((n : ℝ) * F x) * |F x| ^ p))
        (g := fun x ↦ ((2 : ℝ) ^ p * Cp) * |φ x|)
        ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _),
      integral_add (f := fun x ↦ ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * Real.exp ((n : ℝ) * F x))
        (g := fun x ↦ ((2 : ℝ) ^ p * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
          (Real.exp ((n : ℝ) * F x) * |F x| ^ p))
        (h1.const_mul _) (h2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    dsimp only [C1]
    have hmul : (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * C0) =
        ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * VX +
          ((2 : ℝ) ^ p * (2 : ℝ) ^ p * (n : ℝ) ^ p) * K +
          ((2 : ℝ) ^ p * Cp) * C0 := by ring
    rw [hmul]
    gcongr
  rw [MeasureTheory.integral_const_mul] at hint_Ωs
  have hpow_pos : 0 < Real.log s ^ p := Real.rpow_pos_of_pos hlogs_pos p
  exact (le_div_iff₀' hpow_pos).mpr (hint_Ωs.trans hint_rhs)

end Lemma1AndLemma2

/-! ### Part 5: De Giorgi Superlevel Iteration -/

section DeGiorgiIteration

/-- **De Giorgi superlevel iteration** (Kołodziej; Guo–Phong–Song): if $\phi : \mathbb{R} \to
\mathbb{R}$ is antitone and nonnegative, satisfies $t \phi(s + t) \le B \phi(s)^{1 + \beta}$ for
all $s \ge s_0$ and $t > 0$ with $B > 0$, $\beta > 0$, $M_0 \ge 0$, $\phi(s_0) \le M_0$, and
$B M_0^\beta \le 1 / 2$, then $\phi(s) = 0$ for all $s \ge s_0 + \frac{1}{1 - 2^{-\beta}}$. -/
theorem deGiorgi_superlevel_vanish {φ : ℝ → ℝ}
    (hanti : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → φ s₂ ≤ φ s₁)
    (hnn : ∀ s : ℝ, 0 ≤ φ s)
    {B β s0 M0 : ℝ} (hB : 0 < B) (hβ : 0 < β) (hM0_nn : 0 ≤ M0)
    (hinit : φ s0 ≤ M0) (hsmall : B * M0 ^ β ≤ (2 : ℝ)⁻¹)
    (hstep : ∀ {s t : ℝ}, s0 ≤ s → 0 < t → t * φ (s + t) ≤ B * φ s ^ (1 + β)) :
    ∀ {s : ℝ}, s0 + (1 - (2 : ℝ) ^ (-β))⁻¹ ≤ s → φ s = 0 := by
  let r : ℝ := (2 : ℝ) ^ (-β)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two (-β)
  have hr_lt_one : r < 1 := by
    have h1 : (2 : ℝ) ^ (-β) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    simpa [r] using h1
  let seq : ℕ → ℝ := fun k ↦ s0 + ∑ j ∈ Finset.range k, r ^ j
  have hseq_mono : ∀ k : ℕ, s0 ≤ seq k := fun k ↦ by
    dsimp only [seq]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range k) ↦ pow_nonneg hr_pos.le j]
  have hseq_le_lim : ∀ k : ℕ, seq k ≤ s0 + (1 - r)⁻¹ := fun k ↦ by
    dsimp only [seq]
    have hgeom : ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
      have h1 : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne
        have hne2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
        field_simp [hne1, hne2]
        ring
      rw [geom_sum_eq hr_lt_one.ne, h1, div_le_iff₀ (by linarith)]
      have h2 : 1 - r ^ k ≤ 1 := by linarith [pow_nonneg hr_pos.le k]
      calc 1 - r ^ k ≤ 1 := h2
        _ = (1 - r)⁻¹ * (1 - r) := (inv_mul_cancel₀ (by linarith)).symm
    linarith
  have hind : ∀ k : ℕ, φ (seq k) ≤ (2 : ℝ)⁻¹ ^ k * M0 := by
    intro k
    induction k with
    | zero => simpa [seq] using hinit
    | succ k ih =>
      have hdiff : seq (k + 1) = seq k + r ^ k := by
        simp [seq, Finset.sum_range_succ, add_assoc]
      have htk : 0 < r ^ k := pow_pos hr_pos k
      have hst := hstep (hseq_mono k) htk
      rw [← hdiff] at hst
      have hpow_split : ((2 : ℝ)⁻¹ ^ k * M0) ^ (1 + β) =
          (2 : ℝ)⁻¹ ^ k * ((2 : ℝ)⁻¹ ^ k) ^ β * M0 ^ β * M0 := by
        have h1 : ((2 : ℝ)⁻¹ ^ k * M0) ^ (1 + β) =
            ((2 : ℝ)⁻¹ ^ k) ^ (1 + β) * M0 ^ (1 + β) :=
          Real.mul_rpow (by positivity) hM0_nn
        have h2 : ((2 : ℝ)⁻¹ ^ k) ^ (1 + β) =
            ((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ β :=
          Real.rpow_add (by positivity) 1 β
        have h3 : M0 ^ (1 + β) = M0 ^ (1 : ℝ) * M0 ^ β := by
          rcases eq_or_lt_of_le hM0_nn with rfl | hM0_pos
          · simp [show (1 : ℝ) + β ≠ 0 by linarith]
          · exact Real.rpow_add hM0_pos 1 β
        rw [h1, h2, h3, Real.rpow_one, Real.rpow_one]
        ring
      have hrk_eq : ((2 : ℝ)⁻¹ ^ k) ^ β = r ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast r k]
        dsimp only [r]
        rw [← Real.rpow_mul zero_le_two,
          show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have hbound_rhs : B * φ (seq k) ^ (1 + β) ≤ r ^ k * ((2 : ℝ)⁻¹ ^ (k + 1) * M0) := by
        calc B * φ (seq k) ^ (1 + β)
            ≤ B * ((2 : ℝ)⁻¹ ^ k * M0) ^ (1 + β) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hnn _) ih (by linarith)) hB.le
          _ = (B * M0 ^ β) * r ^ k * ((2 : ℝ)⁻¹ ^ k * M0) := by
              rw [hpow_split, hrk_eq]; ring
          _ ≤ (2 : ℝ)⁻¹ * r ^ k * ((2 : ℝ)⁻¹ ^ k * M0) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr_pos.le k))
                (by positivity)
          _ = r ^ k * ((2 : ℝ)⁻¹ ^ (k + 1) * M0) := by
              rw [pow_succ']; ring
      exact (mul_le_mul_iff_right₀ htk).mp (hst.trans hbound_rhs)
  intro s hs
  have hle_zero : φ s ≤ 0 := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * M0) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const M0
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall fun k ↦ ?_)
    exact (hanti ((hseq_le_lim k).trans hs)).trans (hind k)
  exact le_antisymm hle_zero (hnn s)

end DeGiorgiIteration

end Papers.arxiv_2207_08983
end
