module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Trigonometric Polynomials $T_N$, $L^p$ Norm Spaces $T_N^p$, and Convolution Operators

Canonical harmonic-analytic infrastructure on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ equipped
with Lebesgue measure `volume` (of total mass $2\pi$) and complex regular Borel measures
$M(\mathbb{T}) = \mathrm{regularSubmodule}\;(\mathrm{AddCircle}(2\pi))\;\mathbb{C}$:

1. **Trigonometric polynomials $T_N$ (`Papers.arxiv_2209_12294.trigPolySubmodule`)**: the
   $\mathbb{C}$-linear subspace of `C(AddCircle (2 * π), ℂ)` spanned by `fourier k`
   ($-N \le k \le N$), together with Fourier-coefficient expansion and finite-dimensionality.
2. **Normed $L^p$ spaces $T_N^p$ (`Papers.arxiv_2209_12294.trigPolyLp`)**: the linear embedding
   of $T_N$ into `Lp ℂ p volume` ($1 \le p \le \infty$) with exact $L^p$ norm formula
   $\|s\|_{T_N^p}^p = \int_{\mathbb{T}} |s(t)|^p\,dt$ for $1 \le p < \infty$.
3. **Torus & measure Fourier transforms (`Papers.arxiv_2209_12294.fourierTorus`,
   `Papers.arxiv_2209_12294.fourierMeasure`)**: unnormalized transforms
   $\widehat{f}(x) = \int_{-\pi}^{\pi} e^{-ixt} f(t)\,dt$ and
   $\widehat{\mu}(x) = \int_{\mathbb{T}} e^{-ixt}\,d\mu(t)$ matching
   $(2\pi) \cdot \mathrm{fourierCoeff}$ at integer frequencies.
4. **Convolution operators $A_u$ and $M_\mu$ (`Papers.arxiv_2209_12294.convCLM`,
   `Papers.arxiv_2209_12294.measureConvCLM`)**: continuous linear operators on $T_N^p$ given by
   convolution with $u \in L^1(\mathbb{T})$ and $\mu \in M(\mathbb{T})$, spectral action on
   Fourier modes, $L^p$ norm bound for finite Dirac combinations, and exact total variation norm
   of discrete Dirac measures.

## Main declarations

* `Papers.arxiv_2209_12294.trigPolySubmodule`, `Papers.arxiv_2209_12294.trigPolyLp`,
  `Papers.arxiv_2209_12294.trigPolyToLp`: $T_N \subseteq C(\mathbb{T}, \mathbb{C})$,
  $T_N^p \subseteq L^p(\mathbb{T})$, and their canonical linear equivalence.
* `Papers.arxiv_2209_12294.fourierTorus`, `Papers.arxiv_2209_12294.fourierMeasure`:
  Fourier transforms on $L^1(\mathbb{T})$ and $M(\mathbb{T})$.
* `Papers.arxiv_2209_12294.convCLM`, `Papers.arxiv_2209_12294.measureConvCLM`:
  convolution operators $A_u$ and $s \mapsto s * \mu$ as bounded linear operators on $T_N^p$.
* `Papers.arxiv_2209_12294.norm_measureConvCLM_sum_dirac_le`,
  `Papers.arxiv_2209_12294.norm_sum_dirac_regularSubmodule`: operator-norm and
  total-variation norm identities for finite sums of Dirac measures.
-/

public section

namespace Papers.arxiv_2209_12294

open scoped ENNReal Real
open MeasureTheory

/-- Positive period witness `0 < 2π`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma fourier_sub_arg (k : ℤ) (x t : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) k (x - t) =
      fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) (-k) t := by
  rw [sub_eq_add_neg, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    smul_neg, ← neg_smul]
  simp [fourier_apply]

/-! ### Trigonometric polynomials `T_N` and `T_N^p` -/

/-- The $\mathbb{C}$-vector subspace `T_N` of trigonometric polynomials of degree at most `N`
inside `C(AddCircle (2 * π), ℂ)`. -/
noncomputable def trigPolySubmodule (N : ℕ) : Submodule ℂ C(AddCircle (2 * Real.pi), ℂ) :=
  Submodule.span ℂ
    ((fourier (T := 2 * Real.pi)) '' (Finset.Icc (-(N : ℤ)) N : Set ℤ))

/-- Definitional carrier description of `trigPolySubmodule`. -/
theorem trigPolySubmodule_def (N : ℕ) :
    trigPolySubmodule N =
      Submodule.span ℂ
        ((fourier (T := 2 * Real.pi)) '' (Finset.Icc (-(N : ℤ)) N : Set ℤ)) := by
  rfl

/-- Every Fourier monomial `fourier k` with `k ∈ [-N, N]` lies in `trigPolySubmodule N`. -/
theorem fourier_mem_trigPolySubmodule {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    fourier (T := 2 * Real.pi) k ∈ trigPolySubmodule N := by
  rw [trigPolySubmodule_def]
  exact Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩

/-- `s ∈ trigPolySubmodule N` iff `s` is a finite `ℂ`-linear combination of `fourier k` for
`k ∈ Finset.Icc (-N : ℤ) N`. -/
theorem mem_trigPolySubmodule_iff {N : ℕ} {s : C(AddCircle (2 * Real.pi), ℂ)} :
    s ∈ trigPolySubmodule N ↔
      ∃ c : ℤ → ℂ,
        s = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k • fourier (T := 2 * Real.pi) k := by
  classical
  rw [trigPolySubmodule_def, ← Finset.coe_image]
  constructor
  · intro hs
    rw [Submodule.mem_span_finset] at hs
    rcases hs with ⟨g, _, rfl⟩
    refine ⟨fun k ↦ if k ∈ Finset.Icc (-(N : ℤ)) N then g (fourier (T := 2 * Real.pi) k) else 0,
      ?_⟩
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [hk]
    · intro k₁ _ k₂ _ h12
      exact TauCeti.fourier_injective Real.two_pi_pos.ne' h12
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ hk)))

/-- Every `trigPolySubmodule N` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_trigPolySubmodule (N : ℕ) :
    FiniteDimensional ℂ (trigPolySubmodule N) := by
  rw [trigPolySubmodule_def]
  exact FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)

/-- Fourier expansion of `s ∈ trigPolySubmodule N` in terms of its `fourierCoeff`s. -/
theorem eq_sum_fourierCoeff_of_mem_trigPolySubmodule {N : ℕ}
    {s : C(AddCircle (2 * Real.pi), ℂ)} (hs : s ∈ trigPolySubmodule N) :
    s = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      fourierCoeff (T := 2 * Real.pi) (⇑s) k • fourier (T := 2 * Real.pi) k := by
  obtain ⟨c, rfl⟩ := mem_trigPolySubmodule_iff.mp hs
  have hint : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      Integrable (fun t : AddCircle (2 * Real.pi) ↦ c k • fourier (T := 2 * Real.pi) k t)
        AddCircle.haarAddCircle := fun k _ ↦
    (show Continuous fun t : AddCircle (2 * Real.pi) ↦
      c k • fourier (T := 2 * Real.pi) k t by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_fn : (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        c k • fourier (T := 2 * Real.pi) k) : AddCircle (2 * Real.pi) → ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fun t ↦ c k • fourier (T := 2 * Real.pi) k t := by
    ext t
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 1
  rw [hsum_fn, fourierCoeff.sum (Finset.Icc (-(N : ℤ)) N) _ hint, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      fourierCoeff (T := 2 * Real.pi) (fun t ↦ c k • fourier (T := 2 * Real.pi) k t) m =
        if k = m then c m else 0 := by
    intro k _
    simp_rw [smul_eq_mul]
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
    rcases eq_or_ne k m with rfl | hne
    · simp
    · simp [hne, Ne.symm hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hm]

/-- Fourier coefficients of `s ∈ trigPolySubmodule N` vanish outside `[-N, N]`. -/
theorem fourierCoeff_eq_zero_of_mem_trigPolySubmodule {N : ℕ}
    {s : C(AddCircle (2 * Real.pi), ℂ)} (hs : s ∈ trigPolySubmodule N)
    {m : ℤ} (hm : m ∉ Finset.Icc (-(N : ℤ)) N) :
    fourierCoeff (T := 2 * Real.pi) (⇑s) m = 0 := by
  conv_lhs => rw [eq_sum_fourierCoeff_of_mem_trigPolySubmodule hs]
  have hint : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      Integrable (fun t : AddCircle (2 * Real.pi) ↦
          fourierCoeff (T := 2 * Real.pi) (⇑s) k • fourier (T := 2 * Real.pi) k t)
        AddCircle.haarAddCircle := fun k _ ↦
    (show Continuous fun t : AddCircle (2 * Real.pi) ↦
      fourierCoeff (T := 2 * Real.pi) (⇑s) k •
        fourier (T := 2 * Real.pi) k t by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_fn : (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff (T := 2 * Real.pi) (⇑s) k • fourier (T := 2 * Real.pi) k) :
        AddCircle (2 * Real.pi) → ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fun t ↦ fourierCoeff (T := 2 * Real.pi) (⇑s) k • fourier (T := 2 * Real.pi) k t := by
    ext t
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
  rw [hsum_fn, fourierCoeff.sum (Finset.Icc (-(N : ℤ)) N) _ hint, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp_rw [smul_eq_mul]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  have hne : m ≠ k := fun h ↦ hm (h ▸ hk)
  simp [hne]

/-- Pointwise exponential sum evaluation of `s ∈ trigPolySubmodule N` at `(x : ℝ)`. -/
theorem apply_coe_of_mem_trigPolySubmodule {N : ℕ}
    {s : C(AddCircle (2 * Real.pi), ℂ)} (hs : s ∈ trigPolySubmodule N) (x : ℝ) :
    s (x : AddCircle (2 * Real.pi)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff (T := 2 * Real.pi) (⇑s) k * Complex.exp (Complex.I * k * x) := by
  conv_lhs => rw [eq_sum_fourierCoeff_of_mem_trigPolySubmodule hs]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    fourier_coe_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The normed subspace `T_N^p` obtained by embedding `trigPolySubmodule N` into `Lp ℂ p volume`. -/
noncomputable def trigPolyLp (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (volume : Measure (AddCircle (2 * Real.pi)))) :=
  Submodule.map
    (ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ).toLinearMap
    (trigPolySubmodule N)

/-- Definitional image formula for `trigPolyLp`. -/
theorem trigPolyLp_def (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    trigPolyLp N p =
      Submodule.map
        (ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ).toLinearMap
        (trigPolySubmodule N) := by
  rfl

/-- Canonical linear equivalence `trigPolySubmodule N ≃ₗ[ℂ] trigPolyLp N p`. -/
noncomputable def trigPolyToLp (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    trigPolySubmodule N ≃ₗ[ℂ] trigPolyLp N p :=
  let φ : trigPolySubmodule N →ₗ[ℂ] trigPolyLp N p :=
    (ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi)))
        ℂ).toLinearMap.restrict
      (fun _ hs ↦ Submodule.mem_map_of_mem hs)
  LinearEquiv.ofBijective φ
    ⟨fun a b hab ↦ Subtype.ext <| ContinuousMap.toLp_injective volume (congrArg Subtype.val hab),
      fun ⟨y, hy⟩ ↦ by
        rcases Submodule.mem_map.mp hy with ⟨s, hs, rfl⟩
        exact ⟨⟨s, hs⟩, Subtype.ext rfl⟩⟩

@[simp, grind =]
theorem coe_trigPolyToLp (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : trigPolySubmodule N) :
    ((trigPolyToLp N p s : trigPolyLp N p) :
        Lp ℂ p (volume : Measure (AddCircle (2 * Real.pi)))) =
      ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ (s :
        C(AddCircle (2 * Real.pi), ℂ)) := by
  rfl

/-- Every `trigPolyLp N p` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_trigPolyLp (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FiniteDimensional ℂ (trigPolyLp N p) :=
  (trigPolyToLp N p).finiteDimensional

/-- Exact `L^p` norm power identity for a continuous function on `AddCircle (2 * π)` when
`1 ≤ p`. -/
theorem norm_toLp_rpow_eq_integral {p : ℝ} (hp : 1 ≤ p)
    (s : C(AddCircle (2 * Real.pi), ℂ)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
        (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ ^ p =
      ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p := by
  intro _
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [MeasureTheory.Lp.norm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (μ := (volume : Measure (AddCircle (2 * Real.pi))))
      s),
    MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp_ne hp_top
      s.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le,
    Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hp_pos.ne']

/-! ### Torus and measure Fourier transforms -/

/-- The canonical angle representative in `(-π, π]` of `t : AddCircle (2 * π)`. -/
noncomputable def circleAngle (t : AddCircle (2 * Real.pi)) : ℝ :=
  (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) t : ℝ)

/-- Definitional formula for `circleAngle`. -/
theorem circleAngle_def (t : AddCircle (2 * Real.pi)) :
    circleAngle t = (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) t : ℝ) := by
  rfl

/-- The canonical angle representative `circleAngle t` lies in `(-π, π]`. -/
theorem circleAngle_mem_Ioc (t : AddCircle (2 * Real.pi)) :
    circleAngle t ∈ Set.Ioc (-Real.pi) Real.pi := by
  have h := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) t).2
  simpa only [circleAngle_def, show -Real.pi + 2 * Real.pi = Real.pi by ring] using h

@[simp]
theorem coe_circleAngle (t : AddCircle (2 * Real.pi)) :
    (circleAngle t : AddCircle (2 * Real.pi)) = t :=
  AddCircle.coe_equivIoc

@[simp]
theorem circleAngle_coe_of_mem {t : ℝ} (ht : t ∈ Set.Ioc (-Real.pi) Real.pi) :
    circleAngle (t : AddCircle (2 * Real.pi)) = t := by
  have ht' : t ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using ht
  rw [circleAngle_def, AddCircle.equivIoc_coe_of_mem ht']

/-- The canonical angle map `circleAngle` on `AddCircle (2 * π)` is measurable. -/
@[fun_prop]
theorem measurable_circleAngle : Measurable circleAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable

/-- For integer `k`, `exp (-i k circleAngle t) = fourier (-k) t`. -/
theorem cexp_neg_I_int_mul_circleAngle (k : ℤ) (t : AddCircle (2 * Real.pi)) :
    Complex.exp (-Complex.I * ((k : ℝ) : ℂ) * (circleAngle t : ℂ)) =
      fourier (T := 2 * Real.pi) (-k) t := by
  conv_rhs => rw [← coe_circleAngle t, fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The Fourier transform `f̂(x) = ∫_{-π}^{π} e^{-ixt} f(t) dt` on `AddCircle (2 * π)` for
all `x : ℝ`. -/
noncomputable def fourierTorus (f : AddCircle (2 * Real.pi) → ℂ) (x : ℝ) : ℂ :=
  ∫ t : AddCircle (2 * Real.pi), Complex.exp (-Complex.I * (x : ℂ) * (circleAngle t : ℂ)) * f t

/-- Definitional formula for `fourierTorus`. -/
theorem fourierTorus_def (f : AddCircle (2 * Real.pi) → ℂ) (x : ℝ) :
    fourierTorus f x =
      ∫ t : AddCircle (2 * Real.pi),
        Complex.exp (-Complex.I * (x : ℂ) * (circleAngle t : ℂ)) * f t := by
  rfl

/-- At integer frequencies `k : ℤ`, `fourierTorus f k` agrees with
`∫ t : AddCircle (2 * π), fourier (-k) t * f t` (which is `2π * fourierCoeff f k`). -/
theorem fourierTorus_int (f : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    fourierTorus f k = ∫ t : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (-k) t * f t := by
  rw [fourierTorus_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  exact congrArg (· * f t) (cexp_neg_I_int_mul_circleAngle k t)

/-- Relates `fourierTorus f k` at integer frequencies to Mathlib's normalized `fourierCoeff`:
`fourierTorus f k = 2π * fourierCoeff f k`. -/
theorem fourierTorus_int_eq_two_pi_mul_fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    fourierTorus f k = (2 * Real.pi : ℂ) * fourierCoeff (T := 2 * Real.pi) f k := by
  rw [fourierTorus_int, fourierCoeff, AddCircle.integral_haarAddCircle]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero)
  field_simp

/-- The Fourier transform `μ̂(x) = ∫_𝕋 e^{-ixt} dμ(t)` of a complex measure
`μ : VectorMeasure (AddCircle (2 * π)) ℂ`. -/
noncomputable def fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) (x : ℝ) : ℂ :=
  ∫ᵛ t, Complex.exp (-Complex.I * (x : ℂ) * (circleAngle t : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional formula for `fourierMeasure`. -/
theorem fourierMeasure_def (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) (x : ℝ) :
    fourierMeasure μ x =
      ∫ᵛ t, Complex.exp (-Complex.I * (x : ℂ) * (circleAngle t : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rfl

/-- At integer frequencies `k : ℤ`, `fourierMeasure μ k` equals `∫ᵛ t, fourier (-k) t dμ(t)`. -/
theorem fourierMeasure_int (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) (k : ℤ) :
    fourierMeasure μ k =
      ∫ᵛ t, fourier (T := 2 * Real.pi) (-k) t ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [fourierMeasure_def]
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  exact cexp_neg_I_int_mul_circleAngle k t

/-- Fourier transform of a finite linear combination of Dirac measures at integer frequency `k`. -/
theorem fourierMeasure_sum_dirac_int {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (a : ι → AddCircle (2 * Real.pi)) (k : ℤ) :
    fourierMeasure
        (∑ m ∈ S, c m • (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi))
          (𝕜 := ℂ) (a m) : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)) k =
      ∑ m ∈ S, c m * fourier (T := 2 * Real.pi) (-k) (a m) := by
  classical
  rw [fourierMeasure_int]
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have hcont : Continuous (fun t : AddCircle (2 * Real.pi) ↦ fourier (T := 2 * Real.pi) (-k) t) :=
      (fourier (T := 2 * Real.pi) (-k)).continuous
    have hint1 : (c m • (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi))
        (𝕜 := ℂ) (a m) : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)).Integrable
        (fun t ↦ fourier (T := 2 * Real.pi) (-k) t) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : (∑ i ∈ S, c i • (VectorMeasure.regularSubmodule.dirac
        (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a i) :
        VectorMeasure (AddCircle (2 * Real.pi)) ℂ)).Integrable
        (fun t ↦ fourier (T := 2 * Real.pi) (-k) t) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [VectorMeasure.integral_add_vectorMeasure hint1 hint2,
      VectorMeasure.integral_smul_vectorMeasure_mul,
      VectorMeasure.regularSubmodule.coe_dirac,
      VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, ih]

/-! ### Convolution operators `A_u` and `M_μ` on `T_N^p` -/

/-- Pointwise circle convolution `(s * u)(x) = ∫_𝕋 s(x - t) u(t) dt`. -/
noncomputable def convTorus (s : C(AddCircle (2 * Real.pi), ℂ))
    (u : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∫ t : AddCircle (2 * Real.pi), s (x - t) * u t

/-- Definitional formula for `convTorus`. -/
theorem convTorus_def (s : C(AddCircle (2 * Real.pi), ℂ))
    (u : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    convTorus s u x = ∫ t : AddCircle (2 * Real.pi), s (x - t) * u t := by
  rfl

private lemma convTorus_integrable (s : C(AddCircle (2 * Real.pi), ℂ))
    {u : AddCircle (2 * Real.pi) → ℂ}
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi))))
    (x : AddCircle (2 * Real.pi)) :
    Integrable (fun t : AddCircle (2 * Real.pi) ↦ s (x - t) * u t)
      (volume : Measure (AddCircle (2 * Real.pi))) := by
  refine hu.bdd_mul (c := ‖s‖) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  exact Filter.Eventually.of_forall fun t ↦ s.norm_coe_le_norm (x - t)

/-- Fourier-multiplier formula for `convTorus s u` when `s ∈ trigPolySubmodule N` and `u ∈ L¹(𝕋)`:
`(s * u)(x) = ∑_{k=-N}^N c_k û(k) e^{ikx}`. -/
theorem convTorus_eq_sum {N : ℕ} {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {u : AddCircle (2 * Real.pi) → ℂ}
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi))))
    (x : AddCircle (2 * Real.pi)) :
    convTorus s u x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourierTorus u k) *
          fourier (T := 2 * Real.pi) k x := by
  rw [convTorus_def]
  have hs_eq := eq_sum_fourierCoeff_of_mem_trigPolySubmodule hs
  have hint : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      Integrable (fun t : AddCircle (2 * Real.pi) ↦
        (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) * u t)
        (volume : Measure (AddCircle (2 * Real.pi))) := by
    intro k _
    have hbd : AEStronglyMeasurable (fun t ↦
        fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) volume :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine hu.bdd_mul (c := ‖fourierCoeff (T := 2 * Real.pi) (⇑s) k‖) hbd
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hfn : (fun t : AddCircle (2 * Real.pi) ↦ s (x - t) * u t) =
      fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) * u t := by
    ext t
    conv_lhs => rw [hs_eq]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.sum_mul]
  rw [hfn, integral_finsetSum (Finset.Icc (-(N : ℤ)) N) hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : (fun t : AddCircle (2 * Real.pi) ↦
      (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) * u t) =
      fun t ↦ (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k x) *
        (fourier (T := 2 * Real.pi) (-k) t * u t) := by
    ext t
    rw [fourier_sub_arg]
    ring
  rw [hsplit, integral_const_mul, ← fourierTorus_int u k]
  ring

/-- Continuous map `s * u : trigPolySubmodule N` for `s ∈ trigPolySubmodule N` and
`u : AddCircle (2 * π) → ℂ`. -/
noncomputable def convTrigPoly {N : ℕ} (u : AddCircle (2 * Real.pi) → ℂ)
    (s : trigPolySubmodule N) : trigPolySubmodule N :=
  ⟨∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (fourierCoeff (T := 2 * Real.pi) (⇑(s : C(AddCircle (2 * Real.pi), ℂ))) k *
          fourierTorus u k) •
        fourier (T := 2 * Real.pi) k,
    Submodule.sum_mem _ fun _ hk ↦
      Submodule.smul_mem _ _ (fourier_mem_trigPolySubmodule hk)⟩

@[simp, grind =]
theorem coe_convTrigPoly_apply {N : ℕ} (u : AddCircle (2 * Real.pi) → ℂ)
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi))))
    (s : trigPolySubmodule N) (x : AddCircle (2 * Real.pi)) :
    (convTrigPoly u s : C(AddCircle (2 * Real.pi), ℂ)) x = convTorus s u x := by
  rw [convTorus_eq_sum s.2 hu x]
  simp [convTrigPoly, smul_eq_mul]

/-- The convolution operator `A_u : T_N^p →L[ℂ] T_N^p` induced by `convTrigPoly`. -/
noncomputable def convCLM (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : AddCircle (2 * Real.pi) → ℂ)
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi)))) :
    trigPolyLp N p →L[ℂ] trigPolyLp N p :=
  let L_sub : trigPolySubmodule N →ₗ[ℂ] trigPolySubmodule N :=
    { toFun := convTrigPoly u
      map_add' := fun s₁ s₂ ↦ by
        ext x
        simp only [Submodule.coe_add, ContinuousMap.add_apply, coe_convTrigPoly_apply u hu,
          convTorus_def, add_mul]
        exact integral_add (convTorus_integrable s₁.1 hu x) (convTorus_integrable s₂.1 hu x)
      map_smul' := fun c s ↦ by
        ext x
        simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul,
          coe_convTrigPoly_apply u hu, convTorus_def, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  LinearMap.toContinuousLinearMap
    (((trigPolyToLp N p).toLinearMap.comp L_sub).comp (trigPolyToLp N p).symm.toLinearMap)

/-- Action of `convCLM` on embedded trigonometric polynomials. -/
@[simp, grind =]
theorem convCLM_apply_trigPolyToLp (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : AddCircle (2 * Real.pi) → ℂ)
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi))))
    (s : trigPolySubmodule N) :
    convCLM N p u hu (trigPolyToLp N p s) = trigPolyToLp N p (convTrigPoly u s) := by
  change ((trigPolyToLp N p).toLinearMap ((_ : trigPolySubmodule N →ₗ[ℂ] trigPolySubmodule N)
    ((trigPolyToLp N p).symm (trigPolyToLp N p s)))) = _
  rw [(trigPolyToLp N p).symm_apply_apply]
  rfl

/-- Action of `convCLM` on the Fourier basis element `fourier k` (`k ∈ [-N, N]`). -/
theorem convCLM_apply_fourier (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : AddCircle (2 * Real.pi) → ℂ)
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi))))
    {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    convCLM N p u hu (trigPolyToLp N p ⟨fourier (T := 2 * Real.pi) k,
        fourier_mem_trigPolySubmodule hk⟩) =
      fourierTorus u k • trigPolyToLp N p ⟨fourier (T := 2 * Real.pi) k,
        fourier_mem_trigPolySubmodule hk⟩ := by
  rw [convCLM_apply_trigPolyToLp, ← map_smul]
  apply congrArg (trigPolyToLp N p)
  apply Subtype.ext
  ext x
  rw [coe_convTrigPoly_apply u hu, convTorus_eq_sum (fourier_mem_trigPolySubmodule hk) hu x]
  simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul, fourierCoeff_fourier,
    Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro m _ hm
    simp [hm]
  · intro hnot
    exact absurd hk hnot

/-- Pointwise circle convolution with a complex measure: `(s * μ)(x) = ∫_𝕋 s(x - t) dμ(t)`. -/
noncomputable def measureConvTorus (s : C(AddCircle (2 * Real.pi), ℂ))
    (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∫ᵛ t, s (x - t) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional formula for `measureConvTorus`. -/
theorem measureConvTorus_def (s : C(AddCircle (2 * Real.pi), ℂ))
    (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) (x : AddCircle (2 * Real.pi)) :
    measureConvTorus s μ x = ∫ᵛ t, s (x - t) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rfl

/-- Fourier-multiplier formula for `measureConvTorus s μ` when `s ∈ trigPolySubmodule N`:
`(s * μ)(x) = ∑_{k=-N}^N c_k μ̂(k) e^{ikx}`. -/
theorem measureConvTorus_eq_sum {N : ℕ} {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)
    (x : AddCircle (2 * Real.pi)) :
    measureConvTorus s μ x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourierMeasure μ k) *
          fourier (T := 2 * Real.pi) k x := by
  rw [measureConvTorus_def]
  have hs_eq := eq_sum_fourierCoeff_of_mem_trigPolySubmodule hs
  have hfn : (fun t : AddCircle (2 * Real.pi) ↦ s (x - t)) =
      fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t) := by
    ext t
    conv_lhs => rw [hs_eq]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hint : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      μ.Integrable (fun t : AddCircle (2 * Real.pi) ↦
        fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) := by
    intro k _
    have hcont : Continuous (fun t : AddCircle (2 * Real.pi) ↦
        fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hfn, VectorMeasure.integral_finsetSum (Finset.Icc (-(N : ℤ)) N) hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : (fun t : AddCircle (2 * Real.pi) ↦
      fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k (x - t)) =
      fun t ↦ (fourierCoeff (T := 2 * Real.pi) (⇑s) k * fourier (T := 2 * Real.pi) k x) *
        fourier (T := 2 * Real.pi) (-k) t := by
    ext t
    rw [fourier_sub_arg]
    ring
  rw [hsplit, VectorMeasure.integral_const_mul, ← fourierMeasure_int μ k]
  ring

/-- Continuous map `s * μ : trigPolySubmodule N` for `s ∈ trigPolySubmodule N`. -/
noncomputable def measureConvTrigPoly {N : ℕ}
    (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)
    (s : trigPolySubmodule N) : trigPolySubmodule N :=
  ⟨∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (fourierCoeff (T := 2 * Real.pi) (⇑(s : C(AddCircle (2 * Real.pi), ℂ))) k *
          fourierMeasure μ k) •
        fourier (T := 2 * Real.pi) k,
    Submodule.sum_mem _ fun _ hk ↦
      Submodule.smul_mem _ _ (fourier_mem_trigPolySubmodule hk)⟩

@[simp, grind =]
theorem coe_measureConvTrigPoly_apply {N : ℕ}
    (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)
    (s : trigPolySubmodule N) (x : AddCircle (2 * Real.pi)) :
    (measureConvTrigPoly μ s : C(AddCircle (2 * Real.pi), ℂ)) x = measureConvTorus s μ x := by
  rw [measureConvTorus_eq_sum s.2 μ x]
  simp [measureConvTrigPoly, smul_eq_mul]

/-- The measure convolution operator `M_μ : T_N^p →L[ℂ] T_N^p` induced by `measureConvTrigPoly`. -/
noncomputable def measureConvCLM (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ) :
    trigPolyLp N p →L[ℂ] trigPolyLp N p :=
  let μ' : VectorMeasure (AddCircle (2 * Real.pi)) ℂ := μ
  let L_sub : trigPolySubmodule N →ₗ[ℂ] trigPolySubmodule N :=
    { toFun := measureConvTrigPoly μ'
      map_add' := fun s₁ s₂ ↦ by
        ext x
        simp only [Submodule.coe_add, ContinuousMap.add_apply, coe_measureConvTrigPoly_apply,
          measureConvTorus_def]
        have h1 : μ'.Integrable (fun t ↦ s₁.1 (x - t)) :=
          (show Continuous (fun t ↦ s₁.1 (x - t)) by fun_prop).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : μ'.Integrable (fun t ↦ s₂.1 (x - t)) :=
          (show Continuous (fun t ↦ s₂.1 (x - t)) by fun_prop).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        exact VectorMeasure.integral_add h1 h2
      map_smul' := fun c s ↦ by
        ext x
        simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul,
          coe_measureConvTrigPoly_apply, measureConvTorus_def, RingHom.id_apply]
        exact VectorMeasure.integral_const_mul μ' c _ }
  LinearMap.toContinuousLinearMap
    (((trigPolyToLp N p).toLinearMap.comp L_sub).comp (trigPolyToLp N p).symm.toLinearMap)

/-- Action of `measureConvCLM` on embedded trigonometric polynomials. -/
@[simp, grind =]
theorem measureConvCLM_apply_trigPolyToLp (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ)
    (s : trigPolySubmodule N) :
    measureConvCLM N p μ (trigPolyToLp N p s) =
      trigPolyToLp N p (measureConvTrigPoly (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) s) := by
  change ((trigPolyToLp N p).toLinearMap ((_ : trigPolySubmodule N →ₗ[ℂ] trigPolySubmodule N)
    ((trigPolyToLp N p).symm (trigPolyToLp N p s)))) = _
  rw [(trigPolyToLp N p).symm_apply_apply]
  rfl

/-- Action of `measureConvCLM` on the Fourier basis element `fourier k` (`k ∈ [-N, N]`). -/
theorem measureConvCLM_apply_fourier (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    measureConvCLM N p μ (trigPolyToLp N p ⟨fourier (T := 2 * Real.pi) k,
        fourier_mem_trigPolySubmodule hk⟩) =
      fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k •
        trigPolyToLp N p ⟨fourier (T := 2 * Real.pi) k, fourier_mem_trigPolySubmodule hk⟩ := by
  rw [measureConvCLM_apply_trigPolyToLp, ← map_smul]
  apply congrArg (trigPolyToLp N p)
  apply Subtype.ext
  ext x
  rw [coe_measureConvTrigPoly_apply,
    measureConvTorus_eq_sum (fourier_mem_trigPolySubmodule hk)
      (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) x]
  simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul, fourierCoeff_fourier,
    Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro m _ hm
    simp [hm]
  · intro hnot
    exact absurd hk hnot

/-- If `μ̂(k) * û(k) = 1` for all `k ∈ [-N, N]`, then `measureConvCLM N p μ` and `convCLM N p u hu`
are two-sided inverses on `T_N^p`. -/
theorem measureConvCLM_comp_convCLM_eq_id {N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {u : AddCircle (2 * Real.pi) → ℂ}
    (hu : Integrable u (volume : Measure (AddCircle (2 * Real.pi))))
    {μ : VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ}
    (hinv : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k * fourierTorus u k = 1) :
    (measureConvCLM N p μ).comp (convCLM N p u hu) = ContinuousLinearMap.id ℂ (trigPolyLp N p) ∧
      (convCLM N p u hu).comp (measureConvCLM N p μ) =
        ContinuousLinearMap.id ℂ (trigPolyLp N p) := by
  have h1 : ∀ f : trigPolyLp N p, measureConvCLM N p μ (convCLM N p u hu f) = f := by
    intro f
    obtain ⟨s, rfl⟩ := (trigPolyToLp N p).surjective f
    rw [convCLM_apply_trigPolyToLp, measureConvCLM_apply_trigPolyToLp]
    apply congrArg (trigPolyToLp N p)
    apply Subtype.ext
    ext x
    rw [coe_measureConvTrigPoly_apply, measureConvTorus_eq_sum (convTrigPoly u s).2 _ x]
    have hcoeff : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff (T := 2 * Real.pi)
            (⇑(convTrigPoly u s : C(AddCircle (2 * Real.pi), ℂ))) k =
          fourierCoeff (T := 2 * Real.pi) (⇑s.1) k * fourierTorus u k := by
      intro k hk
      dsimp only [convTrigPoly]
      have hint : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
          Integrable (fun t : AddCircle (2 * Real.pi) ↦
              (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m * fourierTorus u m) •
                fourier (T := 2 * Real.pi) m t)
            AddCircle.haarAddCircle := fun m _ ↦
        (show Continuous fun t : AddCircle (2 * Real.pi) ↦
            (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m * fourierTorus u m) •
              fourier (T := 2 * Real.pi) m t by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (⇑(∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m * fourierTorus u m) •
              fourier (T := 2 * Real.pi) m) : AddCircle (2 * Real.pi) → ℂ) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            fun t ↦ (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m * fourierTorus u m) •
              fourier (T := 2 * Real.pi) m t := by
        ext t
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
      rw [hfn, fourierCoeff.sum (Finset.Icc (-(N : ℤ)) N) _ hint, Finset.sum_apply]
      have hterm : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierCoeff (T := 2 * Real.pi)
              (fun t ↦ (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m * fourierTorus u m) •
                fourier (T := 2 * Real.pi) m t) k =
            if m = k then fourierCoeff (T := 2 * Real.pi) (⇑s.1) k * fourierTorus u k else 0 := by
        intro m _
        simp_rw [smul_eq_mul]
        rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
        rcases eq_or_ne m k with rfl | hne
        · simp
        · simp [hne, Ne.symm hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hk]
    conv_rhs => rw [eq_sum_fourierCoeff_of_mem_trigPolySubmodule s.2]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff k hk, mul_assoc (fourierCoeff (T := 2 * Real.pi) (⇑s.1) k),
      mul_comm (fourierTorus u k) (fourierMeasure _ _), hinv k hk, mul_one]
  have h2 : ∀ f : trigPolyLp N p, convCLM N p u hu (measureConvCLM N p μ f) = f := by
    intro f
    obtain ⟨s, rfl⟩ := (trigPolyToLp N p).surjective f
    rw [measureConvCLM_apply_trigPolyToLp, convCLM_apply_trigPolyToLp]
    apply congrArg (trigPolyToLp N p)
    apply Subtype.ext
    ext x
    rw [coe_convTrigPoly_apply u hu, convTorus_eq_sum (measureConvTrigPoly _ s).2 hu x]
    have hcoeff : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff (T := 2 * Real.pi)
            (⇑(measureConvTrigPoly (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) s :
              C(AddCircle (2 * Real.pi), ℂ))) k =
          fourierCoeff (T := 2 * Real.pi) (⇑s.1) k *
            fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k := by
      intro k hk
      dsimp only [measureConvTrigPoly]
      have hint : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
          Integrable (fun t : AddCircle (2 * Real.pi) ↦
              (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m *
                fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) m) •
                fourier (T := 2 * Real.pi) m t)
            AddCircle.haarAddCircle := fun m _ ↦
        (show Continuous fun t : AddCircle (2 * Real.pi) ↦
            (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m *
              fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) m) •
              fourier (T := 2 * Real.pi) m t by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (⇑(∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m *
              fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) m) •
              fourier (T := 2 * Real.pi) m) : AddCircle (2 * Real.pi) → ℂ) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            fun t ↦ (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m *
              fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) m) •
              fourier (T := 2 * Real.pi) m t := by
        ext t
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
      rw [hfn, fourierCoeff.sum (Finset.Icc (-(N : ℤ)) N) _ hint, Finset.sum_apply]
      have hterm : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
          fourierCoeff (T := 2 * Real.pi)
              (fun t ↦ (fourierCoeff (T := 2 * Real.pi) (⇑s.1) m *
                fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) m) •
                fourier (T := 2 * Real.pi) m t) k =
            if m = k then fourierCoeff (T := 2 * Real.pi) (⇑s.1) k *
              fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k else 0 := by
        intro m _
        simp_rw [smul_eq_mul]
        rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
        rcases eq_or_ne m k with rfl | hne
        · simp
        · simp [hne, Ne.symm hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hk]
    conv_rhs => rw [eq_sum_fourierCoeff_of_mem_trigPolySubmodule s.2]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff k hk, mul_assoc (fourierCoeff (T := 2 * Real.pi) (⇑s.1) k), hinv k hk, mul_one]
  exact ⟨ContinuousLinearMap.ext h1, ContinuousLinearMap.ext h2⟩

/-- Pointwise evaluation of convolution with a finite sum of Dirac measures:
`(s * ∑ c_m δ_{a_m})(x) = ∑ c_m s(x - a_m)`. -/
theorem measureConvTorus_sum_dirac {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (a : ι → AddCircle (2 * Real.pi)) (s : C(AddCircle (2 * Real.pi), ℂ))
    (x : AddCircle (2 * Real.pi)) :
    measureConvTorus s
        (∑ m ∈ S, c m • (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi))
          (𝕜 := ℂ) (a m) : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)) x =
      ∑ m ∈ S, c m * s (x - a m) := by
  classical
  rw [measureConvTorus_def]
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have hcont : Continuous (fun t : AddCircle (2 * Real.pi) ↦ s (x - t)) := by fun_prop
    have hint1 : (c m • (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi))
        (𝕜 := ℂ) (a m) : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)).Integrable
        (fun t ↦ s (x - t)) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : (∑ i ∈ S, c i • (VectorMeasure.regularSubmodule.dirac
        (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a i) :
        VectorMeasure (AddCircle (2 * Real.pi)) ℂ)).Integrable (fun t ↦ s (x - t)) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [VectorMeasure.integral_add_vectorMeasure hint1 hint2,
      VectorMeasure.integral_smul_vectorMeasure_mul,
      VectorMeasure.regularSubmodule.coe_dirac,
      VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, ih]

/-- Operator norm bound on `T_N^p` for convolution with a finite sum of Dirac measures:
`‖M_{∑ c_m δ_{a_m}}‖ ≤ ∑ ‖c_m‖`. -/
theorem norm_measureConvCLM_sum_dirac_le {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (a : ι → AddCircle (2 * Real.pi)) (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖measureConvCLM N p (∑ m ∈ S, c m • VectorMeasure.regularSubmodule.dirac
        (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m))‖ ≤
      ∑ m ∈ S, ‖c m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun f ↦ ?_
  obtain ⟨s, rfl⟩ := (trigPolyToLp N p).surjective f
  rw [measureConvCLM_apply_trigPolyToLp]
  change ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ
      (measureConvTrigPoly _ s : C(AddCircle (2 * Real.pi), ℂ))‖ ≤
    (∑ m ∈ S, ‖c m‖) *
      ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ s.1‖
  have hshift : ∀ m : ι,
      ∃ sₘ : C(AddCircle (2 * Real.pi), ℂ), (∀ x, sₘ x = s.1 (x - a m)) ∧
        ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ sₘ‖ =
          ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ s.1‖ := by
    intro m
    let sₘ : C(AddCircle (2 * Real.pi), ℂ) :=
      { toFun := fun x ↦ s.1 (x - a m)
        continuous_toFun := by fun_prop }
    refine ⟨sₘ, fun _ ↦ rfl, ?_⟩
    have hmp : MeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ x - a m) volume volume :=
      MeasureTheory.measurePreserving_sub_right volume (a m)
    have hlp_eq : ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ sₘ =
        Lp.compMeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ x - a m) hmp
          (ContinuousMap.toLp (E := ℂ) p volume ℂ s.1) := by
      apply Lp.ext
      filter_upwards [ContinuousMap.coeFn_toLp (p := p) (μ := volume) (𝕜 := ℂ) sₘ,
        Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp (E := ℂ) p volume ℂ s.1) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp
          (ContinuousMap.coeFn_toLp (p := p) (μ := volume) (𝕜 := ℂ) s.1)]
        with x hx1 hx2 hx3
      rw [hx1, hx2]
      exact hx3.symm
    rw [hlp_eq, Lp.norm_compMeasurePreserving]
  choose sShift hsShift_apply hsShift_norm using hshift
  have h_map_eq : (measureConvTrigPoly (∑ m ∈ S, c m •
      (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m) :
        VectorMeasure (AddCircle (2 * Real.pi)) ℂ)) s : C(AddCircle (2 * Real.pi), ℂ)) =
      ∑ m ∈ S, c m • sShift m := by
    ext x
    simp only [coe_measureConvTrigPoly_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hsShift_apply]
    exact measureConvTorus_sum_dirac S c a s.1 x
  have heq_lp : ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ
      (measureConvTrigPoly (∑ m ∈ S, c m • (VectorMeasure.regularSubmodule.dirac
        (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m) :
        VectorMeasure (AddCircle (2 * Real.pi)) ℂ)) s : C(AddCircle (2 * Real.pi), ℂ)) =
      ∑ m ∈ S, c m • ContinuousMap.toLp (E := ℂ) p volume ℂ (sShift m) := by
    rw [h_map_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦
      (ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ).map_smul
        (c m) (sShift m)
  have hcoe_sum : ((∑ m ∈ S, c m • VectorMeasure.regularSubmodule.dirac
      (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m) :
      VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ) :
      VectorMeasure (AddCircle (2 * Real.pi)) ℂ) =
      ∑ m ∈ S, c m • (VectorMeasure.regularSubmodule.dirac
        (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m) :
        VectorMeasure (AddCircle (2 * Real.pi)) ℂ) := by
    simp [SetLike.val_smul]
  rw [hcoe_sum, heq_lp]
  calc ‖∑ m ∈ S, c m • ContinuousMap.toLp (E := ℂ) p volume ℂ (sShift m)‖
      ≤ ∑ m ∈ S, ‖c m • ContinuousMap.toLp (E := ℂ) p volume ℂ (sShift m)‖ := norm_sum_le _ _
    _ = ∑ m ∈ S, ‖c m‖ *
          ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ s.1‖ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_smul, hsShift_norm m]
    _ = (∑ m ∈ S, ‖c m‖) *
          ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure (AddCircle (2 * Real.pi))) ℂ s.1‖ :=
        (Finset.sum_mul _ _ _).symm

/-- Exact total-variation norm of a finite linear combination of distinct Dirac measures on
`AddCircle (2 * π)` inside `M(𝕋) = VectorMeasure.regularSubmodule (AddCircle (2 * π)) ℂ`. -/
theorem norm_sum_dirac_regularSubmodule {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (a : ι → AddCircle (2 * Real.pi)) (ha : Set.InjOn a (S : Set ι)) :
    ‖∑ m ∈ S, c m • (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi))
        (𝕜 := ℂ) (a m))‖ =
      ∑ m ∈ S, ‖c m‖ := by
  classical
  let μ : VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ :=
    ∑ m ∈ S, c m • VectorMeasure.regularSubmodule.dirac (a m)
  refine le_antisymm ?_ ?_
  · calc ‖μ‖ ≤ ∑ m ∈ S, ‖c m • (VectorMeasure.regularSubmodule.dirac
          (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m))‖ := norm_sum_le _ _
      _ = ∑ m ∈ S, ‖c m‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_smul, VectorMeasure.regularSubmodule.norm_dirac, mul_one]
  · let P : Finset (Set (AddCircle (2 * Real.pi))) := S.image (fun m ↦ {a m})
    have hP_sub : ∀ E ∈ P, E ⊆ Set.univ := fun _ _ ↦ Set.subset_univ _
    have hP_disj : (P : Set (Set (AddCircle (2 * Real.pi)))).PairwiseDisjoint id := by
      intro E hE F hF hEF
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
      refine Set.disjoint_singleton.mpr fun h_eq ↦ hEF ?_
      rw [h_eq]
    have h_le_var : ∑ E ∈ P, ‖(μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) E‖ₑ ≤
        (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ).variation Set.univ :=
      VectorMeasure.le_variation _ MeasurableSet.univ hP_sub hP_disj
    have h_sum_apply : ∀ (T : Finset ι) (g : ι → VectorMeasure (AddCircle (2 * Real.pi)) ℂ)
        (E : Set (AddCircle (2 * Real.pi))), (∑ i ∈ T, g i) E = ∑ i ∈ T, g i E := by
      intro T g E
      induction T using Finset.induction_on with
      | empty => simp
      | insert i T hi ih => simp [hi, ih]
    have h_eval : ∀ m ∈ S,
        (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) {a m} = c m := by
      intro m hm
      have h_coe : (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) =
          ∑ m' ∈ S, c m' • (VectorMeasure.regularSubmodule.dirac
            (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ) (a m') :
            VectorMeasure (AddCircle (2 * Real.pi)) ℂ) := by
        simp [μ, SetLike.val_smul]
      rw [h_coe, h_sum_apply]
      rw [Finset.sum_eq_single m]
      · simp [VectorMeasure.regularSubmodule.coe_dirac, VectorMeasure.dirac_apply_of_mem,
          MeasurableSet.singleton]
      · intro m' hm' hm'_ne
        simp only [smul_apply, VectorMeasure.regularSubmodule.coe_dirac]
        have hnot : a m' ∉ ({a m} : Set (AddCircle (2 * Real.pi))) := fun h ↦
          hm'_ne (ha hm' hm (Set.mem_singleton_iff.mp h))
        rw [VectorMeasure.dirac_apply_of_notMem hnot, smul_zero]
      · intro hnot; exact absurd hm hnot
    have h_sum_eq : ∑ E ∈ P, ‖(μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) E‖ₑ =
        ∑ m ∈ S, ‖c m‖ₑ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [h_eval m hm]
      · intro m₁ hm₁ m₂ hm₂ h_eq
        exact ha hm₁ hm₂ (Set.singleton_eq_singleton_iff.mp h_eq)
    rw [h_sum_eq] at h_le_var
    have hfin : (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ).variation Set.univ ≠ ∞ :=
      measure_ne_top _ _
    have htoReal := ENNReal.toReal_mono hfin h_le_var
    rw [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at htoReal
    have hnorm : ((μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ).variation Set.univ).toReal =
        ‖μ‖ := by
      rw [VectorMeasure.regularSubmodule.norm_def, Measure.real]
    exact htoReal.trans_eq hnorm

end Papers.arxiv_2209_12294
