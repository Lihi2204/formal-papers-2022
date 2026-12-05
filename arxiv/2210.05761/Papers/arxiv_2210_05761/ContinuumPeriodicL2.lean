module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Continuum `L²` Vector Fields and `RCLike` Torus Fourier Bridge

Foundational `L²` Hilbert-space and Fourier-series infrastructure for periodic square-integrable
vector fields on the unit `d`-torus `UnitAddTorus (Fin d)` over any `RCLike` scalar field `𝕜`
(`ℝ` or `ℂ`), supporting the continuum periodic electrical conductivity `Z`-problem from Section I
(Example 1) of Beard, Stefan, Viator Jr., and Welters (2023), *Effective operators and their
variational principles for discrete electrical network problems* (`arXiv:2210.05761`), under
standard Lean axioms.

## Main declarations

* `ContinuumPeriodicL2Vec`, `volume_unitAddTorus_univ`, `inner_continuumPeriodicL2Vec`: the
  Hilbert space `[L²_#(Ω)]^d` of `d`-component periodic `𝕜`-valued vector fields on
  `UnitAddTorus (Fin d)` and its explicit integral inner product.
* `continuumToComplex`, `continuumFromComplex`, `continuumToComplexLp`,
  `continuumFromComplexLp`: `RCLike`-to-`ℂ` scalar and `L²` bridge maps commuting with norms,
  inner products, and integrals.
* `torusFourierLp`, `mFourierCoeff_torusFourierLp`, `hasSum_inner_lp_mFourierCoeff`,
  `exists_lp_mFourierCoeff_eq`, `mFourierCoeff_continuumFromComplexLp_torusFourierLp`: orthonormal
  torus Fourier modes in `Lp ℂ 2`, Parseval identity, and Fourier-mode reconstruction respecting
  real symmetry.
* `constLp`, `norm_constLp_one`, `inner_constLp_one`, `continuumToComplexLp_constLp`,
  `integral_eq_mFourierCoeff_zero`: constant `L²` fields and zero-frequency integration identity.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `ExContinuumPeriodicCondZProb` (`ExContinuumPeriodicCondZProbRealInnerProdAndAvg`) and
  Section I.A: `ContinuumPeriodicL2Vec`, `inner_continuumPeriodicL2Vec`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_05761

open MeasureTheory ComplexConjugate
open scoped ENNReal InnerProductSpace lp

/-! ### 1a. Periodic Continuum `L²` Vector Fields and `RCLike` Torus Fourier Bridge -/

/-- The Hilbert space `[L²_#(Ω)]^d` of `d`-component square-integrable periodic `𝕜`-valued vector
fields on the unit `d`-torus `UnitAddTorus (Fin d)`. -/
abbrev ContinuumPeriodicL2Vec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :=
  PiLp 2 fun _ : Fin d ↦ Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- The normalized Haar volume of the unit `d`-torus `UnitAddTorus (Fin d)` is `1`. -/
theorem volume_unitAddTorus_univ (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 :=
  measure_univ

/-- Explicit integral formula for the `L²` inner product on `ContinuumPeriodicL2Vec 𝕜 d`. -/
theorem inner_continuumPeriodicL2Vec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (E F : ContinuumPeriodicL2Vec 𝕜 d) :
    ⟪E, F⟫_𝕜 = ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), conj (E i x) * F i x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, mul_comm]

/-- Canonical ring homomorphism embedding an `RCLike` scalar field `𝕜` into `ℂ`. -/
def continuumToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := ⟨RCLike.re x, RCLike.im x⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' x y := by
    apply Complex.ext
    · simp [RCLike.mul_re]
    · simp [RCLike.mul_im]
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

theorem continuumToComplex_def (𝕜 : Type*) [RCLike 𝕜] :
    ⇑(continuumToComplex 𝕜) = fun x : 𝕜 ↦ (⟨RCLike.re x, RCLike.im x⟩ : ℂ) := by rfl

@[simp, grind =]
theorem continuumToComplex_re {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    (continuumToComplex 𝕜 x).re = RCLike.re x := by rfl

@[simp, grind =]
theorem continuumToComplex_im {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    (continuumToComplex 𝕜 x).im = RCLike.im x := by rfl

@[simp, grind =]
theorem continuumToComplex_conj {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    continuumToComplex 𝕜 (conj x) = conj (continuumToComplex 𝕜 x) := by
  apply Complex.ext <;> simp [RCLike.conj_re, RCLike.conj_im]

@[simp, grind =]
theorem continuumToComplex_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    continuumToComplex 𝕜 (r : 𝕜) = (r : ℂ) := by
  apply Complex.ext <;> simp

@[simp, grind =]
theorem continuumToComplex_norm {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    ‖continuumToComplex 𝕜 x‖ = ‖x‖ := by
  have hsq : ‖continuumToComplex 𝕜 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem continuumToComplex_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (continuumToComplex 𝕜) := by
  intro x y hxy
  rw [RCLike.ext_iff]
  exact ⟨congrArg Complex.re hxy, congrArg Complex.im hxy⟩

@[grind =]
theorem continuumToComplex_inner {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    continuumToComplex 𝕜 ⟪x, y⟫_𝕜 = ⟪continuumToComplex 𝕜 x, continuumToComplex 𝕜 y⟫_ℂ := by
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, continuumToComplex_conj]

@[simp, grind =]
theorem continuumToComplex_I_of_ne_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) :
    continuumToComplex 𝕜 RCLike.I = Complex.I := by
  have him : RCLike.im (RCLike.I : 𝕜) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
  apply Complex.ext
  · simp [RCLike.I_re]
  · simp [him]

/-- `ℝ`-linear continuous projection `ℂ →L[ℝ] 𝕜` sending `z` to `z.re + z.im * RCLike.I`. -/
def continuumFromComplex (𝕜 : Type*) [RCLike 𝕜] : ℂ →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
      map_add' := fun z w ↦ by
        simp only [Complex.add_re, Complex.add_im, RCLike.ofReal_add, add_mul]
        abel
      map_smul' := fun r z ↦ by
        simp [RCLike.real_smul_eq_coe_mul]
        ring }
    2
    (fun z ↦ by
      have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
        rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
        · simp [h0]
        · have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 ^ 2 := by
            rw [RCLike.norm_sq_eq_def, RCLike.I_re, h1]; norm_num
          exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq)
      calc
        ‖(z.re : 𝕜) + (z.im : 𝕜) * RCLike.I‖
            ≤ ‖(z.re : 𝕜)‖ + ‖(z.im : 𝕜) * RCLike.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| * ‖(RCLike.I : 𝕜)‖ := by
          rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        _ ≤ ‖z‖ + ‖z‖ * 1 :=
          add_le_add (Complex.abs_re_le_norm z)
            (mul_le_mul (Complex.abs_im_le_norm z) hI (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖z‖ := by ring)

theorem continuumFromComplex_def (𝕜 : Type*) [RCLike 𝕜] :
    ⇑(continuumFromComplex 𝕜) = fun z : ℂ ↦ (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I := by rfl

@[simp, grind =]
theorem continuumFromComplex_apply {𝕜 : Type*} [RCLike 𝕜] (z : ℂ) :
    continuumFromComplex 𝕜 z = (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I := by rfl

@[grind =]
theorem continuumFromComplex_continuumToComplex {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    continuumFromComplex 𝕜 (continuumToComplex 𝕜 x) = x := by
  simp [RCLike.re_add_im]

theorem continuumToComplex_continuumFromComplex_of_ne {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (z : ℂ) :
    continuumToComplex 𝕜 (continuumFromComplex 𝕜 z) = z := by
  rw [continuumFromComplex_apply, map_add, map_mul, continuumToComplex_ofReal,
    continuumToComplex_ofReal, continuumToComplex_I_of_ne_zero hI, Complex.re_add_im]

theorem continuumToComplex_continuumFromComplex_of_eq {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (z : ℂ) :
    continuumToComplex 𝕜 (continuumFromComplex 𝕜 z) = (z.re : ℂ) := by
  simp [hI]

private def continuumToComplexCLM (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := continuumToComplex 𝕜
      map_add' := (continuumToComplex 𝕜).map_add
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_mul, map_mul,
          continuumToComplex_ofReal]
        rfl }
    1
    (fun x ↦ by rw [one_mul]; exact (continuumToComplex_norm x).le)

/-- `continuumToComplex 𝕜` commutes with Bochner integration on integrable functions. -/
theorem continuumToComplex_integral {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → 𝕜} (hf : Integrable f μ) :
    continuumToComplex 𝕜 (∫ x, f x ∂μ) = ∫ x, continuumToComplex 𝕜 (f x) ∂μ :=
  ((continuumToComplexCLM 𝕜).integral_comp_comm hf).symm

/-- `ℝ`-linear continuous embedding of `Lp 𝕜 2` on `UnitAddTorus (Fin d)` into `Lp ℂ 2`. -/
def continuumToComplexLp {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) :
    Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (continuumToComplexCLM 𝕜).compLpL 2 volume

theorem coeFn_continuumToComplexLp {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (continuumToComplexLp d u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ continuumToComplex 𝕜 (u x) :=
  (continuumToComplexCLM 𝕜).coeFn_compLpL (p := 2) (μ := volume) u

@[simp, grind =]
theorem continuumToComplexLp_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (c : 𝕜)
    (u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    continuumToComplexLp d (c • u) = continuumToComplex 𝕜 c • continuumToComplexLp d u := by
  ext1
  have h1 := coeFn_continuumToComplexLp (d := d) (c • u)
  have h2 := Lp.coeFn_smul c u
  have h3 := Lp.coeFn_smul (continuumToComplex 𝕜 c) (continuumToComplexLp d u)
  have h4 := coeFn_continuumToComplexLp (d := d) u
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, map_mul, hx3, Pi.smul_apply, smul_eq_mul, hx4]

theorem continuumToComplexLp_inner {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (u v : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ⟪continuumToComplexLp d u, continuumToComplexLp d v⟫_ℂ = continuumToComplex 𝕜 ⟪u, v⟫_𝕜 := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hL : ∫ x : UnitAddTorus (Fin d), ⟪continuumToComplexLp d u x, continuumToComplexLp d v x⟫_ℂ =
      ∫ x : UnitAddTorus (Fin d), continuumToComplex 𝕜 ⟪u x, v x⟫_𝕜 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_continuumToComplexLp u, coeFn_continuumToComplexLp v] with x hxu hxv
    rw [hxu, hxv, continuumToComplex_inner]
  rw [hL, continuumToComplex_integral (MeasureTheory.L2.integrable_inner u v)]

/-- Integrating `continuumToComplexLp d u` commutes with `continuumToComplex 𝕜`. -/
theorem integral_continuumToComplexLp {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫ x : UnitAddTorus (Fin d), continuumToComplexLp d u x) =
      continuumToComplex 𝕜 (∫ x : UnitAddTorus (Fin d), u x) := by
  rw [continuumToComplex_integral ((Lp.memLp u).integrable (by norm_num))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuumToComplexLp u] with x hx
  exact hx

theorem continuumToComplexLp_injective {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) :
    Function.Injective (continuumToComplexLp (𝕜 := 𝕜) d) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := 𝕜).mp
  apply continuumToComplex_injective 𝕜
  rw [map_zero, ← continuumToComplexLp_inner, map_sub, huv, sub_self, inner_zero_left]

/-- `ℝ`-linear continuous projection `Lp ℂ 2 →L[ℝ] Lp 𝕜 2` on `UnitAddTorus (Fin d)`. -/
def continuumFromComplexLp (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ]
      Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (continuumFromComplex 𝕜).compLpL 2 volume

theorem continuumFromComplexLp_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumFromComplexLp 𝕜 d = (continuumFromComplex 𝕜).compLpL 2 volume := by rfl

theorem coeFn_continuumFromComplexLp {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (continuumFromComplexLp 𝕜 d f : UnitAddTorus (Fin d) → 𝕜) =ᵐ[volume]
      fun x ↦ continuumFromComplex 𝕜 (f x) :=
  (continuumFromComplex 𝕜).coeFn_compLpL (p := 2) (μ := volume) f

@[simp, grind =]
theorem continuumFromComplexLp_continuumToComplexLp {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    continuumFromComplexLp 𝕜 d (continuumToComplexLp d u) = u := by
  ext1
  filter_upwards [coeFn_continuumFromComplexLp (𝕜 := 𝕜) (continuumToComplexLp d u),
    coeFn_continuumToComplexLp u] with x hx1 hx2
  rw [hx1, hx2, continuumFromComplex_continuumToComplex]

theorem continuumToComplexLp_continuumFromComplexLp_of_ne {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (hI : (RCLike.I : 𝕜) ≠ 0) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    continuumToComplexLp d (continuumFromComplexLp 𝕜 d f) = f := by
  ext1
  filter_upwards [coeFn_continuumToComplexLp (continuumFromComplexLp 𝕜 d f),
    coeFn_continuumFromComplexLp (𝕜 := 𝕜) f] with x hx1 hx2
  rw [hx1, hx2, continuumToComplex_continuumFromComplex_of_ne hI]

/-- The `k`-th orthonormal Fourier character `UnitAddTorus.mFourier k` viewed in `Lp ℂ 2`. -/
def torusFourierLp {d : ℕ} (k : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
    (UnitAddTorus.mFourier k)

theorem torusFourierLp_def {d : ℕ} (k : Fin d → ℤ) :
    torusFourierLp k =
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier k) := by rfl

theorem coeFn_torusFourierLp {d : ℕ} (k : Fin d → ℤ) :
    (torusFourierLp k : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] UnitAddTorus.mFourier k :=
  ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
    (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier k)

private theorem orthonormal_torusFourierLp (d : ℕ) :
    Orthonormal ℂ (torusFourierLp (d := d)) := by
  rw [orthonormal_iff_ite]; intro m n
  have hmn := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) m n
  rw [MeasureTheory.ContinuousMap.inner_toLp] at hmn
  rw [torusFourierLp_def, torusFourierLp_def, MeasureTheory.ContinuousMap.inner_toLp,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact hmn

private theorem span_torusFourierLp_closure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range (torusFourierLp (d := d)))).topologicalClosure = ⊤ := by
  change (Submodule.span ℂ (Set.range fun k : Fin d → ℤ ↦
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (UnitAddTorus.mFourier k))).topologicalClosure = ⊤
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (by simp)).topologicalClosure_map_submodule UnitAddTorus.span_mFourier_closure_eq_top

private def torusFourierBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  HilbertBasis.mk (orthonormal_torusFourierLp d) (span_torusFourierLp_closure_eq_top d).ge

private theorem coe_torusFourierBasis (d : ℕ) :
    ⇑(torusFourierBasis d) = torusFourierLp (d := d) :=
  HilbertBasis.coe_mk _ _

private theorem torusFourierBasis_repr {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    (torusFourierBasis d).repr f k = UnitAddTorus.mFourierCoeff f k := by
  rw [(torusFourierBasis d).repr_apply_apply f k, MeasureTheory.L2.inner_def,
    coe_torusFourierBasis, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_torusFourierLp k] with x hx
  rw [RCLike.inner_apply, hx, ← UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]

/-- `UnitAddTorus.mFourierCoeff f k` equals the `L²` inner product
`⟪torusFourierLp k, f⟫_ℂ`. -/
theorem mFourierCoeff_eq_inner_torusFourierLp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k = ⟪torusFourierLp (d := d) k, f⟫_ℂ := by
  rw [← torusFourierBasis_repr, HilbertBasis.repr_apply_apply, coe_torusFourierBasis]

/-- Fourier coefficients of the `k₀`-th Fourier mode `torusFourierLp k₀`. -/
theorem mFourierCoeff_torusFourierLp {d : ℕ} (k₀ k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusFourierLp (d := d) k₀) k = if k = k₀ then 1 else 0 := by
  classical
  rw [← torusFourierBasis_repr, ← coe_torusFourierBasis, HilbertBasis.repr_self]
  by_cases hk : k = k₀
  · subst hk; simp [lp.single_apply]
  · simp [hk, lp.single_apply]

/-- Fourier coefficients on `Lp ℂ 2` commute with complex scalar multiplication. -/
theorem mFourierCoeff_smul_lp {d : ℕ} (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (c • f) k = c * UnitAddTorus.mFourierCoeff f k := by
  rw [← torusFourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    torusFourierBasis_repr]

/-- Fourier coefficients on `Lp ℂ 2` commute with addition. -/
theorem mFourierCoeff_add_lp {d : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
  rw [← torusFourierBasis_repr, map_add, lp.coeFn_add, Pi.add_apply,
    torusFourierBasis_repr, torusFourierBasis_repr]

/-- The `k`-th Fourier coefficient functional is continuous on `Lp ℂ 2`. -/
theorem continuous_mFourierCoeff_lp {d : ℕ} (k : Fin d → ℤ) :
    Continuous fun f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ↦
      UnitAddTorus.mFourierCoeff f k :=
  (innerSL ℂ (torusFourierLp (d := d) k)).continuous.congr fun f ↦
    (mFourierCoeff_eq_inner_torusFourierLp f k).symm

/-- The Fourier coefficient sequence of any `f ∈ Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))`
is square-summable (`Memℓp ... 2`). -/
theorem memℓp_mFourierCoeff {d : ℕ} (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Memℓp (UnitAddTorus.mFourierCoeff f) 2 := by
  have heq : UnitAddTorus.mFourierCoeff f = ⇑((torusFourierBasis d).repr f) :=
    funext fun k ↦ (torusFourierBasis_repr f k).symm
  rw [heq]
  exact lp.memℓp _

/-- Parseval identity on `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))` for
`UnitAddTorus.mFourierCoeff`. -/
theorem hasSum_inner_lp_mFourierCoeff {d : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun k : Fin d → ℤ ↦
      conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k)
      ⟪f, g⟫_ℂ := by
  refine ((torusFourierBasis d).hasSum_inner_mul_inner f g).congr_fun fun k ↦ ?_
  rw [coe_torusFourierBasis, mFourierCoeff_eq_inner_torusFourierLp f k,
    mFourierCoeff_eq_inner_torusFourierLp g k, inner_conj_symm]

/-- Complex conjugation swaps Fourier modes `k` and `-k` on `Lp ℂ 2`. -/
theorem mFourierCoeff_conj_lp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ conj (f x)) k =
      conj (UnitAddTorus.mFourierCoeff f (-k)) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul, UnitAddTorus.mFourier_neg]

private theorem integrable_mFourier_mul_lp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-k) x * f x) volume := by
  refine (MeasureTheory.L2.integrable_inner (torusFourierLp (d := d) k) f).congr ?_
  filter_upwards [coeFn_torusFourierLp k] with x hx
  rw [RCLike.inner_apply, hx, ← UnitAddTorus.mFourier_neg, mul_comm]

private theorem integrable_mFourier_mul_conj_lp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-k) x * conj (f x))
      volume := by
  let fconj : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume f
  refine (integrable_mFourier_mul_lp fconj k).congr ?_
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (μ := volume) f] with x hx
  rw [hx]; rfl

/-- Reconstruction of an `Lp 𝕜 2` function on `UnitAddTorus (Fin d)` from prescribed `ℓ²` Fourier
coefficients (requiring Hermitian symmetry `g (-k) = conj (g k)` when `𝕜 = ℝ`). -/
theorem exists_lp_mFourierCoeff_eq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (g : (Fin d → ℤ) → ℂ) (hg : Memℓp g 2)
    (hconj : (RCLike.I : 𝕜) = 0 → ∀ k : Fin d → ℤ, g (-k) = conj (g k)) :
    ∃ u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))),
      ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (continuumToComplexLp d u) k = g k := by
  let f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    (torusFourierBasis d).repr.symm ⟨g, hg⟩
  have hf : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k = g k := fun k ↦ by
    rw [← torusFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨continuumFromComplexLp 𝕜 d f, fun k ↦ ?_⟩
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hre : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (2 : ℂ)⁻¹ * (z + conj z) := fun z ↦ by
      apply Complex.ext <;> simp; ring
    have hae : (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-k) x •
        (continuumToComplexLp d (continuumFromComplexLp 𝕜 d f)) x) =ᵐ[volume]
        fun x ↦ (2 : ℂ)⁻¹ * (UnitAddTorus.mFourier (-k) x * f x +
          UnitAddTorus.mFourier (-k) x * conj (f x)) := by
      filter_upwards [coeFn_continuumToComplexLp (continuumFromComplexLp 𝕜 d f),
        coeFn_continuumFromComplexLp (𝕜 := 𝕜) f] with x hx1 hx2
      rw [hx1, hx2, continuumToComplex_continuumFromComplex_of_eq hI, hre, smul_eq_mul]
      ring
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hae,
      integral_const_mul, integral_add (integrable_mFourier_mul_lp f k)
        (integrable_mFourier_mul_conj_lp f k)]
    have h1 : (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x * f x) = g k := by
      rw [← hf k, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; rfl
    have h2 : (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x * conj (f x)) = g k := by
      have h2' : (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x * conj (f x)) =
          UnitAddTorus.mFourierCoeff (fun x ↦ conj (f x)) k := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; rfl
      rw [h2', mFourierCoeff_conj_lp, hf (-k), hconj hI k, starRingEnd_self_apply]
    rw [h1, h2]
    ring
  · rw [continuumToComplexLp_continuumFromComplexLp_of_ne hI, hf k]

/-- Fourier coefficients of the real-projected Fourier mode
`continuumFromComplexLp 𝕜 d (torusFourierLp k₀)`. -/
theorem mFourierCoeff_continuumFromComplexLp_torusFourierLp (𝕜 : Type*) [RCLike 𝕜]
    {d : ℕ} (k₀ k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (continuumToComplexLp d (continuumFromComplexLp 𝕜 d (torusFourierLp (d := d) k₀))) k =
      if (RCLike.I : 𝕜) = 0 then
        (2 : ℂ)⁻¹ * ((if k = k₀ then 1 else 0) + (if k = -k₀ then 1 else 0))
      else if k = k₀ then 1 else 0 := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hI h]
    have hre : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (2 : ℂ)⁻¹ * (z + conj z) := fun z ↦ by
      apply Complex.ext <;> simp; ring
    have hae : (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-k) x •
        (continuumToComplexLp d
          (continuumFromComplexLp 𝕜 d (torusFourierLp (d := d) k₀))) x) =ᵐ[volume]
        fun x ↦ (2 : ℂ)⁻¹ * (UnitAddTorus.mFourier (-k) x * torusFourierLp (d := d) k₀ x +
          UnitAddTorus.mFourier (-k) x * conj (torusFourierLp (d := d) k₀ x)) := by
      filter_upwards [coeFn_continuumToComplexLp
        (continuumFromComplexLp 𝕜 d (torusFourierLp (d := d) k₀)),
        coeFn_continuumFromComplexLp (𝕜 := 𝕜) (torusFourierLp (d := d) k₀)] with x hx1 hx2
      rw [hx1, hx2, continuumToComplex_continuumFromComplex_of_eq hI, hre, smul_eq_mul]
      ring
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hae,
      integral_const_mul, integral_add
        (integrable_mFourier_mul_lp (torusFourierLp (d := d) k₀) k)
        (integrable_mFourier_mul_conj_lp (torusFourierLp (d := d) k₀) k)]
    have h1 : (∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-k) x * torusFourierLp (d := d) k₀ x) =
        if k = k₀ then 1 else 0 := by
      rw [← mFourierCoeff_torusFourierLp k₀ k,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      rfl
    have h2 : (∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-k) x * conj (torusFourierLp (d := d) k₀ x)) =
        if k = -k₀ then 1 else 0 := by
      have h2' : (∫ x : UnitAddTorus (Fin d),
          UnitAddTorus.mFourier (-k) x * conj (torusFourierLp (d := d) k₀ x)) =
          UnitAddTorus.mFourierCoeff (fun x ↦ conj (torusFourierLp (d := d) k₀ x)) k := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; rfl
      rw [h2', mFourierCoeff_conj_lp, mFourierCoeff_torusFourierLp k₀ (-k)]
      by_cases hk : k = -k₀
      · subst hk; simp
      · have hnk : -k ≠ k₀ := fun h ↦ hk (neg_eq_iff_eq_neg.mp h)
        simp [hk, hnk]
    rw [h1, h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI,
      continuumToComplexLp_continuumFromComplexLp_of_ne hI, mFourierCoeff_torusFourierLp k₀ k]

/-- The integral over `UnitAddTorus (Fin d)` of `f : Lp ℂ 2` equals its zero-th Fourier
coefficient. -/
theorem integral_eq_mFourierCoeff_zero {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫ x : UnitAddTorus (Fin d), f x) = UnitAddTorus.mFourierCoeff f 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp [UnitAddTorus.mFourier_zero]

/-- Constant `L²` function on `UnitAddTorus (Fin d)` taking value `c : 𝕜`. -/
def constLp (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (c : 𝕜) :
    Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜
    (ContinuousMap.const (UnitAddTorus (Fin d)) c)

theorem constLp_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (c : 𝕜) :
    constLp 𝕜 d c =
      ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜
        (ContinuousMap.const (UnitAddTorus (Fin d)) c) := by rfl

/-- Almost-everywhere constant evaluation of `constLp 𝕜 d c`. -/
theorem coeFn_constLp {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) (c : 𝕜) :
    (constLp 𝕜 d c : UnitAddTorus (Fin d) → 𝕜) =ᵐ[volume]
      Function.const (UnitAddTorus (Fin d)) c :=
  ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (𝕜 := 𝕜)
    (volume : Measure (UnitAddTorus (Fin d))) (ContinuousMap.const (UnitAddTorus (Fin d)) c)

/-- Scaling the unit constant function `constLp 𝕜 d 1` by `c` yields `constLp 𝕜 d c`. -/
theorem smul_constLp_one {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) (c : 𝕜) :
    c • constLp 𝕜 d 1 = constLp 𝕜 d c := by
  rw [constLp_def, constLp_def, ← map_smul]
  congr 1; ext x; simp

/-- The constant function `1` in `Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))` has norm `1`. -/
theorem norm_constLp_one (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ‖constLp 𝕜 d 1‖ = 1 := by
  have hsq : ‖constLp 𝕜 d 1‖ ^ 2 = 1 ^ 2 := by
    have hin : ⟪constLp 𝕜 d 1, constLp 𝕜 d 1⟫_𝕜 = 1 := by
      rw [MeasureTheory.L2.inner_def]
      calc
        ∫ x : UnitAddTorus (Fin d), ⟪constLp 𝕜 d 1 x, constLp 𝕜 d 1 x⟫_𝕜
            = ∫ _ : UnitAddTorus (Fin d), (1 : 𝕜) := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_constLp d (1 : 𝕜)] with x hx
          rw [hx, Function.const_apply, RCLike.inner_apply, map_one, mul_one]
        _ = 1 := by simp
    rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, hin,
      RCLike.ofReal_pow, RCLike.ofReal_one, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Inner product with `constLp 𝕜 d 1` equals the integral over `UnitAddTorus (Fin d)`. -/
theorem inner_constLp_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (f : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ⟪constLp 𝕜 d 1, f⟫_𝕜 = ∫ x : UnitAddTorus (Fin d), f x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constLp d (1 : 𝕜)] with x hx
  rw [hx, Function.const_apply, RCLike.inner_apply, map_one, mul_one]

/-- Mapping `constLp 𝕜 d c` via `continuumToComplexLp d` produces `continuumToComplex 𝕜 c` times
the zero-th Fourier mode `torusFourierLp 0`. -/
theorem continuumToComplexLp_constLp {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) (c : 𝕜) :
    continuumToComplexLp d (constLp 𝕜 d c) = continuumToComplex 𝕜 c • torusFourierLp 0 := by
  ext1
  filter_upwards [coeFn_continuumToComplexLp (constLp 𝕜 d c), coeFn_constLp d c,
    Lp.coeFn_smul (continuumToComplex 𝕜 c) (torusFourierLp (d := d) 0),
    coeFn_torusFourierLp (d := d) 0] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Function.const_apply, hx3, Pi.smul_apply, smul_eq_mul, hx4,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one]

end Papers.arxiv_2210_05761
