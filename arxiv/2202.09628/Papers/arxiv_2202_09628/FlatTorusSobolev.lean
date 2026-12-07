module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v2,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.BallAnnulusBounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fourier.Kronecker
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Flat 2-Torus Carrier and Fourier Sobolev Space $H^1(\mathbb{T}^2)$ (`arXiv:2202.09628v2`)

Canonical flat 2-torus Riemannian carrier `FlatTorus2` and real Fourier Sobolev Hilbert space
$H^1(\mathbb{T}^2)$ for $-\Delta + 1$, with dense injective $L^2$ embedding and compact $L^q$
embeddings ($1 < q < \infty$), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `flatTorus2Model`, `FlatTorus2`, `flatTorus2ToTorus`, `flatTorus2OfTorus`, `flatTorus2LpEquiv`:
  flat 2-torus manifold model, Riemannian carrier, and measure-preserving $L^q$ transport to
  `UnitAddTorus (Fin 2)`.
- `torusH1Weight`, `torusH1Submodule`, `TorusH1`, `TorusH1.fourierCoeff`, `TorusH1.norm_sq_eq`:
  real Fourier Sobolev Hilbert space $H^1(\mathbb{T}^2)$ for $-\Delta + 1$.
- `torusH1ToL2`, `torusH1ToL2_injective`, `torusH1ToL2_denseRange`, `torusH1ToLq`,
  `torusH1ToLq_ae_eq_toL2`, `torusH1ToLq_compact`: dense injective $L^2$ embedding and compact
  Rellich–Kondrachov $L^q$ embeddings ($1 < q < \infty$).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology UnitAddTorus
open TauCeti.UnitAddTorus (integral_mFourier mFourierCoeff_eq_integral_volume)
open scoped ComplexConjugate ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2202_09628

private abbrev T2 := UnitAddTorus (Fin 2)
private abbrev ℓ2Z2 := lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2
private abbrev torusVol : Measure T2 := volume

/-! ### 1. Canonical flat 2-torus carrier and measure-preserving transport -/

section Carrier

/-- Model with corners for the two-dimensional unit torus $\mathbb{T}^2$. -/
abbrev flatTorus2Model := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)

/-- The canonical two-dimensional flat Riemannian unit torus carrier. -/
abbrev FlatTorus2 := UnitAddTorus.FlatRiemannian 2

private abbrev flatTorusVol : Measure FlatTorus2 :=
  TauCeti.riemannianVolume flatTorus2Model FlatTorus2

/-- Forgetful map from `FlatTorus2` to `UnitAddTorus (Fin 2)`. -/
abbrev flatTorus2ToTorus : FlatTorus2 → UnitAddTorus (Fin 2) := TauCeti.WithMetric.ofWithMetric

/-- Canonical inclusion of `UnitAddTorus (Fin 2)` into `FlatTorus2`. -/
abbrev flatTorus2OfTorus : UnitAddTorus (Fin 2) → FlatTorus2 :=
  TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)

/-- `flatTorus2ToTorus` preserves measure from Riemannian volume to normalized Haar `volume`. -/
theorem measurePreserving_flatTorus2ToTorus :
    MeasurePreserving flatTorus2ToTorus (TauCeti.riemannianVolume flatTorus2Model FlatTorus2)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  UnitAddTorus.measurePreserving_ofWithMetric_flatRiemannian 2

/-- `flatTorus2OfTorus` preserves measure from normalized Haar `volume` to Riemannian volume. -/
theorem measurePreserving_flatTorus2OfTorus :
    MeasurePreserving flatTorus2OfTorus (volume : Measure (UnitAddTorus (Fin 2)))
      (TauCeti.riemannianVolume flatTorus2Model FlatTorus2) := by
  let h := TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)
  have hemb : MeasurableEmbedding flatTorus2OfTorus := by
    simpa only [h, TauCeti.WithMetric.coe_homeomorph_symm] using h.symm.measurableEmbedding
  refine ⟨hemb.measurable, h.measurableEmbedding.map_injective ?_⟩
  rw [Measure.map_map h.measurable hemb.measurable, TauCeti.WithMetric.coe_homeomorph,
    show flatTorus2ToTorus ∘ flatTorus2OfTorus = id from funext fun _ ↦ rfl, Measure.map_id,
    measurePreserving_flatTorus2ToTorus.map_eq]

/-- The Riemannian volume measure on `FlatTorus2` is a probability measure. -/
theorem isProbabilityMeasure_flatTorus2Vol :
    IsProbabilityMeasure (TauCeti.riemannianVolume flatTorus2Model FlatTorus2) where
  measure_univ := by
    rw [← Set.preimage_univ (f := flatTorus2ToTorus),
      measurePreserving_flatTorus2ToTorus.measure_preimage MeasurableSet.univ.nullMeasurableSet,
      measure_univ (μ := torusVol)]

/-- Linear isometric equivalence between $L^q(\mathbb{T}^2, \mathrm{Haar})$ and
$L^q(\mathrm{FlatTorus2}, \mathrm{vol}_g)$ for every $1 \le q \le \infty$. -/
def flatTorus2LpEquiv (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (volume : Measure (UnitAddTorus (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℝ q (TauCeti.riemannianVolume flatTorus2Model FlatTorus2) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_flatTorus2ToTorus
    measurePreserving_flatTorus2OfTorus (ae_of_all _ fun _ ↦ rfl)

/-- Pointwise a.e. transport identity for `flatTorus2LpEquiv`. -/
theorem coeFn_flatTorus2LpEquiv (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp ℝ q (volume : Measure (UnitAddTorus (Fin 2)))) :
    (flatTorus2LpEquiv q g : FlatTorus2 → ℝ) =ᵐ[TauCeti.riemannianVolume flatTorus2Model FlatTorus2]
      fun x ↦ g (flatTorus2ToTorus x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ measurePreserving_flatTorus2ToTorus
    measurePreserving_flatTorus2OfTorus (ae_of_all _ fun _ ↦ rfl) g

/-- Pointwise a.e. inverse transport identity for `(flatTorus2LpEquiv q).symm`. -/
theorem coeFn_flatTorus2LpEquiv_symm (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℝ q (TauCeti.riemannianVolume flatTorus2Model FlatTorus2)) :
    ((flatTorus2LpEquiv q).symm f : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
      fun z ↦ f (flatTorus2OfTorus z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ measurePreserving_flatTorus2ToTorus
    measurePreserving_flatTorus2OfTorus (ae_of_all _ fun _ ↦ rfl) f

/-- Continuity of the forgetful map `flatTorus2ToTorus`. -/
theorem continuous_flatTorus2ToTorus : Continuous flatTorus2ToTorus := by
  simpa only [TauCeti.WithMetric.coe_homeomorph] using
    (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)).continuous

/-- `flatTorus2ToTorus` is a measurable embedding. -/
theorem measurableEmbedding_flatTorus2ToTorus : MeasurableEmbedding flatTorus2ToTorus := by
  simpa only [TauCeti.WithMetric.coe_homeomorph] using
    (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)).measurableEmbedding

end Carrier

/-! ### 2. Real Fourier Sobolev Hilbert space $H^1(\mathbb{T}^2)$ and compact $L^q$ embeddings -/

section SobolevH1

/-- Pointwise unit norm bound for the Fourier character `mFourier k`. -/
theorem norm_mFourier_le_one (k : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) : ‖mFourier k z‖ ≤ 1 :=
  ((mFourier k).norm_coe_le_norm z).trans_eq (mFourier_norm (n := k))

private theorem integrable_mFourier_smul (k : Fin 2 → ℤ) (g : Lp ℂ 2 torusVol) :
    Integrable (fun z : T2 ↦ mFourier k z • g z) volume :=
  ((Lp.memLp g).integrable one_le_two).bdd_smul 1
    (mFourier k).continuous.aestronglyMeasurable (Eventually.of_forall (norm_mFourier_le_one k))

/-- Almost-everywhere congruence of torus Fourier coefficients. -/
theorem mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus (Fin 2) → E} (h : f =ᵐ[volume] g) (k : Fin 2 → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private def lpCastEquiv {μ₁ μ₂ : Measure T2} (h : μ₁ = μ₂) : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := by
  subst h; exact LinearIsometryEquiv.refl ℂ _

private theorem lpCastEquiv_coe {μ₁ μ₂ : Measure T2} (h : μ₁ = μ₂) (g : Lp ℂ 2 μ₁) :
    (lpCastEquiv h g : T2 → ℂ) = g := by subst h; rfl

/-- Unitary Fourier isomorphism $L^2(\mathbb{T}^2, \mathbb{C}) \simeq \ell^2(\mathbb{Z}^2,
\mathbb{C})$ with respect to normalized Haar `volume`. -/
def mFourierReprVol :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastEquiv (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2))).trans
    mFourierBasis.repr

/-- Evaluation of `mFourierReprVol` at a frequency mode `k` gives `mFourierCoeff`. -/
theorem mFourierReprVol_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (k : Fin 2 → ℤ) : mFourierReprVol f k = mFourierCoeff f k := by
  change mFourierBasis.repr (lpCastEquiv _ f) k = _; rw [mFourierBasis_repr, lpCastEquiv_coe]

/-- Spectral eigenvalue $1 + 4\pi^2 \|k\|_2^2$ of $-\Delta + 1$ at mode $k \in \mathbb{Z}^2$. -/
def torusH1Weight (k : Fin 2 → ℤ) : ℝ := 1 + 4 * Real.pi ^ 2 * ∑ i : Fin 2, (k i : ℝ) ^ 2

/-- Definitional characterization of `torusH1Weight`. -/
theorem torusH1Weight_def (k : Fin 2 → ℤ) :
    torusH1Weight k = 1 + 4 * Real.pi ^ 2 * ∑ i : Fin 2, (k i : ℝ) ^ 2 := by rfl

private theorem one_le_torusH1Weight (k : Fin 2 → ℤ) : 1 ≤ torusH1Weight k :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Positivity of the spectral eigenvalue `torusH1Weight k`. -/
theorem torusH1Weight_pos (k : Fin 2 → ℤ) : 0 < torusH1Weight k :=
  lt_of_lt_of_le zero_lt_one (one_le_torusH1Weight k)

/-- Even symmetry `torusH1Weight (-k) = torusH1Weight k`. -/
theorem torusH1Weight_neg (k : Fin 2 → ℤ) : torusH1Weight (-k) = torusH1Weight k := by
  simp [torusH1Weight]

private abbrev h1Sqrt (k : Fin 2 → ℤ) : ℝ := Real.sqrt (torusH1Weight k)

/-- Lower bound $1 \le \sqrt{1 + 4\pi^2\|k\|_2^2}$. -/
theorem one_le_h1Sqrt (k : Fin 2 → ℤ) : 1 ≤ Real.sqrt (torusH1Weight k) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_torusH1Weight k)

/-- Positivity of $\sqrt{1 + 4\pi^2\|k\|_2^2}$. -/
theorem h1Sqrt_pos (k : Fin 2 → ℤ) : 0 < Real.sqrt (torusH1Weight k) :=
  lt_of_lt_of_le zero_lt_one (one_le_h1Sqrt k)

/-- Even symmetry of $\sqrt{1 + 4\pi^2\|k\|_2^2}$. -/
theorem h1Sqrt_neg (k : Fin 2 → ℤ) :
    Real.sqrt (torusH1Weight (-k)) = Real.sqrt (torusH1Weight k) := by
  simp [torusH1Weight_neg]

/-- Square identity $(\sqrt{1 + 4\pi^2\|k\|_2^2})^2 = 1 + 4\pi^2\|k\|_2^2$. -/
theorem h1Sqrt_sq (k : Fin 2 → ℤ) : Real.sqrt (torusH1Weight k) ^ 2 = torusH1Weight k :=
  Real.sq_sqrt (torusH1Weight_pos k).le

/-- Closed real subspace of $\ell^2(\mathbb{Z}^2, \mathbb{C})$ with $a_{-k} = \overline{a_k}$,
representing $a_k = \sqrt{1 + 4\pi^2\|k\|_2^2}\,\hat{u}(k)$ for real $u \in H^1(\mathbb{T}^2)$. -/
def torusH1Submodule : Submodule ℝ (lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) where
  carrier := { a | ∀ k : Fin 2 → ℤ, a (-k) = star (a k) }
  add_mem' ha hb k := by simp [ha k, hb k]
  zero_mem' k := by simp
  smul_mem' r a ha k := by simp [ha k]

/-- Membership characterization for `torusH1Submodule`. -/
theorem mem_torusH1Submodule_iff (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    a ∈ torusH1Submodule ↔ ∀ k : Fin 2 → ℤ, a (-k) = star (a k) := by exact Iff.rfl

/-- Real Fourier Sobolev Hilbert space $H^1(\mathbb{T}^2)$ for $-\Delta + 1$. -/
abbrev TorusH1 : Type := torusH1Submodule

private def lpEvalCLM (k : Fin 2 → ℤ) : ℓ2Z2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun a : ℓ2Z2 ↦ a k
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun (_ : ℝ) _ ↦ rfl } : ℓ2Z2 →ₗ[ℝ] ℂ)
    1 fun a ↦ by rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero a k

private theorem lpEvalCLM_apply (k : Fin 2 → ℤ) (a : ℓ2Z2) : lpEvalCLM k a = a k := rfl

/-- `torusH1Submodule` is closed in `lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`. -/
theorem isClosed_torusH1Submodule :
    IsClosed (torusH1Submodule : Set (lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2)) := by
  rw [show (torusH1Submodule : Set ℓ2Z2) = ⋂ k : Fin 2 → ℤ, { a | lpEvalCLM (-k) a =
      star (lpEvalCLM k a) } by ext a; simp [torusH1Submodule, lpEvalCLM_apply]]
  exact isClosed_iInter fun k ↦
    isClosed_eq (lpEvalCLM (-k)).continuous (continuous_star.comp (lpEvalCLM k).continuous)

/-- Completeness of `TorusH1`. -/
scoped instance instCompleteSpaceTorusH1 : CompleteSpace TorusH1 :=
  isClosed_torusH1Submodule.completeSpace_coe

/-- The $k$-th Fourier coefficient $\hat{u}(k) = (1 + 4\pi^2\|k\|_2^2)^{-1/2} a_k$ of `u`. -/
def TorusH1.fourierCoeff (u : TorusH1) (k : Fin 2 → ℤ) : ℂ :=
  ((Real.sqrt (torusH1Weight k))⁻¹ : ℝ) • u.1 k

/-- Definitional characterization of `TorusH1.fourierCoeff`. -/
theorem TorusH1.fourierCoeff_def (u : TorusH1) (k : Fin 2 → ℤ) :
    u.fourierCoeff k = ((Real.sqrt (torusH1Weight k))⁻¹ : ℝ) • u.1 k := by rfl

/-- Conjugate symmetry $\hat{u}(-k) = \overline{\hat{u}(k)}$ for `u : TorusH1`. -/
theorem TorusH1.fourierCoeff_neg (u : TorusH1) (k : Fin 2 → ℤ) :
    u.fourierCoeff (-k) = star (u.fourierCoeff k) := by
  simp [TorusH1.fourierCoeff, torusH1Weight_neg, u.2 k]

private theorem norm_sq_ℓ2_eq_tsum (a : ℓ2Z2) : ‖a‖ ^ 2 = ∑' k : Fin 2 → ℤ, ‖a k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun k ↦ real_inner_self_eq_norm_sq (a k)

private theorem summable_norm_sq_ℓ2 (a : ℓ2Z2) : Summable fun k : Fin 2 → ℤ ↦ ‖a k‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 a.2

/-- Norm-squared formula $\|u\|_{H^1}^2 = \sum_{k \in \mathbb{Z}^2} (1 + 4\pi^2\|k\|_2^2)
|\hat{u}(k)|^2$. -/
theorem TorusH1.norm_sq_eq (u : TorusH1) :
    ‖u‖ ^ 2 = ∑' k : Fin 2 → ℤ, torusH1Weight k * ‖u.fourierCoeff k‖ ^ 2 := by
  rw [show ‖u‖ ^ 2 = ‖u.1‖ ^ 2 from rfl, norm_sq_ℓ2_eq_tsum]; refine tsum_congr fun k ↦ ?_
  rw [TorusH1.fourierCoeff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (h1Sqrt_pos k).le),
    mul_pow, inv_pow, h1Sqrt_sq]; field_simp [(torusH1Weight_pos k).ne']

/-- Bounded real-diagonal multiplier operator on $\ell^2(\mathbb{Z}^2, \mathbb{C})$. -/
def lpRealDiagCLM (m : (Fin 2 → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := by
  have hbd (a : ℓ2Z2) (k : Fin 2 → ℤ) : ‖m k • a k‖ ^ 2 ≤ C ^ 2 * ‖a k‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm k) 2) (sq_nonneg _)
  let L : ℓ2Z2 →ₗ[ℝ] ℓ2Z2 :=
    { toFun := fun a ↦ ⟨fun k ↦ m k • a k, (memℓp_gen_iff (by norm_num : (0 : ℝ) <
        (2 : ℝ≥0∞).toReal)).2 <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun k ↦ by simpa [ENNReal.toReal_ofNat] using hbd a k)
          ((summable_norm_sq_ℓ2 a).mul_left (C ^ 2))⟩
      map_add' := fun a b ↦ by ext k; exact smul_add (m k) (a k) (b k)
      map_smul' := fun r a ↦ by ext k; exact smul_comm (m k) r (a k) }
  refine L.mkContinuous C fun a ↦ le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg a))
  rw [mul_pow, norm_sq_ℓ2_eq_tsum, norm_sq_ℓ2_eq_tsum, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (hbd a) (summable_norm_sq_ℓ2 (L a))
    ((summable_norm_sq_ℓ2 a).mul_left (C ^ 2))

/-- Pointwise coordinate evaluation of `lpRealDiagCLM`. -/
@[simp] theorem lpRealDiagCLM_apply (m : (Fin 2 → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, |m k| ≤ C) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (k : Fin 2 → ℤ) :
    lpRealDiagCLM m C hC hm a k = m k • a k := by rfl

/-- Bounded Fourier-coefficient map `TorusH1 →L[ℝ] ℓ²(ℤ², ℂ)` dividing by
$\sqrt{1 + 4\pi^2\|k\|^2}$. -/
def torusH1Toℓ2 : TorusH1 →L[ℝ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpRealDiagCLM (fun k ↦ (h1Sqrt k)⁻¹) 1 zero_le_one fun k ↦ by
    rw [abs_of_pos (inv_pos.2 (h1Sqrt_pos k))]; exact inv_le_one_of_one_le₀ (one_le_h1Sqrt k)).comp
    torusH1Submodule.subtypeL

/-- Pointwise coordinate evaluation of `torusH1Toℓ2`. -/
@[simp] theorem torusH1Toℓ2_apply (u : TorusH1) (k : Fin 2 → ℤ) :
    torusH1Toℓ2 u k = ((Real.sqrt (torusH1Weight k))⁻¹ : ℝ) • u.1 k := by rfl

private def torusH1ToL2C : TorusH1 →L[ℝ] Lp ℂ 2 torusVol :=
  (mFourierReprVol.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    torusH1Toℓ2

/-- Continuous embedding of `TorusH1` into $L^2(\mathbb{T}^2, \mathrm{Haar})$. -/
def torusH1ToL2Torus : TorusH1 →L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  (Complex.reCLM.compLpL 2 torusVol).comp torusH1ToL2C

/-- Left inverse property of real-part projection on `Complex.ofReal` in $L^2(\mathbb{T}^2)$. -/
theorem re_compLp_ofReal (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2)))) :
    Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2))) g) = g := Lp.ext <| by
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLpL 2 torusVol g),
    Complex.ofRealCLM.coeFn_compLp g] with z hz1 hz2
  change (Complex.reCLM.compLp _) z = g z; rw [hz1]
  change Complex.reCLM ((Complex.ofRealCLM.compLp g) z) = g z; rw [hz2]; simp

private theorem ofReal_torusH1ToL2Torus (u : TorusH1) :
    Complex.ofRealCLM.compLpL 2 torusVol (torusH1ToL2Torus u) = torusH1ToL2C u := by
  set g := torusH1ToL2C u
  have hconj : Complex.conjCLE.toContinuousLinearMap.compLpL 2 torusVol g = g := by
    apply mFourierReprVol.injective; ext k
    simp_rw [mFourierReprVol_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have h1 : ∫ z : T2, mFourier (-k) z •
        (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume g) z =
        star (∫ z : T2, mFourier k z • g z) := by
      change _ = Complex.conjCLE.toContinuousLinearMap (∫ z : T2, mFourier k z • g z)
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_mFourier_smul k g)]
      exact integral_congr_ae <| (Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g).mono
        fun z hz ↦ by
          change mFourier (-k) z • (Complex.conjCLE.toContinuousLinearMap.compLp g) z = _
          rw [hz]; simp [mFourier_neg, smul_eq_mul]
    have hsymm (n : Fin 2 → ℤ) : mFourierCoeff (g : T2 → ℂ) n = torusH1Toℓ2 u n := by
      rw [← mFourierReprVol_apply]; exact congrArg (· n) (mFourierReprVol.apply_symm_apply _)
    rw [h1, show (∫ z : T2, mFourier k z • g z) = mFourierCoeff g (-k) by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg],
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hsymm, hsymm]
    change star (u.fourierCoeff (-k)) = u.fourierCoeff k; rw [u.fourierCoeff_neg k, star_star]
  have h4 : (Complex.conjCLE.toContinuousLinearMap.compLp g : T2 → ℂ) =ᵐ[volume] g := by
    change (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume g : _) =ᵐ[volume] g; rw [hconj]
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
    Complex.reCLM.coeFn_compLp g, Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g, h4]
    with z hz1 hz2 hz3 hz4
  change (Complex.ofRealCLM.compLp (Complex.reCLM.compLp g)) z = g z; rw [hz1, hz2]
  have him : (g z).im = 0 := by
    have := congrArg Complex.im (show star (g z) = g z by simpa using hz3.symm.trans hz4)
    simp at this; linarith
  exact Complex.ext (by simp) (by simp [him])

/-- Fourier representation of `Complex.ofReal` composed with `torusH1ToL2Torus`. -/
theorem mFourierReprVol_ofReal_torusH1ToL2Torus (u : TorusH1) :
    mFourierReprVol (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
      (torusH1ToL2Torus u)) = torusH1Toℓ2 u := by
  rw [ofReal_torusH1ToL2Torus]; exact mFourierReprVol.apply_symm_apply _

private theorem inner_lp_real_eq_re_inner_complex (a b : ℓ2Z2) : ⟪a, b⟫_ℝ = (⟪a, b⟫_ℂ).re := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) a b)]
  exact tsum_congr fun k ↦ by simp [Complex.inner, RCLike.inner_apply]

/-- Continuous embedding of `TorusH1` into `Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model
FlatTorus2)`. -/
def torusH1ToL2 : TorusH1 →L[ℝ] Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2) :=
  (flatTorus2LpEquiv 2).toContinuousLinearEquiv.toContinuousLinearMap.comp torusH1ToL2Torus

/-- Factorization of `torusH1ToL2` through `flatTorus2LpEquiv 2` and `torusH1ToL2Torus`. -/
theorem torusH1ToL2_apply (u : TorusH1) :
    torusH1ToL2 u = flatTorus2LpEquiv 2 (torusH1ToL2Torus u) := by rfl

/-- Injectivity of `torusH1ToL2`. -/
theorem torusH1ToL2_injective : Function.Injective torusH1ToL2 := fun u v huv ↦ by
  have h3 : torusH1Toℓ2 u = torusH1Toℓ2 v := mFourierReprVol.symm.injective <| by
    have heq : torusH1ToL2Torus u = torusH1ToL2Torus v :=
      (flatTorus2LpEquiv 2).injective (by simpa [torusH1ToL2_apply] using huv)
    change torusH1ToL2C u = torusH1ToL2C v
    rw [← ofReal_torusH1ToL2Torus u, ← ofReal_torusH1ToL2Torus v, heq]
  ext k; exact smul_right_injective ℂ (inv_ne_zero (h1Sqrt_pos k).ne') (congrArg (· k) h3)

/-- Hermitian symmetry of Fourier coefficients for real-valued $L^2(\mathbb{T}^2)$ functions. -/
theorem fourierCoeff_ofReal_neg (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (k : Fin 2 → ℤ) :
    mFourierReprVol (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2))) f)
        (-k) =
      star (mFourierReprVol (Complex.ofRealCLM.compLpL 2
        (volume : Measure (UnitAddTorus (Fin 2))) f) k) := by
  set fC := Complex.ofRealCLM.compLpL 2 torusVol f
  simp_rw [mFourierReprVol_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  change _ = Complex.conjCLE.toContinuousLinearMap (∫ z : T2, mFourier (-k) z • fC z)
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_mFourier_smul (-k) fC)]
  refine integral_congr_ae <| (Complex.ofRealCLM.coeFn_compLp f).mono fun z hz ↦ ?_
  change mFourier (- -k) z • (Complex.ofRealCLM.compLp f) z =
    star (mFourier (-k) z • (Complex.ofRealCLM.compLp f) z)
  rw [neg_neg, hz, show mFourier (-k) z = star (mFourier k z) by rw [mFourier_neg]; rfl]
  simp [smul_eq_mul]

/-- Plancherel identity for the $L^2(\mathrm{FlatTorus2})$ inner product against
`torusH1ToL2 u`. -/
theorem inner_torusH1ToL2_left (u : TorusH1)
    (w : Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2)) :
    ⟪torusH1ToL2 u, w⟫_ℝ = ⟪torusH1Toℓ2 u, mFourierReprVol
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
        ((flatTorus2LpEquiv 2).symm w))⟫_ℝ := by
  set f := torusH1ToL2Torus u; set g := (flatTorus2LpEquiv 2).symm w
  have h1 : ⟪torusH1ToL2 u, w⟫_ℝ = ⟪f, g⟫_ℝ := by
    simpa [torusH1ToL2, f, g] using
      ((flatTorus2LpEquiv 2).symm.inner_map_map (torusH1ToL2 u) w).symm
  have h2 : ⟪f, g⟫_ℝ = (⟪Complex.ofRealCLM.compLpL 2 torusVol f,
      Complex.ofRealCLM.compLpL 2 torusVol g⟫_ℂ).re := by
    rw [L2.inner_def, L2.inner_def, show (∫ a : T2, ⟪(Complex.ofRealCLM.compLpL 2 volume f) a,
        (Complex.ofRealCLM.compLpL 2 volume g) a⟫_ℂ).re = ∫ a : T2,
        (⟪(Complex.ofRealCLM.compLpL 2 volume f) a,
          (Complex.ofRealCLM.compLpL 2 volume g) a⟫_ℂ).re by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (L2.integrable_inner
        (Complex.ofRealCLM.compLpL 2 volume f) (Complex.ofRealCLM.compLpL 2 volume g))).symm]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g]
      with z hfz hgz
    change ⟪(f : T2 → ℝ) z, (g : T2 → ℝ) z⟫_ℝ =
      (⟪(Complex.ofRealCLM.compLp f) z, (Complex.ofRealCLM.compLp g) z⟫_ℂ).re
    rw [hfz, hgz]; simp [RCLike.inner_apply]
  rw [h1, h2, ofReal_torusH1ToL2Torus, inner_lp_real_eq_re_inner_complex]; congr 1
  rw [← mFourierReprVol.inner_map_map (torusH1ToL2C u) (Complex.ofRealCLM.compLpL 2 torusVol g)]
  congr 1; exact mFourierReprVol.apply_symm_apply _

/-- Conjugate-symmetric mode pair $c e_k + \overline{c} e_{-k}$ in `TorusH1`. -/
def torusH1Pair (k : Fin 2 → ℤ) (c : ℂ) : TorusH1 :=
  ⟨lp.single 2 k c + lp.single 2 (-k) (star c), fun n ↦ by
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
    have h1 : (-n = k) ↔ n = -k := ⟨fun h ↦ by rw [← neg_neg n, h], fun h ↦ by rw [h, neg_neg]⟩
    rw [star_add, if_congr h1 rfl rfl, if_congr neg_inj rfl rfl, add_comm]
    congr 1 <;> [by_cases h : n = k <;> simp [h]; by_cases h : n = -k <;> simp [h]]⟩

/-- Pointwise Fourier coordinate formula for `torusH1Pair`. -/
theorem torusH1Pair_coe_apply (k : Fin 2 → ℤ) (c : ℂ) (n : Fin 2 → ℤ) :
    (torusH1Pair k c).1 n = (if n = k then c else 0) + (if n = -k then star c else 0) := by
  simp [torusH1Pair, lp.single_apply, Pi.single_apply]

/-- Orthogonality to the range of `torusH1ToL2` forces a function in $L^2(\mathrm{FlatTorus2})$
to vanish. -/
theorem eq_zero_of_forall_inner_torusH1ToL2_eq_zero
    {w : Lp ℝ 2 (TauCeti.riemannianVolume flatTorus2Model FlatTorus2)}
    (hw_orth : ∀ u : TorusH1, ⟪torusH1ToL2 u, w⟫_ℝ = 0) : w = 0 := by
  set g := (flatTorus2LpEquiv 2).symm w; set gC := Complex.ofRealCLM.compLpL 2 torusVol g
  set b := mFourierReprVol gC
  have hb_zero (k : Fin 2 → ℤ) : b k = 0 := by
    let u := torusH1Pair k (h1Sqrt k • b k)
    have hu_orth := hw_orth u; rw [inner_torusH1ToL2_left] at hu_orth
    have hterm : torusH1Toℓ2 u = lp.single 2 k (b k) + lp.single 2 (-k) (star (b k)) := by
      ext n; change ((h1Sqrt n)⁻¹ : ℝ) • u.1 n = _
      simp only [u, torusH1Pair, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
        smul_add]; congr 1 <;> split_ifs with h
      · subst h; rw [smul_smul, inv_mul_cancel₀ (h1Sqrt_pos n).ne', one_smul]
      · simp
      · subst h; dsimp only [h1Sqrt]; rw [h1Sqrt_neg, star_smul, star_trivial, smul_smul,
          inv_mul_cancel₀ (h1Sqrt_pos k).ne', one_smul]
      · simp
    rw [hterm, inner_add_left, inner_lp_real_eq_re_inner_complex,
      inner_lp_real_eq_re_inner_complex, lp.inner_single_left, lp.inner_single_left] at hu_orth
    change (⟪b k, b k⟫_ℂ).re + (⟪star (b k), b (-k)⟫_ℂ).re = 0 at hu_orth
    rw [fourierCoeff_ofReal_neg g k] at hu_orth
    simp only [RCLike.inner_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at hu_orth
    exact Complex.ext (by simp; nlinarith [sq_nonneg (b k).re, sq_nonneg (b k).im])
      (by simp; nlinarith [sq_nonneg (b k).re, sq_nonneg (b k).im])
  have hgC : gC = 0 := mFourierReprVol.injective (by rw [map_zero]; ext k; exact hb_zero k)
  exact (flatTorus2LpEquiv 2).symm.injective <| by
    rw [map_zero]; exact (re_compLp_ofReal g).symm.trans (by
      rw [show Complex.ofRealCLM.compLpL 2 torusVol g = gC from rfl, hgC, map_zero])

/-- Density of `torusH1ToL2` in $L^2(\mathrm{FlatTorus2}, \mathrm{vol}_g)$. -/
theorem torusH1ToL2_denseRange : DenseRange torusH1ToL2 := by
  change Dense (LinearMap.range torusH1ToL2.toLinearMap : Set (Lp ℝ 2 flatTorusVol))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  exact fun _ hw ↦ eq_zero_of_forall_inner_torusH1ToL2_eq_zero fun u ↦
    (Submodule.mem_orthogonal _ _).1 hw _ ⟨u, rfl⟩

/-! #### Riesz–Thorin Hausdorff–Young synthesis and compact $H^1 \hookrightarrow L^q$ embeddings -/

private theorem eLpNorm_count_eq_ofReal {p : ℝ} (hp : 0 < p) {f : (Fin 2 → ℤ) → ℂ}
    (hf : Summable fun k : Fin 2 → ℤ ↦ ‖f k‖ ^ p) :
    eLpNorm f (ENNReal.ofReal p) Measure.count =
      ENNReal.ofReal ((∑' k : Fin 2 → ℤ, ‖f k‖ ^ p) ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp)
    ENNReal.ofReal_ne_top (measurable_of_countable _).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, lintegral_count,
    show (∑' k, ‖f k‖ₑ ^ p) = ENNReal.ofReal (∑' k, ‖f k‖ ^ p) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hf]
      exact tsum_congr fun k ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le],
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by positivity)]

private theorem eLpNorm_count_two_eq {f : (Fin 2 → ℤ) → ℂ} (hf : Memℓp f 2) :
    eLpNorm f 2 Measure.count = ENNReal.ofReal ((∑' k : Fin 2 → ℤ, ‖f k‖ ^ 2) ^ (1 / (2 : ℝ))) := by
  simpa [ENNReal.ofReal_ofNat] using eLpNorm_count_eq_ofReal zero_lt_two (by
    simpa [ENNReal.toReal_ofNat] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 hf)

private theorem memℓp_two_of_countLp (f : Lp ℂ 2 (Measure.count : Measure (Fin 2 → ℤ))) :
    Memℓp (f : (Fin 2 → ℤ) → ℂ) 2 := by
  have hlt := Lp.eLpNorm_lt_top f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, one_div, lintegral_count] at hlt
  have htsum_lt : (∑' k : Fin 2 → ℤ, ‖f k‖ₑ ^ (2 : ℝ)) < ∞ := by
    by_contra htop; push Not at htop
    rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ∞ hlt
  exact memℓp_gen <| (ENNReal.summable_toReal htsum_lt.ne).congr fun k ↦ by
    simp only [ENNReal.toReal_ofNat, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

private theorem eLpNorm_mFourierReprVol_symm_le {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : 2 ≤ q)
    (a : ℓ2Z2) (hap : MemLp (a : (Fin 2 → ℤ) → ℂ) p Measure.count) :
    eLpNorm (mFourierReprVol.symm a) q torusVol ≤
      eLpNorm (a : (Fin 2 → ℤ) → ℂ) p Measure.count := by
  let toℓ2 : Lp ℂ 2 (Measure.count : Measure (Fin 2 → ℤ)) →ₗᵢ[ℂ] ℓ2Z2 :=
    { toFun := fun f ↦ ⟨(f : (Fin 2 → ℤ) → ℂ), memℓp_two_of_countLp f⟩
      map_add' := fun f g ↦ by ext k; exact (Measure.ae_count_iff.1 (Lp.coeFn_add f g)) k
      map_smul' := fun c f ↦ by ext k; exact (Measure.ae_count_iff.1 (Lp.coeFn_smul c f)) k
      norm_map' := fun f ↦ by
        let b : ℓ2Z2 := ⟨(f : (Fin 2 → ℤ) → ℂ), memℓp_two_of_countLp f⟩; change ‖b‖ = ‖f‖
        rw [Lp.norm_def, eLpNorm_count_two_eq b.2, ENNReal.toReal_ofReal (by positivity)]
        simpa [b, ENNReal.toReal_ofNat] using
          lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) b }
  let invF : Lp ℂ 2 (Measure.count : Measure (Fin 2 → ℤ)) →L[ℂ] Lp ℂ 2 torusVol :=
    mFourierReprVol.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      toℓ2.toContinuousLinearMap
  have hnorm : ‖invF‖ ≤ (1 : ℝ≥0) := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [NNReal.coe_one, one_mul]; change ‖mFourierReprVol.symm (toℓ2 f)‖ ≤ ‖f‖
    rw [mFourierReprVol.symm.norm_map, toℓ2.norm_map]
  have htop (f : Lp ℂ 2 (Measure.count : Measure (Fin 2 → ℤ))) (hf : Integrable f Measure.count) :
      eLpNorm (invF f) ∞ torusVol ≤ (1 : ℝ≥0) * eLpNorm f 1 Measure.count := by
    rw [ENNReal.coe_one, one_mul]
    have hsum_norm : Summable fun k : Fin 2 → ℤ ↦ ‖f k‖ :=
      (ENNReal.summable_toReal (by simpa [hasFiniteIntegral_iff_eNorm, lintegral_count] using hf.2 :
        ∑' k : Fin 2 → ℤ, ‖f k‖ₑ < ∞).ne).congr fun k ↦ by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    have hsum_C : Summable fun k : Fin 2 → ℤ ↦ f k • mFourier k :=
      Summable.of_norm <| by simpa [norm_smul, mFourier_norm] using hsum_norm
    set F : C(T2, ℂ) := ∑' k : Fin 2 → ℤ, f k • mFourier k
    have hF_eval (z : T2) : F z = ∑' k : Fin 2 → ℤ, f k • mFourier k z :=
      ((hsum_C.hasSum.map (ContinuousMap.evalCLM ℂ z)
        (ContinuousMap.evalCLM ℂ z).continuous).tsum_eq).symm
    have hF_Lp : invF f = ContinuousMap.toLp 2 torusVol ℂ F := by
      apply mFourierReprVol.injective; ext k
      rw [show mFourierReprVol (invF f) k = f k by
            change mFourierReprVol (mFourierReprVol.symm (toℓ2 f)) k = f k
            rw [mFourierReprVol.apply_symm_apply]; rfl,
        mFourierReprVol_apply, mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp torusVol F) k,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp_rw [show ∀ z : T2, mFourier (-k) z • F z =
          ∑' n : Fin 2 → ℤ, mFourier (-k) z • (f n • mFourier n z) from fun z ↦
        (((hsum_C.hasSum.map (ContinuousMap.evalCLM ℂ z)
          (ContinuousMap.evalCLM ℂ z).continuous).const_smul (mFourier (-k) z)).tsum_eq).symm]
      rw [← integral_tsum_of_summable_integral_norm
        (fun n ↦ (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun n ↦ (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const ‖f n‖) (ae_of_all _ fun z ↦ by
              change ‖mFourier (-k) z • (f n • mFourier n z)‖ ≤ ‖f n‖; rw [norm_smul, norm_smul]
              exact (mul_le_mul (norm_mFourier_le_one (-k) z) (mul_le_mul_of_nonneg_left
                (norm_mFourier_le_one n z) (norm_nonneg _)) (by positivity) zero_le_one).trans_eq
                (by ring))).trans_eq (by simp [probReal_univ])) hsum_norm)]
      simp_rw [show ∀ n : Fin 2 → ℤ, ∫ z : T2, mFourier (-k) z • (f n • mFourier n z) =
          if n = k then f k else 0 from fun n ↦ by
        rw [show (fun z : T2 ↦ mFourier (-k) z • (f n • mFourier n z)) =
            fun z ↦ f n * mFourier (-k + n) z from funext fun z ↦ by
              rw [mFourier_add]; simp [smul_eq_mul]; ring,
          integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
        have h1 : (-k + n = 0) ↔ n = k := ⟨fun h ↦ funext fun i ↦ by
          have hi := congrFun h i; simp at hi; omega, fun h ↦ by simp [h]⟩
        rw [if_congr h1 rfl rfl]; split_ifs with hnk <;> [subst hnk; skip] <;> simp]; simp
    rw [hF_Lp, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine (eLpNormEssSup_le_of_ae_bound (C := ∑' k : Fin 2 → ℤ, ‖f k‖) ?_).trans_eq ?_
    · filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) torusVol F] with z hz
      change ‖(ContinuousMap.toLp 2 torusVol ℂ F : T2 → ℂ) z‖ ≤ _; rw [hz, hF_eval z]
      refine tsum_of_norm_bounded hsum_norm.hasSum fun k ↦ ?_; rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (norm_mFourier_le_one k z) (norm_nonneg _)).trans_eq
        (mul_one _)
    · rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, lintegral_count,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_norm]
      exact tsum_congr fun k ↦ ofReal_norm (f k)
  have ha2 : MemLp (a : (Fin 2 → ℤ) → ℂ) 2 Measure.count := by
    rw [memLp_iff, eLpNorm_count_two_eq a.2]; exact ENNReal.ofReal_lt_top
  set f := ha2.toLp (a : (Fin 2 → ℤ) → ℂ)
  have hT : invF f = mFourierReprVol.symm a := by
    change mFourierReprVol.symm (toℓ2 f) = mFourierReprVol.symm a
    congr 1; ext k; exact (Measure.ae_count_iff.1 ha2.coeFn_toLp) k
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm invF htop hnorm hq f
    (hap.ae_eq ha2.coeFn_toLp.symm)
  rwa [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul, hT,
    eLpNorm_congr_ae ha2.coeFn_toLp] at hRT

/-- Summability of $(1 + 4\pi^2\|k\|_2^2)^{-\alpha}$ over $k \in \mathbb{Z}^2$ for $\alpha > 1$. -/
theorem summable_torusH1Weight_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable fun k : Fin 2 → ℤ ↦ torusH1Weight k ^ (-α) := by
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (torusH1Weight_pos k).le _) (fun k ↦ ?_)
    ((TauCeti.summable_pi_int_norm_rpow (d := Fin 2) (-2 * α) (by simp; linarith)).add
      (summable_of_ne_finset_zero (s := {0}) (f := fun k : Fin 2 → ℤ ↦ if k = 0 then (1 : ℝ) else 0)
        fun k hk ↦ by simp only [Finset.mem_singleton] at hk; simp [hk]))
  change torusH1Weight k ^ (-α) ≤ ‖k‖ ^ (-2 * α) + if k = 0 then 1 else 0
  rcases eq_or_ne k 0 with rfl | hk
  · simp [torusH1Weight, Real.zero_rpow (by linarith : -(2 * α) ≠ 0)]
  · have hnorm_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hki : ‖k‖ ^ 2 ≤ ∑ i : Fin 2, (k i : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg k) ((pi_norm_le_iff_of_nonneg (by positivity)).2
        fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _] :
          ‖k‖ ≤ max ‖k 0‖ ‖k 1‖) 2
      rw [Fin.sum_univ_two]; rcases le_total ‖k 0‖ ‖k 1‖ with hle | hle
      · rw [max_eq_right hle, ← Int.norm_cast_real (k 1), Real.norm_eq_abs, sq_abs] at hsq
        linarith [sq_nonneg (k 0 : ℝ)]
      · rw [max_eq_left hle, ← Int.norm_cast_real (k 0), Real.norm_eq_abs, sq_abs] at hsq
        linarith [sq_nonneg (k 1 : ℝ)]
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hw_ge : ‖k‖ ^ 2 ≤ torusH1Weight k := by
      rw [torusH1Weight_def]
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (k i : ℝ)]
    simp only [hk, ite_false, add_zero]
    exact (by
      rw [Real.rpow_neg (torusH1Weight_pos k).le, Real.rpow_neg (sq_nonneg _),
        inv_le_inv₀ (Real.rpow_pos_of_pos (torusH1Weight_pos k) _)
          (Real.rpow_pos_of_pos (sq_pos_of_pos hnorm_pos) _)]
      exact Real.rpow_le_rpow (sq_nonneg _) hw_ge (by linarith) :
        torusH1Weight k ^ (-α) ≤ (‖k‖ ^ 2) ^ (-α)).trans_eq
      (by rw [← Real.rpow_natCast ‖k‖ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; push_cast; ring)

/-- Integer lattice cube $[-N, N]^2 \subset \mathbb{Z}^2$. -/
def intBox (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Cofinality of `intBox` in `Finset (Fin 2 → ℤ)`. -/
theorem tendsto_intBox_atTop : Tendsto intBox atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s; by_cases hs : s.Nonempty
  · let b : (Fin 2 → ℤ) → ℕ := fun k ↦ max (k 0).natAbs (k 1).natAbs
    refine ⟨s.sup b, fun N hMN k hk ↦ ?_⟩
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
    have hbi : (k i).natAbs ≤ b k := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hkN : (k i).natAbs ≤ N := hbi.trans ((Finset.le_sup (f := b) hk).trans hMN)
    exact abs_le.1 (by have := Int.natCast_natAbs (k i); omega)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs]; exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩

private abbrev sobolevExpR (q : ℝ≥0∞) : ℝ := max 3 q.toReal
private abbrev sobolevExpP (q : ℝ≥0∞) : ℝ := sobolevExpR q / (sobolevExpR q - 1)

private theorem sobolevExp_bounds (q : ℝ≥0∞) :
    2 < sobolevExpR q ∧ 1 < sobolevExpP q ∧ sobolevExpP q < 2 := by
  have hr2 : 2 < sobolevExpR q :=
    lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left 3 q.toReal)
  exact ⟨hr2, by rw [sobolevExpP, one_lt_div (by linarith)]; linarith,
    by rw [sobolevExpP, div_lt_iff₀ (by linarith)]; linarith⟩

private def tailSobolevConst (q : ℝ≥0∞) (S : Finset (Fin 2 → ℤ)) : ℝ :=
  let p := sobolevExpP q
  (∑' k : Fin 2 → ℤ, if k ∈ S then 0 else torusH1Weight k ^ (-(p / (2 - p)))) ^ ((2 - p) / (2 * p))

private theorem tailSobolevConst_nonneg (q : ℝ≥0∞) (S : Finset (Fin 2 → ℤ)) :
    0 ≤ tailSobolevConst q S := Real.rpow_nonneg (tsum_nonneg fun k ↦ by
  split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (torusH1Weight_pos k).le _]) _

private theorem memLp_and_eLpNorm_torusH1_tail {q : ℝ≥0∞} (hq_top : q ≠ ∞)
    (S : Finset (Fin 2 → ℤ)) (u : TorusH1) (hS : ∀ k ∈ S, u.1 k = 0) :
    MemLp (torusH1ToL2Torus u : T2 → ℝ) q torusVol ∧
      eLpNorm (torusH1ToL2Torus u : T2 → ℝ) q torusVol ≤
        ENNReal.ofReal (tailSobolevConst q S * ‖u‖) := by
  obtain ⟨hr2, hp1, hp2⟩ := sobolevExp_bounds q
  set r := sobolevExpR q; set p := sobolevExpP q; have hp0 : 0 < p := by linarith
  have _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal r) :=
    ENNReal.holderConjugate_iff.2 (Real.holderConjugate_iff.2 ⟨hp1, by
      dsimp only [p, sobolevExpP]
      field_simp [(by linarith : r - 1 ≠ 0)]; ring⟩).inv_add_inv_ennreal
  set s : ℝ := 2 / p; set s' : ℝ := 2 / (2 - p)
  have hconj_s : s'.HolderConjugate s := Real.holderConjugate_iff.2
    ⟨by dsimp only [s']; rw [one_lt_div (by linarith)]; linarith,
      by dsimp only [s, s']; field_simp [(by linarith : 2 - p ≠ 0)]; ring⟩
  let wS (k : Fin 2 → ℤ) : ℝ := if k ∈ S then 0 else torusH1Weight k ^ (-(p / (2 - p)))
  have hwS_nn (k : Fin 2 → ℤ) : 0 ≤ wS k := by
    dsimp only [wS]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (torusH1Weight_pos k).le _]
  have hw_pt (k : Fin 2 → ℤ) : (if k ∈ S then (0 : ℝ) else h1Sqrt k ^ (-p)) ^ s' = wS k := by
    dsimp only [wS]; by_cases hk : k ∈ S
    · simp [hk, Real.zero_rpow (by positivity : s' ≠ 0)]
    · simp only [hk, ite_false]; dsimp only [h1Sqrt]
      rw [← Real.rpow_mul (h1Sqrt_pos k).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (torusH1Weight_pos k).le]; congr 1; dsimp only [s']
      field_simp [(by linarith : 2 - p ≠ 0)]
  have hsum_w : Summable fun k : Fin 2 → ℤ ↦ (if k ∈ S then (0 : ℝ) else h1Sqrt k ^ (-p)) ^ s' := by
    simp_rw [hw_pt]
    exact Summable.of_nonneg_of_le hwS_nn (fun k ↦ by
      dsimp only [wS]; split_ifs
      · exact Real.rpow_nonneg (torusH1Weight_pos k).le _
      · exact le_rfl) (summable_torusH1Weight_rpow_neg (by rw [one_lt_div (by linarith)]; linarith))
  have hholder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj_s
    (f := fun k : Fin 2 → ℤ ↦ if k ∈ S then (0 : ℝ) else h1Sqrt k ^ (-p))
    (g := fun k : Fin 2 → ℤ ↦ ‖u.1 k‖ ^ p)
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (h1Sqrt_pos k).le _])
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_w
    ((summable_norm_sq_ℓ2 u.1).congr fun k ↦ by
      rw [← Real.rpow_mul (norm_nonneg _),
        show p * s = 2 by dsimp only [s]; field_simp [hp0.ne'], Real.rpow_two])
  have hterm_eq (k : Fin 2 → ℤ) : ‖if k ∈ S then (0 : ℂ) else u.fourierCoeff k‖ ^ p =
      (if k ∈ S then (0 : ℝ) else h1Sqrt k ^ (-p)) * ‖u.1 k‖ ^ p := by
    by_cases hk : k ∈ S
    · simp [hk, Real.zero_rpow hp0.ne']
    · simp only [hk, ite_false, TorusH1.fourierCoeff_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (h1Sqrt_pos k).le)]
      rw [Real.mul_rpow (inv_nonneg.2 (h1Sqrt_pos k).le) (norm_nonneg _),
        Real.inv_rpow (h1Sqrt_pos k).le, Real.rpow_neg (h1Sqrt_pos k).le]
  have htsum_le : (∑' k : Fin 2 → ℤ, ‖if k ∈ S then (0 : ℂ) else u.fourierCoeff k‖ ^ p) ≤
      (∑' k : Fin 2 → ℤ, wS k) ^ ((2 - p) / 2) * ‖u‖ ^ p := by
    have h1 := hholder.2; simp_rw [← hterm_eq, hw_pt] at h1
    have hu_eq : (∑' k : Fin 2 → ℤ, (‖(u.1 : (Fin 2 → ℤ) → ℂ) k‖ ^ p) ^ s) ^ (1 / s) = ‖u‖ ^ p := by
      rw [show (∑' k : Fin 2 → ℤ, (‖(u.1 : (Fin 2 → ℤ) → ℂ) k‖ ^ p) ^ s) = ‖u‖ ^ 2 by
            rw [show ‖u‖ ^ 2 = ‖u.1‖ ^ 2 from rfl, norm_sq_ℓ2_eq_tsum]
            exact tsum_congr fun k ↦ by
              rw [← Real.rpow_mul (norm_nonneg _),
                show p * s = 2 by dsimp only [s]; field_simp [hp0.ne'], Real.rpow_two],
        show 1 / s = p / 2 by dsimp only [s]; field_simp, ← Real.rpow_natCast ‖u‖ 2,
        ← Real.rpow_mul (norm_nonneg u)]; congr 1; ring
    exact h1.trans_eq (congrArg₂ (· * ·) (by dsimp only [s']; field_simp) hu_eq)
  have hel := eLpNorm_count_eq_ofReal hp0 (hholder.1.congr fun k ↦ (hterm_eq k).symm)
  have hbound_p : eLpNorm (fun k : Fin 2 → ℤ ↦ if k ∈ S then (0 : ℂ) else u.fourierCoeff k)
      (ENNReal.ofReal p) Measure.count ≤ ENNReal.ofReal (tailSobolevConst q S * ‖u‖) := by
    rw [hel]; refine ENNReal.ofReal_le_ofReal ?_
    have hw_nn : 0 ≤ ∑' k : Fin 2 → ℤ, wS k := tsum_nonneg hwS_nn
    exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum_le
      (by positivity)).trans_eq (by
        rw [Real.mul_rpow (Real.rpow_nonneg hw_nn _) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hw_nn, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
          Real.rpow_one]; dsimp only [tailSobolevConst, wS]; congr 2; ring)
  have hseq_eq : (torusH1Toℓ2 u : (Fin 2 → ℤ) → ℂ) =
      fun k : Fin 2 → ℤ ↦ if k ∈ S then (0 : ℂ) else u.fourierCoeff k := funext fun k ↦ by
    change ((h1Sqrt k)⁻¹ : ℝ) • u.1 k = _
    by_cases hk : k ∈ S <;> simp [hk, TorusH1.fourierCoeff_def, hS k]
  have hHY := eLpNorm_mFourierReprVol_symm_le (p := ENNReal.ofReal p) (q := ENNReal.ofReal r)
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hr2.le)
    (torusH1Toℓ2 u) (by rw [hseq_eq, memLp_iff, hel]; exact ENNReal.ofReal_lt_top)
  rw [hseq_eq] at hHY
  have hre_le : eLpNorm (torusH1ToL2Torus u : T2 → ℝ) (ENNReal.ofReal r) volume ≤
      eLpNorm (torusH1ToL2C u : T2 → ℂ) (ENNReal.ofReal r) volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) <|
      (Complex.reCLM.coeFn_compLp (torusH1ToL2C u)).mono fun z hz ↦ by
        change ‖(Complex.reCLM.compLp (torusH1ToL2C u)) z‖ ≤ ‖(torusH1ToL2C u) z‖
        rw [hz, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have hqr : q ≤ ENNReal.ofReal r := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hq_top]
    exact ENNReal.ofReal_le_ofReal (le_max_right 3 q.toReal)
  have htot := (eLpNorm_le_eLpNorm_of_exponent_le hqr).trans (hre_le.trans (hHY.trans hbound_p))
  exact ⟨by rw [memLp_iff]; exact htot.trans_lt ENNReal.ofReal_lt_top, htot⟩

private def torusH1ToLqTorus (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ∞) :
    TorusH1 →L[ℝ] Lp ℝ q torusVol :=
  let hmem (u : TorusH1) : MemLp (torusH1ToL2Torus u : T2 → ℝ) q torusVol :=
    (memLp_and_eLpNorm_torusH1_tail hq_top ∅ u (by simp)).1
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (torusH1ToL2Torus u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(hmem (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp,
          (map_add torusH1ToL2Torus u v ▸ Lp.coeFn_add (torusH1ToL2Torus u) (torusH1ToL2Torus v))]
          with _ hz1 hz2 hzu hzv hz_add
        rw [hz1, hz_add, hz2, Pi.add_apply, Pi.add_apply, hzu, hzv]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp _),
          (hmem u).coeFn_toLp,
          (map_smul torusH1ToL2Torus c u ▸ Lp.coeFn_smul c (torusH1ToL2Torus u))]
          with _ hz1 hz2 hzu hz_smul
        change ((hmem (c • u)).toLp _) _ = ((RingHom.id ℝ c) • (hmem u).toLp _) _
        rw [RingHom.id_apply, hz1, hz_smul, hz2, Pi.smul_apply, Pi.smul_apply, hzu] }
    (tailSobolevConst q ∅) fun u ↦ by
      change ‖(hmem u).toLp (torusH1ToL2Torus u)‖ ≤ tailSobolevConst q ∅ * ‖u‖
      rw [Lp.norm_def, eLpNorm_congr_ae (hmem u).coeFn_toLp]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (tailSobolevConst_nonneg q ∅) (norm_nonneg u))
        (memLp_and_eLpNorm_torusH1_tail hq_top ∅ u (by simp)).2

/-- Continuous Sobolev embedding of `TorusH1` into `Lp ℝ q (TauCeti.riemannianVolume
flatTorus2Model FlatTorus2)` for all $1 < q < \infty$. -/
def torusH1ToLq (q : ℝ≥0∞) [Fact (1 ≤ q)] (_hq : 1 < q) (hq_top : q ≠ ∞) :
    TorusH1 →L[ℝ] Lp ℝ q (TauCeti.riemannianVolume flatTorus2Model FlatTorus2) :=
  (flatTorus2LpEquiv q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (torusH1ToLqTorus q hq_top)

/-- Almost-everywhere compatibility between `torusH1ToLq` and `torusH1ToL2`. -/
theorem torusH1ToLq_ae_eq_toL2 (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (u : TorusH1) :
    (torusH1ToLq q hq hq_top u : FlatTorus2 → ℝ) =ᵐ[TauCeti.riemannianVolume flatTorus2Model
        FlatTorus2] (torusH1ToL2 u : FlatTorus2 → ℝ) :=
  (coeFn_flatTorus2LpEquiv q _).trans
    ((measurePreserving_flatTorus2ToTorus.quasiMeasurePreserving.ae_eq_comp
      (memLp_and_eLpNorm_torusH1_tail hq_top ∅ u (by simp)).1.coeFn_toLp).trans
      (coeFn_flatTorus2LpEquiv 2 _).symm)

/-- Compactness of `torusH1ToLq q hq hq_top` for all $1 < q < \infty$. -/
theorem torusH1ToLq_compact (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsCompactOperator (torusH1ToLq q hq hq_top) := by
  let T := torusH1ToLq q hq hq_top
  let trunc (N : ℕ) : TorusH1 →L[ℝ] TorusH1 :=
    (lpRealDiagCLM (fun k ↦ if k ∈ intBox N then 1 else 0) 1 zero_le_one
      (fun k ↦ by split_ifs <;> simp)).comp torusH1Submodule.subtypeL |>.codRestrict
        torusH1Submodule fun u k ↦ by
          have hneg : -k ∈ intBox N ↔ k ∈ intBox N := by
            simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
            exact forall_congr' fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩,
              fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
          change (if -k ∈ intBox N then (1 : ℝ) else 0) • u.1 (-k) =
            star ((if k ∈ intBox N then (1 : ℝ) else 0) • u.1 k)
          by_cases hk : k ∈ intBox N <;> [simp [hneg.2 hk, hk, u.2 k]; simp [mt hneg.1 hk, hk]]
  have hcomp_trunc (N : ℕ) : IsCompactOperator (trunc N) := by
    let res : TorusH1 →L[ℝ] (intBox N → ℂ) :=
      ContinuousLinearMap.pi fun k : intBox N ↦ (lpEvalCLM k.1).comp torusH1Submodule.subtypeL
    let extMap : (intBox N → ℂ) →L[ℝ] ℓ2Z2 := ∑ k ∈ (Finset.univ : Finset (intBox N)),
      (lp.singleContinuousLinearMap ℝ (fun _ : Fin 2 → ℤ ↦ ℂ) 2 k.1).comp
        (ContinuousLinearMap.proj (R := ℝ) k)
    have heq : (fun u : TorusH1 ↦ (trunc N u).1) = extMap ∘ res := by
      funext u; ext m
      simp only [Function.comp_apply, extMap, sum_apply, lp.coeFn_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
      change (if m ∈ intBox N then (1 : ℝ) else 0) • u.1 m = _
      simp_rw [show ∀ c : intBox N, ContinuousLinearMap.proj (R := ℝ) c (res u) = u.1 c.1 from
        fun c ↦ by simp [res, lpEvalCLM_apply]]
      by_cases hm : m ∈ intBox N
      · simp only [hm, ite_true, one_smul]; rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [lp.single_apply]
        · intro b _ hbm; simp [lp.single_apply, show m ≠ b.1 from fun h ↦ hbm (Subtype.ext h.symm)]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · simp only [hm, ite_false, zero_smul]
        exact (Finset.sum_eq_zero fun b _ ↦ by
          simp [lp.single_apply, show m ≠ b.1 from fun h ↦ hm (h ▸ b.2)]).symm
    have hcod := ((isCompactOperator_of_locallyCompactSpace_dom res).clm_comp extMap).codRestrict
      (V := torusH1Submodule) (fun u ↦ by rw [← heq]; exact (trunc N u).2) isClosed_torusH1Submodule
    convert hcod using 1; funext u; ext m; exact congrArg (fun a : ℓ2Z2 ↦ a m) (congrFun heq u)
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N ↦ T.comp (trunc N)) ?_
    (Eventually.of_forall fun N ↦ (hcomp_trunc N).clm_comp T)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, hp1, hp2⟩ := sobolevExp_bounds q
  set p := sobolevExpP q; have hexp_pos : 0 < (2 - p) / (2 * p) := by positivity
  let f : (Fin 2 → ℤ) → ℝ := fun k ↦ torusH1Weight k ^ (-(p / (2 - p)))
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ Real.rpow_nonneg (torusH1Weight_pos k).le _
  have hf_sum : Summable f :=
    summable_torusH1Weight_rpow_neg (by rw [one_lt_div (by linarith)]; linarith)
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' k : Fin 2 → ℤ, if k ∈ intBox N then 0 else f k)
      atTop (𝓝 0) := by
    have htend := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      ((ENNReal.tendsto_tsum_compl_atTop_zero (by
        rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]; exact ENNReal.ofReal_ne_top)).comp
        tendsto_intBox_atTop)
    rw [ENNReal.toReal_zero] at htend; refine htend.congr fun N ↦ ?_
    have hite : Summable fun k : Fin 2 → ℤ ↦ if k ∈ intBox N then 0 else f k :=
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact le_rfl; exact hf_nn k])
        (fun k ↦ by split_ifs <;> [exact hf_nn k; exact le_rfl]) hf_sum
    dsimp only [Function.comp_apply]
    rw [show (∑' b : { x // x ∉ intBox N }, ENNReal.ofReal (f b)) =
          ENNReal.ofReal (∑' k : Fin 2 → ℤ, if k ∈ intBox N then 0 else f k) by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> [exact le_rfl; exact hf_nn k])
            hite, show (∑' b : { x // x ∉ intBox N }, ENNReal.ofReal (f b)) =
            ∑' b : ((intBox N : Set (Fin 2 → ℤ))ᶜ : Set (Fin 2 → ℤ)), ENNReal.ofReal (f b) from rfl,
          tsum_subtype (s := (intBox N : Set (Fin 2 → ℤ))ᶜ) (fun k ↦ ENNReal.ofReal (f k))]
        exact tsum_congr fun k ↦ by by_cases hk : k ∈ intBox N <;> simp [Set.indicator, hk],
      ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact hf_nn k])]
  have htend_rpow : Tendsto (fun N : ℕ ↦ tailSobolevConst q (intBox N)) atTop (𝓝 0) := by
    have hcomp := ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).comp htend_tail
    rwa [Real.zero_rpow hexp_pos.ne'] at hcomp
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend_rpow (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩; rw [dist_eq_norm]
  have hcN_lt : tailSobolevConst q (intBox N) < ε / 2 := by
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tailSobolevConst_nonneg q (intBox N))] at h
  have hop : ‖T.comp (trunc N) - T‖ ≤ tailSobolevConst q (intBox N) :=
    ContinuousLinearMap.opNorm_le_bound _ (tailSobolevConst_nonneg q (intBox N)) fun u ↦ by
      have hae : (torusH1ToLqTorus q hq_top (u - trunc N u) : T2 → ℝ) =ᵐ[torusVol]
          torusH1ToL2Torus (u - trunc N u) :=
        (memLp_and_eLpNorm_torusH1_tail hq_top ∅ (u - trunc N u) (by simp)).1.coeFn_toLp
      rw [show (T.comp (trunc N) - T) u = -T (u - trunc N u) by simp [map_sub], norm_neg,
        show ‖T (u - trunc N u)‖ = ‖torusH1ToLqTorus q hq_top (u - trunc N u)‖ from
          (flatTorus2LpEquiv q).norm_map _, Lp.norm_def, eLpNorm_congr_ae hae]
      have hvanish : ∀ k ∈ intBox N, (u - trunc N u).1 k = 0 := fun k hk ↦ by
        change u.1 k - (if k ∈ intBox N then (1 : ℝ) else 0) • u.1 k = 0; simp [hk]
      have hnorm_proj : ‖u - trunc N u‖ ≤ ‖u‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg u)
        change ‖u.1 - (trunc N u).1‖ ^ 2 ≤ ‖u.1‖ ^ 2; rw [norm_sq_ℓ2_eq_tsum, norm_sq_ℓ2_eq_tsum]
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          (summable_norm_sq_ℓ2 (u.1 - (trunc N u).1)) (summable_norm_sq_ℓ2 u.1)
        change ‖u.1 k - (if k ∈ intBox N then (1 : ℝ) else 0) • u.1 k‖ ^ 2 ≤ ‖u.1 k‖ ^ 2
        by_cases hk : k ∈ intBox N <;> simp [hk]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (tailSobolevConst_nonneg q (intBox N)) (norm_nonneg u))
        ((memLp_and_eLpNorm_torusH1_tail hq_top (intBox N) (u - trunc N u) hvanish).2.trans
          (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hnorm_proj (tailSobolevConst_nonneg q (intBox N)))))
  linarith

end SobolevH1

end Papers.arxiv_2202_09628
