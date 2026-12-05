module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_05865.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Convolution Powers and Fourier Inversion on `ℤ^a × ℤ^b` (`arxiv-2206.05865`, Section 5)

Foundational setup for Section 5 of Randles–Saloff-Coste (`arXiv:2206.05865`),
*On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
operators*:

## Main declarations

- `latToEuclid`: canonical embedding of `ℤ^a × ℤ^b` into `ℝ^a × ℝ^b`.
- `torusBox`, `shiftedTorus`, `shiftedClosedBox`: standard torus `(-π, π]^{a+b}`, shifted torus
  representations `(-π, π]^{a+b} + ξ'`, and closed torus boxes `[-π, π]^{a+b} + ξ₀`.
- `convStep`, `convPower`: discrete convolution and iterated convolution powers `φ^{(n)}`.
- `fourierTransform`, `fourierTransform_periodic`, `fourierTransform_convPower`: discrete Fourier
  transform `φ̂(ξ) = ∑_x φ(x) e^{i x · ξ}`, its `2π`-periodicity, and `((φ^{(n)})^)(ξ) = φ̂(ξ)^n`.
- `integral_exp_prodInner_shiftedTorus`, `integral_exp_prodInner_sub_shiftedTorus`: character
  orthogonality on any shifted torus `shiftedTorus ξ'`.
- `convPower_fourier_inversion_shifted`, `convPower_fourier_inversion`: Fourier inversion for
  convolution powers on `shiftedTorus ξ'` and `torusBox a b`.
- `latSupNorm`: supremum norm `‖f‖_∞ = sup_x |f(x)|` for finitely supported functions on
  `ℤ^a × ℤ^b`.
- `exists_bound_lt_one_on_shiftedClosedBox_diff`: uniform bound `ρ < 1` on
  `shiftedClosedBox ξ₀ \ O` under a unique-maximum hypothesis at `ξ₀`.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`, `\label{sec:ConvPower}`:
  convolution powers, Fourier transform, `\label{eq:ConvolutionFTRepresentation}` (Fourier
  inversion), `\label{thm:LLT}` (torus shift & `ρ < 1` bound off an open neighborhood), and
  `\label{cor:ConvSupNorm}` (supremum norm `‖φ^{(n)}‖_∞`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2206_05865

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

public section

/-! ### Integer lattice embedding and torus boxes -/

section LatticeAndTorus

/-- Canonical embedding of the integer lattice `ℤ^a × ℤ^b` into `ℝ^a × ℝ^b`. -/
noncomputable def latToEuclid {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) :=
  (WithLp.toLp 2 (fun i : Fin a => (x.1 i : ℝ)), WithLp.toLp 2 (fun j : Fin b => (x.2 j : ℝ)))

theorem latToEuclid_def {a b : ℕ} : latToEuclid (a := a) (b := b) = fun x =>
    (WithLp.toLp 2 (fun i : Fin a => (x.1 i : ℝ)),
     WithLp.toLp 2 (fun j : Fin b => (x.2 j : ℝ))) := by rfl

@[simp] theorem latToEuclid_fst {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ)) (i : Fin a) :
    (latToEuclid x).1 i = (x.1 i : ℝ) := by rfl

@[simp] theorem latToEuclid_snd {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ)) (j : Fin b) :
    (latToEuclid x).2 j = (x.2 j : ℝ) := by rfl

@[simp] theorem latToEuclid_zero {a b : ℕ} :
    latToEuclid (0 : (Fin a → ℤ) × (Fin b → ℤ)) = 0 := by ext i <;> simp

@[simp] theorem latToEuclid_add {a b : ℕ} (x y : (Fin a → ℤ) × (Fin b → ℤ)) :
    latToEuclid (x + y) = latToEuclid x + latToEuclid y := by ext i <;> simp

@[simp] theorem latToEuclid_neg {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    latToEuclid (-x) = -latToEuclid x := by ext i <;> simp

@[simp] theorem latToEuclid_sub {a b : ℕ} (x y : (Fin a → ℤ) × (Fin b → ℤ)) :
    latToEuclid (x - y) = latToEuclid x - latToEuclid y := by ext i <;> simp

theorem latToEuclid_injective {a b : ℕ} :
    Function.Injective (latToEuclid (a := a) (b := b)) := by
  intro x y hxy; ext i
  · exact Int.cast_injective (congr_arg (fun p => p.1 i) hxy)
  · exact Int.cast_injective (congr_arg (fun p => p.2 i) hxy)

theorem prodInner_latToEuclid {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ))
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    prodInner (latToEuclid x) ξ =
      (∑ i : Fin a, (x.1 i : ℝ) * ξ.1 i) + ∑ j : Fin b, (x.2 j : ℝ) * ξ.2 j := by
  rw [prodInner_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, latToEuclid_fst, latToEuclid_snd]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem prodInner_latToEuclid_left_add {a b : ℕ} (x y : (Fin a → ℤ) × (Fin b → ℤ))
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    prodInner (latToEuclid (x + y)) ξ =
      prodInner (latToEuclid x) ξ + prodInner (latToEuclid y) ξ := by
  simp only [prodInner_latToEuclid, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add,
    add_mul, Finset.sum_add_distrib]; ring

theorem prodInner_latToEuclid_left_neg {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ))
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    prodInner (latToEuclid (-x)) ξ = -prodInner (latToEuclid x) ξ := by
  simp only [prodInner_latToEuclid, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.cast_neg,
    neg_mul, Finset.sum_neg_distrib]; ring

theorem prodInner_latToEuclid_left_sub {a b : ℕ} (x y : (Fin a → ℤ) × (Fin b → ℤ))
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    prodInner (latToEuclid (x - y)) ξ =
      prodInner (latToEuclid x) ξ - prodInner (latToEuclid y) ξ := by
  rw [sub_eq_add_neg, prodInner_latToEuclid_left_add, prodInner_latToEuclid_left_neg]; ring

theorem prodInner_latToEuclid_right_add {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ))
    (ξ η : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    prodInner (latToEuclid x) (ξ + η) =
      prodInner (latToEuclid x) ξ + prodInner (latToEuclid x) η := by
  simp only [prodInner_latToEuclid, Prod.fst_add, Prod.snd_add, PiLp.add_apply, mul_add,
    Finset.sum_add_distrib]; ring

private lemma continuous_prodInner_latToEuclid {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      prodInner (latToEuclid x) ξ) := by
  simp_rw [prodInner_latToEuclid]; fun_prop

/-- The standard torus box `(-π, π]^{a+b}` in `ℝ^a × ℝ^b`. -/
def torusBox (a b : ℕ) : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
  {ξ | (∀ i : Fin a, ξ.1 i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
       (∀ j : Fin b, ξ.2 j ∈ Set.Ioc (-Real.pi) Real.pi)}

theorem torusBox_def (a b : ℕ) :
    torusBox a b = {ξ | (∀ i : Fin a, ξ.1 i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      (∀ j : Fin b, ξ.2 j ∈ Set.Ioc (-Real.pi) Real.pi)} := by rfl

@[simp] theorem mem_torusBox_iff {a b : ℕ}
    {ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)} :
    ξ ∈ torusBox a b ↔ (∀ i : Fin a, ξ.1 i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      (∀ j : Fin b, ξ.2 j ∈ Set.Ioc (-Real.pi) Real.pi) := by rfl

/-- Shifted representation `(-π, π]^{a+b} + ξ'` of the `(a + b)`-dimensional torus. -/
def shiftedTorus {a b : ℕ} (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
  {ξ | (∀ i : Fin a, ξ.1 i ∈ Set.Ioc (ξ'.1 i - Real.pi) (ξ'.1 i + Real.pi)) ∧
       (∀ j : Fin b, ξ.2 j ∈ Set.Ioc (ξ'.2 j - Real.pi) (ξ'.2 j + Real.pi))}

theorem shiftedTorus_def {a b : ℕ} (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    shiftedTorus ξ' =
      {ξ | (∀ i : Fin a, ξ.1 i ∈ Set.Ioc (ξ'.1 i - Real.pi) (ξ'.1 i + Real.pi)) ∧
           (∀ j : Fin b, ξ.2 j ∈ Set.Ioc (ξ'.2 j - Real.pi) (ξ'.2 j + Real.pi))} := by rfl

@[simp] theorem mem_shiftedTorus_iff {a b : ℕ}
    {ξ' ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)} :
    ξ ∈ shiftedTorus ξ' ↔
      (∀ i : Fin a, ξ.1 i ∈ Set.Ioc (ξ'.1 i - Real.pi) (ξ'.1 i + Real.pi)) ∧
      (∀ j : Fin b, ξ.2 j ∈ Set.Ioc (ξ'.2 j - Real.pi) (ξ'.2 j + Real.pi)) := by rfl

@[simp] theorem shiftedTorus_zero (a b : ℕ) :
    shiftedTorus (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) = torusBox a b := by
  ext ξ; simp

theorem self_mem_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) : ξ' ∈ shiftedTorus ξ' := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩ <;> linarith [Real.pi_pos]

/-- Closed torus box `[-π, π]^{a+b} + ξ₀` centered at `ξ₀`. -/
def shiftedClosedBox {a b : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
  {ξ | (∀ i : Fin a, ξ.1 i ∈ Set.Icc (ξ₀.1 i - Real.pi) (ξ₀.1 i + Real.pi)) ∧
       (∀ j : Fin b, ξ.2 j ∈ Set.Icc (ξ₀.2 j - Real.pi) (ξ₀.2 j + Real.pi))}

theorem shiftedClosedBox_def {a b : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    shiftedClosedBox ξ₀ =
      {ξ | (∀ i : Fin a, ξ.1 i ∈ Set.Icc (ξ₀.1 i - Real.pi) (ξ₀.1 i + Real.pi)) ∧
           (∀ j : Fin b, ξ.2 j ∈ Set.Icc (ξ₀.2 j - Real.pi) (ξ₀.2 j + Real.pi))} := by rfl

@[simp] theorem mem_shiftedClosedBox_iff {a b : ℕ}
    {ξ₀ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)} :
    ξ ∈ shiftedClosedBox ξ₀ ↔
      (∀ i : Fin a, ξ.1 i ∈ Set.Icc (ξ₀.1 i - Real.pi) (ξ₀.1 i + Real.pi)) ∧
      (∀ j : Fin b, ξ.2 j ∈ Set.Icc (ξ₀.2 j - Real.pi) (ξ₀.2 j + Real.pi)) := by rfl

theorem self_mem_shiftedClosedBox {a b : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) : ξ₀ ∈ shiftedClosedBox ξ₀ := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩ <;> linarith [Real.pi_pos]

theorem shiftedTorus_subset_shiftedClosedBox {a b : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    shiftedTorus ξ₀ ⊆ shiftedClosedBox ξ₀ := fun _ hξ =>
  ⟨fun i => Set.Ioc_subset_Icc_self (hξ.1 i), fun j => Set.Ioc_subset_Icc_self (hξ.2 j)⟩

theorem mem_interior_shiftedTorus {a b : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    ξ₀ ∈ interior (shiftedTorus ξ₀) := by
  rw [mem_interior]
  let e₁ := EuclideanSpace.equiv (Fin a) ℝ
  let e₂ := EuclideanSpace.equiv (Fin b) ℝ
  let U₁ := e₁ ⁻¹' Set.pi Set.univ fun i => Set.Ioo (ξ₀.1 i - Real.pi) (ξ₀.1 i + Real.pi)
  let U₂ := e₂ ⁻¹' Set.pi Set.univ fun j => Set.Ioo (ξ₀.2 j - Real.pi) (ξ₀.2 j + Real.pi)
  refine ⟨U₁ ×ˢ U₂, fun ξ ⟨h1, h2⟩ => ⟨fun i => Set.Ioo_subset_Ioc_self (h1 i trivial),
      fun j => Set.Ioo_subset_Ioc_self (h2 j trivial)⟩, ?_, ?_⟩
  · exact ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage e₁.continuous).prod
      ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage e₂.continuous)
  · refine ⟨fun i _ => ⟨?_, ?_⟩, fun j _ => ⟨?_, ?_⟩⟩ <;>
      simp only [e₁, e₂, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] <;>
      linarith [Real.pi_pos]

theorem isCompact_shiftedClosedBox {a b : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    IsCompact (shiftedClosedBox ξ₀) := by
  let e := (EuclideanSpace.equiv (Fin a) ℝ).toHomeomorph.prodCongr
    (EuclideanSpace.equiv (Fin b) ℝ).toHomeomorph
  let K := (Set.pi Set.univ fun i => Set.Icc (ξ₀.1 i - Real.pi) (ξ₀.1 i + Real.pi)) ×ˢ
    (Set.pi Set.univ fun j => Set.Icc (ξ₀.2 j - Real.pi) (ξ₀.2 j + Real.pi))
  have hpre : shiftedClosedBox ξ₀ = e ⁻¹' K := by
    ext ξ; dsimp only [e, K]; rw [Set.mem_preimage, mem_shiftedClosedBox_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i _ => h1 i, fun j _ => h2 j⟩,
      fun ⟨h1, h2⟩ => ⟨fun i => h1 i trivial, fun j => h2 j trivial⟩⟩
  rw [hpre]
  exact e.isCompact_preimage.mpr
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))

private lemma measurableSet_euclidBox_Ioc {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet {η : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n, η i ∈ Set.Ioc (c i - Real.pi) (c i + Real.pi)} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable

private lemma shiftedTorus_eq_prod {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    shiftedTorus ξ' =
      {η : EuclideanSpace ℝ (Fin a) |
        ∀ i : Fin a, η i ∈ Set.Ioc (ξ'.1 i - Real.pi) (ξ'.1 i + Real.pi)} ×ˢ
      {ζ : EuclideanSpace ℝ (Fin b) |
        ∀ j : Fin b, ζ j ∈ Set.Ioc (ξ'.2 j - Real.pi) (ξ'.2 j + Real.pi)} := by ext ξ; rfl

theorem measurableSet_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    MeasurableSet (shiftedTorus ξ') := by
  rw [shiftedTorus_eq_prod]
  exact (measurableSet_euclidBox_Ioc ξ'.1).prod (measurableSet_euclidBox_Ioc ξ'.2)

theorem measurableSet_torusBox (a b : ℕ) : MeasurableSet (torusBox a b) := by
  rw [← shiftedTorus_zero]; exact measurableSet_shiftedTorus 0

private lemma volume_euclidBox_Ioc {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    volume {η : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, η i ∈ Set.Ioc (c i - Real.pi) (c i + Real.pi)} =
      ENNReal.ofReal ((2 * Real.pi) ^ n) := by
  let S_pi := Set.pi Set.univ fun i : Fin n => Set.Ioc (c i - Real.pi) (c i + Real.pi)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (ι := Fin n)
  have hpre : e ⁻¹' {η : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n, η i ∈ Set.Ioc (c i - Real.pi) (c i + Real.pi)} = S_pi := by
    ext u; simp [S_pi, e]
  rw [← he.measure_preimage (measurableSet_euclidBox_Ioc c).nullMeasurableSet, hpre,
    Real.volume_pi_Ioc]
  have hterm : ∀ i : Fin n, ENNReal.ofReal ((c i + Real.pi) - (c i - Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) := fun i => by congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (mul_nonneg zero_le_two Real.pi_pos.le) n).symm

theorem volume_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    volume (shiftedTorus ξ') = ENNReal.ofReal ((2 * Real.pi) ^ (a + b)) := by
  rw [shiftedTorus_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, volume_euclidBox_Ioc,
    volume_euclidBox_Ioc,
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) a), pow_add]

theorem volume_real_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    volume.real (shiftedTorus ξ') = (2 * Real.pi) ^ (a + b) := by
  rw [Measure.real, volume_shiftedTorus,
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)]

theorem volume_torusBox (a b : ℕ) :
    volume (torusBox a b) = ENNReal.ofReal ((2 * Real.pi) ^ (a + b)) := by
  rw [← shiftedTorus_zero]; exact volume_shiftedTorus 0

theorem volume_real_torusBox (a b : ℕ) :
    volume.real (torusBox a b) = (2 * Real.pi) ^ (a + b) := by
  rw [← shiftedTorus_zero]; exact volume_real_shiftedTorus 0

private lemma exists_add_two_pi_mem_Ioc (c t : ℝ) :
    ∃ k : ℤ, t + 2 * Real.pi * (k : ℝ) ∈ Set.Ioc (c - Real.pi) (c + Real.pi) := by
  refine ⟨⌊(c - t) / (2 * Real.pi) + 1 / 2⌋, ?_⟩
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le ((c - t) / (2 * Real.pi) + 1 / 2)) hpi.le
  have h2 := mul_lt_mul_of_pos_left (Int.sub_one_lt_floor ((c - t) / (2 * Real.pi) + 1 / 2)) hpi
  rw [show 2 * Real.pi * ((c - t) / (2 * Real.pi) + 1 / 2) = c - t + Real.pi by
    field_simp [Real.pi_ne_zero]] at h1
  rw [show 2 * Real.pi * ((c - t) / (2 * Real.pi) + 1 / 2 - 1) = c - t - Real.pi by
    field_simp [Real.pi_ne_zero]; ring] at h2
  exact ⟨by linarith, by linarith⟩

theorem exists_add_two_pi_mem_shiftedTorus {a b : ℕ}
    (ξ' ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    ∃ k : (Fin a → ℤ) × (Fin b → ℤ), ξ + (2 * Real.pi) • latToEuclid k ∈ shiftedTorus ξ' := by
  choose k1 hk1 using fun i : Fin a => exists_add_two_pi_mem_Ioc (ξ'.1 i) (ξ.1 i)
  choose k2 hk2 using fun j : Fin b => exists_add_two_pi_mem_Ioc (ξ'.2 j) (ξ.2 j)
  refine ⟨(k1, k2), fun i => ?_, fun j => ?_⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hk1 i
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hk2 j

theorem eq_zero_of_add_two_pi_mem_shiftedClosedBox {a b : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    {k : (Fin a → ℤ) × (Fin b → ℤ)}
    (hk : ξ₀ + (2 * Real.pi) • latToEuclid k ∈ shiftedClosedBox ξ₀) : k = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcomp : ∀ (c : ℝ) (m : ℤ),
      c + 2 * Real.pi * (m : ℝ) ∈ Set.Icc (c - Real.pi) (c + Real.pi) → m = 0 := by
    intro c m ⟨hm1, hm2⟩
    have hgt : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < (m : ℝ))
    have hlt : m < (1 : ℤ) := by exact_mod_cast (by nlinarith : (m : ℝ) < (1 : ℝ))
    omega
  ext i
  · exact hcomp (ξ₀.1 i) (k.1 i)
      (by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hk.1 i)
  · exact hcomp (ξ₀.2 i) (k.2 i)
      (by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hk.2 i)

end LatticeAndTorus

/-! ### Discrete convolution, convolution powers, and Fourier transform -/

section ConvolutionAndFourier

/-- Discrete convolution `(ψ * φ)(x) = ∑_{y} ψ(x - y) φ(y)` of finitely supported functions
on `ℤ^a × ℤ^b`. -/
noncomputable def convStep {a b : ℕ} (ψ φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ :=
  ψ.sum fun u c => φ.sum fun v d => Finsupp.single (u + v) (c * d)

theorem convStep_def {a b : ℕ} (ψ φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    convStep ψ φ = ψ.sum fun u c => φ.sum fun v d => Finsupp.single (u + v) (c * d) := by rfl

theorem convStep_apply {a b : ℕ} (ψ φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    convStep ψ φ x = ∑ y ∈ φ.support, ψ (x - y) * φ y := by
  classical
  rw [convStep_def, Finsupp.sum_apply]
  simp_rw [Finsupp.sum_apply, Finsupp.single_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hmem : x - y ∈ ψ.support
  · rw [Finset.sum_eq_single (x - y)
      (fun u _ hu => ite_eq_right_iff.mpr fun heq => False.elim (hu (eq_sub_of_add_eq heq)))
      (fun hnot => absurd hmem hnot)]; simp
  · rw [Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun heq =>
      False.elim (hmem (by simpa [eq_sub_of_add_eq heq] using hu))]
    simp [Finsupp.notMem_support_iff.mp hmem]

@[simp] theorem convStep_single_left_one {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    convStep (Finsupp.single 0 1) φ = φ := by
  classical
  ext x; rw [convStep_apply]
  by_cases hx : x ∈ φ.support
  · rw [Finset.sum_eq_single x (fun y _ hy => by simp [sub_ne_zero.mpr hy.symm])
      (fun hnot => absurd hx hnot)]; simp
  · rw [Finset.sum_eq_zero fun y hy => by
      simp [show x - y ≠ 0 from fun heq => hx (by rwa [sub_eq_zero.mp heq])]]
    exact (Finsupp.notMem_support_iff.mp hx).symm

/-- Iterated convolution powers `φ^{(n)}` on `ℤ^a × ℤ^b`, with `φ^{(0)} = δ_0`, `φ^{(1)} = φ`,
and `φ^{(n+1)} = φ^{(n)} * φ`. -/
noncomputable def convPower {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    ℕ → (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ
  | 0 => Finsupp.single 0 1
  | n + 1 => convStep (convPower φ n) φ

@[simp] theorem convPower_zero {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    convPower φ 0 = Finsupp.single 0 1 := by rfl

theorem convPower_succ {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) (n : ℕ) :
    convPower φ (n + 1) = convStep (convPower φ n) φ := by rfl

@[simp] theorem convPower_one {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    convPower φ 1 = φ := by rw [convPower_succ, convPower_zero, convStep_single_left_one]

theorem convPower_succ_apply {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (n : ℕ) (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    convPower φ (n + 1) x = ∑ y ∈ φ.support, convPower φ n (x - y) * φ y := by
  rw [convPower_succ, convStep_apply]

/-- The discrete Fourier transform `φ̂(ξ) = ∑_{x ∈ ℤ^a × ℤ^b} φ(x) exp(i * (x · ξ))`. -/
noncomputable def fourierTransform {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) : ℂ :=
  φ.sum fun x c => c * Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ))

theorem fourierTransform_def {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    fourierTransform φ = fun ξ =>
      φ.sum fun x c => c * Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) := by rfl

theorem fourierTransform_apply {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform φ ξ =
      φ.sum fun x c => c * Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) := by rfl

@[simp] theorem fourierTransform_zero {a b : ℕ}
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform (0 : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) ξ = 0 := by
  simp [fourierTransform_apply]

@[simp] theorem fourierTransform_single {a b : ℕ} (x : (Fin a → ℤ) × (Fin b → ℤ)) (c : ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform (Finsupp.single x c) ξ =
      c * Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) := by
  rw [fourierTransform_apply, Finsupp.sum_single_index (zero_mul _)]

theorem fourierTransform_add {a b : ℕ} (ψ φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform (ψ + φ) ξ = fourierTransform ψ ξ + fourierTransform φ ξ := by
  rw [fourierTransform_apply, fourierTransform_apply, fourierTransform_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem fourierTransform_smul {a b : ℕ} (c : ℂ) (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform (c • φ) ξ = c * fourierTransform φ ξ := by
  simp only [fourierTransform_apply, Finsupp.sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_subset (Finsupp.support_smul : (c • φ).support ⊆ φ.support), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun x _ => by ring
  · intro x _ hx
    have h0 : c * φ x = 0 := by simpa [smul_eq_mul] using Finsupp.notMem_support_iff.mp hx
    rw [h0, zero_mul]

theorem continuous_fourierTransform {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) : Continuous (fourierTransform φ) := by
  rw [fourierTransform_def]; simp only [Finsupp.sum, prodInner_latToEuclid]; fun_prop

/-- The Fourier transform `φ̂` is `2π`-periodic in every coordinate. -/
theorem fourierTransform_periodic {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (k : (Fin a → ℤ) × (Fin b → ℤ)) :
    fourierTransform φ (ξ + (2 * Real.pi) • latToEuclid k) = fourierTransform φ ξ := by
  simp only [fourierTransform_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; rw [prodInner_latToEuclid_right_add]
  let m : ℤ := ∑ i : Fin a, x.1 i * k.1 i + ∑ j : Fin b, x.2 j * k.2 j
  have hper : prodInner (latToEuclid x) ((2 * Real.pi) • latToEuclid k) =
      (m : ℝ) * (2 * Real.pi) := by
    rw [prodInner_latToEuclid]
    simp only [m, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
      latToEuclid_fst, latToEuclid_snd, Int.cast_add, Int.cast_sum, Int.cast_mul]
    simp_rw [mul_comm (2 * Real.pi), ← mul_assoc, ← Finset.sum_mul, ← add_mul]
  rw [hper, Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I m, mul_one]

theorem fourierTransform_convStep {a b : ℕ} (ψ φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform (convStep ψ φ) ξ = fourierTransform ψ ξ * fourierTransform φ ξ := by
  rw [fourierTransform_apply, convStep_def,
    Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  have hinner : ∀ u c, (φ.sum fun v d => Finsupp.single (u + v) (c * d)).sum
      (fun x r => r * Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) =
      c * Complex.exp (Complex.I * (prodInner (latToEuclid u) ξ : ℂ)) *
        fourierTransform φ ξ := fun u c => by
    rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      fourierTransform_apply, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    rw [Finsupp.sum_single_index (zero_mul _), prodInner_latToEuclid_left_add,
      Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  simp_rw [hinner]; rw [← Finsupp.sum_mul]; rfl

/-- Fourier transform turns convolution powers into pointwise powers:
`((φ^{(n)})^)(ξ) = φ̂(ξ)^n`. -/
@[simp] theorem fourierTransform_convPower {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) (n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    fourierTransform (convPower φ n) ξ = (fourierTransform φ ξ) ^ n := by
  induction n with
  | zero => simp [convPower_zero]
  | succ n ih => rw [convPower_succ, fourierTransform_convStep, ih, pow_succ]

end ConvolutionAndFourier

/-! ### Orthogonality on shifted tori and Fourier inversion -/

section FourierInversion

private lemma intervalIntegral_exp_mul_int {c : ℝ} {k : ℤ} :
    ∫ t in (c - Real.pi)..(c + Real.pi), Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero]
    rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  · have hne : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ)))) =
        fun t : ℝ => Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ)) := by ext t; ring_nf
    have hexp : (Complex.I * (k : ℂ)) * ((c + Real.pi : ℝ) : ℂ) =
        (Complex.I * (k : ℂ)) * ((c - Real.pi : ℝ) : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hfun, integral_exp_mul_complex hne, hexp, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I k, mul_one, sub_self, zero_div]

private lemma setIntegral_exp_fin_box {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    ∫ η in {η : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, η i ∈ Set.Ioc (c i - Real.pi) (c i + Real.pi)},
      (∏ i : Fin n, Complex.exp (Complex.I * ((k i : ℂ) * (η i : ℂ)))) =
      if k = 0 then (2 * Real.pi : ℂ) ^ n else 0 := by
  let S := {η : EuclideanSpace ℝ (Fin n) |
    ∀ i : Fin n, η i ∈ Set.Ioc (c i - Real.pi) (c i + Real.pi)}
  let S_pi := Set.pi Set.univ fun i : Fin n => Set.Ioc (c i - Real.pi) (c i + Real.pi)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (ι := Fin n)
  have hpre : e ⁻¹' S = S_pi := by ext u; simp [S, S_pi, e]
  have hmap : ∫ η in S, (∏ i : Fin n, Complex.exp (Complex.I * ((k i : ℂ) * (η i : ℂ)))) =
      ∫ u in S_pi, (∏ i : Fin n, Complex.exp (Complex.I * ((k i : ℂ) * (u i : ℂ)))) := by
    have hc := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun η : EuclideanSpace ℝ (Fin n) =>
        ∏ i : Fin n, Complex.exp (Complex.I * ((k i : ℂ) * (η i : ℂ)))) S
    rw [hpre] at hc; simpa [e] using hc.symm
  rw [hmap, show (volume : Measure (Fin n → ℝ)).restrict S_pi = Measure.pi fun i : Fin n =>
      (volume : Measure ℝ).restrict (Set.Ioc (c i - Real.pi) (c i + Real.pi)) from
    Measure.restrict_pi_pi (fun _ => volume) fun i => Set.Ioc (c i - Real.pi) (c i + Real.pi),
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun i (t : ℝ) => Complex.exp (Complex.I * ((k i : ℂ) * (t : ℂ))))]
  have h1d : ∀ i : Fin n, ∫ t in Set.Ioc (c i - Real.pi) (c i + Real.pi),
      Complex.exp (Complex.I * ((k i : ℂ) * (t : ℂ))) =
      if k i = 0 then (2 * Real.pi : ℂ) else 0 := fun i => by
    rw [← intervalIntegral.integral_of_le
      (show c i - Real.pi ≤ c i + Real.pi by linarith [Real.pi_pos])]
    exact intervalIntegral_exp_mul_int
  simp_rw [h1d]
  split_ifs with hk
  · subst hk; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [show k i ≠ 0 from hi])

/-- Character orthogonality on any shifted torus `(-π, π]^{a+b} + ξ'`. -/
theorem integral_exp_prodInner_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    ∫ ξ in shiftedTorus ξ', Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) =
      if x = 0 then (2 * Real.pi : ℂ) ^ (a + b) else 0 := by
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) =
      fun ξ => (∏ i : Fin a, Complex.exp (Complex.I * ((x.1 i : ℂ) * (ξ.1 i : ℂ)))) *
        (∏ j : Fin b, Complex.exp (Complex.I * ((x.2 j : ℂ) * (ξ.2 j : ℂ)))) := by
    ext ξ; rw [prodInner_latToEuclid, Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 1 <;> · push_cast; rw [Finset.mul_sum, Complex.exp_sum]
  rw [shiftedTorus_eq_prod, hfun, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
    (fun η : EuclideanSpace ℝ (Fin a) =>
      ∏ i : Fin a, Complex.exp (Complex.I * ((x.1 i : ℂ) * (η i : ℂ))))
    (fun ζ : EuclideanSpace ℝ (Fin b) =>
      ∏ j : Fin b, Complex.exp (Complex.I * ((x.2 j : ℂ) * (ζ j : ℂ)))) _ _,
    setIntegral_exp_fin_box ξ'.1 x.1, setIntegral_exp_fin_box ξ'.2 x.2]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;> simp [Prod.ext_iff, h1, h2, pow_add]

/-- Orthogonality of characters `e^{i y · ξ}` and `e^{-i x · ξ}` on `shiftedTorus ξ'`. -/
theorem integral_exp_prodInner_sub_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (x y : (Fin a → ℤ) × (Fin b → ℤ)) :
    ∫ ξ in shiftedTorus ξ',
      Complex.exp (Complex.I * (prodInner (latToEuclid y) ξ : ℂ)) *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) =
      if y = x then (2 * Real.pi : ℂ) ^ (a + b) else 0 := by
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (Complex.I * (prodInner (latToEuclid y) ξ : ℂ)) *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) =
      fun ξ => Complex.exp (Complex.I * (prodInner (latToEuclid (y - x)) ξ : ℂ)) := by
    ext ξ; rw [← Complex.exp_add, prodInner_latToEuclid_left_sub, Complex.ofReal_sub]
    congr 1; ring
  rw [hfun, integral_exp_prodInner_shiftedTorus ξ' (y - x)]; simp_rw [sub_eq_zero]

private lemma integrableOn_exp_prodInner_shiftedTorus {a b : ℕ}
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (x y : (Fin a → ℤ) × (Fin b → ℤ)) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (Complex.I * (prodInner (latToEuclid y) ξ : ℂ)) *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) (shiftedTorus ξ') := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (Complex.I * (prodInner (latToEuclid y) ξ : ℂ)) *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_prodInner_latToEuclid y)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_prodInner_latToEuclid x))))
  exact (hcont.continuousOn.integrableOn_compact (isCompact_shiftedClosedBox ξ')).mono_set
    (shiftedTorus_subset_shiftedClosedBox ξ')

/-- Fourier inversion for any finitely supported function on `ℤ^a × ℤ^b` over any shifted
torus `(-π, π]^{a+b} + ξ'`. -/
theorem fourier_inversion_shifted {a b : ℕ} (ψ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    ψ x = ((2 * Real.pi : ℂ) ^ (a + b))⁻¹ *
      ∫ ξ in shiftedTorus ξ',
        fourierTransform ψ ξ * Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) := by
  classical
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      fourierTransform ψ ξ * Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) =
      fun ξ => ∑ y ∈ ψ.support, ψ y *
        (Complex.exp (Complex.I * (prodInner (latToEuclid y) ξ : ℂ)) *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))) := by
    ext ξ; rw [fourierTransform_apply, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrew, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_exp_prodInner_sub_shiftedTorus]
    have hsum : ∑ y ∈ ψ.support, ψ y * (if y = x then (2 * Real.pi : ℂ) ^ (a + b) else 0) =
        ψ x * (2 * Real.pi : ℂ) ^ (a + b) := by
      by_cases hx : x ∈ ψ.support
      · rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]; simp
      · rw [Finset.sum_eq_zero fun y hy => by simp [show y ≠ x from fun h => hx (h ▸ hy)]]
        simp [Finsupp.notMem_support_iff.mp hx]
    have hpow : (2 * Real.pi : ℂ) ^ (a + b) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [hsum, mul_left_comm, inv_mul_cancel₀ hpow, mul_one]
  · intro y _; exact (integrableOn_exp_prodInner_shiftedTorus ξ' x y).const_mul (ψ y)

/-- Fourier inversion for convolution powers `φ^{(n)}` on any shifted torus
`(-π, π]^{a+b} + ξ'`. -/
theorem convPower_fourier_inversion_shifted {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) (n : ℕ)
    (ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    convPower φ n x = ((2 * Real.pi : ℂ) ^ (a + b))⁻¹ *
      ∫ ξ in shiftedTorus ξ',
        (fourierTransform φ ξ) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) := by
  simp_rw [← fourierTransform_convPower]; exact fourier_inversion_shifted (convPower φ n) ξ' x

/-- Fourier inversion for convolution powers `φ^{(n)}` on the standard torus `(-π, π]^{a+b}`. -/
theorem convPower_fourier_inversion {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) (n : ℕ) (x : (Fin a → ℤ) × (Fin b → ℤ)) :
    convPower φ n x = ((2 * Real.pi : ℂ) ^ (a + b))⁻¹ *
      ∫ ξ in torusBox a b,
        (fourierTransform φ ξ) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ)) := by
  rw [← shiftedTorus_zero]; exact convPower_fourier_inversion_shifted φ n 0 x

end FourierInversion

/-! ### Lattice supremum norm and unique-maximum estimate -/

section SupNormAndUniqueMax

/-- The supremum norm `‖f‖_∞ = sup_{x ∈ ℤ^a × ℤ^b} |f(x)|` of a finitely supported function on
`ℤ^a × ℤ^b`. -/
noncomputable def latSupNorm {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) : ℝ :=
  sSup (Set.range fun x => ‖f x‖)

theorem latSupNorm_def {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    latSupNorm f = sSup (Set.range fun x => ‖f x‖) := by rfl

private lemma bddAbove_range_norm_finsupp {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    BddAbove (Set.range fun x => ‖f x‖) := by
  refine ⟨∑ y ∈ f.support, ‖f y‖, ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only
  by_cases hx : x ∈ f.support
  · exact Finset.single_le_sum (fun y _ => norm_nonneg (f y)) hx
  · rw [Finsupp.notMem_support_iff.mp hx, norm_zero]
    exact Finset.sum_nonneg fun y _ => norm_nonneg (f y)

theorem latSupNorm_nonneg {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) : 0 ≤ latSupNorm f := by
  rw [latSupNorm_def]
  exact le_csSup_of_le (bddAbove_range_norm_finsupp f) ⟨0, rfl⟩ (norm_nonneg _)

theorem norm_apply_le_latSupNorm {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (x : (Fin a → ℤ) × (Fin b → ℤ)) : ‖f x‖ ≤ latSupNorm f := by
  rw [latSupNorm_def]; exact le_csSup (bddAbove_range_norm_finsupp f) ⟨x, rfl⟩

theorem latSupNorm_le {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) {C : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C) : latSupNorm f ≤ C := by
  rw [latSupNorm_def]; exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

theorem latSupNorm_le_iff {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) {C : ℝ} :
    latSupNorm f ≤ C ↔ ∀ x, ‖f x‖ ≤ C :=
  ⟨fun h x => (norm_apply_le_latSupNorm f x).trans h, latSupNorm_le f⟩

@[simp] theorem latSupNorm_zero {a b : ℕ} :
    latSupNorm (0 : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) = 0 :=
  le_antisymm (latSupNorm_le 0 (fun _ => by simp)) (latSupNorm_nonneg 0)

@[simp] theorem latSupNorm_eq_zero_iff {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    latSupNorm f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ latSupNorm_zero⟩
  ext x
  exact norm_eq_zero.mp (le_antisymm ((norm_apply_le_latSupNorm f x).trans h.le) (norm_nonneg _))

theorem latSupNorm_pos_iff {a b : ℕ} (f : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ) :
    0 < latSupNorm f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [latSupNorm_nonneg, latSupNorm_eq_zero_iff]

theorem latSupNorm_convPower_pos {a b : ℕ} (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    {ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hξ : fourierTransform φ ξ ≠ 0) (n : ℕ) : 0 < latSupNorm (convPower φ n) := by
  rw [latSupNorm_pos_iff]; intro hzero
  have hft : fourierTransform (convPower φ n) ξ = 0 := by rw [hzero, fourierTransform_zero]
  rw [fourierTransform_convPower] at hft; exact pow_ne_zero n hξ hft

theorem fourierTransform_norm_le_one_of_shiftedTorus {a b : ℕ}
    {φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ}
    {ξ' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hmax : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    ‖fourierTransform φ ξ‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_add_two_pi_mem_shiftedTorus ξ' ξ
  rw [← fourierTransform_periodic φ ξ k]; exact hmax _ hk

theorem fourierTransform_norm_lt_one_on_shiftedClosedBox {a b : ℕ}
    {φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ}
    {ξ' ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hmax : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ ≤ 1)
    (huniq : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hξ : ξ ∈ shiftedClosedBox ξ₀) (hne : ξ ≠ ξ₀) : ‖fourierTransform φ ξ‖ < 1 := by
  refine lt_of_le_of_ne (fourierTransform_norm_le_one_of_shiftedTorus hmax ξ) fun heq => hne ?_
  obtain ⟨k, hk⟩ := exists_add_two_pi_mem_shiftedTorus ξ' ξ
  have heq' : ‖fourierTransform φ (ξ + (2 * Real.pi) • latToEuclid k)‖ = 1 := by
    rwa [fourierTransform_periodic]
  have hshift : ξ + (2 * Real.pi) • latToEuclid k = ξ₀ := huniq _ hk heq'
  have hmem : ξ₀ + (2 * Real.pi) • latToEuclid (-k) ∈ shiftedClosedBox ξ₀ := by
    rwa [show ξ₀ + (2 * Real.pi) • latToEuclid (-k) = ξ by
      rw [← hshift, latToEuclid_neg, smul_neg]; abel]
  have hk' : k = 0 := neg_eq_zero.mp (eq_zero_of_add_two_pi_mem_shiftedClosedBox hmem)
  rwa [hk', latToEuclid_zero, smul_zero, add_zero] at hshift

/-- Unique-maximum estimate: if `|φ̂|` is bounded by `1` on `shiftedTorus ξ'` and equals `1`
there only at `ξ₀`, then on `shiftedClosedBox ξ₀ \ O` (for any open neighborhood `O` of `ξ₀`),
`‖fourierTransform φ ξ‖` is uniformly bounded by some `ρ ∈ (0, 1)`. -/
theorem exists_bound_lt_one_on_shiftedClosedBox_diff {a b : ℕ}
    {φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ}
    {ξ' ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hmax : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ ≤ 1)
    (huniq : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {O : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (hO_open : IsOpen O) (hξ₀O : ξ₀ ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ ξ ∈ shiftedClosedBox ξ₀ \ O, ‖fourierTransform φ ξ‖ ≤ ρ := by
  by_cases hne : (shiftedClosedBox ξ₀ \ O).Nonempty
  · have hcomp : IsCompact (shiftedClosedBox ξ₀ \ O) :=
      (isCompact_shiftedClosedBox ξ₀).diff hO_open
    have hcont : ContinuousOn (fun ξ => ‖fourierTransform φ ξ‖) (shiftedClosedBox ξ₀ \ O) :=
      (continuous_fourierTransform φ).norm.continuousOn
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_max⟩ := hcomp.exists_isMaxOn hne hcont
    have hlt1 : ‖fourierTransform φ ξ₁‖ < 1 :=
      fourierTransform_norm_lt_one_on_shiftedClosedBox hmax huniq hξ₁_mem.1
        (fun h => hξ₁_mem.2 (h ▸ hξ₀O))
    exact ⟨max (1 / 2) ‖fourierTransform φ ξ₁‖, lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) hlt1, fun ξ hξ => (hξ₁_max hξ).trans (le_max_right _ _)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, by norm_num, by norm_num, fun ξ hξ => by rw [hne] at hξ; exact False.elim hξ⟩

/-- Specialization of `exists_bound_lt_one_on_shiftedClosedBox_diff` to `torusBox a b`. -/
theorem exists_bound_lt_one_on_shiftedClosedBox_diff_torusBox {a b : ℕ}
    {φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ}
    {ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hmax : ∀ ξ ∈ torusBox a b, ‖fourierTransform φ ξ‖ ≤ 1)
    (huniq : ∀ ξ ∈ torusBox a b, ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {O : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (hO_open : IsOpen O) (hξ₀O : ξ₀ ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ ξ ∈ shiftedClosedBox ξ₀ \ O, ‖fourierTransform φ ξ‖ ≤ ρ := by
  rw [← shiftedTorus_zero] at hmax huniq
  exact exists_bound_lt_one_on_shiftedClosedBox_diff hmax huniq hO_open hξ₀O

/-- Corollary bounding `‖fourierTransform φ ξ‖ ≤ ρ < 1` on `shiftedTorus ξ₀ \ O`. -/
theorem exists_bound_lt_one_on_shiftedTorus_diff {a b : ℕ}
    {φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ}
    {ξ' ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    (hmax : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ ≤ 1)
    (huniq : ∀ ξ ∈ shiftedTorus ξ', ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {O : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (hO_open : IsOpen O) (hξ₀O : ξ₀ ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ ξ ∈ shiftedTorus ξ₀ \ O, ‖fourierTransform φ ξ‖ ≤ ρ := by
  obtain ⟨ρ, hρ0, hρ1, hbd⟩ :=
    exists_bound_lt_one_on_shiftedClosedBox_diff hmax huniq hO_open hξ₀O
  exact ⟨ρ, hρ0, hρ1, fun ξ hξ => hbd ξ ⟨shiftedTorus_subset_shiftedClosedBox ξ₀ hξ.1, hξ.2⟩⟩

end SupNormAndUniqueMax

end

end Papers.arxiv_2206_05865
