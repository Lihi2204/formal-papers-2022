module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinod Patidar, Gurpreet Kaur, "A novel
   conservative chaos driven dynamic DNA coding for image encryption", arXiv:2207.05475,
   https://arxiv.org/abs/2207.05475, DOI: https://doi.org/10.3389/fams.2022.1100839. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.BitVec
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 2D Conservative Chaotic Standard Map (Section 2.2)

Formalizes Section 2.2 of Patidar and Kaur, *"A novel conservative chaos driven dynamic DNA coding
for image encryption"* (`arXiv:2207.05475`, `paper.md:120-139`), including:

1. The lifted Chirikov standard map $T_K(X, Y) = (X + K \sin Y, X + K \sin Y + Y)$ on
   $\mathbb{R}^2$, its explicit global inverse, Fréchet derivative, unit Jacobian determinant,
   symplecticity ($DT_K \in \mathrm{Sp}_2(\mathbb{R})$), and preservation of 2D Lebesgue measure.
2. Its canonical descent to the 2-torus $\mathbb{T}^2 = \mathrm{AddCircle}(2\pi)^2$, proved to be
   an explicit bijection preserving the product Haar measure.
3. The modular $[0, 2\pi)^2$ iteration formulas (`paper.md:125-126`), DOTP byte quantization
   (`paper.md:162-163`), and 8-region equal-area phase-space partitioning (`paper.md:137-138`)
   for generating pseudo-random rule sequences in `Fin 8`.

## Main definitions

* `Papers.arxiv_2207_05475.standardMapLift`, `standardMapLiftEquiv`: lifted map on $\mathbb{R}^2$.
* `Papers.arxiv_2207_05475.standardMapJacobian`, `standardMapJacobianSymp`: Jacobian matrix.
* `Papers.arxiv_2207_05475.standardMapTorus`, `standardMapTorusEquiv`: induced map on
  $\mathrm{AddCircle}(2\pi) \times \mathrm{AddCircle}(2\pi)$.
* `Papers.arxiv_2207_05475.modTwoPi`, `standardMapMod`: modular $[0, 2\pi)^2$ standard map.
* `Papers.arxiv_2207_05475.quantizeToByte`: byte quantization
  $\lfloor (x / 2\pi) \cdot 256 \rfloor$.
* `Papers.arxiv_2207_05475.EqualAreaPartition`, `gridPartition`, `prngSequence`: 8-region
  equal-area phase-space partition and pseudo-random sequence generator.

## Main results

* `Papers.arxiv_2207_05475.hasFDerivAt_standardMapLift`: exact Fréchet derivative of $T_K$.
* `Papers.arxiv_2207_05475.det_standardMapJacobian`: $\det(DT_K(X, Y)) = 1$ everywhere.
* `Papers.arxiv_2207_05475.standardMapJacobianSymp_mem_symplecticGroup`:
  $DT_K \in \mathrm{Sp}_2(\mathbb{R})$.
* `Papers.arxiv_2207_05475.measurePreserving_standardMapLift`:
  $T_K$ preserves 2D Lebesgue measure.
* `Papers.arxiv_2207_05475.measurePreserving_standardMapTorus`: torus standard map preserves
  product Haar measure on $\mathrm{AddCircle}(2\pi)^2$.
* `Papers.arxiv_2207_05475.toPhaseTorus_standardMapMod_iterate`: modular $[0, 2\pi)^2$ iterates
  agree modulo $2\pi$ with torus iterates for all $n \in \mathbb{N}$.
* `Papers.arxiv_2207_05475.quantizeToByte_toNat_eq`: quantization on $[0, 2\pi)$ stays within
  $\{0, \dots, 255\}$ with no modular wraparound.
-/

public section

namespace Papers.arxiv_2207_05475

open MeasureTheory Set

/-! ### General shear measure-preservation lemmas -/

private lemma measurePreserving_shear_fst {G H : Type*}
    [MeasurableSpace G] [MeasurableSpace H] [AddGroup G] [MeasurableAdd₂ G]
    (μ : Measure G) (ν : Measure H) [SFinite μ] [SFinite ν] [Measure.IsAddRightInvariant μ]
    {f : H → G} (hf : Measurable f) :
    MeasurePreserving (fun p : G × H ↦ (p.1 + f p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable (fun p : G × H ↦ (p.1 + f p.2, p.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  congr 1 with y
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun p : G × H ↦ (p.1 + f p.2, p.2)) ⁻¹' s) =
      (fun x ↦ x + f y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_add_right μ (f y)).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

private lemma measurePreserving_shear_snd {G H : Type*}
    [MeasurableSpace G] [MeasurableSpace H] [AddGroup H] [MeasurableAdd₂ H]
    (μ : Measure G) (ν : Measure H) [SFinite μ] [SFinite ν] [Measure.IsAddRightInvariant ν]
    {f : G → H} (hf : Measurable f) :
    MeasurePreserving (fun p : G × H ↦ (p.1, p.2 + f p.1)) (μ.prod ν) (μ.prod ν) := by
  have h1 := measurePreserving_shear_fst ν μ hf
  have hcomp := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp
    (h1.comp (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  exact hcomp

/-! ### Lifted 2D conservative chaotic standard map on `ℝ × ℝ` -/

/-- Lifted 2D conservative chaotic standard map on `ℝ × ℝ` (`paper.md:125-126`):
$T_K(X, Y) = (X + K \sin Y, X + K \sin Y + Y)$. -/
noncomputable def standardMapLift (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + K * Real.sin p.2, p.1 + K * Real.sin p.2 + p.2)

/-- Explicit inverse of the lifted 2D conservative chaotic standard map on `ℝ × ℝ`:
$T_K^{-1}(X', Y') = (X' - K \sin(Y' - X'), Y' - X')$. -/
noncomputable def standardMapLiftInv (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - K * Real.sin (p.2 - p.1), p.2 - p.1)

/-- `standardMapLiftInv K` is a left inverse of `standardMapLift K`. -/
@[simp]
theorem standardMapLiftInv_standardMapLift (K : ℝ) (p : ℝ × ℝ) :
    standardMapLiftInv K (standardMapLift K p) = p := by
  rcases p with ⟨x, y⟩
  simp only [standardMapLift, standardMapLiftInv, Prod.mk.injEq]
  constructor <;> ring_nf

/-- `standardMapLiftInv K` is a right inverse of `standardMapLift K`. -/
@[simp]
theorem standardMapLift_standardMapLiftInv (K : ℝ) (p : ℝ × ℝ) :
    standardMapLift K (standardMapLiftInv K p) = p := by
  rcases p with ⟨x, y⟩
  simp only [standardMapLift, standardMapLiftInv, Prod.mk.injEq]
  constructor <;> ring_nf

/-- Global bijection induced by the lifted 2D standard map on `ℝ × ℝ`. -/
noncomputable def standardMapLiftEquiv (K : ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun := standardMapLift K
  invFun := standardMapLiftInv K
  left_inv := standardMapLiftInv_standardMapLift K
  right_inv := standardMapLift_standardMapLiftInv K

/-- The lifted 2D standard map is continuous. -/
@[fun_prop]
theorem continuous_standardMapLift (K : ℝ) : Continuous (standardMapLift K) := by
  unfold standardMapLift
  fun_prop

/-- Periodicity of the lifted standard map under `(2πℤ)²` lattice shifts. -/
theorem standardMapLift_add_two_pi_int (K : ℝ) (p : ℝ × ℝ) (m n : ℤ) :
    standardMapLift K (p.1 + m * (2 * Real.pi), p.2 + n * (2 * Real.pi)) =
      ((standardMapLift K p).1 + m * (2 * Real.pi),
       (standardMapLift K p).2 + (m + n : ℤ) * (2 * Real.pi)) := by
  have hsin : Real.sin (p.2 + n * (2 * Real.pi)) = Real.sin p.2 := by
    simpa [mul_comm] using Real.sin_periodic.int_mul n p.2
  simp only [standardMapLift, hsin, Int.cast_add, Prod.mk.injEq]
  constructor <;> ring

/-- Jacobian matrix $DT_K(X, Y)$ of the 2D standard map (`paper.md:125-126`). -/
noncomputable def standardMapJacobian (K y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => K * Real.cos y
    | 1, 0 => 1
    | 1, 1 => 1 + K * Real.cos y

/-- The Jacobian determinant of the standard map is identically $1$ (conservative dynamics). -/
@[simp]
theorem det_standardMapJacobian (K y : ℝ) : (standardMapJacobian K y).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [standardMapJacobian, Matrix.of_apply]
  ring

/-- Symplectic `Unit ⊕ Unit` presentation of the standard map Jacobian matrix. -/
noncomputable def standardMapJacobianSymp (K y : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | .inl _, .inl _ => 1
    | .inl _, .inr _ => K * Real.cos y
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 1 + K * Real.cos y

/-- The Jacobian matrix of the standard map lies in the symplectic group $\mathrm{Sp}_2(\mathbb{R})$
for every parameter $K$ and every phase coordinate $y$. -/
theorem standardMapJacobianSymp_mem_symplecticGroup (K y : ℝ) :
    standardMapJacobianSymp K y ∈ Matrix.symplecticGroup Unit ℝ := by
  change standardMapJacobianSymp K y * Matrix.J Unit ℝ *
      (standardMapJacobianSymp K y).transpose = Matrix.J Unit ℝ
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Matrix.J, standardMapJacobianSymp]

/-- Exact Fréchet derivative of `standardMapLift K` at every point `p : ℝ × ℝ`. -/
noncomputable def standardMapFDeriv (K y : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + (K * Real.cos y) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ + (1 + K * Real.cos y) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `standardMapLift K` has exact Fréchet derivative `standardMapFDeriv K p.2` at `p`. -/
theorem hasFDerivAt_standardMapLift (K : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (standardMapLift K) (standardMapFDeriv K p.2) p := by
  have hsin : HasFDerivAt (fun q : ℝ × ℝ ↦ K * Real.sin q.2)
      ((K * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasDerivAt (fun t : ℝ ↦ K * Real.sin t) (K * Real.cos p.2) p.2 :=
      (Real.hasDerivAt_sin p.2).const_mul K
    exact h1.comp_hasFDerivAt p (hasFDerivAt_snd (p := p))
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + K * Real.sin q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + (K * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (p := p)).add hsin
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + K * Real.sin q.2 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 + K * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsum := hfst.add (hasFDerivAt_snd (p := p))
    convert hsum using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_apply, smul_apply, smul_eq_mul]
    ring
  exact hfst.prodMk hsnd

/-- Action of the Fréchet derivative `standardMapFDeriv K y` matches matrix-vector multiplication
by `standardMapJacobian K y`. -/
theorem standardMapFDeriv_apply (K y u v : ℝ) :
    standardMapFDeriv K y (u, v) =
      (standardMapJacobian K y 0 0 * u + standardMapJacobian K y 0 1 * v,
       standardMapJacobian K y 1 0 * u + standardMapJacobian K y 1 1 * v) := by
  simp only [standardMapFDeriv, standardMapJacobian, Matrix.of_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, smul_eq_mul, one_mul]

/-- The lifted 2D conservative chaotic standard map preserves 2D Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_standardMapLift (K : ℝ) :
    MeasurePreserving (standardMapLift K) (volume.prod volume) (volume.prod volume) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + K * Real.sin p.2, p.2))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_shear_fst volume volume (measurable_const.mul Real.continuous_sin.measurable)
  have h2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_shear_snd volume volume measurable_id
  have hcomp : (fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1)) ∘
      (fun p : ℝ × ℝ ↦ (p.1 + K * Real.sin p.2, p.2)) = standardMapLift K := by
    funext ⟨x, y⟩
    simp only [Function.comp_apply, standardMapLift, Prod.mk.injEq, true_and]
    ring
  rw [← hcomp]
  exact h2.comp h1

/-! ### Torus standard map on `AddCircle (2 * π) × AddCircle (2 * π)` -/

/-- Canonical 2-torus phase space
$\mathbb{T}^2 = \mathrm{AddCircle}(2\pi) \times \mathrm{AddCircle}(2\pi)$. -/
abbrev PhaseTorus : Type := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Normalized Haar probability measure on `AddCircle (2 * Real.pi)`. -/
noncomputable abbrev circleHaar : Measure (AddCircle (2 * Real.pi)) :=
  @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩

/-- Sine descended to the additive circle `AddCircle (2 * Real.pi)`. -/
noncomputable def sinCircle : AddCircle (2 * Real.pi) → ℝ :=
  Real.sin_periodic.lift

/-- Evaluation of `sinCircle` on a real angle quotient class. -/
@[simp]
theorem sinCircle_coe (y : ℝ) : sinCircle (y : AddCircle (2 * Real.pi)) = Real.sin y :=
  Real.sin_periodic.lift_coe y

/-- `sinCircle` is continuous on `AddCircle (2 * Real.pi)`. -/
@[fun_prop]
theorem continuous_sinCircle : Continuous sinCircle :=
  continuous_coinduced_dom.mpr Real.continuous_sin

/-- Standard map descended to the 2-torus `PhaseTorus` (`paper.md:125-126`). -/
noncomputable def standardMapTorus (K : ℝ) (p : PhaseTorus) : PhaseTorus :=
  let x' : AddCircle (2 * Real.pi) := p.1 + ((K * sinCircle p.2 : ℝ) : AddCircle (2 * Real.pi))
  (x', x' + p.2)

/-- Explicit inverse of `standardMapTorus K` on `PhaseTorus`. -/
noncomputable def standardMapTorusInv (K : ℝ) (p : PhaseTorus) : PhaseTorus :=
  (p.1 - ((K * sinCircle (p.2 - p.1) : ℝ) : AddCircle (2 * Real.pi)), p.2 - p.1)

/-- `standardMapTorusInv K` is a left inverse of `standardMapTorus K`. -/
@[simp]
theorem standardMapTorusInv_standardMapTorus (K : ℝ) (p : PhaseTorus) :
    standardMapTorusInv K (standardMapTorus K p) = p := by
  rcases p with ⟨x, y⟩
  simp only [standardMapTorus, standardMapTorusInv, add_sub_cancel_left, add_sub_cancel_right]

/-- `standardMapTorusInv K` is a right inverse of `standardMapTorus K`. -/
@[simp]
theorem standardMapTorus_standardMapTorusInv (K : ℝ) (p : PhaseTorus) :
    standardMapTorus K (standardMapTorusInv K p) = p := by
  rcases p with ⟨x, y⟩
  simp only [standardMapTorus, standardMapTorusInv, sub_add_cancel, add_sub_cancel]

/-- Global bijection on `PhaseTorus` induced by the conservative standard map. -/
noncomputable def standardMapTorusEquiv (K : ℝ) : PhaseTorus ≃ PhaseTorus where
  toFun := standardMapTorus K
  invFun := standardMapTorusInv K
  left_inv := standardMapTorusInv_standardMapTorus K
  right_inv := standardMapTorus_standardMapTorusInv K

/-- Quotient projection `ℝ × ℝ → PhaseTorus`. -/
noncomputable def toPhaseTorus (p : ℝ × ℝ) : PhaseTorus :=
  ((p.1 : AddCircle (2 * Real.pi)), (p.2 : AddCircle (2 * Real.pi)))

/-- The torus standard map commutes with quotient projection from `ℝ × ℝ`. -/
theorem standardMapTorus_toPhaseTorus (K : ℝ) (p : ℝ × ℝ) :
    standardMapTorus K (toPhaseTorus p) = toPhaseTorus (standardMapLift K p) := by
  rcases p with ⟨x, y⟩
  simp only [standardMapTorus, standardMapLift, toPhaseTorus, sinCircle_coe,
    QuotientAddGroup.mk_add]

/-- The conservative chaotic standard map preserves the product Haar measure on the 2-torus
$\mathrm{AddCircle}(2\pi)^2$. -/
theorem measurePreserving_standardMapTorus (K : ℝ) :
    MeasurePreserving (standardMapTorus K)
      (circleHaar.prod circleHaar) (circleHaar.prod circleHaar) := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hf : Measurable (fun y : AddCircle (2 * Real.pi) ↦
      ((K * sinCircle y : ℝ) : AddCircle (2 * Real.pi))) :=
    (QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_sinCircle)).measurable
  have h1 := measurePreserving_shear_fst circleHaar circleHaar hf
  have h2 := measurePreserving_shear_snd circleHaar circleHaar measurable_id
  have hcomp : (fun p : PhaseTorus ↦ (p.1, p.2 + p.1)) ∘
      (fun p : PhaseTorus ↦
        (p.1 + ((K * sinCircle p.2 : ℝ) : AddCircle (2 * Real.pi)), p.2)) =
      standardMapTorus K := by
    funext ⟨x, y⟩
    simp only [Function.comp_apply, standardMapTorus, Prod.mk.injEq, true_and]
    exact add_comm y _
  rw [← hcomp]
  exact h2.comp h1

/-! ### Modular `[0, 2π)²` representation, byte quantization, and 8-region partitioning -/

/-- Canonical reduction modulo $2\pi$ into the half-open interval $[0, 2\pi)$. -/
noncomputable def modTwoPi (x : ℝ) : ℝ :=
  2 * Real.pi * Int.fract (x / (2 * Real.pi))

/-- `modTwoPi x` is always nonnegative. -/
theorem modTwoPi_nonneg (x : ℝ) : 0 ≤ modTwoPi x :=
  mul_nonneg (le_of_lt Real.two_pi_pos) (Int.fract_nonneg _)

/-- `modTwoPi x` is strictly less than `2 * π`. -/
theorem modTwoPi_lt_two_pi (x : ℝ) : modTwoPi x < 2 * Real.pi := by
  have h := Int.fract_lt_one (x / (2 * Real.pi))
  calc
    modTwoPi x = 2 * Real.pi * Int.fract (x / (2 * Real.pi)) := rfl
    _ < 2 * Real.pi * 1 := mul_lt_mul_of_pos_left h Real.two_pi_pos
    _ = 2 * Real.pi := mul_one _

/-- `modTwoPi` fixes every point already in `[0, 2π)`. -/
theorem modTwoPi_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 * Real.pi) : modTwoPi x = x := by
  have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hd0 : 0 ≤ x / (2 * Real.pi) := div_nonneg h0 (le_of_lt hpos)
  have hd1 : x / (2 * Real.pi) < 1 := (div_lt_one hpos).mpr h1
  unfold modTwoPi
  rw [Int.fract_eq_self.mpr ⟨hd0, hd1⟩]
  exact mul_div_cancel₀ x (ne_of_gt hpos)

/-- `modTwoPi` is invariant under adding integer multiples of `2 * π`. -/
theorem modTwoPi_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    modTwoPi (x + k * (2 * Real.pi)) = modTwoPi x := by
  have hne : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
  unfold modTwoPi
  rw [add_div, mul_div_cancel_right₀ _ hne, Int.fract_add_intCast]

/-- `modTwoPi 0 = 0`. -/
@[simp]
theorem modTwoPi_zero : modTwoPi 0 = 0 := by
  simp [modTwoPi]

/-- `modTwoPi (2 * π) = 0`. -/
@[simp]
theorem modTwoPi_two_pi : modTwoPi (2 * Real.pi) = 0 := by
  simpa using modTwoPi_add_int_mul_two_pi 0 1

/-- `modTwoPi x` represents the same coset as `x` in `AddCircle (2 * Real.pi)`. -/
@[simp]
theorem coe_modTwoPi (x : ℝ) :
    ((modTwoPi x : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
  have hpos : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
  have hdiff : x - modTwoPi x = ⌊x / (2 * Real.pi)⌋ • (2 * Real.pi) := by
    unfold modTwoPi
    rw [Int.fract, zsmul_eq_mul]
    field_simp [hpos]
    ring
  symm
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨⌊x / (2 * Real.pi)⌋, by simpa [sub_eq_add_neg] using hdiff.symm⟩

/-- Modular $[0, 2\pi)^2$ form of the 2D conservative chaotic standard map (`paper.md:125-126`). -/
noncomputable def standardMapMod (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x' := modTwoPi (p.1 + K * Real.sin p.2)
  (x', modTwoPi (x' + p.2))

/-- Coordinate formula for `standardMapMod K (x, y)`. -/
theorem standardMapMod_eq (K x y : ℝ) :
    standardMapMod K (x, y) =
      (modTwoPi (x + K * Real.sin y), modTwoPi (modTwoPi (x + K * Real.sin y) + y)) := by
  rfl

/-- The square phase space $[0, 2\pi) \times [0, 2\pi)$. -/
noncomputable def phaseSpace : Set (ℝ × ℝ) :=
  Ico 0 (2 * Real.pi) ×ˢ Ico 0 (2 * Real.pi)

/-- Every iterate of `standardMapMod K` lies in the phase space `[0, 2π) × [0, 2π)`. -/
theorem standardMapMod_mem_phaseSpace (K : ℝ) (p : ℝ × ℝ) :
    standardMapMod K p ∈ phaseSpace :=
  ⟨⟨modTwoPi_nonneg _, modTwoPi_lt_two_pi _⟩, ⟨modTwoPi_nonneg _, modTwoPi_lt_two_pi _⟩⟩

/-- One step of `standardMapMod K` agrees with `standardMapTorus K` on `PhaseTorus`. -/
theorem toPhaseTorus_standardMapMod (K : ℝ) (p : ℝ × ℝ) :
    toPhaseTorus (standardMapMod K p) = standardMapTorus K (toPhaseTorus p) := by
  rcases p with ⟨x, y⟩
  simp only [standardMapMod, standardMapTorus, toPhaseTorus, sinCircle_coe, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [coe_modTwoPi, QuotientAddGroup.mk_add]
  · rw [coe_modTwoPi, QuotientAddGroup.mk_add, coe_modTwoPi, QuotientAddGroup.mk_add]

/-- All `n`-th iterates of `standardMapMod K` agree modulo $2\pi$ with `standardMapTorus K`. -/
theorem toPhaseTorus_standardMapMod_iterate (K : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    toPhaseTorus ((standardMapMod K)^[n] p) = (standardMapTorus K)^[n] (toPhaseTorus p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, toPhaseTorus_standardMapMod]

/-- Quantization of a phase-space coordinate $x \in [0, 2\pi)$ to an 8-bit pixel byte
$\lfloor (x / 2\pi) \cdot 256 \rfloor$ (`paper.md:162-163`). -/
noncomputable def quantizeToByte (x : ℝ) : BitVec 8 :=
  BitVec.ofNat 8 ⌊x / (2 * Real.pi) * 256⌋.toNat

/-- Quantizing `0` yields `0#8`. -/
@[simp]
theorem quantizeToByte_zero : quantizeToByte 0 = 0#8 := by
  simp [quantizeToByte]

/-- Exact byte evaluation when `(x / (2 * π)) * 256` equals a natural number `n`. -/
theorem quantizeToByte_of_eq_nat {x : ℝ} {n : ℕ} (h : x / (2 * Real.pi) * 256 = (n : ℝ)) :
    quantizeToByte x = BitVec.ofNat 8 n := by
  unfold quantizeToByte
  rw [h, Int.floor_natCast, Int.toNat_natCast]

/-- On `[0, 2π)`, `quantizeToByte x` produces an integer in `{0, …, 255}` with no mod-256 loss. -/
theorem quantizeToByte_toNat_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 * Real.pi) :
    (quantizeToByte x).toNat = ⌊x / (2 * Real.pi) * 256⌋.toNat ∧
      0 ≤ ⌊x / (2 * Real.pi) * 256⌋ ∧ ⌊x / (2 * Real.pi) * 256⌋ < 256 := by
  have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlo : 0 ≤ x / (2 * Real.pi) * 256 := by positivity
  have hhi : x / (2 * Real.pi) * 256 < 256 := by
    have hd : x / (2 * Real.pi) < 1 := (div_lt_one hpos).mpr h1
    linarith
  have hf0 : 0 ≤ ⌊x / (2 * Real.pi) * 256⌋ := Int.floor_nonneg.mpr hlo
  have hf1 : ⌊x / (2 * Real.pi) * 256⌋ < 256 := Int.floor_lt.mpr (by exact_mod_cast hhi)
  have hnat : ⌊x / (2 * Real.pi) * 256⌋.toNat < 256 := by omega
  refine ⟨?_, hf0, hf1⟩
  simp only [quantizeToByte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hnat

/-- Total 2D Lebesgue measure of the phase space $[0, 2\pi)^2$ is $(2\pi)^2$. -/
theorem volume_phaseSpace :
    (volume.prod volume) phaseSpace = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
  rw [phaseSpace, Measure.prod_prod, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (le_of_lt Real.two_pi_pos), sq]

/-- An 8-region measurable equal-area partition of the phase space $[0, 2\pi)^2$
(`paper.md:137-138`), each region having 2D Lebesgue measure $\frac{(2\pi)^2}{8} = \frac{\pi^2}{2}$.
-/
@[ext]
structure EqualAreaPartition where
  /-- Assigns each phase-space point to one of the 8 regions (0-indexed for regions 1–8). -/
  region : ℝ × ℝ → Fin 8
  /-- Measurability of the region assignment map. -/
  measurable_region : Measurable region
  /-- Each of the 8 regions intersects `[0, 2π)²` in a set of 2D Lebesgue measure `π² / 2`. -/
  measure_region : ∀ r : Fin 8,
    (volume.prod volume) (phaseSpace ∩ region ⁻¹' {r}) = ENNReal.ofReal (Real.pi ^ 2 / 2)

private noncomputable def gridXIdx (x : ℝ) : Fin 4 :=
  if x < Real.pi / 2 then 0
  else if x < Real.pi then 1
  else if x < 3 * Real.pi / 2 then 2
  else 3

private noncomputable def gridYIdx (y : ℝ) : Fin 2 :=
  if y < Real.pi then 0 else 1

/-- Region assignment for a canonical $4 \times 2$ equal-area rectangular partition of
$[0, 2\pi)^2$. -/
noncomputable def gridRegion (p : ℝ × ℝ) : Fin 8 :=
  ⟨(gridXIdx p.1).val + 4 * (gridYIdx p.2).val, by omega⟩

private lemma measurable_gridRegion : Measurable gridRegion := by
  have hx0 : MeasurableSet {p : ℝ × ℝ | p.1 < Real.pi / 2} :=
    measurableSet_lt measurable_fst measurable_const
  have hx1 : MeasurableSet {p : ℝ × ℝ | p.1 < Real.pi} :=
    measurableSet_lt measurable_fst measurable_const
  have hx2 : MeasurableSet {p : ℝ × ℝ | p.1 < 3 * Real.pi / 2} :=
    measurableSet_lt measurable_fst measurable_const
  have hy0 : MeasurableSet {p : ℝ × ℝ | p.2 < Real.pi} :=
    measurableSet_lt measurable_snd measurable_const
  have hx : Measurable fun p : ℝ × ℝ ↦ gridXIdx p.1 :=
    Measurable.ite hx0 measurable_const
      (Measurable.ite hx1 measurable_const
        (Measurable.ite hx2 measurable_const measurable_const))
  have hy : Measurable fun p : ℝ × ℝ ↦ gridYIdx p.2 :=
    Measurable.ite hy0 measurable_const measurable_const
  have hcomb : Measurable (fun q : Fin 4 × Fin 2 ↦ (⟨q.1.val + 4 * q.2.val, by omega⟩ : Fin 8)) :=
    measurable_of_finite _
  exact hcomb.comp (hx.prodMk hy)

private lemma mem_Ico_and_gridXIdx_iff (x : ℝ) (k : Fin 4) :
    (x ∈ Ico 0 (2 * Real.pi) ∧ gridXIdx x = k) ↔
      x ∈ Ico ((k.val : ℝ) * (Real.pi / 2)) (((k.val : ℝ) + 1) * (Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases k <;>
    (simp only [mem_Ico, gridXIdx, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat];
      split_ifs <;> constructor)
  all_goals first
    | (rintro ⟨⟨_, _⟩, h⟩; exact absurd h (by decide))
    | (rintro ⟨⟨_, _⟩, _⟩; exact ⟨by linarith, by linarith⟩)
    | (rintro ⟨_, _⟩; exact ⟨⟨by linarith, by linarith⟩, rfl⟩)
    | (rintro ⟨_, _⟩; linarith)

private lemma mem_Ico_and_gridYIdx_iff (y : ℝ) (j : Fin 2) :
    (y ∈ Ico 0 (2 * Real.pi) ∧ gridYIdx y = j) ↔
      y ∈ Ico ((j.val : ℝ) * Real.pi) (((j.val : ℝ) + 1) * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases j <;>
    (simp only [mem_Ico, gridYIdx, Nat.cast_zero, Nat.cast_one];
      split_ifs <;> constructor)
  all_goals first
    | (rintro ⟨⟨_, _⟩, h⟩; exact absurd h (by decide))
    | (rintro ⟨⟨_, _⟩, _⟩; exact ⟨by linarith, by linarith⟩)
    | (rintro ⟨_, _⟩; exact ⟨⟨by linarith, by linarith⟩, rfl⟩)
    | (rintro ⟨_, _⟩; linarith)

private lemma gridRegion_preimage_eq (r : Fin 8) :
    phaseSpace ∩ gridRegion ⁻¹' {r} =
      Ico (((r.val % 4 : ℕ) : ℝ) * (Real.pi / 2))
        ((((r.val % 4 : ℕ) : ℝ) + 1) * (Real.pi / 2)) ×ˢ
      Ico (((r.val / 4 : ℕ) : ℝ) * Real.pi) ((((r.val / 4 : ℕ) : ℝ) + 1) * Real.pi) := by
  let k : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
  let j : Fin 2 := ⟨r.val / 4, by omega⟩
  ext ⟨x, y⟩
  simp only [mem_inter_iff, phaseSpace, mem_prod, mem_preimage, mem_singleton_iff]
  have hsplit : gridRegion (x, y) = r ↔ gridXIdx x = k ∧ gridYIdx y = j := by
    simp only [gridRegion, Fin.ext_iff, k, j]
    have hx := (gridXIdx x).isLt
    have hy := (gridYIdx y).isLt
    omega
  rw [hsplit]
  have hx := mem_Ico_and_gridXIdx_iff x k
  have hy := mem_Ico_and_gridYIdx_iff y j
  simp only [k, j] at hx hy
  tauto

/-- Concrete canonical 8-region equal-area rectangular partition of $[0, 2\pi)^2$ into
$4 \times 2$ congruent rectangles of area $\pi^2 / 2$. -/
noncomputable def gridPartition : EqualAreaPartition where
  region := gridRegion
  measurable_region := measurable_gridRegion
  measure_region r := by
    rw [gridRegion_preimage_eq r, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    have h1 : (((r.val % 4 : ℕ) : ℝ) + 1) * (Real.pi / 2) -
        ((r.val % 4 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by ring
    have h2 : (((r.val / 4 : ℕ) : ℝ) + 1) * Real.pi -
        ((r.val / 4 : ℕ) : ℝ) * Real.pi = Real.pi := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- Pseudo-random rule sequence of length `L` in `Fin 8` generated by iterating the modular
2D conservative chaotic standard map (`paper.md:137-138, 166-169`). -/
noncomputable def prngSequence (K : ℝ) (p₀ : ℝ × ℝ) (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    Fin L → Fin 8 :=
  fun i ↦ part ((standardMapMod K)^[i.val + 1] p₀)

end Papers.arxiv_2207_05475
