module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Lifting-based variational multiclass segmentation
   algorithm: design, convergence analysis, and implementation with applications in medical
   imaging", arXiv:2202.04680 (v3), https://arxiv.org/abs/2202.04680. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discretization of the Reduced Segmentation Functional and Fréchet Derivative Calculus

Finite-difference spatial discretization, smoothed regional fitting operator, discrete reduced
segmentation energy, and Fréchet derivative / adjoint calculus for Gruber, Schwab, Court,
Gizewski, and Haltmeier (`arXiv:2202.04680v3`), under standard Lean axioms.

## Main declarations

* `DiscreteImage`, `DiscreteVectorField`, `DiscreteChannels`, `DiscreteDualField`: real Hilbert
  spaces `ℍ = ℝ^{N₁ × N₂}`, `ℍ × ℍ`, `ℍ^K`, and `(ℍ × ℍ)^K`.
* `discreteGrad1`, `discreteGrad2`, `discreteGrad`, `discreteMultiGrad`, `discreteDiv`,
  `adjoint_discreteGrad_eq_neg_discreteDiv`: forward-difference gradients and `∇* = -\mathrm{div}`.
* `discreteTV`, `discreteSimplex`, `discreteSimplexIndicator`, `smoothL1`, `discreteMean`,
  `discreteChannelMap`, `discreteFidelityMap`, `discreteReducedEnergy`: isotropic discrete TV,
  simplex `𝔸`, smoothed `ℓ₁` averages, fidelity map `M`, and reduced energy `ℛ_{φ, λ}`.
* `discreteDiagT`, `discreteDiagU`, `gradSmoothL1`, `discreteOpQ`, `discreteChannelDeriv`,
  `hasFDerivAt_discreteChannelMap`, `adjoint_discreteChannelDeriv`,
  `hasFDerivAt_discreteFidelityMap`: exact Fréchet derivative `(Dm)(u)`, adjoint `(Dm)(u)*`, and
  multichannel lift `(DM)(u)`.

## Source correspondence

* `main.tex`, Section `\label{discretesetting}` (lines 539–602),
  equations `\label{eq:dd1}`–`\label{eq:dd3}` and `\label{eq:minD}`.
* `main.tex`, Section 4.3, equation `\label{derivative}` (670–696).

## Formalization Notes

* **Unscaled boundary rows in `∇₁*` and `∇₂*`** (`arXiv:2202.04680v3`, Section 4.1, lines 558–570):
  the displayed formulas write `-v₁[1, i₂]` at `i₁ = 1` and `v₁[N₁ - 1, i₂]` at `i₁ = N₁`, omitting
  `/ h` on boundary rows when `h ≠ 1` (agreeing for `h = 1, N₁ ≥ 2` by
  `paperUnscaledGrad1Adjoint_eq_of_h_eq_one`, but failing for `h = 2` on `ℝ^{2 × 1}` by
  `not_adjoint_paperUnscaledGrad1Adjoint`). Repaired in `discreteGrad1AdjointFormula`,
  `discreteGrad2AdjointFormula`, and `discreteDiv` (`adjoint_discreteGrad_eq_neg_discreteDiv`).
* **Sign and smoothed-`ℓ₁` gradient typos in `(Dm)(u)`** (`arXiv:2202.04680v3`, Section 4.3,
  equation `(4.6)`, lines 684–693): differentiating `m(u) = u · (A(u) 1 - φ)²` yields
  `(Dm)(u) = T(u)² + 2 U(u) T(u) Q(u)` with `∇|u|_{1, ε}[i] = u[i] / (u[i]² + ε)^{1/2}`, whereas
  lines 684–685 write `T(u)² - 2 U(u) T(u) Q(u)` and line 693 writes `|u|_{1, ε}⁻¹ u`. Witnessed by
  `not_hasFDerivAt_paperFormulaChannelDeriv` (`ℝ^{1 × 1}`, `ε = 3, u = 1, φ = 1`: `-1/8` vs `5/8`)
  and `paperOpQ_ne_discreteOpQ` (`ℝ^{2 × 1}`, `ε = 9, u = (4, 0), φ = (1, 0)`).
-/

public section
noncomputable section

namespace Papers.arxiv_2202_04680

open ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Discrete Grid Hilbert Spaces `ℍ`, `ℍ × ℍ`, `ℍ^K`, and `(ℍ × ℍ)^K` -/

/-- Discrete scalar image space `ℍ = ℝ^{N₁ × N₂}` equipped with the `ℓ₂` inner product. -/
abbrev DiscreteImage (N₁ N₂ : ℕ) : Type := EuclideanSpace ℝ (Fin N₁ × Fin N₂)
/-- Discrete two-component vector field space `ℍ × ℍ` equipped with the product `ℓ₂` norm. -/
abbrev DiscreteVectorField (N₁ N₂ : ℕ) : Type :=
  WithLp 2 (DiscreteImage N₁ N₂ × DiscreteImage N₁ N₂)
/-- Multichannel discrete primal space `ℍ^K` equipped with the `ℓ₂` direct-sum inner product. -/
abbrev DiscreteChannels (K N₁ N₂ : ℕ) : Type := PiLp 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂)
/-- Multichannel discrete dual space `(ℍ × ℍ)^K ≅ ℍ^{2K}` equipped with the `ℓ₂` inner product. -/
abbrev DiscreteDualField (K N₁ N₂ : ℕ) : Type := PiLp 2 (fun _ : Fin K ↦ DiscreteVectorField N₁ N₂)

/-- Pixelwise formula for the real inner product on `DiscreteImage N₁ N₂`. -/
theorem discreteImage_inner_apply {N₁ N₂ : ℕ} (u v : DiscreteImage N₁ N₂) :
    ⟪u, v⟫_ℝ = ∑ i : Fin N₁ × Fin N₂, u i * v i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- All-ones discrete image `𝟙 ∈ ℍ`. -/
def discreteOnes (N₁ N₂ : ℕ) : DiscreteImage N₁ N₂ := WithLp.toLp 2 (fun _ ↦ 1)
theorem discreteOnes_def (N₁ N₂ : ℕ) : discreteOnes N₁ N₂ = WithLp.toLp 2 (fun _ ↦ 1) := by rfl
@[simp] theorem discreteOnes_apply (N₁ N₂ : ℕ) (i : Fin N₁ × Fin N₂) :
    discreteOnes N₁ N₂ i = 1 := by rfl

/-! ### 2. Discrete Forward-Difference Gradient `∇ = (∇₁, ∇₂)` and Adjoint `∇* = -\mathrm{div}` -/

/-- First-axis forward-difference discrete derivative `∇₁ : ℍ →L[ℝ] ℍ`. -/
def discreteGrad1 (N₁ N₂ : ℕ) (h : ℝ) : DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦
        if h₁ : i.1.val + 1 < N₁ then (u (⟨i.1.val + 1, h₁⟩, i.2) - u i) / h else 0
      map_add' := fun _ _ ↦ by ext; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        ext; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
@[simp] theorem discreteGrad1_apply (N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) : discreteGrad1 N₁ N₂ h u i =
      if h₁ : i.1.val + 1 < N₁ then (u (⟨i.1.val + 1, h₁⟩, i.2) - u i) / h else 0 := by rfl

/-- Second-axis forward-difference discrete derivative `∇₂ : ℍ →L[ℝ] ℍ`. -/
def discreteGrad2 (N₁ N₂ : ℕ) (h : ℝ) : DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦
        if h₂ : i.2.val + 1 < N₂ then (u (i.1, ⟨i.2.val + 1, h₂⟩) - u i) / h else 0
      map_add' := fun _ _ ↦ by ext; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        ext; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
@[simp] theorem discreteGrad2_apply (N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) : discreteGrad2 N₁ N₂ h u i =
      if h₂ : i.2.val + 1 < N₂ then (u (i.1, ⟨i.2.val + 1, h₂⟩) - u i) / h else 0 := by rfl

/-- Single-channel discrete gradient `∇ = (∇₁, ∇₂) : ℍ →L[ℝ] ℍ × ℍ`. -/
def discreteGrad (N₁ N₂ : ℕ) (h : ℝ) : DiscreteImage N₁ N₂ →L[ℝ] DiscreteVectorField N₁ N₂ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteImage N₁ N₂)
    (DiscreteImage N₁ N₂)).symm.toContinuousLinearMap).comp
    ((discreteGrad1 N₁ N₂ h).prod (discreteGrad2 N₁ N₂ h))
@[simp] theorem discreteGrad_apply (N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteImage N₁ N₂) :
    discreteGrad N₁ N₂ h u = WithLp.toLp 2 (discreteGrad1 N₁ N₂ h u, discreteGrad2 N₁ N₂ h u) := by
  rfl

/-- Componentwise multichannel discrete gradient `∇ : ℍ^K →L[ℝ] (ℍ × ℍ)^K`. -/
def discreteMultiGrad (K N₁ N₂ : ℕ) (h : ℝ) :
    DiscreteChannels K N₁ N₂ →L[ℝ] DiscreteDualField K N₁ N₂ :=
  ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin K ↦ DiscreteVectorField N₁ N₂)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun k ↦
      (discreteGrad N₁ N₂ h).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂) k))
theorem discreteMultiGrad_apply (K N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteChannels K N₁ N₂) :
    discreteMultiGrad K N₁ N₂ h u = WithLp.toLp 2 (fun k ↦ discreteGrad N₁ N₂ h (u k)) := by rfl
@[simp] theorem discreteMultiGrad_apply_channel (K N₁ N₂ : ℕ) (h : ℝ)
    (u : DiscreteChannels K N₁ N₂) (k : Fin K) :
    discreteMultiGrad K N₁ N₂ h u k = discreteGrad N₁ N₂ h (u k) := by rfl

/-- Exact backward-difference formula for the adjoint `∇₁* v₁` on `ℍ`. -/
def discreteGrad1AdjointFormula (N₁ N₂ : ℕ) (h : ℝ) (v₁ : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ :=
  WithLp.toLp 2 fun i ↦ (if i.1.val + 1 < N₁ then -v₁ i / h else 0) +
    (if h0 : 0 < i.1.val then v₁ (⟨i.1.val - 1, by omega⟩, i.2) / h else 0)
@[simp] theorem discreteGrad1AdjointFormula_apply (N₁ N₂ : ℕ) (h : ℝ) (v₁ : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) :
    discreteGrad1AdjointFormula N₁ N₂ h v₁ i = (if i.1.val + 1 < N₁ then -v₁ i / h else 0) +
      (if h0 : 0 < i.1.val then v₁ (⟨i.1.val - 1, by omega⟩, i.2) / h else 0) := by rfl

/-- Exact backward-difference formula for the adjoint `∇₂* v₂` on `ℍ`. -/
def discreteGrad2AdjointFormula (N₁ N₂ : ℕ) (h : ℝ) (v₂ : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ :=
  WithLp.toLp 2 fun i ↦ (if i.2.val + 1 < N₂ then -v₂ i / h else 0) +
    (if h0 : 0 < i.2.val then v₂ (i.1, ⟨i.2.val - 1, by omega⟩) / h else 0)
@[simp] theorem discreteGrad2AdjointFormula_apply (N₁ N₂ : ℕ) (h : ℝ) (v₂ : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) :
    discreteGrad2AdjointFormula N₁ N₂ h v₂ i = (if i.2.val + 1 < N₂ then -v₂ i / h else 0) +
      (if h0 : 0 < i.2.val then v₂ (i.1, ⟨i.2.val - 1, by omega⟩) / h else 0) := by rfl

/-- Discrete divergence operator `\mathrm{div} : ℍ × ℍ → ℍ` satisfying `∇* = -\mathrm{div}`. -/
def discreteDiv (N₁ N₂ : ℕ) (h : ℝ) (v : DiscreteVectorField N₁ N₂) : DiscreteImage N₁ N₂ :=
  -(discreteGrad1AdjointFormula N₁ N₂ h v.ofLp.1 + discreteGrad2AdjointFormula N₁ N₂ h v.ofLp.2)
theorem discreteDiv_def (N₁ N₂ : ℕ) (h : ℝ) (v : DiscreteVectorField N₁ N₂) :
    discreteDiv N₁ N₂ h v = -(discreteGrad1AdjointFormula N₁ N₂ h v.ofLp.1 +
      discreteGrad2AdjointFormula N₁ N₂ h v.ofLp.2) := by rfl

private theorem sum_forward_diff_mul_eq {N : ℕ} (h : ℝ) (a b : Fin N → ℝ) :
    ∑ k : Fin N, (if hk : k.val + 1 < N then (a ⟨k.val + 1, hk⟩ - a k) / h else 0) * b k =
      ∑ k : Fin N, a k * ((if k.val + 1 < N then -b k / h else 0) +
        (if h0 : 0 < k.val then b ⟨k.val - 1, by omega⟩ / h else 0)) := by
  have hlhs : ∑ k : Fin N, (if hk : k.val + 1 < N then (a ⟨k.val + 1, hk⟩ - a k) / h else 0) * b k =
      (∑ k : Fin N, if hk : k.val + 1 < N then a ⟨k.val + 1, hk⟩ * (b k / h) else 0) +
        ∑ k : Fin N, a k * (if k.val + 1 < N then -b k / h else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hrhs : ∑ k : Fin N, a k * ((if k.val + 1 < N then -b k / h else 0) +
        (if h0 : 0 < k.val then b ⟨k.val - 1, by omega⟩ / h else 0)) =
      (∑ k : Fin N, if h0 : 0 < k.val then a k * (b ⟨k.val - 1, by omega⟩ / h) else 0) +
        ∑ k : Fin N, a k * (if k.val + 1 < N then -b k / h else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h0 : 0 < k.val <;> simp [h0, mul_add, add_comm]
  rw [hlhs, hrhs]; congr 1
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [show ¬ ((Fin.last m).val + 1 < m + 1) by simp, ↓reduceDIte, add_zero,
      show ¬ (0 < (0 : Fin (m + 1)).val) by simp, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (Fin.castSucc k).val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
    have hk0 : 0 < (Fin.succ k).val := Fin.succ_pos k
    simp only [hk1, hk0, ↓reduceDIte]
    have hsucc : (⟨(Fin.castSucc k).val + 1, hk1⟩ : Fin (m + 1)) = Fin.succ k := by ext; simp
    have hpred : (⟨(Fin.succ k).val - 1, by omega⟩ : Fin (m + 1)) = Fin.castSucc k := by ext; simp
    rw [hsucc, hpred]

theorem inner_discreteGrad1_eq (N₁ N₂ : ℕ) (h : ℝ) (u v₁ : DiscreteImage N₁ N₂) :
    ⟪discreteGrad1 N₁ N₂ h u, v₁⟫_ℝ = ⟪u, discreteGrad1AdjointFormula N₁ N₂ h v₁⟫_ℝ := by
  simp only [discreteImage_inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun i₂ _ ↦ by
    simpa [discreteGrad1_apply, discreteGrad1AdjointFormula_apply] using
      sum_forward_diff_mul_eq h (fun i₁ ↦ u (i₁, i₂)) (fun i₁ ↦ v₁ (i₁, i₂))

theorem inner_discreteGrad2_eq (N₁ N₂ : ℕ) (h : ℝ) (u v₂ : DiscreteImage N₁ N₂) :
    ⟪discreteGrad2 N₁ N₂ h u, v₂⟫_ℝ = ⟪u, discreteGrad2AdjointFormula N₁ N₂ h v₂⟫_ℝ := by
  simp only [discreteImage_inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by
    simpa [discreteGrad2_apply, discreteGrad2AdjointFormula_apply] using
      sum_forward_diff_mul_eq h (fun i₂ ↦ u (i₁, i₂)) (fun i₂ ↦ v₂ (i₁, i₂))

/-- The Hilbert-space adjoint of `discreteGrad1` is `discreteGrad1AdjointFormula`. -/
theorem adjoint_discreteGrad1_eq (N₁ N₂ : ℕ) (h : ℝ) (v₁ : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteGrad1 N₁ N₂ h) v₁ =
      discreteGrad1AdjointFormula N₁ N₂ h v₁ :=
  ext_inner_left ℝ fun u ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_discreteGrad1_eq]

/-- The Hilbert-space adjoint of `discreteGrad2` is `discreteGrad2AdjointFormula`. -/
theorem adjoint_discreteGrad2_eq (N₁ N₂ : ℕ) (h : ℝ) (v₂ : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteGrad2 N₁ N₂ h) v₂ =
      discreteGrad2AdjointFormula N₁ N₂ h v₂ :=
  ext_inner_left ℝ fun u ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_discreteGrad2_eq]

/-- Discrete integration-by-parts identity `∇* v = -\mathrm{div} v`. -/
theorem adjoint_discreteGrad_eq_neg_discreteDiv (N₁ N₂ : ℕ) (h : ℝ)
    (v : DiscreteVectorField N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteGrad N₁ N₂ h) v = -discreteDiv N₁ N₂ h v := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  simp only [discreteGrad_apply, inner_discreteGrad1_eq, inner_discreteGrad2_eq, discreteDiv,
    neg_neg, inner_add_right]

private theorem inner_single_channel {K N₁ N₂ : ℕ} (k : Fin K)
    (z : DiscreteImage N₁ N₂) (w : DiscreteChannels K N₁ N₂) :
    ⟪(WithLp.toLp 2 (Pi.single k z) : DiscreteChannels K N₁ N₂), w⟫_ℝ = ⟪z, w k⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Channelwise formula for the adjoint of the multichannel discrete gradient `∇*`. -/
@[simp] theorem adjoint_discreteMultiGrad_apply (K N₁ N₂ : ℕ) (h : ℝ)
    (v : DiscreteDualField K N₁ N₂) (k : Fin K) :
    ContinuousLinearMap.adjoint (discreteMultiGrad K N₁ N₂ h) v k = -discreteDiv N₁ N₂ h (v k) := by
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [← inner_single_channel k z, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
    Finset.sum_eq_single k]
  · simp [← adjoint_discreteGrad_eq_neg_discreteDiv, ContinuousLinearMap.adjoint_inner_right]
  · intro j _ hjk; simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Literal unscaled boundary expression for `∇₁* v₁`, omitting `/ h` on boundary rows. -/
def paperUnscaledGrad1Adjoint (N₁ N₂ : ℕ) (h : ℝ) (v₁ : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ :=
  WithLp.toLp 2 fun i ↦
    if i.1.val = 0 then -v₁ i
    else if i.1.val + 1 < N₁ then -(v₁ i - v₁ (⟨i.1.val - 1, by omega⟩, i.2)) / h
    else if h0 : 0 < i.1.val then v₁ (⟨i.1.val - 1, by omega⟩, i.2) else 0

/-- For `h = 1` and `N₁ ≥ 2`, `paperUnscaledGrad1Adjoint` equals `discreteGrad1AdjointFormula`. -/
theorem paperUnscaledGrad1Adjoint_eq_of_h_eq_one {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁)
    (v₁ : DiscreteImage N₁ N₂) :
    paperUnscaledGrad1Adjoint N₁ N₂ 1 v₁ = discreteGrad1AdjointFormula N₁ N₂ 1 v₁ := by
  ext ⟨⟨i₁, hi₁⟩, i₂⟩; simp only [paperUnscaledGrad1Adjoint, discreteGrad1AdjointFormula]
  by_cases hz : i₁ = 0
  · subst hz; simp [show (0 : ℕ) + 1 < N₁ by omega]
  · have hpos : 0 < i₁ := Nat.pos_of_ne_zero hz
    by_cases hlt : i₁ + 1 < N₁
    · simp only [hz, ↓reduceIte, hlt, hpos, ↓reduceDIte]; ring
    · simp [hz, hlt, hpos]

/-- Counterexample for `h ≠ 1`: on a `2 × 1` grid with `h = 2`, `paperUnscaledGrad1Adjoint`
violates the Hilbert-space adjoint identity for `∇₁`. -/
theorem not_adjoint_paperUnscaledGrad1Adjoint :
    ∃ u v₁ : DiscreteImage 2 1,
      ⟪discreteGrad1 2 1 2 u, v₁⟫_ℝ ≠ ⟪u, paperUnscaledGrad1Adjoint 2 1 2 v₁⟫_ℝ := by
  let p0 : Fin 2 × Fin 1 := (0, 0)
  let u : DiscreteImage 2 1 := WithLp.toLp 2 fun i ↦ if i = p0 then 1 else 0
  refine ⟨u, u, ?_⟩
  simp only [discreteImage_inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [u, p0, discreteGrad1_apply, paperUnscaledGrad1Adjoint]

/-! ### 3. Discrete Isotropic TV, Simplex `𝔸`, Smoothed Fidelity `M(u)`, and Reduced Energy -/

/-- Discrete isotropic total variation seminorm `∑ i, √((∇₁ u [i])² + (∇₂ u [i])²)` on `ℍ`. -/
def discreteTV (N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteImage N₁ N₂) : ℝ :=
  ∑ i : Fin N₁ × Fin N₂,
    Real.sqrt ((discreteGrad1 N₁ N₂ h u i) ^ 2 + (discreteGrad2 N₁ N₂ h u i) ^ 2)
theorem discreteTV_def (N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteImage N₁ N₂) :
    discreteTV N₁ N₂ h u = ∑ i : Fin N₁ × Fin N₂,
      Real.sqrt ((discreteGrad1 N₁ N₂ h u i) ^ 2 + (discreteGrad2 N₁ N₂ h u i) ^ 2) := by rfl
theorem discreteTV_nonneg (N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteImage N₁ N₂) :
    0 ≤ discreteTV N₁ N₂ h u := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Mixed `(2, 1)`-norm `‖v‖_{2, 1} = ∑ k, ∑ i, √(v_{k, 1}[i]² + v_{k, 2}[i]²)` on `(ℍ × ℍ)^K`. -/
def discreteNorm21 {K N₁ N₂ : ℕ} (v : DiscreteDualField K N₁ N₂) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂, Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2)
theorem discreteNorm21_def {K N₁ N₂ : ℕ} (v : DiscreteDualField K N₁ N₂) :
    discreteNorm21 v = ∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂,
      Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2) := by rfl
theorem discreteNorm21_nonneg {K N₁ N₂ : ℕ} (v : DiscreteDualField K N₁ N₂) :
    0 ≤ discreteNorm21 v :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
@[simp] theorem discreteNorm21_multiGrad (K N₁ N₂ : ℕ) (h : ℝ) (u : DiscreteChannels K N₁ N₂) :
    discreteNorm21 (discreteMultiGrad K N₁ N₂ h u) = ∑ k : Fin K, discreteTV N₁ N₂ h (u k) := by
  rfl

/-- Entrywise `ℓ_{1, 1}` norm `‖w‖_{1, 1}` on `(ℍ × ℍ)^K`. -/
def discreteNorm11 {K N₁ N₂ : ℕ} (w : DiscreteDualField K N₁ N₂) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂, (|(w k).ofLp.1 i| + |(w k).ofLp.2 i|)
theorem discreteNorm11_def {K N₁ N₂ : ℕ} (w : DiscreteDualField K N₁ N₂) :
    discreteNorm11 w =
      ∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂, (|(w k).ofLp.1 i| + |(w k).ofLp.2 i|) := by rfl
theorem discreteNorm11_nonneg {K N₁ N₂ : ℕ} (w : DiscreteDualField K N₁ N₂) :
    0 ≤ discreteNorm11 w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Discrete admissible simplex `𝔸 = {u ∈ ℍ^K | (∀ k i, 0 ≤ u_k[i]) ∧ ∀ i, ∑ k, u_k[i] = 1}`. -/
def discreteSimplex (K N₁ N₂ : ℕ) : Set (DiscreteChannels K N₁ N₂) :=
  {u | (∀ k i, 0 ≤ u k i) ∧ ∀ i, ∑ k, u k i = 1}
theorem discreteSimplex_def (K N₁ N₂ : ℕ) :
    discreteSimplex K N₁ N₂ = {u | (∀ k i, 0 ≤ u k i) ∧ ∀ i, ∑ k, u k i = 1} := by rfl
@[simp] theorem mem_discreteSimplex_iff {K N₁ N₂ : ℕ} {u : DiscreteChannels K N₁ N₂} :
    u ∈ discreteSimplex K N₁ N₂ ↔ (∀ k i, 0 ≤ u k i) ∧ ∀ i, ∑ k, u k i = 1 := by rfl
theorem le_one_of_mem_discreteSimplex {K N₁ N₂ : ℕ} {u : DiscreteChannels K N₁ N₂}
    (hu : u ∈ discreteSimplex K N₁ N₂) (k : Fin K) (i : Fin N₁ × Fin N₂) : u k i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hu.1 j i) (Finset.mem_univ k)).trans_eq (hu.2 i)

theorem uniform_mem_discreteSimplex {K N₁ N₂ : ℕ} (hK : 0 < K) :
    WithLp.toLp 2 (fun _ : Fin K ↦ WithLp.toLp 2 (fun _ : Fin N₁ × Fin N₂ ↦ (1 : ℝ) / K)) ∈
      discreteSimplex K N₁ N₂ := by
  refine ⟨fun _ _ ↦ by positivity, fun _ ↦ ?_⟩
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hK']

theorem discreteSimplex_nonempty {K N₁ N₂ : ℕ} (hK : 0 < K) :
    (discreteSimplex K N₁ N₂).Nonempty := ⟨_, uniform_mem_discreteSimplex hK⟩

theorem convex_discreteSimplex (K N₁ N₂ : ℕ) : Convex ℝ (discreteSimplex K N₁ N₂) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun k i ↦ add_nonneg (mul_nonneg ha (hu.1 k i)) (mul_nonneg hb (hv.1 k i)), fun i ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hu.2 i, hv.2 i, mul_one, hab]

theorem isClosed_discreteSimplex (K N₁ N₂ : ℕ) : IsClosed (discreteSimplex K N₁ N₂) := by
  have hcoord : ∀ (k : Fin K) (i : Fin N₁ × Fin N₂),
      Continuous (fun u : DiscreteChannels K N₁ N₂ ↦ u k i) := fun k i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N₁ × Fin N₂ ↦ ℝ) i).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂) k)).continuous
  have hsum : ∀ (i : Fin N₁ × Fin N₂) (s : Finset (Fin K)),
      Continuous (fun u : DiscreteChannels K N₁ N₂ ↦ ∑ k ∈ s, u k i) := by
    intro i s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert k s hk ih => simp only [Finset.sum_insert hk]; exact (hcoord k i).add ih
  have h1 : IsClosed {u : DiscreteChannels K N₁ N₂ | ∀ k i, 0 ≤ u k i} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ isClosed_Ici.preimage (hcoord k i)
  have h2 : IsClosed {u : DiscreteChannels K N₁ N₂ | ∀ i, ∑ k, u k i = 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (hsum i Finset.univ) continuous_const
  exact h1.inter h2

/-- Extended-nonnegative indicator `i_𝔸 : ℍ^K → ℝ≥0∞` of `discreteSimplex`. -/
def discreteSimplexIndicator {K N₁ N₂ : ℕ} (u : DiscreteChannels K N₁ N₂) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (u ∈ discreteSimplex K N₁ N₂) (Classical.propDecidable _) 0 ∞
theorem discreteSimplexIndicator_def {K N₁ N₂ : ℕ} (u : DiscreteChannels K N₁ N₂) :
    discreteSimplexIndicator u =
      @ite ℝ≥0∞ (u ∈ discreteSimplex K N₁ N₂) (Classical.propDecidable _) 0 ∞ := by rfl
@[simp] theorem discreteSimplexIndicator_of_mem {K N₁ N₂ : ℕ} {u : DiscreteChannels K N₁ N₂}
    (hu : u ∈ discreteSimplex K N₁ N₂) : discreteSimplexIndicator u = 0 := by
  classical simp [discreteSimplexIndicator, hu]
@[simp] theorem discreteSimplexIndicator_of_notMem {K N₁ N₂ : ℕ} {u : DiscreteChannels K N₁ N₂}
    (hu : u ∉ discreteSimplex K N₁ N₂) : discreteSimplexIndicator u = ∞ := by
  classical simp [discreteSimplexIndicator, hu]

/-- `EReal`-valued indicator `i_𝔸 : ℍ^K → EReal` of `discreteSimplex` for proximal calculus. -/
def discreteSimplexIndicatorEReal {K N₁ N₂ : ℕ} (u : DiscreteChannels K N₁ N₂) : EReal :=
  @ite EReal (u ∈ discreteSimplex K N₁ N₂) (Classical.propDecidable _) 0 ⊤
theorem discreteSimplexIndicatorEReal_def {K N₁ N₂ : ℕ} (u : DiscreteChannels K N₁ N₂) :
    discreteSimplexIndicatorEReal u =
      @ite EReal (u ∈ discreteSimplex K N₁ N₂) (Classical.propDecidable _) 0 ⊤ := by rfl
@[simp] theorem coe_discreteSimplexIndicator {K N₁ N₂ : ℕ} (u : DiscreteChannels K N₁ N₂) :
    (discreteSimplexIndicator u : EReal) = discreteSimplexIndicatorEReal u := by
  classical
  by_cases hu : u ∈ discreteSimplex K N₁ N₂ <;>
    simp [discreteSimplexIndicator, discreteSimplexIndicatorEReal, hu]

/-- Twice-differentiable smoothed `ℓ₁` approximation `|u|_{1, ε} = ∑ i, √(u[i]² + ε)` on `ℍ`. -/
def smoothL1 (ε : ℝ) {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) : ℝ :=
  ∑ i : Fin N₁ × Fin N₂, Real.sqrt ((u i) ^ 2 + ε)
theorem smoothL1_def (ε : ℝ) {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) :
    smoothL1 ε u = ∑ i : Fin N₁ × Fin N₂, Real.sqrt ((u i) ^ 2 + ε) := by rfl
theorem smoothL1_pos {ε : ℝ} {N₁ N₂ : ℕ} (hε : 0 < ε) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (u : DiscreteImage N₁ N₂) : 0 < smoothL1 ε u :=
  Finset.sum_pos (fun _ _ ↦ Real.sqrt_pos.mpr (by positivity))
    ⟨(⟨0, hN₁⟩, ⟨0, hN₂⟩), Finset.mem_univ _⟩
theorem smoothL1_ne_zero {ε : ℝ} {N₁ N₂ : ℕ} (hε : 0 < ε) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (u : DiscreteImage N₁ N₂) : smoothL1 ε u ≠ 0 := (smoothL1_pos hε hN₁ hN₂ u).ne'

/-- Smoothed regional channel mean `A(u) = ⟪u, φ⟫_ℝ / |u|_{1, ε}`. -/
def discreteMean (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) : ℝ := ⟪u, φ⟫_ℝ / smoothL1 ε u
theorem discreteMean_def (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    discreteMean ε φ u = ⟪u, φ⟫_ℝ / smoothL1 ε u := by rfl

/-- Single-channel nonlinear data-fitting map `m(u) = u · (A(u) 𝟙 - φ)²` on `ℍ`. -/
def discreteChannelMap (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) : DiscreteImage N₁ N₂ :=
  WithLp.toLp 2 fun i ↦ u i * (discreteMean ε φ u - φ i) ^ 2
theorem discreteChannelMap_def (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    discreteChannelMap ε φ u = WithLp.toLp 2 fun i ↦ u i * (discreteMean ε φ u - φ i) ^ 2 := by
  rfl
@[simp] theorem discreteChannelMap_apply (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) : discreteChannelMap ε φ u i = u i * (discreteMean ε φ u - φ i) ^ 2 := by
  rfl

/-- Multichannel nonlinear data-fitting operator `M : ℍ^K → (ℍ × ℍ)^K`. -/
def discreteFidelityMap (ε : ℝ) {K N₁ N₂ : ℕ} (φ u : DiscreteChannels K N₁ N₂) :
    DiscreteDualField K N₁ N₂ :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2
    (discreteChannelMap ε (φ k) (u k), discreteChannelMap ε (φ k) (discreteOnes N₁ N₂ - u k))
theorem discreteFidelityMap_def (ε : ℝ) {K N₁ N₂ : ℕ} (φ u : DiscreteChannels K N₁ N₂) :
    discreteFidelityMap ε φ u = WithLp.toLp 2 fun k ↦ WithLp.toLp 2
      (discreteChannelMap ε (φ k) (u k),
        discreteChannelMap ε (φ k) (discreteOnes N₁ N₂ - u k)) := by rfl
@[simp] theorem discreteFidelityMap_apply (ε : ℝ) {K N₁ N₂ : ℕ} (φ u : DiscreteChannels K N₁ N₂)
    (k : Fin K) : discreteFidelityMap ε φ u k = WithLp.toLp 2
      (discreteChannelMap ε (φ k) (u k),
        discreteChannelMap ε (φ k) (discreteOnes N₁ N₂ - u k)) := by rfl

/-- On `discreteSimplex`, all entries of `M(u)` are nonnegative. -/
theorem discreteNorm11_fidelityMap_of_mem_simplex (ε : ℝ) {K N₁ N₂ : ℕ}
    (φ : DiscreteChannels K N₁ N₂) {u : DiscreteChannels K N₁ N₂}
    (hu : u ∈ discreteSimplex K N₁ N₂) :
    discreteNorm11 (discreteFidelityMap ε φ u) =
      ∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂,
        (u k i * (discreteMean ε (φ k) (u k) - φ k i) ^ 2 +
          (1 - u k i) * (discreteMean ε (φ k) (discreteOnes N₁ N₂ - u k) - φ k i) ^ 2) := by
  rw [discreteNorm11]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : 0 ≤ 1 - u k i := sub_nonneg.mpr (le_one_of_mem_discreteSimplex hu k i)
  simp only [discreteFidelityMap_apply, discreteChannelMap_apply, PiLp.sub_apply,
    discreteOnes_apply]
  rw [abs_of_nonneg (mul_nonneg (hu.1 k i) (sq_nonneg _)),
    abs_of_nonneg (mul_nonneg h1 (sq_nonneg _))]

/-- Discrete reduced segmentation energy `ℛ_{φ, λ}(u)` valued in `ℝ≥0∞`. -/
def discreteReducedEnergy (ε : ℝ) {K N₁ N₂ : ℕ} (h : ℝ) (φ : DiscreteChannels K N₁ N₂)
    (lam : ℝ) (u : DiscreteChannels K N₁ N₂) : ℝ≥0∞ :=
  discreteSimplexIndicator u + ENNReal.ofReal (lam * ∑ k : Fin K, discreteTV N₁ N₂ h (u k)) +
    ENNReal.ofReal (discreteNorm11 (discreteFidelityMap ε φ u))
theorem discreteReducedEnergy_def (ε : ℝ) {K N₁ N₂ : ℕ} (h : ℝ) (φ : DiscreteChannels K N₁ N₂)
    (lam : ℝ) (u : DiscreteChannels K N₁ N₂) :
    discreteReducedEnergy ε h φ lam u = discreteSimplexIndicator u +
      ENNReal.ofReal (lam * ∑ k : Fin K, discreteTV N₁ N₂ h (u k)) +
      ENNReal.ofReal (discreteNorm11 (discreteFidelityMap ε φ u)) := by rfl
theorem discreteReducedEnergy_of_mem (ε : ℝ) {K N₁ N₂ : ℕ} (h : ℝ) (φ : DiscreteChannels K N₁ N₂)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : DiscreteChannels K N₁ N₂} (hu : u ∈ discreteSimplex K N₁ N₂) :
    discreteReducedEnergy ε h φ lam u =
      ENNReal.ofReal (lam * ∑ k : Fin K, discreteTV N₁ N₂ h (u k) +
        discreteNorm11 (discreteFidelityMap ε φ u)) := by
  have htv : 0 ≤ lam * ∑ k : Fin K, discreteTV N₁ N₂ h (u k) :=
    mul_nonneg hlam (Finset.sum_nonneg fun k _ ↦ discreteTV_nonneg N₁ N₂ h (u k))
  rw [discreteReducedEnergy, discreteSimplexIndicator_of_mem hu, zero_add,
    ENNReal.ofReal_add htv (discreteNorm11_nonneg _)]
@[simp] theorem discreteReducedEnergy_of_notMem (ε : ℝ) {K N₁ N₂ : ℕ} (h : ℝ)
    (φ : DiscreteChannels K N₁ N₂) (lam : ℝ) {u : DiscreteChannels K N₁ N₂}
    (hu : u ∉ discreteSimplex K N₁ N₂) : discreteReducedEnergy ε h φ lam u = ∞ := by
  simp [discreteReducedEnergy, discreteSimplexIndicator_of_notMem hu]

/-! ### 4. Fréchet Derivative `(Dm)(u)`, Adjoint `(Dm)(u)*`, and Counterexamples -/

/-- Coordinatewise diagonal multiplication operator `\mathrm{diag}(w) : ℍ →L[ℝ] ℍ`. -/
def discreteDiag {N₁ N₂ : ℕ} (w : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ w i * v i
      map_add' := fun _ _ ↦ by ext; simp only [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
@[simp] theorem discreteDiag_apply {N₁ N₂ : ℕ} (w v : DiscreteImage N₁ N₂) (i : Fin N₁ × Fin N₂) :
    discreteDiag w v i = w i * v i := by rfl
@[simp] theorem adjoint_discreteDiag {N₁ N₂ : ℕ} (w : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteDiag w) = discreteDiag w := by
  ext v i
  have heq : ContinuousLinearMap.adjoint (discreteDiag w) v = discreteDiag w v := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [discreteImage_inner_apply, discreteDiag_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]

/-- Diagonal operator `T(u) = \mathrm{diag}(A(u) 𝟙 - φ) : ℍ →L[ℝ] ℍ`. -/
def discreteDiagT (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  discreteDiag (discreteMean ε φ u • discreteOnes N₁ N₂ - φ)
theorem discreteDiagT_def (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    discreteDiagT ε φ u = discreteDiag (discreteMean ε φ u • discreteOnes N₁ N₂ - φ) := by rfl
@[simp] theorem discreteDiagT_apply (ε : ℝ) {N₁ N₂ : ℕ} (φ u v : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) : discreteDiagT ε φ u v i = (discreteMean ε φ u - φ i) * v i := by
  simp [discreteDiagT]
@[simp] theorem adjoint_discreteDiagT (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteDiagT ε φ u) = discreteDiagT ε φ u :=
  adjoint_discreteDiag _

/-- Diagonal operator `U(u) = \mathrm{diag}(u) : ℍ →L[ℝ] ℍ`. -/
def discreteDiagU {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ := discreteDiag u
theorem discreteDiagU_def {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) :
    discreteDiagU u = discreteDiag u := by rfl
@[simp] theorem discreteDiagU_apply {N₁ N₂ : ℕ} (u v : DiscreteImage N₁ N₂) (i : Fin N₁ × Fin N₂) :
    discreteDiagU u v i = u i * v i := by rfl
@[simp] theorem adjoint_discreteDiagU {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteDiagU u) = discreteDiagU u := adjoint_discreteDiag _

/-- Riesz gradient `∇|u|_{1, ε}` of `smoothL1 ε`, with entries `u[i] / √(u[i]² + ε)`. -/
def gradSmoothL1 (ε : ℝ) {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) : DiscreteImage N₁ N₂ :=
  WithLp.toLp 2 fun i ↦ u i / Real.sqrt ((u i) ^ 2 + ε)
theorem gradSmoothL1_def (ε : ℝ) {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂) :
    gradSmoothL1 ε u = WithLp.toLp 2 fun i ↦ u i / Real.sqrt ((u i) ^ 2 + ε) := by rfl
@[simp] theorem gradSmoothL1_apply (ε : ℝ) {N₁ N₂ : ℕ} (u : DiscreteImage N₁ N₂)
    (i : Fin N₁ × Fin N₂) : gradSmoothL1 ε u i = u i / Real.sqrt ((u i) ^ 2 + ε) := by rfl

/-- Exact Fréchet derivative of `smoothL1 ε` for `0 < ε`. -/
theorem hasFDerivAt_smoothL1 {ε : ℝ} {N₁ N₂ : ℕ} (hε : 0 < ε) (u : DiscreteImage N₁ N₂) :
    HasFDerivAt (smoothL1 ε) (innerSL ℝ (gradSmoothL1 ε u)) u := by
  have hsum : ∀ i ∈ (Finset.univ : Finset (Fin N₁ × Fin N₂)),
      HasFDerivAt (fun v : DiscreteImage N₁ N₂ ↦ Real.sqrt ((v i) ^ 2 + ε))
        ((u i / Real.sqrt ((u i) ^ 2 + ε)) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N₁ × Fin N₂ ↦ ℝ) i) u := by
    intro i _
    have hsq := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u i).pow 2).add_const ε
    refine (hsq.sqrt (by positivity)).congr_fderiv ?_
    ext δu
    simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < (u i) ^ 2 + ε)]
  have hfn : smoothL1 ε = ∑ i ∈ (Finset.univ : Finset (Fin N₁ × Fin N₂)),
      fun v : DiscreteImage N₁ N₂ ↦ Real.sqrt ((v i) ^ 2 + ε) := by ext v; simp [smoothL1]
  rw [hfn]; refine (HasFDerivAt.sum hsum).congr_fderiv ?_
  ext δu; simp [innerSL_apply_apply, discreteImage_inner_apply]

/-- Exact Fréchet derivative of `discreteMean ε φ` for `0 < ε`, `0 < N₁`, and `0 < N₂`. -/
theorem hasFDerivAt_discreteMean {ε : ℝ} {N₁ N₂ : ℕ} (hε : 0 < ε) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (φ u : DiscreteImage N₁ N₂) :
    HasFDerivAt (discreteMean ε φ)
      (((smoothL1 ε u) ^ 2)⁻¹ •
        innerSL ℝ (smoothL1 ε u • φ - ⟪u, φ⟫_ℝ • gradSmoothL1 ε u)) u := by
  have hnum : HasFDerivAt (fun v : DiscreteImage N₁ N₂ ↦ ⟪v, φ⟫_ℝ) (innerSL ℝ φ) u := by
    have heq : (fun v : DiscreteImage N₁ N₂ ↦ ⟪v, φ⟫_ℝ) = innerSL ℝ φ := by
      ext v; exact real_inner_comm φ v
    rw [heq]; exact (innerSL ℝ φ).hasFDerivAt
  have hne : smoothL1 ε u ≠ 0 := smoothL1_ne_zero hε hN₁ hN₂ u
  have hinv := (hasFDerivAt_inv hne).comp u (hasFDerivAt_smoothL1 hε u)
  have hfn : discreteMean ε φ =
      (fun v : DiscreteImage N₁ N₂ ↦ ⟪v, φ⟫_ℝ) * (fun v ↦ (smoothL1 ε v)⁻¹) := by
    ext v; simp [discreteMean, div_eq_mul_inv]
  rw [hfn]; refine (hnum.mul hinv).congr_fderiv ?_
  ext δu
  simp only [add_apply, smul_apply, comp_apply, Function.comp_apply, toSpanSingleton_apply,
    innerSL_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  field_simp [hne]; ring

/-- Exact rank-one operator `Q(u)` representing the Fréchet derivative of `u ↦ A(u) 𝟙`. -/
def discreteOpQ (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  (toSpanSingleton ℝ (discreteOnes N₁ N₂)).comp
    (((smoothL1 ε u) ^ 2)⁻¹ • innerSL ℝ (smoothL1 ε u • φ - ⟪u, φ⟫_ℝ • gradSmoothL1 ε u))
theorem discreteOpQ_def (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    discreteOpQ ε φ u = (toSpanSingleton ℝ (discreteOnes N₁ N₂)).comp
      (((smoothL1 ε u) ^ 2)⁻¹ • innerSL ℝ (smoothL1 ε u • φ - ⟪u, φ⟫_ℝ • gradSmoothL1 ε u)) := by
  rfl
@[simp] theorem discreteOpQ_apply (ε : ℝ) {N₁ N₂ : ℕ} (φ u δu : DiscreteImage N₁ N₂) :
    discreteOpQ ε φ u δu = (((smoothL1 ε u) ^ 2)⁻¹ *
      ⟪smoothL1 ε u • φ - ⟪u, φ⟫_ℝ • gradSmoothL1 ε u, δu⟫_ℝ) • discreteOnes N₁ N₂ := by
  ext i
  simp only [discreteOpQ, comp_apply, smul_apply, toSpanSingleton_apply, innerSL_apply_apply,
    PiLp.smul_apply, discreteOnes_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul]

/-- Closed-form action of the Hilbert-space adjoint `Q(u)*` on `ℍ`. -/
theorem adjoint_discreteOpQ_apply (ε : ℝ) {N₁ N₂ : ℕ} (φ u w : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteOpQ ε φ u) w =
      (((smoothL1 ε u) ^ 2)⁻¹ * ⟪discreteOnes N₁ N₂, w⟫_ℝ) •
        (smoothL1 ε u • φ - ⟪u, φ⟫_ℝ • gradSmoothL1 ε u) := by
  rw [discreteOpQ, ContinuousLinearMap.adjoint_comp, map_smul,
    ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.adjoint_toSpanSingleton]
  simp [comp_apply, toSpanSingleton_apply, innerSL_apply_apply, mul_smul]

/-- Exact Fréchet derivative `(Dm)(u) = T(u)² + 2 U(u) T(u) Q(u)` of `discreteChannelMap ε φ`. -/
def discreteChannelDeriv (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  (discreteDiagT ε φ u).comp (discreteDiagT ε φ u) +
    (2 : ℝ) • ((discreteDiagU u).comp ((discreteDiagT ε φ u).comp (discreteOpQ ε φ u)))
theorem discreteChannelDeriv_def (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    discreteChannelDeriv ε φ u = (discreteDiagT ε φ u).comp (discreteDiagT ε φ u) +
      (2 : ℝ) • ((discreteDiagU u).comp ((discreteDiagT ε φ u).comp (discreteOpQ ε φ u))) := by rfl

/-- Exact Fréchet differentiability of `discreteChannelMap ε φ` for `0 < ε`, `0 < N₁`, `0 < N₂`. -/
theorem hasFDerivAt_discreteChannelMap {ε : ℝ} {N₁ N₂ : ℕ} (hε : 0 < ε) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (φ u : DiscreteImage N₁ N₂) :
    HasFDerivAt (discreteChannelMap ε φ) (discreteChannelDeriv ε φ u) u := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i; rw [hasFDerivWithinAt_univ]
  have hcoord := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u i
  have hsub := (hasFDerivAt_discreteMean hε hN₁ hN₂ φ u).sub_const (φ i)
  change HasFDerivAt
    (((fun v : DiscreteImage N₁ N₂ ↦ v i) * fun v ↦ (discreteMean ε φ v - φ i) ^ 2)) _ u
  refine (hcoord.mul (hsub.pow 2)).congr_fderiv ?_
  ext δu
  simp only [comp_apply, PiLp.proj_apply, discreteChannelDeriv, add_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, discreteDiagT_apply, discreteDiagU_apply, discreteOpQ_apply,
    discreteOnes_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]; ring

/-- Exact Hilbert-space adjoint formula `(Dm)(u)* = T(u)² + 2 Q(u)* T(u) U(u)`. -/
theorem adjoint_discreteChannelDeriv (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    ContinuousLinearMap.adjoint (discreteChannelDeriv ε φ u) =
      (discreteDiagT ε φ u).comp (discreteDiagT ε φ u) +
        (2 : ℝ) • ((ContinuousLinearMap.adjoint (discreteOpQ ε φ u)).comp
          ((discreteDiagT ε φ u).comp (discreteDiagU u))) := by
  rw [discreteChannelDeriv, map_add, map_smul, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_discreteDiagT,
    adjoint_discreteDiagU, ContinuousLinearMap.comp_assoc]

/-- Literal rank-one operator replacing `gradSmoothL1 ε u` by `|u|_{1, ε}⁻¹ u`. -/
def paperOpQ (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  (toSpanSingleton ℝ (discreteOnes N₁ N₂)).comp
    (((smoothL1 ε u) ^ 2)⁻¹ • innerSL ℝ (smoothL1 ε u • φ - (⟪u, φ⟫_ℝ * (smoothL1 ε u)⁻¹) • u))

/-- Literal derivative formula `T(u)² - 2 U(u) T(u) Q_paper(u)` with negated second term. -/
def paperFormulaChannelDeriv (ε : ℝ) {N₁ N₂ : ℕ} (φ u : DiscreteImage N₁ N₂) :
    DiscreteImage N₁ N₂ →L[ℝ] DiscreteImage N₁ N₂ :=
  (discreteDiagT ε φ u).comp (discreteDiagT ε φ u) -
    (2 : ℝ) • ((discreteDiagU u).comp ((discreteDiagT ε φ u).comp (paperOpQ ε φ u)))

/-- Counterexample on `ℍ = ℝ^{1 × 1}` with `ε = 3`, `u = 𝟙`, and `φ = 𝟙`: the true Fréchet
derivative multiplies by `-1/8`, whereas `paperFormulaChannelDeriv` multiplies by `5/8`. -/
theorem not_hasFDerivAt_paperFormulaChannelDeriv :
    let φ : DiscreteImage 1 1 := discreteOnes 1 1
    let u : DiscreteImage 1 1 := discreteOnes 1 1
    ¬ HasFDerivAt (discreteChannelMap 3 φ) (paperFormulaChannelDeriv 3 φ u) u := by
  intro φ u hbad
  have htrue := hasFDerivAt_discreteChannelMap (ε := 3) (N₁ := 1) (N₂ := 1)
    (by norm_num) (by decide) (by decide) φ u
  have hval := congr_arg (fun L : DiscreteImage 1 1 →L[ℝ] DiscreteImage 1 1 ↦ L u (0, 0))
    (hbad.unique htrue)
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 3) = 2 := by
    rw [show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [paperFormulaChannelDeriv, discreteChannelDeriv, paperOpQ, discreteOpQ, sub_apply,
    add_apply, smul_apply, comp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    discreteDiagT_apply, discreteDiagU_apply, toSpanSingleton_apply, innerSL_apply_apply,
    discreteMean, smoothL1, gradSmoothL1_apply, discreteImage_inner_apply, Fintype.sum_prod_type,
    Fin.sum_univ_one, φ, u, discreteOnes_apply, smul_eq_mul, hsqrt] at hval
  norm_num at hval

/-- Counterexample on `ℍ = ℝ^{2 × 1}` with `ε = 9`, `u = (4, 0)`, `φ = (1, 0)` showing that
`paperOpQ` differs from the exact rank-one operator `discreteOpQ`. -/
theorem paperOpQ_ne_discreteOpQ :
    ∃ φ u : DiscreteImage 2 1, paperOpQ 9 φ u ≠ discreteOpQ 9 φ u := by
  let p0 : Fin 2 × Fin 1 := (0, 0)
  let φ : DiscreteImage 2 1 := WithLp.toLp 2 fun i ↦ if i = p0 then 1 else 0
  let u : DiscreteImage 2 1 := WithLp.toLp 2 fun i ↦ if i = p0 then 4 else 0
  refine ⟨φ, u, fun h ↦ ?_⟩
  have hval := congr_arg (fun L : DiscreteImage 2 1 →L[ℝ] DiscreteImage 2 1 ↦ L φ p0) h
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [paperOpQ, discreteOpQ, comp_apply, smul_apply, toSpanSingleton_apply,
    innerSL_apply_apply, PiLp.smul_apply, PiLp.sub_apply, discreteOnes_apply, smoothL1,
    gradSmoothL1_apply, discreteImage_inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, φ, u, p0, smul_eq_mul] at hval
  norm_num [h25, h9] at hval

/-- Fréchet derivative operator `(DM)(u) : ℍ^K →L[ℝ] (ℍ × ℍ)^K` of `discreteFidelityMap ε φ`. -/
def discreteFidelityDeriv (ε : ℝ) {K N₁ N₂ : ℕ} (φ u : DiscreteChannels K N₁ N₂) :
    DiscreteChannels K N₁ N₂ →L[ℝ] DiscreteDualField K N₁ N₂ :=
  ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin K ↦ DiscreteVectorField N₁ N₂)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun k ↦
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteImage N₁ N₂)
        (DiscreteImage N₁ N₂)).symm.toContinuousLinearMap).comp
        (((discreteChannelDeriv ε (φ k) (u k)).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂) k)).prod
          ((-(discreteChannelDeriv ε (φ k) (discreteOnes N₁ N₂ - u k))).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂) k))))
@[simp] theorem discreteFidelityDeriv_apply (ε : ℝ) {K N₁ N₂ : ℕ}
    (φ u δu : DiscreteChannels K N₁ N₂) (k : Fin K) :
    discreteFidelityDeriv ε φ u δu k =
      WithLp.toLp 2 (discreteChannelDeriv ε (φ k) (u k) (δu k),
        -(discreteChannelDeriv ε (φ k) (discreteOnes N₁ N₂ - u k) (δu k))) := by rfl

/-- Exact Fréchet differentiability of `discreteFidelityMap ε φ` for `0 < ε`, `0 < N₁`, `0 < N₂`. -/
theorem hasFDerivAt_discreteFidelityMap {ε : ℝ} {K N₁ N₂ : ℕ} (hε : 0 < ε) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (φ u : DiscreteChannels K N₁ N₂) :
    HasFDerivAt (discreteFidelityMap ε φ) (discreteFidelityDeriv ε φ u) u := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro k
  rw [hasFDerivWithinAt_univ, ← (WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteImage N₁ N₂)
    (DiscreteImage N₁ N₂)).comp_hasFDerivAt_iff]
  have hproj := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u k
  have h1 := (hasFDerivAt_discreteChannelMap hε hN₁ hN₂ (φ k) (u k)).comp u hproj
  have hsub : HasFDerivAt (fun v : DiscreteChannels K N₁ N₂ ↦ discreteOnes N₁ N₂ - v k)
      (-PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂) k) u := by
    rw [← Pi.sub_def]
    exact ((hasFDerivAt_const (discreteOnes N₁ N₂) u).sub hproj).congr_fderiv (zero_sub _)
  have hc :=
    (hasFDerivAt_discreteChannelMap hε hN₁ hN₂ (φ k) (discreteOnes N₁ N₂ - u k)).comp u hsub
  have h2 : HasFDerivAt
      (discreteChannelMap ε (φ k) ∘ fun v : DiscreteChannels K N₁ N₂ ↦ discreteOnes N₁ N₂ - v k)
      ((-(discreteChannelDeriv ε (φ k) (discreteOnes N₁ N₂ - u k))).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteImage N₁ N₂) k)) u :=
    hc.congr_fderiv ((comp_neg _ _).trans (neg_comp _ _).symm)
  exact (h1.prodMk h2).congr_fderiv rfl

/-- Channelwise formula for the Hilbert-space adjoint `(DM)(u)* : (ℍ × ℍ)^K →L[ℝ] ℍ^K`. -/
@[simp] theorem adjoint_discreteFidelityDeriv_apply (ε : ℝ) {K N₁ N₂ : ℕ}
    (φ u : DiscreteChannels K N₁ N₂) (w : DiscreteDualField K N₁ N₂) (k : Fin K) :
    ContinuousLinearMap.adjoint (discreteFidelityDeriv ε φ u) w k =
      ContinuousLinearMap.adjoint (discreteChannelDeriv ε (φ k) (u k)) (w k).ofLp.1 -
        ContinuousLinearMap.adjoint
          (discreteChannelDeriv ε (φ k) (discreteOnes N₁ N₂ - u k)) (w k).ofLp.2 := by
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [← inner_single_channel k z, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
    Finset.sum_eq_single k]
  · simp only [discreteFidelityDeriv_apply, Pi.single_eq_same, WithLp.prod_inner_apply,
      inner_neg_left, inner_sub_right]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right]
    ring
  · intro j _ hjk; simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

end Papers.arxiv_2202_04680
