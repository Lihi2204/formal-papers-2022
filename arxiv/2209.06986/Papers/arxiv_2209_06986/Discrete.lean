module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2209_06986.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Dynamics of 3D Nilpotent Polynomial Vector Fields

This file formalizes the discrete dynamical system analysis of real $3$-dimensional nilpotent
polynomial vector fields `F : ℝ³ → ℝ³`:

- Case 1 (`a₁₂ = 0`, covering `deg P₂ > 1` and `deg A₁ ≤ 1`): every orbit reaches the unique fixed
  point in three iterations, so there are no `2`-cycles and the fixed point is a global attractor.
- Case 2 (`a₁₂ ≠ 0`, i.e., `deg A₁ = 2`, which forces `deg P₂ = 1`): conjugation by a second
  polynomial automorphism `Ψ₂` reduces `G` to `Hdisc`, yielding a unique fixed point, no `2`-cycles,
  and a `3`-cycle that is not a repeller (both spectrally via a zero eigenvalue of the linearization
  of `F^[3]` and topologically via arbitrarily close points mapped to the cycle in three steps).
- Analysis of linear `P₁` (unique `3`-cycle with multiplier `L₂₂ = 4`), an explicit quadratic `P₁`
  example with an attracting `3`-cycle (`L₂₂ = 0`), and the invariant parabolic surface reached in
  one step.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2209_06986

open Polynomial Filter Topology Set

public section

noncomputable section

private theorem eval_of_natDegree_eq_one {P : Polynomial ℝ} (h : P.natDegree = 1) (s : ℝ) :
    P.eval s = P.leadingCoeff * s + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, h, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Polynomial.leadingCoeff, h]
  ring

private theorem derivative_of_natDegree_eq_one {P : Polynomial ℝ} (h : P.natDegree = 1) :
    Polynomial.derivative P = C P.leadingCoeff := by
  ext n
  cases n with
  | zero =>
    simp [Polynomial.coeff_derivative, Polynomial.leadingCoeff, h]
  | succ k =>
    have hlt : P.natDegree < k + 2 := by omega
    simp [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private theorem contDiff_poly_eval {n : WithTop ℕ∞} (P : Polynomial ℝ) :
    ContDiff ℝ n (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow k)

private theorem minimalPeriod_conj {α β : Type*} {f : α → α} {g : β → β}
    (e : α → β) (eInv : β → α) (hl : ∀ x, eInv (e x) = x)
    (hconj : ∀ x, g (e x) = e (f x)) (x : α) :
    Function.minimalPeriod g (e x) = Function.minimalPeriod f x := by
  have hiter : ∀ n, g^[n] (e x) = e (f^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
  have hper : ∀ n, Function.IsPeriodicPt g n (e x) ↔ Function.IsPeriodicPt f n x := by
    intro n
    change g^[n] (e x) = e x ↔ f^[n] x = x
    rw [hiter n]
    exact ⟨fun h => by simpa [hl] using congrArg eInv h, fun h => congrArg e h⟩
  classical
  simp only [Function.minimalPeriod]
  have heq : (e x ∈ Function.periodicPts g) ↔ (x ∈ Function.periodicPts f) := by
    simp [Function.mem_periodicPts, hper]
  by_cases hx : x ∈ Function.periodicPts f
  · have hgx : e x ∈ Function.periodicPts g := heq.mpr hx
    simp only [hx, hgx, ↓reduceDIte]
    congr 1
    ext n
    simp [hper]
  · have hgx : e x ∉ Function.periodicPts g := fun h => hx (heq.mp h)
    simp [hx, hgx]

namespace NilpotentVectorField

variable (S : NilpotentVectorField)

/-! ### Case 1: `a₁₂ = 0` (`deg P₂ > 1` or `deg A₁ ≤ 1`) -/

/-- Third coordinate of the unique fixed point of `G` when `a₁₂ = 0`. -/
def case1W₀ : ℝ := S.A₃ + S.a₂₀ / S.denom

/-- Second coordinate of the unique fixed point of `G` when `a₁₂ = 0`. -/
def case1V₀ : ℝ := S.P₂.eval S.case1W₀ + S.a₁₀

/-- First coordinate of the unique fixed point of `G` when `a₁₂ = 0`. -/
def case1U₀ : ℝ := S.P₁.eval S.case1V₀

/-- The unique fixed point of `G` when `a₁₂ = 0`. -/
def case1FixedG : Fin 3 → ℝ := ![S.case1U₀, S.case1V₀, S.case1W₀]

theorem case1W₀_def : S.case1W₀ = S.A₃ + S.a₂₀ / S.denom := by unfold case1W₀; rfl
theorem case1V₀_def : S.case1V₀ = S.P₂.eval S.case1W₀ + S.a₁₀ := by unfold case1V₀; rfl
theorem case1U₀_def : S.case1U₀ = S.P₁.eval S.case1V₀ := by unfold case1U₀; rfl

@[simp] theorem case1FixedG_zero : S.case1FixedG 0 = S.case1U₀ := by unfold case1FixedG; rfl
@[simp] theorem case1FixedG_one : S.case1FixedG 1 = S.case1V₀ := by unfold case1FixedG; rfl
@[simp] theorem case1FixedG_two : S.case1FixedG 2 = S.case1W₀ := by unfold case1FixedG; rfl

/-- When `a₁₂ = 0`, three iterations of `G` send every point in `ℝ³` to `case1FixedG`. -/
theorem iterate_G_three_of_a₁₂_eq_zero (ha : S.a₁₂ = 0) (q : Fin 3 → ℝ) :
    S.G^[3] q = S.case1FixedG := by
  have h1_2 : S.G q 2 = S.case1W₀ := by
    simp [ha, case1W₀_def]
  have h2_2 : S.G (S.G q) 2 = S.case1W₀ := by
    simp [ha, case1W₀_def]
  have h2_1 : S.G (S.G q) 1 = S.case1V₀ := by
    simp [ha, h1_2, case1V₀_def]
  change S.G (S.G (S.G q)) = S.case1FixedG
  ext i
  fin_cases i
  · change S.G (S.G (S.G q)) 0 = S.case1U₀
    simp [h2_1, case1U₀_def]
  · change S.G (S.G (S.G q)) 1 = S.case1V₀
    simp [ha, h2_2, case1V₀_def]
  · change S.G (S.G (S.G q)) 2 = S.case1W₀
    simp [ha, case1W₀_def]

/-- When `a₁₂ = 0`, `case1FixedG` is a fixed point of `G`. -/
theorem isFixedPt_G_case1 (ha : S.a₁₂ = 0) : Function.IsFixedPt S.G S.case1FixedG := by
  change S.G S.case1FixedG = S.case1FixedG
  have h := S.iterate_G_three_of_a₁₂_eq_zero ha (S.G S.case1FixedG)
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
    S.iterate_G_three_of_a₁₂_eq_zero ha S.case1FixedG] at h
  exact h

/-- When `a₁₂ = 0`, `case1FixedG` is the unique fixed point of `G`. -/
theorem isFixedPt_G_iff_of_a₁₂_eq_zero (ha : S.a₁₂ = 0) (q : Fin 3 → ℝ) :
    Function.IsFixedPt S.G q ↔ q = S.case1FixedG := by
  constructor
  · intro hq
    have h3 : S.G^[3] q = q := hq.iterate 3
    rw [S.iterate_G_three_of_a₁₂_eq_zero ha q] at h3
    exact h3.symm
  · rintro rfl
    exact S.isFixedPt_G_case1 ha

/-- When `a₁₂ = 0`, every `2`-periodic point of `G` is the unique fixed point `case1FixedG`. -/
theorem no_two_cycles_G_of_a₁₂_eq_zero (ha : S.a₁₂ = 0) {q : Fin 3 → ℝ}
    (hq : Function.IsPeriodicPt S.G 2 q) : q = S.case1FixedG := by
  have h4 : S.G^[4] q = q := by
    change S.G^[2] (S.G^[2] q) = q
    rw [hq, hq]
  have h4' : S.G^[4] q = S.case1FixedG := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
      S.iterate_G_three_of_a₁₂_eq_zero ha q]
    exact S.isFixedPt_G_case1 ha
  rw [← h4, h4']

/-- When `a₁₂ = 0`, three iterations of `F` send every point in `ℝ³` to `Ψ (case1FixedG)`. -/
theorem iterate_F_three_of_a₁₂_eq_zero (ha : S.a₁₂ = 0) (p : Fin 3 → ℝ) :
    S.F^[3] p = S.Psi S.case1FixedG := by
  have h := S.iterate_F_Psi 3 (S.PsiInv p)
  rw [S.Psi_PsiInv, S.iterate_G_three_of_a₁₂_eq_zero ha] at h
  exact h

/-! ### Case 2: `a₁₂ ≠ 0` (`deg A₁ = 2`, which forces `deg P₂ = 1`) -/

/-- Auxiliary constant `α = P₂(0) + a₁₀` for the second conjugation in the quadratic `A₁` case. -/
def alpha : ℝ := S.P₂.coeff 0 + S.a₁₀

/-- Auxiliary constant `ν = p₂ A₃ + a₂₀ + α` appearing in the twice-conjugated discrete map. -/
def nu : ℝ := S.p₂ * S.A₃ + S.a₂₀ + S.alpha

theorem alpha_def : S.alpha = S.P₂.coeff 0 + S.a₁₀ := by unfold alpha; rfl
theorem nu_def : S.nu = S.p₂ * S.A₃ + S.a₂₀ + S.alpha := by unfold nu; rfl

/-- Second polynomial automorphism `Ψ₂ : ℝ³ → ℝ³` conjugating `G` to `Hdisc`. -/
def Psi₂ (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 + S.P₁.eval (q 1),
    q 1,
    (q 2 + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) + 2 * q 0) - S.alpha) / S.p₂]

/-- Inverse `Ψ₂⁻¹ : ℝ³ → ℝ³` of the second polynomial automorphism. -/
def Psi₂Inv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 - S.P₁.eval (q 1),
    q 1,
    S.p₂ * q 2 + S.alpha + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) - 2 * q 0)]

/-- Twice-conjugated discrete map `H = Ψ₂⁻¹ ∘ G ∘ Ψ₂` on `ℝ³`. -/
def Hdisc (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![S.P₁.eval (q 1) - S.P₁.eval (q 2),
    q 2,
    S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) ^ 2 + S.nu]

@[simp] theorem Psi₂_apply_zero (q : Fin 3 → ℝ) : S.Psi₂ q 0 = q 0 + S.P₁.eval (q 1) := by
  unfold Psi₂; rfl
@[simp] theorem Psi₂_apply_one (q : Fin 3 → ℝ) : S.Psi₂ q 1 = q 1 := by
  unfold Psi₂; rfl
@[simp] theorem Psi₂_apply_two (q : Fin 3 → ℝ) :
    S.Psi₂ q 2 =
      (q 2 + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) + 2 * q 0) - S.alpha) / S.p₂ := by
  unfold Psi₂; rfl

@[simp] theorem Psi₂Inv_apply_zero (q : Fin 3 → ℝ) : S.Psi₂Inv q 0 = q 0 - S.P₁.eval (q 1) := by
  unfold Psi₂Inv; rfl
@[simp] theorem Psi₂Inv_apply_one (q : Fin 3 → ℝ) : S.Psi₂Inv q 1 = q 1 := by
  unfold Psi₂Inv; rfl
@[simp] theorem Psi₂Inv_apply_two (q : Fin 3 → ℝ) :
    S.Psi₂Inv q 2 =
      S.p₂ * q 2 + S.alpha + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) - 2 * q 0) := by
  unfold Psi₂Inv; rfl

@[simp] theorem Hdisc_apply_zero (q : Fin 3 → ℝ) :
    S.Hdisc q 0 = S.P₁.eval (q 1) - S.P₁.eval (q 2) := by
  unfold Hdisc; rfl
@[simp] theorem Hdisc_apply_one (q : Fin 3 → ℝ) : S.Hdisc q 1 = q 2 := by
  unfold Hdisc; rfl
@[simp] theorem Hdisc_apply_two (q : Fin 3 → ℝ) :
    S.Hdisc q 2 = S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) ^ 2 + S.nu := by
  unfold Hdisc; rfl

/-- Right inverse identity `Ψ₂ (Ψ₂⁻¹ q) = q`. -/
@[simp] theorem Psi₂_Psi₂Inv (q : Fin 3 → ℝ) : S.Psi₂ (S.Psi₂Inv q) = q := by
  have hp2 : S.p₂ ≠ 0 := S.p₂_ne_zero
  ext i
  fin_cases i
  · change S.Psi₂ (S.Psi₂Inv q) 0 = q 0
    simp
  · change S.Psi₂ (S.Psi₂Inv q) 1 = q 1
    simp
  · change S.Psi₂ (S.Psi₂Inv q) 2 = q 2
    simp only [Psi₂_apply_two, Psi₂Inv_apply_zero, Psi₂Inv_apply_one, Psi₂Inv_apply_two]
    field_simp [hp2]
    ring

/-- Left inverse identity `Ψ₂⁻¹ (Ψ₂ q) = q`. -/
@[simp] theorem Psi₂Inv_Psi₂ (q : Fin 3 → ℝ) : S.Psi₂Inv (S.Psi₂ q) = q := by
  have hp2 : S.p₂ ≠ 0 := S.p₂_ne_zero
  ext i
  fin_cases i
  · change S.Psi₂Inv (S.Psi₂ q) 0 = q 0
    simp
  · change S.Psi₂Inv (S.Psi₂ q) 1 = q 1
    simp
  · change S.Psi₂Inv (S.Psi₂ q) 2 = q 2
    simp only [Psi₂Inv_apply_two, Psi₂_apply_zero, Psi₂_apply_one, Psi₂_apply_two]
    field_simp [hp2]
    ring

theorem contDiff_Psi₂ {n : WithTop ℕ∞} : ContDiff ℝ n S.Psi₂ := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · change ContDiff ℝ n (fun q : Fin 3 → ℝ => q 0 + S.P₁.eval (q 1))
    exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).add
      ((contDiff_poly_eval S.P₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  · change ContDiff ℝ n (fun q : Fin 3 → ℝ =>
      (q 2 + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) + 2 * q 0) - S.alpha) / S.p₂)
    have hP : ContDiff ℝ n (fun q : Fin 3 → ℝ => S.P₁.eval (q 1)) :=
      (contDiff_poly_eval S.P₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
    have h0 : ContDiff ℝ n (fun q : Fin 3 → ℝ => q 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
    have h2 : ContDiff ℝ n (fun q : Fin 3 → ℝ => q 2) :=
      contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
    exact (((h2.add ((contDiff_const.mul hP).mul (hP.add (contDiff_const.mul h0)))).sub
      contDiff_const).div_const S.p₂)

theorem contDiff_Psi₂Inv {n : WithTop ℕ∞} : ContDiff ℝ n S.Psi₂Inv := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · change ContDiff ℝ n (fun q : Fin 3 → ℝ => q 0 - S.P₁.eval (q 1))
    exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).sub
      ((contDiff_poly_eval S.P₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  · change ContDiff ℝ n (fun q : Fin 3 → ℝ =>
      S.p₂ * q 2 + S.alpha + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) - 2 * q 0))
    have hP : ContDiff ℝ n (fun q : Fin 3 → ℝ => S.P₁.eval (q 1)) :=
      (contDiff_poly_eval S.P₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
    have h0 : ContDiff ℝ n (fun q : Fin 3 → ℝ => q 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
    have h2 : ContDiff ℝ n (fun q : Fin 3 → ℝ => q 2) :=
      contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
    exact ((contDiff_const.mul h2).add contDiff_const).add
      ((contDiff_const.mul hP).mul (hP.sub (contDiff_const.mul h0)))

/-- Second conjugation identity: when `a₁₂ ≠ 0`, `Ψ₂⁻¹ ∘ G ∘ Ψ₂ = Hdisc`. -/
theorem Psi₂Inv_comp_G_comp_Psi₂ (ha : S.a₁₂ ≠ 0) (q : Fin 3 → ℝ) :
    S.Psi₂Inv (S.G (S.Psi₂ q)) = S.Hdisc q := by
  have hd2 : S.P₂.natDegree = 1 := by
    simpa [S.d₂_eq] using S.d₂_eq_one_of_a₁₂_ne_zero ha
  have hdenom : S.denom = S.p₂ := by
    rw [S.denom_eq, S.d₂_eq, hd2]
    simp
  have hp2 : S.p₂ ≠ 0 := S.p₂_ne_zero
  have hP2eval : ∀ s : ℝ, S.P₂.eval s = S.p₂ * s + S.P₂.coeff 0 := fun s => by
    simpa [S.p₂_eq] using eval_of_natDegree_eq_one hd2 s
  have hG1 : S.G (S.Psi₂ q) 1 = q 2 := by
    simp only [G_apply_one, Psi₂_apply_zero, Psi₂_apply_one, Psi₂_apply_two, hP2eval, alpha_def]
    field_simp [hp2]
    ring
  ext i
  fin_cases i
  · change S.Psi₂Inv (S.G (S.Psi₂ q)) 0 = S.Hdisc q 0
    simp [hG1]
  · change S.Psi₂Inv (S.G (S.Psi₂ q)) 1 = S.Hdisc q 1
    simp [hG1]
  · change S.Psi₂Inv (S.G (S.Psi₂ q)) 2 = S.Hdisc q 2
    simp only [Psi₂Inv_apply_two, G_apply_zero, G_apply_two, Psi₂_apply_one, hG1, hdenom,
      Hdisc_apply_two, nu_def]
    field_simp [hp2]
    ring

/-- Iterate conjugacy between `G` and `Hdisc` via `Ψ₂` when `a₁₂ ≠ 0`. -/
theorem iterate_G_Psi₂ (ha : S.a₁₂ ≠ 0) (n : ℕ) (q : Fin 3 → ℝ) :
    S.G^[n] (S.Psi₂ q) = S.Psi₂ (S.Hdisc^[n] q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : S.G (S.Psi₂ q) = S.Psi₂ (S.Hdisc q) := by
      rw [← S.Psi₂Inv_comp_G_comp_Psi₂ ha q, S.Psi₂_Psi₂Inv]
    rw [hstep, ih]

/-- Iterate conjugacy between `F` and `Hdisc` via `Ψ ∘ Ψ₂` when `a₁₂ ≠ 0`. -/
theorem iterate_F_Psi_Psi₂ (ha : S.a₁₂ ≠ 0) (n : ℕ) (q : Fin 3 → ℝ) :
    S.F^[n] (S.Psi (S.Psi₂ q)) = S.Psi (S.Psi₂ (S.Hdisc^[n] q)) := by
  rw [S.iterate_F_Psi, S.iterate_G_Psi₂ ha]

/-- The unique fixed point of `Hdisc` is `(0, ν, ν)`. -/
theorem isFixedPt_Hdisc_iff (q : Fin 3 → ℝ) :
    Function.IsFixedPt S.Hdisc q ↔ q = ![0, S.nu, S.nu] := by
  constructor
  · intro hq
    have h0 : S.P₁.eval (q 1) - S.P₁.eval (q 2) = q 0 := by
      simpa using congrFun hq 0
    have h1 : q 2 = q 1 := by
      simpa using congrFun hq 1
    have h2 : S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) ^ 2 + S.nu = q 2 := by
      simpa using congrFun hq 2
    have hq0 : q 0 = 0 := by
      rw [h1] at h0
      linarith
    have hq1 : q 1 = S.nu := by
      rw [h1] at h2
      simpa using h2.symm
    have hq2 : q 2 = S.nu := by rw [h1, hq1]
    ext i
    fin_cases i
    · exact hq0
    · exact hq1
    · exact hq2
  · rintro rfl
    change S.Hdisc ![0, S.nu, S.nu] = ![0, S.nu, S.nu]
    ext i
    fin_cases i <;> simp

/-- Every `2`-periodic point of `Hdisc` is the unique fixed point `(0, ν, ν)`. -/
theorem no_two_cycles_Hdisc {q : Fin 3 → ℝ} (hq : Function.IsPeriodicPt S.Hdisc 2 q) :
    q = ![0, S.nu, S.nu] := by
  have hq' : S.Hdisc (S.Hdisc q) = q := hq
  have h1 : S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) ^ 2 + S.nu = q 1 := by
    simpa using congrFun hq' 1
  have h0 : S.P₁.eval (q 2) - S.P₁.eval (q 1) = q 0 := by
    have := congrFun hq' 0
    simp only [Hdisc_apply_zero, Hdisc_apply_one, Hdisc_apply_two] at this
    rw [h1] at this
    exact this
  have h2 : S.a₁₂ * (S.P₁.eval (q 2) - S.P₁.eval (q 1)) ^ 2 + S.nu = q 2 := by
    have := congrFun hq' 2
    simp only [Hdisc_apply_two, Hdisc_apply_one] at this
    rw [h1] at this
    exact this
  have h12 : q 1 = q 2 := by
    have hsq : (S.P₁.eval (q 1) - S.P₁.eval (q 2)) ^ 2 =
        (S.P₁.eval (q 2) - S.P₁.eval (q 1)) ^ 2 := by ring
    linarith
  have hq0 : q 0 = 0 := by
    rw [h12] at h0
    linarith
  have hq2 : q 2 = S.nu := by
    rw [h12] at h2
    simpa using h2.symm
  have hq1 : q 1 = S.nu := by rw [h12, hq2]
  ext i
  fin_cases i
  · exact hq0
  · exact hq1
  · exact hq2

/-! ### Existence of a `3`-cycle via the polynomial `h` -/

/-- The univariate polynomial `h(s) = a₁₂ (P₁(s) - P₁(ν))² + ν - s` governing `3`-cycles. -/
def hPoly : Polynomial ℝ :=
  C S.a₁₂ * (S.P₁ - C (S.P₁.eval S.nu)) ^ 2 + C S.nu - X

theorem hPoly_def :
    S.hPoly = C S.a₁₂ * (S.P₁ - C (S.P₁.eval S.nu)) ^ 2 + C S.nu - X := by
  unfold hPoly; rfl

@[simp] theorem eval_hPoly (s : ℝ) :
    S.hPoly.eval s = S.a₁₂ * (S.P₁.eval s - S.P₁.eval S.nu) ^ 2 + S.nu - s := by
  simp [hPoly]

theorem eval_hPoly_nu : S.hPoly.eval S.nu = 0 := by
  simp

theorem eval_derivative_hPoly (s : ℝ) :
    (Polynomial.derivative S.hPoly).eval s =
      2 * S.a₁₂ * (S.P₁.eval s - S.P₁.eval S.nu) * (Polynomial.derivative S.P₁).eval s - 1 := by
  have hd : HasDerivAt (fun x => S.hPoly.eval x)
      (2 * S.a₁₂ * (S.P₁.eval s - S.P₁.eval S.nu) * (Polynomial.derivative S.P₁).eval s - 1) s := by
    have hP : HasDerivAt (fun x => S.P₁.eval x - S.P₁.eval S.nu)
        ((Polynomial.derivative S.P₁).eval s) s :=
      (S.P₁.hasDerivAt s).sub_const (S.P₁.eval S.nu)
    have hsq : HasDerivAt (fun x => (S.P₁.eval x - S.P₁.eval S.nu) ^ 2)
        (2 * (S.P₁.eval s - S.P₁.eval S.nu) ^ (2 - 1) * (Polynomial.derivative S.P₁).eval s) s :=
      hP.pow 2
    have hmul : HasDerivAt (fun x => S.a₁₂ * (S.P₁.eval x - S.P₁.eval S.nu) ^ 2 + S.nu - x)
        (S.a₁₂ * (2 * (S.P₁.eval s - S.P₁.eval S.nu) ^ (2 - 1) *
          (Polynomial.derivative S.P₁).eval s) - 1) s :=
      ((hsq.const_mul S.a₁₂).add_const S.nu).sub (hasDerivAt_id s)
    have hfun : (fun x => S.a₁₂ * (S.P₁.eval x - S.P₁.eval S.nu) ^ 2 + S.nu - x) =
        (fun x => S.hPoly.eval x) := by
      funext x
      exact (S.eval_hPoly x).symm
    rw [hfun] at hmul
    convert hmul using 1
    ring
  exact (S.hPoly.hasDerivAt s).unique hd

theorem eval_derivative_hPoly_nu : (Polynomial.derivative S.hPoly).eval S.nu = -1 := by
  rw [S.eval_derivative_hPoly]
  ring

theorem natDegree_hPoly (ha : S.a₁₂ ≠ 0) : S.hPoly.natDegree = 2 * S.P₁.natDegree := by
  set Q : Polynomial ℝ := S.P₁ - C (S.P₁.eval S.nu)
  have hQdeg : Q.natDegree = S.P₁.natDegree := by
    dsimp [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    simpa using S.d₁_pos
  have hQne : Q ≠ 0 := by
    intro h0
    have := S.d₁_pos
    rw [S.d₁_eq, ← hQdeg, h0] at this
    simp at this
  have hQ2deg : (Q ^ 2).natDegree = 2 * S.P₁.natDegree := by
    rw [Polynomial.natDegree_pow, hQdeg]
  have hmuldeg : (C S.a₁₂ * Q ^ 2).natDegree = 2 * S.P₁.natDegree := by
    rw [Polynomial.natDegree_C_mul ha, hQ2deg]
  have hlin : (C S.nu - X : Polynomial ℝ).natDegree ≤ 1 := by
    compute_degree!
  have hlt : (C S.nu - X : Polynomial ℝ).natDegree < (C S.a₁₂ * Q ^ 2).natDegree := by
    have hd1 : 1 ≤ S.P₁.natDegree := S.hP₁
    omega
  have hEq : S.hPoly = C S.a₁₂ * Q ^ 2 + (C S.nu - X) := by
    rw [hPoly_def]
    ring
  rw [hEq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmuldeg]

theorem leadingCoeff_hPoly (ha : S.a₁₂ ≠ 0) : S.hPoly.leadingCoeff = S.a₁₂ * S.p₁ ^ 2 := by
  set Q : Polynomial ℝ := S.P₁ - C (S.P₁.eval S.nu)
  have hQdeg : Q.natDegree = S.P₁.natDegree := by
    dsimp [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    simpa using S.d₁_pos
  have hQlc : Q.leadingCoeff = S.p₁ := by
    dsimp [Q]
    rw [S.p₁_eq]
    apply Polynomial.leadingCoeff_sub_of_degree_lt
    exact lt_of_le_of_lt Polynomial.degree_C_le (by
      rw [Polynomial.degree_eq_natDegree S.P₁_ne_zero]
      have hd1 : 0 < S.P₁.natDegree := by simpa [S.d₁_eq] using S.d₁_pos
      exact_mod_cast hd1)
  have hmuldeg : (C S.a₁₂ * Q ^ 2).natDegree = 2 * S.P₁.natDegree := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_pow, hQdeg]
  have hlin : (C S.nu - X : Polynomial ℝ).natDegree ≤ 1 := by
    compute_degree!
  have hlt : (C S.nu - X : Polynomial ℝ).natDegree < (C S.a₁₂ * Q ^ 2).natDegree := by
    have hd1 : 1 ≤ S.P₁.natDegree := S.hP₁
    omega
  have hEq : S.hPoly = (C S.nu - X) + C S.a₁₂ * Q ^ 2 := by
    rw [hPoly_def]
    ring
  rw [hEq, Polynomial.leadingCoeff_add_of_degree_lt]
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, hQlc]
  · apply Polynomial.degree_lt_degree
    exact hlt

/-- When `a₁₂ ≠ 0`, `h` has a real root `s₀ ≠ ν`. -/
theorem exists_root_hPoly_ne_nu (ha : S.a₁₂ ≠ 0) :
    ∃ s₀ : ℝ, s₀ ≠ S.nu ∧ S.hPoly.eval s₀ = 0 := by
  have hderiv : HasDerivAt (fun s => S.hPoly.eval s) (-1) S.nu := by
    simpa [S.eval_derivative_hPoly_nu] using S.hPoly.hasDerivAt S.nu
  have htend := hasDerivAt_iff_tendsto.mp hderiv
  rw [Metric.tendsto_nhds] at htend
  have hev := htend (1 / 2) (by norm_num)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  have hε_lt : ε < δ := by dsimp [ε]; linarith
  have hneg_right : S.hPoly.eval (S.nu + ε) < 0 := by
    have hd : dist (S.nu + ε) S.nu < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      exact hε_lt
    have hb := hball hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    simp only [Real.norm_eq_abs, smul_eq_mul, add_sub_cancel_left, S.eval_hPoly_nu, sub_zero,
      abs_of_pos hε] at hb
    have hmul : |S.hPoly.eval (S.nu + ε) - ε * -1| < (1 / 2) * ε := by
      have h1 : ε⁻¹ * |S.hPoly.eval (S.nu + ε) - ε * -1| * ε < (1 / 2) * ε :=
        mul_lt_mul_of_pos_right hb hε
      rwa [mul_comm ε⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hε), mul_one] at h1
    have hup := (abs_lt.mp hmul).2
    linarith
  have hpos_left : 0 < S.hPoly.eval (S.nu - ε) := by
    have hd : dist (S.nu - ε) S.nu < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε]
      exact hε_lt
    have hb := hball hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    simp only [Real.norm_eq_abs, smul_eq_mul, sub_sub_cancel_left, S.eval_hPoly_nu, sub_zero,
      abs_neg, abs_of_pos hε] at hb
    have hmul : |S.hPoly.eval (S.nu - ε) - -ε * -1| < (1 / 2) * ε := by
      have h1 : ε⁻¹ * |S.hPoly.eval (S.nu - ε) - -ε * -1| * ε < (1 / 2) * ε :=
        mul_lt_mul_of_pos_right hb hε
      rwa [mul_comm ε⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hε), mul_one] at h1
    have hlo := (abs_lt.mp hmul).1
    linarith
  have hdeg_pos : 0 < S.hPoly.degree := by
    have hne : S.hPoly ≠ 0 := by
      intro h0
      have := S.eval_derivative_hPoly_nu
      simp [h0] at this
    rw [Polynomial.degree_eq_natDegree hne, S.natDegree_hPoly ha]
    have hd1 : 0 < S.P₁.natDegree := by simpa [S.d₁_eq] using S.d₁_pos
    exact_mod_cast (by omega : 0 < 2 * S.P₁.natDegree)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · -- Case `a₁₂ < 0`: `h(-t) → -∞` as `t → +∞`, find root in `[-M, ν - ε]`.
    set Q : Polynomial ℝ := S.hPoly.comp (-X)
    have hQeval : ∀ t : ℝ, Q.eval t = S.hPoly.eval (-t) := fun t => by
      simp [Q]
    have hQnat : Q.natDegree = S.hPoly.natDegree := by
      dsimp [Q]
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    have hQdeg_pos : 0 < Q.degree := by
      have hQne : Q ≠ 0 := by
        intro h0
        have := congrArg (fun p : Polynomial ℝ => p.eval (-(S.nu - ε))) h0
        rw [hQeval, neg_neg, Polynomial.eval_zero] at this
        linarith
      rw [Polynomial.degree_eq_natDegree hQne, hQnat, S.natDegree_hPoly ha]
      have hd1 : 0 < S.P₁.natDegree := by simpa [S.d₁_eq] using S.d₁_pos
      exact_mod_cast (by omega : 0 < 2 * S.P₁.natDegree)
    have hQlc : Q.leadingCoeff = S.hPoly.leadingCoeff := by
      have hne : (-X : Polynomial ℝ).natDegree ≠ 0 := by
        simp [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      dsimp [Q]
      rw [Polynomial.leadingCoeff_comp hne, Polynomial.leadingCoeff_neg,
        Polynomial.leadingCoeff_X, S.natDegree_hPoly ha, pow_mul, neg_one_sq, one_pow, mul_one]
    have hQlc_neg : Q.leadingCoeff ≤ 0 := by
      rw [hQlc, S.leadingCoeff_hPoly ha]
      have hp1sq : 0 ≤ S.p₁ ^ 2 := sq_nonneg S.p₁
      nlinarith
    have htendBot : Tendsto (fun t : ℝ => Q.eval t) atTop atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hQdeg_pos hQlc_neg
    have hevBot : ∀ᶠ t : ℝ in atTop, Q.eval t < 0 := htendBot (Iio_mem_atBot 0)
    rw [eventually_atTop] at hevBot
    obtain ⟨M₀, hM₀⟩ := hevBot
    set M := max M₀ (-(S.nu - ε) + 1)
    have hM_neg : S.hPoly.eval (-M) < 0 := by
      rw [← hQeval M]
      exact hM₀ M (le_max_left _ _)
    have hle : -M ≤ S.nu - ε := by
      have : -(S.nu - ε) + 1 ≤ M := le_max_right _ _
      linarith
    have hmem : (0 : ℝ) ∈ Icc (S.hPoly.eval (-M)) (S.hPoly.eval (S.nu - ε)) :=
      ⟨le_of_lt hM_neg, le_of_lt hpos_left⟩
    have hcont : ContinuousOn (fun s => S.hPoly.eval s) (Icc (-M) (S.nu - ε)) :=
      (contDiff_poly_eval (n := 0) S.hPoly).continuous.continuousOn
    obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := intermediate_value_Icc hle hcont hmem
    refine ⟨s₀, ?_, hs₀_zero⟩
    have : s₀ ≤ S.nu - ε := hs₀_mem.2
    linarith
  · -- Case `a₁₂ > 0`: `h(t) → +∞` as `t → +∞`, find root in `[ν + ε, M]`.
    have hlc_pos : 0 ≤ S.hPoly.leadingCoeff := by
      rw [S.leadingCoeff_hPoly ha]
      exact mul_nonneg (le_of_lt hpos) (sq_nonneg S.p₁)
    have htendTop : Tendsto (fun t : ℝ => S.hPoly.eval t) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc_pos
    have hevTop : ∀ᶠ t : ℝ in atTop, 0 < S.hPoly.eval t := htendTop (Ioi_mem_atTop 0)
    rw [eventually_atTop] at hevTop
    obtain ⟨M₀, hM₀⟩ := hevTop
    set M := max M₀ (S.nu + ε + 1)
    have hM_pos : 0 < S.hPoly.eval M := hM₀ M (le_max_left _ _)
    have hle : S.nu + ε ≤ M := by
      have : S.nu + ε + 1 ≤ M := le_max_right _ _
      linarith
    have hmem : (0 : ℝ) ∈ Icc (S.hPoly.eval (S.nu + ε)) (S.hPoly.eval M) :=
      ⟨le_of_lt hneg_right, le_of_lt hM_pos⟩
    have hcont : ContinuousOn (fun s => S.hPoly.eval s) (Icc (S.nu + ε) M) :=
      (contDiff_poly_eval (n := 0) S.hPoly).continuous.continuousOn
    obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := intermediate_value_Icc hle hcont hmem
    refine ⟨s₀, ?_, hs₀_zero⟩
    have : S.nu + ε ≤ s₀ := hs₀_mem.1
    linarith

/-! ### Explicit `3`-cycle of `Hdisc` and its minimal period -/

theorem Hdisc_three_cycle_step1 {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    S.Hdisc ![0, s₀, S.nu] = ![S.P₁.eval s₀ - S.P₁.eval S.nu, S.nu, s₀] := by
  have heq : S.a₁₂ * (S.P₁.eval s₀ - S.P₁.eval S.nu) ^ 2 + S.nu = s₀ := by
    rw [S.eval_hPoly] at hs
    linarith
  ext i
  fin_cases i <;> simp [heq]

theorem Hdisc_three_cycle_step2 {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    S.Hdisc^[2] ![0, s₀, S.nu] = ![S.P₁.eval S.nu - S.P₁.eval s₀, s₀, s₀] := by
  have heq : S.a₁₂ * (S.P₁.eval S.nu - S.P₁.eval s₀) ^ 2 + S.nu = s₀ := by
    rw [S.eval_hPoly] at hs
    have hsq : (S.P₁.eval S.nu - S.P₁.eval s₀) ^ 2 = (S.P₁.eval s₀ - S.P₁.eval S.nu) ^ 2 := by ring
    linarith
  change S.Hdisc (S.Hdisc ![0, s₀, S.nu]) = _
  rw [S.Hdisc_three_cycle_step1 hs]
  ext i
  fin_cases i <;> simp [heq]

theorem Hdisc_three_cycle_step3 {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    S.Hdisc^[3] ![0, s₀, S.nu] = ![0, s₀, S.nu] := by
  change S.Hdisc (S.Hdisc^[2] ![0, s₀, S.nu]) = _
  rw [S.Hdisc_three_cycle_step2 hs]
  ext i
  fin_cases i <;> simp

theorem minimalPeriod_Hdisc_three_cycle {s₀ : ℝ} (hne : s₀ ≠ S.nu) (hs : S.hPoly.eval s₀ = 0) :
    Function.minimalPeriod S.Hdisc ![0, s₀, S.nu] = 3 := by
  set p₀ : Fin 3 → ℝ := ![0, s₀, S.nu]
  have hper3 : Function.IsPeriodicPt S.Hdisc 3 p₀ := S.Hdisc_three_cycle_step3 hs
  have hdvd : Function.minimalPeriod S.Hdisc p₀ ∣ 3 := hper3.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod S.Hdisc p₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by norm_num, hper3⟩
  have hle : Function.minimalPeriod S.Hdisc p₀ ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : Function.minimalPeriod S.Hdisc p₀ ≠ 1 := by
    intro h1
    have hfix : S.Hdisc p₀ = p₀ := by
      simpa [h1] using Function.iterate_minimalPeriod (f := S.Hdisc) (x := p₀)
    have hcoord := congrFun hfix 1
    simp [p₀] at hcoord
    exact hne hcoord.symm
  have hne2 : Function.minimalPeriod S.Hdisc p₀ ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    omega
  omega

theorem minimalPeriod_F_three_cycle (ha : S.a₁₂ ≠ 0) {s₀ : ℝ}
    (hne : s₀ ≠ S.nu) (hs : S.hPoly.eval s₀ = 0) :
    Function.minimalPeriod S.F (S.Psi (S.Psi₂ ![0, s₀, S.nu])) = 3 := by
  have hconj : ∀ x : Fin 3 → ℝ,
      S.F (S.Psi (S.Psi₂ x)) = S.Psi (S.Psi₂ (S.Hdisc x)) := fun x => by
    simpa using S.iterate_F_Psi_Psi₂ ha 1 x
  have hl : ∀ x : Fin 3 → ℝ, S.Psi₂Inv (S.PsiInv (S.Psi (S.Psi₂ x))) = x := fun x => by
    simp
  rw [minimalPeriod_conj (fun x => S.Psi (S.Psi₂ x)) (fun y => S.Psi₂Inv (S.PsiInv y)) hl hconj]
  exact S.minimalPeriod_Hdisc_three_cycle hne hs

/-! ### Linearization of `Hdisc` and non-repeller property of the `3`-cycle -/

/-- Jacobian matrix `DH(q)` of the twice-conjugated discrete map `Hdisc` at `q ∈ ℝ³`. -/
def DH (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (Polynomial.derivative S.P₁).eval (q 1), -((Polynomial.derivative S.P₁).eval (q 2));
     0, 0, 1;
     0, 2 * S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) * (Polynomial.derivative S.P₁).eval (q 1),
        -2 * S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) * (Polynomial.derivative S.P₁).eval (q 2)]

/-- The `(2, 2)` entry (in `1`-based indexing) `L₂₂(s₀)` of the linearization of `Hdisc^[3]` at
`(0, s₀, ν)`. -/
def L₂₂ (s₀ : ℝ) : ℝ :=
  4 * S.a₁₂ ^ 2 * (S.P₁.eval s₀ - S.P₁.eval S.nu) ^ 2 * ((Polynomial.derivative S.P₁).eval s₀) ^ 2

theorem L₂₂_def (s₀ : ℝ) :
    S.L₂₂ s₀ =
      4 * S.a₁₂ ^ 2 * (S.P₁.eval s₀ - S.P₁.eval S.nu) ^ 2 *
        ((Polynomial.derivative S.P₁).eval s₀) ^ 2 := by
  unfold L₂₂; rfl

theorem DH_def (q : Fin 3 → ℝ) :
    S.DH q =
      !![0, (Polynomial.derivative S.P₁).eval (q 1), -((Polynomial.derivative S.P₁).eval (q 2));
         0, 0, 1;
         0, 2 * S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) *
              (Polynomial.derivative S.P₁).eval (q 1),
            -2 * S.a₁₂ * (S.P₁.eval (q 1) - S.P₁.eval (q 2)) *
              (Polynomial.derivative S.P₁).eval (q 2)] := by
  unfold DH; rfl

/-- Exact Fréchet derivative of `Hdisc` at `q ∈ ℝ³`, given by the Jacobian matrix `DH(q)`. -/
theorem hasFDerivAt_Hdisc (q : Fin 3 → ℝ) :
    HasFDerivAt S.Hdisc (Matrix.toLin' (S.DH q)).toContinuousLinearMap q := by
  apply hasFDerivAt_pi''
  have hproj1 : HasFDerivAt (fun x : Fin 3 → ℝ => x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  have hproj2 : HasFDerivAt (fun x : Fin 3 → ℝ => x 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have hP1 : HasFDerivAt (fun x : Fin 3 → ℝ => S.P₁.eval (x 1))
      (((Polynomial.derivative S.P₁).eval (q 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) q := by
    simpa [Function.comp_def] using (S.P₁.hasDerivAt (q 1)).comp_hasFDerivAt q hproj1
  have hP2 : HasFDerivAt (fun x : Fin 3 → ℝ => S.P₁.eval (x 2))
      (((Polynomial.derivative S.P₁).eval (q 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) q := by
    simpa [Function.comp_def] using (S.P₁.hasDerivAt (q 2)).comp_hasFDerivAt q hproj2
  have hdiff : HasFDerivAt (fun x : Fin 3 → ℝ => S.P₁.eval (x 1) - S.P₁.eval (x 2))
      (((Polynomial.derivative S.P₁).eval (q 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 -
        ((Polynomial.derivative S.P₁).eval (q 2)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) q :=
    hP1.sub hP2
  intro i
  fin_cases i
  · change HasFDerivAt (fun x : Fin 3 → ℝ => S.P₁.eval (x 1) - S.P₁.eval (x 2))
      ((ContinuousLinearMap.proj 0).comp (Matrix.toLin' (S.DH q)).toContinuousLinearMap) q
    convert hdiff using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, DH_def]
    ring
  · change HasFDerivAt (fun x : Fin 3 → ℝ => x 2)
      ((ContinuousLinearMap.proj 1).comp (Matrix.toLin' (S.DH q)).toContinuousLinearMap) q
    convert hproj2 using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, DH_def]
  · change HasFDerivAt
      (fun x : Fin 3 → ℝ => S.a₁₂ * (S.P₁.eval (x 1) - S.P₁.eval (x 2)) ^ 2 + S.nu)
      ((ContinuousLinearMap.proj 2).comp (Matrix.toLin' (S.DH q)).toContinuousLinearMap) q
    have h2 := ((hdiff.pow 2).const_mul S.a₁₂).add_const S.nu
    convert h2 using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, DH_def]
    ring

/-- Fréchet derivative of the third iterate `Hdisc^[3]` at `q ∈ ℝ³` via the chain rule. -/
theorem hasFDerivAt_Hdisc_three (q : Fin 3 → ℝ) :
    HasFDerivAt (S.Hdisc^[3])
      (Matrix.toLin'
        (S.DH (S.Hdisc^[2] q) * S.DH (S.Hdisc q) * S.DH q)).toContinuousLinearMap q := by
  have h0 := S.hasFDerivAt_Hdisc q
  have h1 := S.hasFDerivAt_Hdisc (S.Hdisc q)
  have h2 := S.hasFDerivAt_Hdisc (S.Hdisc^[2] q)
  have h10 : HasFDerivAt (S.Hdisc^[2])
      (((Matrix.toLin' (S.DH (S.Hdisc q))).toContinuousLinearMap).comp
        (Matrix.toLin' (S.DH q)).toContinuousLinearMap) q :=
    h1.comp q h0
  have h210 : HasFDerivAt (S.Hdisc^[3])
      (((Matrix.toLin' (S.DH (S.Hdisc^[2] q))).toContinuousLinearMap).comp
        (((Matrix.toLin' (S.DH (S.Hdisc q))).toContinuousLinearMap).comp
          (Matrix.toLin' (S.DH q)).toContinuousLinearMap)) q :=
    h2.comp q h10
  convert h210 using 1
  ext v
  simp

/-- Structure of the Jacobian matrix of `Hdisc^[3]` at the `3`-cycle point `(0, s₀, ν)`:
first column is zero, third row is zero, middle diagonal entry is `L₂₂(s₀)`, and determinant
is `0`. -/
theorem DH_three_cycle_props {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    let p₀ : Fin 3 → ℝ := ![0, s₀, S.nu]
    let M3 := S.DH (S.Hdisc^[2] p₀) * S.DH (S.Hdisc p₀) * S.DH p₀
    (∀ i : Fin 3, M3 i 0 = 0) ∧
    (∀ j : Fin 3, M3 2 j = 0) ∧
    M3 1 1 = S.L₂₂ s₀ ∧
    M3.det = 0 := by
  dsimp only
  set p₀ : Fin 3 → ℝ := ![0, s₀, S.nu]
  set M3 := S.DH (S.Hdisc^[2] p₀) * S.DH (S.Hdisc p₀) * S.DH p₀
  have hp1 : S.Hdisc p₀ = ![S.P₁.eval s₀ - S.P₁.eval S.nu, S.nu, s₀] :=
    S.Hdisc_three_cycle_step1 hs
  have hp2 : S.Hdisc^[2] p₀ = ![S.P₁.eval S.nu - S.P₁.eval s₀, s₀, s₀] :=
    S.Hdisc_three_cycle_step2 hs
  have hcol0 : ∀ i : Fin 3, M3 i 0 = 0 := by
    intro i
    dsimp only [M3]
    rw [hp1, hp2]
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, DH_def, p₀]
  have hrow2 : ∀ j : Fin 3, M3 2 j = 0 := by
    intro j
    dsimp only [M3]
    rw [hp1, hp2]
    fin_cases j <;>
      simp [Matrix.mul_apply, DH_def, p₀]
  have h11 : M3 1 1 = S.L₂₂ s₀ := by
    dsimp only [M3]
    rw [hp1, hp2]
    simp [Matrix.mul_apply, Fin.sum_univ_three, DH_def, L₂₂_def, p₀]
    ring
  have hdet : M3.det = 0 := by
    rw [Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3) hrow2]
  exact ⟨hcol0, hrow2, h11, hdet⟩

/-- The first standard basis vector `e₀ = (1, 0, 0)` lies in the kernel of `D(Hdisc^[3])(p₀)`. -/
theorem fderiv_Hdisc_three_single_zero {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    fderiv ℝ (S.Hdisc^[3]) ![0, s₀, S.nu] (Pi.single 0 1) = 0 := by
  set p₀ : Fin 3 → ℝ := ![0, s₀, S.nu]
  set M3 := S.DH (S.Hdisc^[2] p₀) * S.DH (S.Hdisc p₀) * S.DH p₀
  have hf := (S.hasFDerivAt_Hdisc_three p₀).fderiv
  have hcol0 := (S.DH_three_cycle_props hs).1
  rw [hf]
  ext i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Pi.single_apply, Fin.isValue, ite_true,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false,
    mul_one, mul_zero, add_zero, Pi.zero_apply]
  exact hcol0 i

/-- Spectral non-repeller property: `0` is an eigenvalue of `D(F^[3])(q₀)` at the `3`-cycle
point `q₀ = Ψ(Ψ₂(0, s₀, ν))`. -/
theorem exists_kernel_vec_fderiv_F_three (ha : S.a₁₂ ≠ 0) {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    let q₀ := S.Psi (S.Psi₂ ![0, s₀, S.nu])
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ fderiv ℝ (S.F^[3]) q₀ v = 0 := by
  dsimp only
  set p₀ : Fin 3 → ℝ := ![0, s₀, S.nu]
  set Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => S.Psi (S.Psi₂ x)
  set ΦInv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => S.Psi₂Inv (S.PsiInv y)
  have hΦcd : ContDiff ℝ 1 Φ := S.contDiff_Psi.comp S.contDiff_Psi₂
  have hΦInvcd : ContDiff ℝ 1 ΦInv := S.contDiff_Psi₂Inv.comp S.contDiff_PsiInv
  have hΦdiff : DifferentiableAt ℝ Φ p₀ := hΦcd.differentiable one_ne_zero p₀
  have hΦInvdiff : DifferentiableAt ℝ ΦInv (Φ p₀) := hΦInvcd.differentiable one_ne_zero (Φ p₀)
  have hHdiff : DifferentiableAt ℝ (S.Hdisc^[3]) p₀ :=
    (S.hasFDerivAt_Hdisc_three p₀).differentiableAt
  have hleft : ΦInv ∘ Φ = id := by
    funext x
    simp [Φ, ΦInv]
  have hid : (fderiv ℝ ΦInv (Φ p₀)).comp (fderiv ℝ Φ p₀) =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
    have hcomp := (hΦInvdiff.hasFDerivAt.comp p₀ hΦdiff.hasFDerivAt).fderiv
    have heq : fderiv ℝ (ΦInv ∘ Φ) p₀ = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      rw [hleft, fderiv_id]
    rw [← heq]
    exact hcomp.symm
  set v : Fin 3 → ℝ := fderiv ℝ Φ p₀ (Pi.single 0 1)
  have hv_inv : fderiv ℝ ΦInv (Φ p₀) v = Pi.single 0 1 := by
    have := ContinuousLinearMap.ext_iff.mp hid (Pi.single 0 1)
    simpa [v] using this
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = 0 := by
      rw [← hv_inv, hv0, map_zero]
    have := congrFun h1 0
    simp at this
  have hF3_eq : S.F^[3] = Φ ∘ S.Hdisc^[3] ∘ ΦInv := by
    funext y
    have h := S.iterate_F_Psi_Psi₂ ha 3 (ΦInv y)
    have hinv : Φ (ΦInv y) = y := by simp [Φ, ΦInv]
    change S.F^[3] y = Φ (S.Hdisc^[3] (ΦInv y))
    rw [← hinv] at *
    simpa [Φ, ΦInv] using S.iterate_F_Psi_Psi₂ ha 3 (ΦInv y)
  have hH3p0 : S.Hdisc^[3] (ΦInv (Φ p₀)) = p₀ := by
    have : ΦInv (Φ p₀) = p₀ := by simp [Φ, ΦInv]
    rw [this]
    exact S.Hdisc_three_cycle_step3 hs
  have hΦdiff2 : DifferentiableAt ℝ Φ (S.Hdisc^[3] (ΦInv (Φ p₀))) := by
    rw [hH3p0]
    exact hΦdiff
  have hHdiff2 : DifferentiableAt ℝ (S.Hdisc^[3]) (ΦInv (Φ p₀)) := by
    have : ΦInv (Φ p₀) = p₀ := by simp [Φ, ΦInv]
    rwa [this]
  have hfF3 : HasFDerivAt (S.F^[3])
      ((fderiv ℝ Φ (S.Hdisc^[3] (ΦInv (Φ p₀)))).comp
        ((fderiv ℝ (S.Hdisc^[3]) (ΦInv (Φ p₀))).comp (fderiv ℝ ΦInv (Φ p₀)))) (Φ p₀) := by
    rw [hF3_eq]
    exact hΦdiff2.hasFDerivAt.comp (Φ p₀)
      (hHdiff2.hasFDerivAt.comp (Φ p₀) hΦInvdiff.hasFDerivAt)
  refine ⟨v, hv_ne, ?_⟩
  rw [hfF3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hv_inv]
  have hp : ΦInv (Φ p₀) = p₀ := by simp [Φ, ΦInv]
  rw [hp, S.fderiv_Hdisc_three_single_zero hs, map_zero]

/-- Topological non-repeller property: arbitrarily close to the `3`-cycle point `q₀`, there exist
distinct points mapped onto `q₀` by `F^[3]`. -/
theorem topological_nonrepeller_F_three (ha : S.a₁₂ ≠ 0) {s₀ : ℝ} (hs : S.hPoly.eval s₀ = 0) :
    let q₀ := S.Psi (S.Psi₂ ![0, s₀, S.nu])
    ∀ ε > 0, ∃ q : Fin 3 → ℝ, q ≠ q₀ ∧ dist q q₀ < ε ∧ S.F^[3] q = q₀ := by
  dsimp only
  set p₀ : Fin 3 → ℝ := ![0, s₀, S.nu]
  set q₀ : Fin 3 → ℝ := S.Psi (S.Psi₂ p₀)
  intro ε hε
  have hcont_curve : Continuous (fun t : ℝ => S.Psi (S.Psi₂ ![t, s₀, S.nu])) := by
    have hΦ : Continuous (fun x : Fin 3 → ℝ => S.Psi (S.Psi₂ x)) :=
      S.continuous_Psi.comp (S.contDiff_Psi₂ (n := 0)).continuous
    refine hΦ.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hca := Metric.continuousAt_iff.mp (hcont_curve.continuousAt (x := (0 : ℝ))) ε hε
  obtain ⟨δ, hδ, hdist⟩ := hca
  set t := δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < δ := by dsimp [t]; linarith
  have htd : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt
  refine ⟨S.Psi (S.Psi₂ ![t, s₀, S.nu]), ?_, hdist htd, ?_⟩
  · intro heq
    dsimp only [q₀] at heq
    have hinj := congrArg (fun y => S.Psi₂Inv (S.PsiInv y)) heq
    simp only [PsiInv_Psi, Psi₂Inv_Psi₂] at hinj
    have h0 := congrFun hinj 0
    simp [p₀] at h0
    linarith
  · rw [S.iterate_F_Psi_Psi₂ ha 3]
    congr 2
    have hstep1 : S.Hdisc ![t, s₀, S.nu] = S.Hdisc p₀ := by
      ext i
      fin_cases i <;> simp [p₀]
    change S.Hdisc (S.Hdisc (S.Hdisc ![t, s₀, S.nu])) = p₀
    rw [hstep1]
    exact S.Hdisc_three_cycle_step3 hs

end NilpotentVectorField

/-! ### Main Discrete Dynamics Theorems and Remarks -/

/-- Every discrete nilpotent polynomial system `F` has a unique fixed point in `ℝ³`. -/
theorem discrete_unique_fixedPt (S : NilpotentVectorField) :
    ∃! p : Fin 3 → ℝ, Function.IsFixedPt S.F p := by
  by_cases ha : S.a₁₂ = 0
  · refine ⟨S.Psi S.case1FixedG, ?_, ?_⟩
    · change S.F (S.Psi S.case1FixedG) = S.Psi S.case1FixedG
      have h := S.iterate_F_Psi 1 S.case1FixedG
      simpa [(S.isFixedPt_G_case1 ha).eq] using h
    · intro p hp
      have hG : Function.IsFixedPt S.G (S.PsiInv p) := by
        change S.G (S.PsiInv p) = S.PsiInv p
        have h := S.iterate_G_PsiInv 1 p
        simpa [hp.eq] using h
      have hq := (S.isFixedPt_G_iff_of_a₁₂_eq_zero ha (S.PsiInv p)).mp hG
      rw [← S.Psi_PsiInv p, hq]
  · refine ⟨S.Psi (S.Psi₂ ![0, S.nu, S.nu]), ?_, ?_⟩
    · change S.F (S.Psi (S.Psi₂ ![0, S.nu, S.nu])) = S.Psi (S.Psi₂ ![0, S.nu, S.nu])
      have h := S.iterate_F_Psi_Psi₂ ha 1 ![0, S.nu, S.nu]
      have hfix : S.Hdisc ![0, S.nu, S.nu] = ![0, S.nu, S.nu] :=
        (S.isFixedPt_Hdisc_iff _).mpr rfl
      simpa [hfix] using h
    · intro p hp
      set x := S.Psi₂Inv (S.PsiInv p)
      have hx : S.Psi (S.Psi₂ x) = p := by simp [x]
      have hH : Function.IsFixedPt S.Hdisc x := by
        change S.Hdisc x = x
        have h := S.iterate_F_Psi_Psi₂ ha 1 x
        simp only [Function.iterate_one] at h
        rw [hx, hp.eq] at h
        have hinj := congrArg (fun y => S.Psi₂Inv (S.PsiInv y)) h
        simpa [x] using hinj.symm
      have hxeq := (S.isFixedPt_Hdisc_iff x).mp hH
      rw [← hx, hxeq]

/-- Every `2`-periodic point of `F` is a fixed point (no `2`-cycles exist). -/
theorem discrete_no_two_cycles (S : NilpotentVectorField) :
    ∀ p : Fin 3 → ℝ, Function.IsPeriodicPt S.F 2 p → Function.IsFixedPt S.F p := by
  intro p hp
  by_cases ha : S.a₁₂ = 0
  · have hG2 : Function.IsPeriodicPt S.G 2 (S.PsiInv p) := by
      change S.G^[2] (S.PsiInv p) = S.PsiInv p
      rw [S.iterate_G_PsiInv 2 p, hp.eq]
    have hq := S.no_two_cycles_G_of_a₁₂_eq_zero ha hG2
    have hp_eq : p = S.Psi S.case1FixedG := by rw [← S.Psi_PsiInv p, hq]
    rw [hp_eq]
    change S.F (S.Psi S.case1FixedG) = S.Psi S.case1FixedG
    simpa [(S.isFixedPt_G_case1 ha).eq] using S.iterate_F_Psi 1 S.case1FixedG
  · set x := S.Psi₂Inv (S.PsiInv p)
    have hx : S.Psi (S.Psi₂ x) = p := by simp [x]
    have hH2 : Function.IsPeriodicPt S.Hdisc 2 x := by
      change S.Hdisc^[2] x = x
      have h := S.iterate_F_Psi_Psi₂ ha 2 x
      rw [hx, hp.eq] at h
      have hinj := congrArg (fun y => S.Psi₂Inv (S.PsiInv y)) h
      simpa [x] using hinj.symm
    have hxeq := S.no_two_cycles_Hdisc hH2
    rw [← hx, hxeq]
    change S.F (S.Psi (S.Psi₂ ![0, S.nu, S.nu])) = S.Psi (S.Psi₂ ![0, S.nu, S.nu])
    have hfix : S.Hdisc ![0, S.nu, S.nu] = ![0, S.nu, S.nu] :=
      (S.isFixedPt_Hdisc_iff _).mpr rfl
    simpa [hfix] using S.iterate_F_Psi_Psi₂ ha 1 ![0, S.nu, S.nu]

/-- If `deg A₁ ≤ 1`, the unique fixed point of `F` is a global attractor reached from any initial
point in three iterations. -/
theorem discrete_global_attractor_of_deg_le_one (S : NilpotentVectorField)
    (hA₁ : S.A₁.natDegree ≤ 1) :
    ∃ p₀ : Fin 3 → ℝ, Function.IsFixedPt S.F p₀ ∧ (∀ p : Fin 3 → ℝ, S.F^[3] p = p₀) := by
  have ha : S.a₁₂ = 0 := S.natDegree_A₁_le_one_iff.mp hA₁
  refine ⟨S.Psi S.case1FixedG, ?_, S.iterate_F_three_of_a₁₂_eq_zero ha⟩
  change S.F (S.Psi S.case1FixedG) = S.Psi S.case1FixedG
  simpa [(S.isFixedPt_G_case1 ha).eq] using S.iterate_F_Psi 1 S.case1FixedG

/-- If `deg A₁ = 2`, the discrete system `F` has a `3`-cycle that is not a repeller (spectrally
having a zero eigenvalue for `D(F^[3])` and topologically having arbitrarily close points mapped
to the cycle in three steps). -/
theorem discrete_exists_three_cycle_not_repeller (S : NilpotentVectorField)
    (hA₁ : S.A₁.natDegree = 2) :
    ∃ q₀ : Fin 3 → ℝ,
      Function.minimalPeriod S.F q₀ = 3 ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ fderiv ℝ (S.F^[3]) q₀ v = 0) ∧
      (∀ ε > 0, ∃ q : Fin 3 → ℝ, q ≠ q₀ ∧ dist q q₀ < ε ∧ S.F^[3] q = q₀) := by
  have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
  obtain ⟨s₀, hne, hs⟩ := S.exists_root_hPoly_ne_nu ha
  exact ⟨S.Psi (S.Psi₂ ![0, s₀, S.nu]),
    S.minimalPeriod_F_three_cycle ha hne hs,
    S.exists_kernel_vec_fderiv_F_three ha hs,
    S.topological_nonrepeller_F_three ha hs⟩

/-- Complete discrete dynamics dichotomy for 3D nilpotent polynomial vector fields:
unique fixed point, no `2`-cycles, global attraction in three steps when `deg A₁ ≤ 1`, and a
non-repelling `3`-cycle when `deg A₁ = 2`. -/
theorem theorem_1 (S : NilpotentVectorField) :
    (∃! p : Fin 3 → ℝ, Function.IsFixedPt S.F p) ∧
    (∀ p : Fin 3 → ℝ, Function.IsPeriodicPt S.F 2 p → Function.IsFixedPt S.F p) ∧
    (S.A₁.natDegree ≤ 1 →
      ∃ p₀ : Fin 3 → ℝ, Function.IsFixedPt S.F p₀ ∧ (∀ p : Fin 3 → ℝ, S.F^[3] p = p₀)) ∧
    (S.A₁.natDegree = 2 →
      ∃ q₀ : Fin 3 → ℝ,
        Function.minimalPeriod S.F q₀ = 3 ∧
        (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ fderiv ℝ (S.F^[3]) q₀ v = 0) ∧
        (∀ ε > 0, ∃ q : Fin 3 → ℝ, q ≠ q₀ ∧ dist q q₀ < ε ∧ S.F^[3] q = q₀)) :=
  ⟨discrete_unique_fixedPt S,
   discrete_no_two_cycles S,
   discrete_global_attractor_of_deg_le_one S,
   discrete_exists_three_cycle_not_repeller S⟩

/-- When `P₁` is linear and `deg A₁ = 2`, the equation `h(s) = 0` has a unique solution `s₀ ≠ ν`,
and the multiplier `L₂₂(s₀)` equals `4` (so the `3`-cycle is not an attractor). -/
theorem remark_3_1_linear (S : NilpotentVectorField)
    (hP₁ : S.P₁.natDegree = 1) (hA₁ : S.A₁.natDegree = 2) :
    (∃! s₀ : ℝ, s₀ ≠ S.nu ∧ S.hPoly.eval s₀ = 0) ∧
    (∀ s₀ : ℝ, s₀ ≠ S.nu → S.hPoly.eval s₀ = 0 → S.L₂₂ s₀ = 4) := by
  have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
  have hp1 : S.p₁ ≠ 0 := S.p₁_ne_zero
  have hP1eval : ∀ s : ℝ, S.P₁.eval s = S.p₁ * s + S.P₁.coeff 0 := fun s => by
    simpa [S.p₁_eq] using eval_of_natDegree_eq_one hP₁ s
  have hP1deriv : ∀ s : ℝ, (Polynomial.derivative S.P₁).eval s = S.p₁ := fun s => by
    rw [derivative_of_natDegree_eq_one hP₁, Polynomial.eval_C, S.p₁_eq]
  have hfac : ∀ s : ℝ, S.hPoly.eval s = (s - S.nu) * (S.a₁₂ * S.p₁ ^ 2 * (s - S.nu) - 1) := by
    intro s
    rw [S.eval_hPoly, hP1eval s, hP1eval S.nu]
    ring
  have hchar : ∀ s : ℝ, s ≠ S.nu →
      (S.hPoly.eval s = 0 ↔ s = S.nu + 1 / (S.a₁₂ * S.p₁ ^ 2)) := by
    intro s hne
    rw [hfac s, mul_eq_zero]
    have hsub : s - S.nu ≠ 0 := sub_ne_zero.mpr hne
    simp only [hsub, false_or]
    have hden : S.a₁₂ * S.p₁ ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hp1)
    constructor
    · intro h
      have h1 : S.a₁₂ * S.p₁ ^ 2 * (s - S.nu) = 1 := sub_eq_zero.mp h
      field_simp [hden]
      linarith
    · intro hs
      rw [hs]
      field_simp [hden]
      ring
  have hden : S.a₁₂ * S.p₁ ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hp1)
  set sstar : ℝ := S.nu + 1 / (S.a₁₂ * S.p₁ ^ 2)
  have hsstar_ne : sstar ≠ S.nu := by
    dsimp [sstar]
    intro h
    have : 1 / (S.a₁₂ * S.p₁ ^ 2) = 0 := by linarith
    exact one_div_ne_zero hden this
  constructor
  · refine ⟨sstar, ⟨hsstar_ne, (hchar sstar hsstar_ne).mpr rfl⟩, ?_⟩
    rintro s₀ ⟨hne, hs⟩
    exact (hchar s₀ hne).mp hs
  · intro s₀ hne hs
    have hs_eq : s₀ = sstar := (hchar s₀ hne).mp hs
    rw [S.L₂₂_def, hP1eval s₀, hP1eval S.nu, hP1deriv s₀, hs_eq]
    dsimp [sstar]
    field_simp [ha, hp1]
    ring

/-- Explicit quadratic `P₁` nilpotent vector field with `P₁(s) = 2s - s²`, `P₂(s) = s`, `a₁₂ = 1`,
and all other scalar parameters `0`, admitting a super-attracting `3`-cycle (`L₂₂ = 0`). -/
def remark31AttractingSystem : NilpotentVectorField where
  P₁ := C (2 : ℝ) * X - X ^ 2
  P₂ := X
  hP₁ := by
    have hdeg : (C (2 : ℝ) * X - X ^ 2 : Polynomial ℝ).natDegree = 2 := by
      have h2 : (C (2 : ℝ) * X - X ^ 2 : Polynomial ℝ) = -(X ^ 2) + C (2 : ℝ) * X := by ring
      rw [h2, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · have h1 : (C (2 : ℝ) * X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
        simp only [Polynomial.natDegree_neg, Polynomial.natDegree_pow, Polynomial.natDegree_X,
          mul_one]
        omega
    omega
  hP₂ := by simp
  a₁₀ := 0
  a₁₁ := 0
  a₁₂ := 1
  a₂₀ := 0
  a₂₁ := 0
  A₃ := 0
  hd₂ := by simp

/-- Existence of a quadratic `P₁` nilpotent system with an attracting `3`-cycle (`|L₂₂| < 1`). -/
theorem remark_3_1_attracting_example :
    let S := remark31AttractingSystem
    S.P₁.natDegree = 2 ∧
    S.A₁.natDegree = 2 ∧
    S.nu = 0 ∧
    (1 : ℝ) ≠ S.nu ∧
    S.hPoly.eval 1 = 0 ∧
    Function.minimalPeriod S.F (S.Psi (S.Psi₂ ![0, 1, S.nu])) = 3 ∧
    S.L₂₂ 1 = 0 ∧
    |S.L₂₂ 1| < 1 := by
  dsimp only
  set S := remark31AttractingSystem
  have hP1 : S.P₁ = C (2 : ℝ) * X - X ^ 2 := rfl
  have hP2 : S.P₂ = X := rfl
  have ha12 : S.a₁₂ = 1 := rfl
  have hP1deg : S.P₁.natDegree = 2 := by
    rw [hP1]
    have h2 : (C (2 : ℝ) * X - X ^ 2 : Polynomial ℝ) = -(X ^ 2) + C (2 : ℝ) * X := by ring
    rw [h2, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · have h1 : (C (2 : ℝ) * X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
      simp only [Polynomial.natDegree_neg, Polynomial.natDegree_pow, Polynomial.natDegree_X,
        mul_one]
      omega
  have hA1deg : S.A₁.natDegree = 2 := S.natDegree_A₁_eq_two_iff.mpr (by rw [ha12]; norm_num)
  have hnu : S.nu = 0 := by
    rw [S.nu_def, S.alpha_def, S.p₂_eq, hP2]
    change (X : Polynomial ℝ).leadingCoeff * 0 + 0 + ((X : Polynomial ℝ).coeff 0 + 0) = 0
    simp
  have hne : (1 : ℝ) ≠ S.nu := by rw [hnu]; norm_num
  have hroot : S.hPoly.eval 1 = 0 := by
    rw [S.eval_hPoly, hnu, ha12, hP1]
    norm_num
  have hper : Function.minimalPeriod S.F (S.Psi (S.Psi₂ ![0, 1, S.nu])) = 3 :=
    S.minimalPeriod_F_three_cycle (by rw [ha12]; norm_num) hne hroot
  have hderiv : (Polynomial.derivative S.P₁).eval 1 = 0 := by
    rw [hP1]
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_pow]
  have hL22 : S.L₂₂ 1 = 0 := by
    rw [S.L₂₂_def, hderiv]
    ring
  refine ⟨hP1deg, hA1deg, hnu, hne, hroot, hper, hL22, ?_⟩
  rw [hL22]
  norm_num

/-- Every point of `ℝ³` reaches the parabolic surface `w = (a₁₂ / (d₂ p_{d₂})) u² + A₃ +
a₂₀ / (d₂ p_{d₂})` after a single iteration of `G`. -/
theorem discrete_reaches_parabolic_surface (S : NilpotentVectorField) (q : Fin 3 → ℝ) :
    S.G q 2 = S.a₁₂ / S.denom * (S.G q 0) ^ 2 + S.A₃ + S.a₂₀ / S.denom := by
  simp

end

end

end Papers.arxiv_2209_06986
