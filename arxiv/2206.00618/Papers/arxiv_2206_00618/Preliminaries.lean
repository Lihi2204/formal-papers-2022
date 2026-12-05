module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Preliminary Calculus, Yakubovich S-Lemma, and Fermat Optimality Conditions

Algebraic operations and Fréchet calculus for quadratic functionals (`QuadFunc`), Yakubovich's
S-lemma and the generalized S-lemma alternative (`yakubovich_sLemma`, `GenSAlternative`), and
first- and second-order Fermat optimality conditions (`fermat_first_order`,
`fermat_second_order`, `fermat_second_order_posSemidef`, `fermat_convex_iff`) in
`Papers.arxiv_2206_00618`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Sections 1–2:
- `\eqref{QCQP1}`, `\eqref{fuctional}`: `QuadFunc.subConst`, `QuadFunc.smul`, `QuadFunc.add`,
  `QuadFunc.linearComb`, `QuadFunc.hasFDerivAt_eval`, `QuadFunc.convexOn_eval_iff`,
  `QuadFunc.isMinOn_univ_eval_iff`.
- `\label{Slemma}` (Theorem 1): `yakubovich_sLemma`.
- `\label{genSlemma}` (Definition 1): `GenSAlternative`, `not_both_genSAlternative`.
- `\label{fermat}` (Theorem 2): `fermat_first_order`, `fermat_second_order`, `hessianMatrix`,
  `fermat_second_order_posSemidef`.
- `\label{fermatconv}` (Theorem 3): `fermat_convex_iff`.
-/

public section

namespace Papers.arxiv_2206_00618

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder

/-! ### Algebraic Operations and Calculus for Quadratic Functionals -/

section QuadFuncOps

variable {n : Type*}

/-- Subtracting a constant from a quadratic functional. -/
@[expose]
def QuadFunc.subConst (f : QuadFunc n) (r : ℝ) : QuadFunc n where
  quad := f.quad
  isSymm := f.isSymm
  lin := f.lin
  const := f.const - r

@[simp, grind =]
lemma QuadFunc.subConst_quad (f : QuadFunc n) (r : ℝ) : (f.subConst r).quad = f.quad := rfl

@[simp, grind =]
lemma QuadFunc.subConst_lin (f : QuadFunc n) (r : ℝ) : (f.subConst r).lin = f.lin := rfl

@[simp, grind =]
lemma QuadFunc.subConst_const (f : QuadFunc n) (r : ℝ) :
    (f.subConst r).const = f.const - r := rfl

/-- Evaluation of `QuadFunc.subConst`. -/
@[grind =]
lemma QuadFunc.subConst_eval [Fintype n] (f : QuadFunc n) (r : ℝ) (x : n → ℝ) :
    (f.subConst r).eval x = f.eval x - r := by
  simp only [QuadFunc.eval_apply, QuadFunc.subConst]
  ring

/-- Gradient of `QuadFunc.subConst`. -/
@[simp, grind =]
lemma QuadFunc.subConst_grad [Fintype n] (f : QuadFunc n) (r : ℝ) (x : n → ℝ) :
    (f.subConst r).grad x = f.grad x := rfl

/-- Scalar multiple of a quadratic functional. -/
@[expose]
def QuadFunc.smul (r : ℝ) (f : QuadFunc n) : QuadFunc n where
  quad := r • f.quad
  isSymm := f.isSymm.smul r
  lin := r • f.lin
  const := r * f.const

@[simp, grind =]
lemma QuadFunc.smul_quad (r : ℝ) (f : QuadFunc n) : (f.smul r).quad = r • f.quad := rfl

@[simp, grind =]
lemma QuadFunc.smul_lin (r : ℝ) (f : QuadFunc n) : (f.smul r).lin = r • f.lin := rfl

@[simp, grind =]
lemma QuadFunc.smul_const (r : ℝ) (f : QuadFunc n) : (f.smul r).const = r * f.const := rfl

/-- Evaluation of `QuadFunc.smul`. -/
@[grind =]
lemma QuadFunc.smul_eval [Fintype n] (r : ℝ) (f : QuadFunc n) (x : n → ℝ) :
    (f.smul r).eval x = r * f.eval x := by
  simp only [QuadFunc.eval_apply, QuadFunc.smul, Matrix.smul_mulVec, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Gradient of `QuadFunc.smul`. -/
@[grind =]
lemma QuadFunc.smul_grad [Fintype n] (r : ℝ) (f : QuadFunc n) (x : n → ℝ) :
    (f.smul r).grad x = r • f.grad x := by
  ext i
  simp only [QuadFunc.grad_apply, QuadFunc.smul, Pi.smul_apply, Pi.add_apply, Pi.mul_apply,
    Pi.ofNat_apply, Matrix.smul_mulVec, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Sum of two quadratic functionals. -/
@[expose]
def QuadFunc.add (f g : QuadFunc n) : QuadFunc n where
  quad := f.quad + g.quad
  isSymm := f.isSymm.add g.isSymm
  lin := f.lin + g.lin
  const := f.const + g.const

@[simp, grind =]
lemma QuadFunc.add_quad (f g : QuadFunc n) : (f.add g).quad = f.quad + g.quad := rfl

@[simp, grind =]
lemma QuadFunc.add_lin (f g : QuadFunc n) : (f.add g).lin = f.lin + g.lin := rfl

@[simp, grind =]
lemma QuadFunc.add_const (f g : QuadFunc n) : (f.add g).const = f.const + g.const := rfl

/-- Evaluation of `QuadFunc.add`. -/
@[grind =]
lemma QuadFunc.add_eval [Fintype n] (f g : QuadFunc n) (x : n → ℝ) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [QuadFunc.eval_apply, QuadFunc.add, Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- Gradient of `QuadFunc.add`. -/
@[grind =]
lemma QuadFunc.add_grad [Fintype n] (f g : QuadFunc n) (x : n → ℝ) :
    (f.add g).grad x = f.grad x + g.grad x := by
  ext i
  simp only [QuadFunc.grad_apply, QuadFunc.add, Pi.smul_apply, Pi.add_apply, Pi.mul_apply,
    Pi.ofNat_apply, Matrix.add_mulVec, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Linear combination of a finite family of quadratic functionals. -/
@[expose]
def QuadFunc.linearComb {ι : Type*} [Fintype ι] (γ : ι → ℝ) (f : ι → QuadFunc n) :
    QuadFunc n where
  quad := ∑ k, γ k • (f k).quad
  isSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_smul, (f k).isSymm.eq]
  lin := ∑ k, γ k • (f k).lin
  const := ∑ k, γ k * (f k).const

@[simp, grind =]
lemma QuadFunc.linearComb_quad {ι : Type*} [Fintype ι] (γ : ι → ℝ) (f : ι → QuadFunc n) :
    (QuadFunc.linearComb γ f).quad = ∑ k, γ k • (f k).quad := rfl

@[simp, grind =]
lemma QuadFunc.linearComb_lin {ι : Type*} [Fintype ι] (γ : ι → ℝ) (f : ι → QuadFunc n) :
    (QuadFunc.linearComb γ f).lin = ∑ k, γ k • (f k).lin := rfl

@[simp, grind =]
lemma QuadFunc.linearComb_const {ι : Type*} [Fintype ι] (γ : ι → ℝ) (f : ι → QuadFunc n) :
    (QuadFunc.linearComb γ f).const = ∑ k, γ k * (f k).const := rfl

/-- Evaluation of `QuadFunc.linearComb`. -/
@[grind =]
lemma QuadFunc.linearComb_eval [Fintype n] {ι : Type*} [Fintype ι] (γ : ι → ℝ) (f : ι → QuadFunc n)
    (x : n → ℝ) :
    (QuadFunc.linearComb γ f).eval x = ∑ k, γ k * (f k).eval x := by
  rw [QuadFunc.eval_apply]
  simp only [QuadFunc.linearComb, QuadFunc.eval_apply, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Gradient of `QuadFunc.linearComb`. -/
lemma QuadFunc.linearComb_grad [Fintype n] {ι : Type*} [Fintype ι] (γ : ι → ℝ) (f : ι → QuadFunc n)
    (x : n → ℝ) :
    (QuadFunc.linearComb γ f).grad x = ∑ k, γ k • (f k).grad x := by
  ext i
  simp only [QuadFunc.grad_apply, QuadFunc.linearComb, Pi.smul_apply, Pi.add_apply, Pi.mul_apply,
    Pi.ofNat_apply, Finset.sum_apply, Matrix.sum_mulVec, Matrix.smul_mulVec, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end QuadFuncOps

section QuadFuncCalculus

variable {n : Type*} [Fintype n]

private lemma dotProduct_mulVec_symm (f : QuadFunc n) (x y : n → ℝ) :
    x ⬝ᵥ f.quad *ᵥ y = y ⬝ᵥ f.quad *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, f.isSymm.eq, dotProduct_comm]

/-- Taylor expansion of `QuadFunc.eval` around `x` along increment `h`. -/
theorem QuadFunc.eval_add (f : QuadFunc n) (x h : n → ℝ) :
    f.eval (x + h) = f.eval x + f.grad x ⬝ᵥ h + h ⬝ᵥ f.quad *ᵥ h := by
  have hsym := dotProduct_mulVec_symm f x h
  have hcomm : f.quad *ᵥ x ⬝ᵥ h = h ⬝ᵥ f.quad *ᵥ x := dotProduct_comm _ _
  have hgrad_dot : f.grad x ⬝ᵥ h = 2 * (f.quad *ᵥ x ⬝ᵥ h + f.lin ⬝ᵥ h) := by
    change (2 • (f.quad *ᵥ x + f.lin)) ⬝ᵥ h = _
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    change ((2 : ℝ) • (f.quad *ᵥ x + f.lin)) ⬝ᵥ h = _
    rw [smul_dotProduct, add_dotProduct, smul_eq_mul]
  rw [hgrad_dot]
  simp only [QuadFunc.eval_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  linarith

/-- Exact Fréchet derivative of `QuadFunc.eval` at `x`: the linear map `h ↦ f.grad x ⬝ᵥ h`. -/
theorem QuadFunc.hasFDerivAt_eval (f : QuadFunc n) (x : n → ℝ) :
    HasFDerivAt f.eval
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ f.grad x ⬝ᵥ h
           map_add' := fun h₁ h₂ ↦ dotProduct_add (f.grad x) h₁ h₂
           map_smul' := fun r h ↦ by simp [dotProduct_smul] } : (n → ℝ) →ₗ[ℝ] ℝ)) x := by
  let Llin : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ f.grad x ⬝ᵥ h
      map_add' := fun h₁ h₂ ↦ dotProduct_add (f.grad x) h₁ h₂
      map_smul' := fun r h ↦ by simp [dotProduct_smul] }
  let L : (n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Llin
  change HasFDerivAt f.eval L x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : n → ℝ ↦ f.eval (x + h) - f.eval x - L h) =
      fun h ↦ h ⬝ᵥ f.quad *ᵥ h := by
    ext h
    have hL : L h = f.grad x ⬝ᵥ h := rfl
    rw [hL, f.eval_add]
    ring
  rw [hrem]
  let B : (n → ℝ) →L[ℝ] (n → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      ({ toFun := fun u ↦
           ({ toFun := fun v ↦ u ⬝ᵥ f.quad *ᵥ v
              map_add' := fun v₁ v₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add]
              map_smul' := fun r v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] } :
             (n → ℝ) →ₗ[ℝ] ℝ)
         map_add' := fun u₁ u₂ ↦ by
           ext v; simp [add_dotProduct]
         map_smul' := fun r u ↦ by
           ext v; simp [smul_dotProduct] } : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ)
      (∑ i : n, ∑ j : n, |f.quad i j|)
      (fun u v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Real.norm_eq_abs]
        calc |∑ i, u i * ∑ j, f.quad i j * v j|
            ≤ ∑ i, |u i * ∑ j, f.quad i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |u i| * |∑ j, f.quad i j * v j| := by
                refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
          _ ≤ ∑ i, ‖u‖ * (∑ j, |f.quad i j| * ‖v‖) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hu : |u i| ≤ ‖u‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
                have hv : |∑ j, f.quad i j * v j| ≤ ∑ j, |f.quad i j| * ‖v‖ := by
                  calc |∑ j, f.quad i j * v j|
                      ≤ ∑ j, |f.quad i j * v j| := Finset.abs_sum_le_sum_abs _ _
                    _ = ∑ j, |f.quad i j| * |v j| := by
                          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
                    _ ≤ ∑ j, |f.quad i j| * ‖v‖ := by
                          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
                            (abs_nonneg _)
                          simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
                exact mul_le_mul hu hv (abs_nonneg _) (norm_nonneg u)
          _ = (∑ i, ∑ j, |f.quad i j|) * ‖u‖ * ‖v‖ := by
                simp_rw [← Finset.sum_mul]
                rw [← Finset.mul_sum, ← Finset.sum_mul]
                ring)
  have hB : (fun h : n → ℝ ↦ h ⬝ᵥ f.quad *ᵥ h) = fun h ↦ B h h := by
    ext h; rfl
  rw [hB]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : n → ℝ)
    (show (0 : ℝ) < c / (‖B‖ + 1) by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hle : ‖B h h‖ ≤ ‖B‖ * ‖h‖ * ‖h‖ := B.le_opNorm₂ h h
  have hB_lt : ‖B‖ * ‖h‖ ≤ c := by
    have hpos : 0 < ‖B‖ + 1 := by positivity
    have h1 : ‖h‖ * (‖B‖ + 1) < c := (lt_div_iff₀ hpos).mp hh
    nlinarith [norm_nonneg h, norm_nonneg B]
  calc ‖B h h‖ ≤ (‖B‖ * ‖h‖) * ‖h‖ := hle
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hB_lt (norm_nonneg h)

/-- Evaluation of the Fréchet derivative `fderiv ℝ f.eval x` at direction `h`. -/
@[simp]
lemma QuadFunc.fderiv_eval_apply (f : QuadFunc n) (x h : n → ℝ) :
    fderiv ℝ f.eval x h = f.grad x ⬝ᵥ h := by
  have hf := (f.hasFDerivAt_eval x).fderiv
  rw [hf]
  rfl

/-- `fderiv ℝ f.eval x = 0` if and only if `f.grad x = 0`. -/
lemma QuadFunc.fderiv_eval_eq_zero_iff (f : QuadFunc n) (x : n → ℝ) :
    fderiv ℝ f.eval x = 0 ↔ f.grad x = 0 := by
  constructor
  · intro h
    classical
    ext i
    have hi : fderiv ℝ f.eval x (Pi.single i 1) = 0 := by rw [h]; rfl
    rw [f.fderiv_eval_apply] at hi
    simpa [dotProduct, Pi.single_apply] using hi
  · intro h
    ext v
    rw [f.fderiv_eval_apply, h, zero_dotProduct]
    rfl

/-- Convexity of `f.eval` on `Set.univ` is equivalent to `f.quad.PosSemidef`. -/
theorem QuadFunc.convexOn_eval_iff (f : QuadFunc n) :
    ConvexOn ℝ Set.univ f.eval ↔ f.quad.PosSemidef := by
  have hident (x y : n → ℝ) (a b : ℝ) (hab : a + b = 1) :
      a * f.eval x + b * f.eval y - f.eval (a • x + b • y) =
        a * b * ((x - y) ⬝ᵥ f.quad *ᵥ (x - y)) := by
    have hsym := dotProduct_mulVec_symm f x y
    have hb : b = 1 - a := by linarith
    simp only [QuadFunc.eval_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [hsym, hb]
    ring
  constructor
  · intro hconv
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr f.isSymm) fun w ↦ ?_
    have hineq := hconv.2 (mem_univ w) (mem_univ (0 : n → ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hid := hident w 0 (1 / 2) (1 / 2) (by norm_num)
    simp only [smul_eq_mul, sub_zero] at hineq hid
    change 0 ≤ w ⬝ᵥ f.quad *ᵥ w
    linarith
  · intro hpsd
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hid := hident x y a b hab
    have hnn : 0 ≤ a * b * ((x - y) ⬝ᵥ f.quad *ᵥ (x - y)) :=
      mul_nonneg (mul_nonneg ha hb) (by simpa using hpsd.dotProduct_mulVec_nonneg (x - y))
    simp only [smul_eq_mul]
    linarith

/-- If `f.eval` attains its global minimum on `Set.univ` at `xStar`, then `f.grad xStar = 0`
and `f.quad.PosSemidef`. -/
theorem QuadFunc.grad_eq_zero_and_posSemidef_of_isMinOn_univ (f : QuadFunc n) {xStar : n → ℝ}
    (hmin : IsMinOn f.eval Set.univ xStar) :
    f.grad xStar = 0 ∧ f.quad.PosSemidef := by
  have hge : ∀ h : n → ℝ, 0 ≤ f.grad xStar ⬝ᵥ h + h ⬝ᵥ f.quad *ᵥ h := fun h ↦ by
    have h1 : f.eval xStar ≤ f.eval (xStar + h) := hmin (mem_univ (xStar + h))
    rw [f.eval_add] at h1
    linarith
  have hgrad : f.grad xStar = 0 := by
    have hdot : ∀ h : n → ℝ, f.grad xStar ⬝ᵥ h = 0 := fun h ↦ by
      by_contra hne
      let a := h ⬝ᵥ f.quad *ᵥ h
      let b := f.grad xStar ⬝ᵥ h
      have hquad : ∀ t : ℝ, 0 ≤ b * t + a * t ^ 2 := fun t ↦ by
        have ht := hge (t • h)
        simp only [dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul] at ht
        linarith
      have hb0 : b = 0 := by
        by_contra hb
        let c := |a| + 1
        have hc : 0 < c := by positivity
        let t := -b / (2 * c)
        have ht := hquad t
        have h1 : b * t = -(b ^ 2 / (2 * c)) := by dsimp [t]; ring
        have hsq : t ^ 2 = b ^ 2 / (4 * c ^ 2) := by
          dsimp [t]; field_simp [ne_of_gt hc]; ring
        have h2 : a * t ^ 2 ≤ |a| * (b ^ 2 / (4 * c ^ 2)) := by
          rw [hsq]
          exact mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
        have h3 : |a| * (b ^ 2 / (4 * c ^ 2)) < b ^ 2 / (2 * c) := by
          have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
          have hfrac : |a| / (4 * c ^ 2) < 1 / (2 * c) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            dsimp [c]
            nlinarith [abs_nonneg a]
          have hmul := mul_lt_mul_of_pos_left hfrac hb2
          have hL : b ^ 2 * (|a| / (4 * c ^ 2)) = |a| * (b ^ 2 / (4 * c ^ 2)) := by ring
          have hR : b ^ 2 * (1 / (2 * c)) = b ^ 2 / (2 * c) := by ring
          linarith
        linarith
      exact hne hb0
    classical
    ext i
    simpa [dotProduct, Pi.single_apply] using hdot (Pi.single i 1)
  refine ⟨hgrad, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr f.isSymm) fun h ↦ ?_⟩
  have := hge h
  rw [hgrad, zero_dotProduct, zero_add] at this
  simpa using this

/-- When `f.quad.PosSemidef`, `xStar` is a global minimizer of `f.eval` on `Set.univ`
if and only if `f.grad xStar = 0`. -/
theorem QuadFunc.isMinOn_univ_eval_iff (f : QuadFunc n) (hpsd : f.quad.PosSemidef)
    (xStar : n → ℝ) :
    IsMinOn f.eval Set.univ xStar ↔ f.grad xStar = 0 := by
  constructor
  · intro hmin
    exact (f.grad_eq_zero_and_posSemidef_of_isMinOn_univ hmin).1
  · intro hgrad x _
    change f.eval xStar ≤ f.eval x
    have hadd := f.eval_add xStar (x - xStar)
    rw [add_sub_cancel, hgrad, zero_dotProduct, add_zero] at hadd
    have hnn : 0 ≤ (x - xStar) ⬝ᵥ f.quad *ᵥ (x - xStar) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (x - xStar)
    linarith

end QuadFuncCalculus

/-- `a • I` is positive semidefinite if and only if `0 ≤ a` (when `ι` is finite and nonempty). -/
lemma smul_one_posSemidef_iff {ι : Type*} [Finite ι] [DecidableEq ι] [Nonempty ι] (a : ℝ) :
    (a • (1 : Matrix ι ι ℝ)).PosSemidef ↔ 0 ≤ a := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hi := h (Pi.single i₀ 1)
    simpa [dotProduct, Pi.single_apply] using hi
  · intro ha
    refine ⟨(Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul a)), fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg ha (dotProduct_self_star_nonneg x)

/-! ### Yakubovich S-Lemma and Generalized S-Lemma -/

section SLemma

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Yakubovich's S-Lemma**: for quadratic functionals `f, g` on `ℝⁿ` with a strict
feasibility witness `∃ x₀, g(x₀) < 0`, the system `f(x) < 0 ∧ g(x) ≤ 0` has no solution if and
only if there exists `γ ≥ 0` such that `f(x) + γ g(x) ≥ 0` for all `x ∈ ℝⁿ`. -/
theorem yakubovich_sLemma (f g : QuadFunc n) (hSlater : ∃ x₀ : n → ℝ, g.eval x₀ < 0) :
    (¬ ∃ x : n → ℝ, f.eval x < 0 ∧ g.eval x ≤ 0) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ∀ x : n → ℝ, 0 ≤ f.eval x + γ * g.eval x :=
  Matrix.sLemma_inhomog_not_exists_lt_iff f.isSymm g.isSymm hSlater

/-- **Generalized S-Lemma alternative** (Definition 1): a finite family of
quadratic functionals satisfies the generalized S-alternative if exactly one of the following holds:
1. `∃ x, ∀ k, f_k(x) < 0`;
2. `∃ γ ≥ 0, γ ≠ 0 ∧ ∀ x, 0 ≤ ∑ k, γ_k f_k(x)`. -/
@[expose]
def GenSAlternative (f : m → QuadFunc n) : Prop :=
  Xor (∃ x : n → ℝ, ∀ k : m, (f k).eval x < 0)
    (∃ γ : m → ℝ, (∀ k : m, 0 ≤ γ k) ∧ γ ≠ 0 ∧ ∀ x : n → ℝ, 0 ≤ ∑ k : m, γ k * (f k).eval x)

/-- Definitional unfolding of `GenSAlternative`. -/
lemma genSAlternative_def (f : m → QuadFunc n) :
    GenSAlternative f =
      Xor (∃ x : n → ℝ, ∀ k : m, (f k).eval x < 0)
        (∃ γ : m → ℝ,
          (∀ k : m, 0 ≤ γ k) ∧ γ ≠ 0 ∧ ∀ x : n → ℝ, 0 ≤ ∑ k : m, γ k * (f k).eval x) :=
  rfl

/-- The two alternatives of the generalized S-lemma can never hold simultaneously. -/
theorem not_both_genSAlternative (f : m → QuadFunc n) :
    ¬ ((∃ x : n → ℝ, ∀ k : m, (f k).eval x < 0) ∧
        ∃ γ : m → ℝ,
          (∀ k : m, 0 ≤ γ k) ∧ γ ≠ 0 ∧ ∀ x : n → ℝ, 0 ≤ ∑ k : m, γ k * (f k).eval x) := by
  rintro ⟨⟨x, hx⟩, ⟨γ, hγ_nn, hγ_ne, hsum⟩⟩
  have hex : ∃ k₀ : m, 0 < γ k₀ := by
    by_contra! hle
    apply hγ_ne
    ext k
    exact le_antisymm (hle k) (hγ_nn k)
  obtain ⟨k₀, hk₀⟩ := hex
  have hneg : ∑ k : m, γ k * (f k).eval x < 0 := by
    have hpos : 0 < ∑ k : m, -(γ k * (f k).eval x) :=
      Finset.sum_pos'
        (fun k _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (le_of_lt (hx k))))
        ⟨k₀, Finset.mem_univ _, neg_pos.mpr (mul_neg_of_pos_of_neg hk₀ (hx k₀))⟩
    rw [Finset.sum_neg_distrib] at hpos
    linarith
  linarith [hsum x]

end SLemma

/-! ### Fermat Necessary and Sufficient Optimality Conditions -/

section Fermat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order Fermat necessary optimality condition**:
if `f : E → ℝ` is differentiable at `xStar ∈ D` and has a local minimum on an open set `D` at
`xStar`, then `fderiv ℝ f xStar = 0`. -/
theorem fermat_first_order {f : E → ℝ} {D : Set E} {xStar : E}
    (hD : IsOpen D) (hx : xStar ∈ D) (hdiff : DifferentiableAt ℝ f xStar)
    (hmin : IsLocalMinOn f D xStar) :
    fderiv ℝ f xStar = 0 :=
  (hmin.isLocalMin (hD.mem_nhds hx)).hasFDerivAt_eq_zero hdiff.hasFDerivAt

/-- **Second-order Fermat necessary optimality condition**:
if `f : E → ℝ` is `C²` on an open set `D` and has a local minimum on `D` at `xStar ∈ D`,
then its second Fréchet derivative at `xStar` is positive semidefinite:
`0 ≤ fderiv ℝ (fderiv ℝ f) xStar v v` for all `v : E`. -/
theorem fermat_second_order {f : E → ℝ} {D : Set E} {xStar : E}
    (hD : IsOpen D) (hx : xStar ∈ D) (hf : ContDiffOn ℝ 2 f D)
    (hmin : IsLocalMinOn f D xStar) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) xStar v v := by
  let γ : ℝ → E := fun t ↦ xStar + t • v
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = xStar := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    rw [one_smul] at h1
    exact h1.const_add xStar
  have hU : γ ⁻¹' D ∈ 𝓝 (0 : ℝ) := (hD.preimage hγ_cont).mem_nhds (by simpa [hγ0] using hx)
  have hg_min : IsLocalMin g 0 := by
    have hloc : ∀ᶠ y in 𝓝 (γ 0), f xStar ≤ f y := by
      rw [hγ0]; exact hmin.isLocalMin (hD.mem_nhds hx)
    have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), f xStar ≤ f (γ t) := hγ_cont.continuousAt.eventually hloc
    filter_upwards [hpre] with t ht
    simpa [g, hγ0] using ht
  have hf_diff_at : ∀ y ∈ D, DifferentiableAt ℝ f y := fun y hy ↦
    (hf.differentiableOn (by norm_num)).differentiableAt (hD.mem_nhds hy)
  have hf'_diff_at : DifferentiableAt ℝ (fderiv ℝ f) xStar := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) D :=
      hf.fderiv_of_isOpen hD (m := 1) (by norm_num)
    exact (h1.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds hx)
  have hg_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (fderiv ℝ f (γ t) v) t := by
    filter_upwards [hU] with t ht
    exact (hf_diff_at (γ t) ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hg'_eq_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ f (γ t) v := by
    filter_upwards [hg_deriv_ev] with t ht
    exact ht.deriv
  have hderiv_g' : HasDerivAt (fun t ↦ fderiv ℝ f (γ t) v)
      (fderiv ℝ (fderiv ℝ f) xStar v v) 0 := by
    have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) xStar) (γ 0) := by
      rw [hγ0]; exact hf'_diff_at.hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ f (γ t))
        ((fderiv ℝ (fderiv ℝ f) xStar) v) 0 := hfd.comp_hasDerivAt 0 (hγ_deriv 0)
    have happ := hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using happ
  have hg'' : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ f) xStar v v) 0 :=
    hderiv_g'.congr_of_eventuallyEq hg'_eq_ev
  have hg'0 : deriv g 0 = 0 := hg_min.deriv_eq_zero
  -- If `g''(0) < 0`, then `g'(t) < 0` for small `t > 0`, contradicting `g(0) ≤ g(t)` via MVT.
  by_contra! hneg
  have hslope : Tendsto (fun t : ℝ ↦ (deriv g t - deriv g 0) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) xStar v v)) := by
    have h0 := hg''.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div] using h0
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht htpos
    rw [hg'0, sub_zero] at ht
    have hpos : (0 : ℝ) < t := htpos
    have hmul : deriv g t < 0 * t := (div_lt_iff₀ hpos).mp ht
    linarith
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      deriv g t < 0 ∧ g 0 ≤ g t ∧ HasDerivAt g (fderiv ℝ f (γ t) v) t :=
    hev_neg.and ((eventually_nhdsWithin_of_eventually_nhds hg_min).and
      (eventually_nhdsWithin_of_eventually_nhds hg_deriv_ev))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ_pos, hδ⟩ := hall
  have hdiff_At : ∀ t ∈ Ioo 0 (δ / 2), DifferentiableAt ℝ g t := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    exact (hδ hdist ht.1).2.2.differentiableAt
  have hcont_on : ContinuousOn g (Icc 0 (δ / 2)) := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0]
      exact (hg_deriv_ev.self_of_nhds).continuousAt.continuousWithinAt
    · have htpos : (0 : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
        linarith [ht.2]
      exact (hδ hdist htpos).2.2.continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g (half_pos hδ_pos) hcont_on
    (fun t ht ↦ (hdiff_At t ht).differentiableWithinAt)
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    linarith [hc_mem.2]
  have hderiv_c : deriv g c < 0 := (hδ hc_dist hc_mem.1).1
  have hmin_end : g 0 ≤ g (δ / 2) :=
    (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
      (half_pos hδ_pos)).2.1
  have hslope_nonneg : 0 ≤ (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr hmin_end) (by linarith)
  linarith

/-- **Fermat necessary and sufficient optimality conditions for convex functions**:
if `f : E → ℝ` is convex and differentiable on an open set `D` (where `ConvexOn ℝ D f` includes
convexity of `D`), then `xStar ∈ D` is a global minimizer of `f` on `D` if and only if
`fderiv ℝ f xStar = 0`. -/
theorem fermat_convex_iff {f : E → ℝ} {D : Set E} {xStar : E}
    (hD : IsOpen D) (hx : xStar ∈ D) (hconv : ConvexOn ℝ D f)
    (hdiff : DifferentiableAt ℝ f xStar) :
    IsMinOn f D xStar ↔ fderiv ℝ f xStar = 0 := by
  constructor
  · intro hmin
    exact fermat_first_order hD hx hdiff hmin.isLocalMinOn
  · intro hf0 y hy
    change f xStar ≤ f y
    have hsec : ∀ t ∈ Ioo (0 : ℝ) 1,
        (f (xStar + t • (y - xStar)) - f xStar) / t ≤ f y - f xStar := by
      intro t ht
      have hcomb : xStar + t • (y - xStar) = (1 - t) • xStar + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hineq := hconv.2 hx hy (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt ht.1) (by ring)
      rw [hcomb]
      simp only [smul_eq_mul] at hineq
      rw [div_le_iff₀ ht.1]
      linarith
    have hγ : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • (y - xStar)) ((1 : ℝ) • (y - xStar)) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)
      rw [one_smul] at h1
      exact h1.const_add xStar
    have hfd : HasFDerivAt f (fderiv ℝ f xStar) (xStar + (0 : ℝ) • (y - xStar)) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (y - xStar)))
        (fderiv ℝ f xStar (y - xStar)) 0 := hfd.comp_hasDerivAt 0 hγ
    have htend : Tendsto (fun t : ℝ ↦ (f (xStar + t • (y - xStar)) - f xStar) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := hcomp.tendsto_slope_zero_right
      simpa [hf0, smul_eq_mul, inv_mul_eq_div] using h0
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (f (xStar + t • (y - xStar)) - f xStar) / t ≤ f y - f xStar := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hsec t ht
    have hle : (0 : ℝ) ≤ f y - f xStar := le_of_tendsto htend hev
    linarith

end Fermat

section Hessian

/-- The Hessian matrix `∇² f(x)` of `f : (n → ℝ) → ℝ` at `x`, whose `(i, j)` entry is the
second Fréchet derivative `D² f(x)(e_i, e_j)`. -/
@[expose]
def hessianMatrix {n : Type*} [DecidableEq n] (f : (n → ℝ) → ℝ) (x : n → ℝ) :
    Matrix n n ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)

/-- **Second-order Fermat condition in matrix form**: if `f : (n → ℝ) → ℝ` is `C²` on an open
set `D` and has a local minimum on `D` at `xStar ∈ D`, then `hessianMatrix f xStar` is positive
semidefinite. -/
theorem fermat_second_order_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {f : (n → ℝ) → ℝ} {D : Set (n → ℝ)} {xStar : n → ℝ}
    (hD : IsOpen D) (hx : xStar ∈ D) (hf : ContDiffOn ℝ 2 f D)
    (hmin : IsLocalMinOn f D xStar) :
    (hessianMatrix f xStar).PosSemidef := by
  have hsymm_snd : IsSymmSndFDerivAt ℝ f xStar :=
    (hf.contDiffAt (hD.mem_nhds hx)).isSymmSndFDerivAt
      (minSmoothness_of_isRCLikeNormedField (𝕜 := ℝ) (n := 2)).le
  have hsymm : (hessianMatrix f xStar).IsSymm := by
    ext i j
    exact hsymm_snd.eq (Pi.single j 1) (Pi.single i 1)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  have hv_eq : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hquad : v ⬝ᵥ hessianMatrix f xStar *ᵥ v = fderiv ℝ (fderiv ℝ f) xStar v v := by
    conv_rhs => rw [hv_eq]
    simp [map_sum, map_smul, hsymm_snd.eq, dotProduct, Matrix.mulVec, hessianMatrix, mul_comm]
  rw [star_trivial, hquad]
  exact fermat_second_order hD hx hf hmin v

end Hessian

/-! ### Unconditional Non-Degenerate Witnesses -/

section Witnesses

/-- Unconditional non-degenerate witness for `yakubovich_sLemma` on `Fin 3`. -/
theorem exists_yakubovich_sLemma_witness :
    ∃ f g : QuadFunc (Fin 3),
      f.quad ≠ 0 ∧ g.quad ≠ 0 ∧ f.lin ≠ 0 ∧ g.lin ≠ 0 ∧
      (∃ x₀, g.eval x₀ < 0) ∧
      (¬ ∃ x, f.eval x < 0 ∧ g.eval x ≤ 0) ∧
      ∃ γ : ℝ, 0 ≤ γ ∧ ∀ x, 0 ≤ f.eval x + γ * g.eval x := by
  let f : QuadFunc (Fin 3) := ⟨1, Matrix.isSymm_one, fun _ ↦ -1, 0⟩
  let g : QuadFunc (Fin 3) := ⟨1, Matrix.isSymm_one, fun _ ↦ 1, 0⟩
  have hf_quad : f.quad ≠ 0 := fun h ↦ by
    have h00 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := congrFun (congrFun h 0) 0
    simp at h00
  have hf_lin : f.lin ≠ 0 := fun h ↦ by
    have h0 : f.lin 0 = 0 := congrFun h 0
    norm_num [f] at h0
  have hg_lin : g.lin ≠ 0 := fun h ↦ by
    have h0 : g.lin 0 = 0 := congrFun h 0
    norm_num [g] at h0
  have hg_slater : ∃ x₀, g.eval x₀ < 0 := ⟨fun _ ↦ -1, by
    simp [QuadFunc.eval_apply, g, dotProduct]⟩
  have hcert : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ x, 0 ≤ f.eval x + γ * g.eval x := ⟨1, zero_le_one, fun x ↦ by
    simp only [QuadFunc.eval_apply, f, g, Matrix.one_mulVec, one_mul, dotProduct,
      Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]⟩
  exact ⟨f, g, hf_quad, hf_quad, hf_lin, hg_lin, hg_slater,
    (yakubovich_sLemma f g hg_slater).mpr hcert, hcert⟩

/-- Unconditional non-degenerate witness for `fermat_convex_iff` and
`fermat_second_order_posSemidef` on `Fin 3`. -/
theorem exists_fermat_convex_witness :
    ∃ (f : QuadFunc (Fin 3)) (D : Set (Fin 3 → ℝ)) (xStar : Fin 3 → ℝ),
      IsOpen D ∧ Convex ℝ D ∧ xStar ∈ D ∧ xStar ≠ 0 ∧ f.lin ≠ 0 ∧
      ConvexOn ℝ D f.eval ∧ DifferentiableAt ℝ f.eval xStar ∧
      IsMinOn f.eval D xStar ∧ fderiv ℝ f.eval xStar = 0 ∧
      (hessianMatrix f.eval xStar).PosSemidef := by
  let f : QuadFunc (Fin 3) := ⟨1, Matrix.isSymm_one, fun _ ↦ -1, 0⟩
  let xStar : Fin 3 → ℝ := fun _ ↦ 1
  have hx_ne : xStar ≠ 0 := fun h ↦ by
    have h0 : xStar 0 = 0 := congrFun h 0
    norm_num [xStar] at h0
  have hlin_ne : f.lin ≠ 0 := fun h ↦ by
    have h0 : f.lin 0 = 0 := congrFun h 0
    norm_num [f] at h0
  have hpsd : f.quad.PosSemidef := by
    have h1 : f.quad = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := (one_smul _ _).symm
    rw [h1]
    exact (smul_one_posSemidef_iff 1).mpr zero_le_one
  have hgrad : f.grad xStar = 0 := by ext i; simp [QuadFunc.grad_apply, f, xStar]
  let D2L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ (2 • (f.quad *ᵥ u)) ⬝ᵥ h
           map_add' := fun h₁ h₂ ↦ dotProduct_add _ h₁ h₂
           map_smul' := fun r h ↦ by simp [dotProduct_smul] } : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
      map_add' := fun u₁ u₂ ↦ by ext h; simp [Matrix.mulVec_add, add_dotProduct]
      map_smul' := fun r u ↦ by ext h; simp [Matrix.mulVec_smul, smul_dotProduct] }
  let D2 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap D2L
  have hgrad_fd : HasFDerivAt (fderiv ℝ f.eval) D2 xStar := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun u : Fin 3 → ℝ ↦
        fderiv ℝ f.eval (xStar + u) - fderiv ℝ f.eval xStar - D2 u) = fun _ ↦ 0 := by
      ext u h
      simp only [sub_apply, zero_apply, QuadFunc.fderiv_eval_apply]
      have hD2 : D2 u h = (2 • (f.quad *ᵥ u)) ⬝ᵥ h := rfl
      rw [hD2]
      simp [QuadFunc.grad_apply, Matrix.mulVec_add, add_dotProduct, nsmul_eq_mul]
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hhess : (hessianMatrix f.eval xStar).PosSemidef := by
    have hhess_eq : hessianMatrix f.eval xStar = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp only [hessianMatrix, hgrad_fd.fderiv, Matrix.smul_apply, smul_eq_mul]
      change (2 • (f.quad *ᵥ Pi.single i 1)) ⬝ᵥ Pi.single j 1 =
        2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      simp [f, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hhess_eq]
    exact (smul_one_posSemidef_iff 2).mpr (by norm_num)
  exact ⟨f, Set.univ, xStar, isOpen_univ, convex_univ, mem_univ xStar, hx_ne, hlin_ne,
    f.convexOn_eval_iff.mpr hpsd, (f.hasFDerivAt_eval xStar).differentiableAt,
    (f.isMinOn_univ_eval_iff hpsd xStar).mpr hgrad,
    (f.fderiv_eval_eq_zero_iff xStar).mpr hgrad, hhess⟩

end Witnesses

end

end Papers.arxiv_2206_00618
