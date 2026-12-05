module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2201_04526.BorelResummation
public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.PainleveISetup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.CharacteristicResummation
import Papers.arxiv_2201_04526.FormalExtraction
import Papers.arxiv_2201_04526.FormalPerturbation

/-!
# The Painlevé I Equation: Formal Recursion and Proposition 3

Formalizes Section 3 (Proposition 3, , `project.tex:1143-1259`) of
`arXiv:2201.04526v4` on Stokes sectors `stokesSectorPlus` and `stokesSectorMinus`.
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section FormalPainleveI

/-- Predicate asserting that `q_hat : ℕ → ℂ → ℂ` is a formal perturbative solution of
`ℏ^2 ∂_x^2 q = 6 q^2 + x` on an open domain `U ⊆ ℂ`. -/
@[expose]
def IsPainleveIFormalSolution (U : Set ℂ) (q_hat : ℕ → ℂ → ℂ) : Prop :=
  IsOpen U ∧ (∀ n, DifferentiableOn ℂ (q_hat n) U) ∧
    ∀ x ∈ U, 6 * q_hat 0 x ^ 2 + x = 0 ∧
      12 * q_hat 0 x * q_hat 1 x = 0 ∧
      ∀ n : ℕ, deriv (deriv (q_hat n)) x =
        6 * ∑ r ∈ Finset.range (n + 3), q_hat r x * q_hat (n + 2 - r) x

/-- First-order Painlevé I system `ℏ ∂_x (q, p)^T = (p, 6 q^2 + x)^T` (`project.tex:1155-1157`). -/
noncomputable def painleveISystem : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ
  | 0 => fun p ↦ ![p.2 1, 6 * p.2 0 ^ 2 + p.1]
  | _ + 1 => fun _ ↦ 0

@[simp]
theorem painleveISystem_zero (p : ℂ × (Fin 2 → ℂ)) :
    painleveISystem 0 p = ![p.2 1, 6 * p.2 0 ^ 2 + p.1] := by
  rfl

@[simp]
theorem painleveISystem_succ (k : ℕ) (p : ℂ × (Fin 2 → ℂ)) :
    painleveISystem (k + 1) p = 0 := by
  rfl

private lemma formalComposeCoeff_painleveISystem (f : ℕ → ℂ → Fin 2 → ℂ) (n : ℕ) (x : ℂ) :
    formalComposeCoeff painleveISystem f n x =
      ![f n x 1,
        6 * (∑ r ∈ Finset.range (n + 1), f r x 0 * f (n - r) x 0) +
          if n = 0 then x else 0] := by
  rw [formalComposeCoeff_def, Finset.sum_range_succ']
  have htail : (∑ k ∈ Finset.range n, ((n - (k + 1)).factorial : ℂ)⁻¹ •
      iteratedDeriv (n - (k + 1)) (fun h : ℂ ↦ painleveISystem (k + 1)
        (x, ∑ j ∈ Finset.range (n - (k + 1) + 1), h ^ j • f j x)) 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [painleveISystem_succ]
  rw [htail, zero_add, Nat.sub_zero]
  let P0 : ℂ → ℂ := fun h ↦ ∑ j ∈ Finset.range (n + 1), h ^ j * f j x 0
  let P1 : ℂ → ℂ := fun h ↦ ∑ j ∈ Finset.range (n + 1), h ^ j * f j x 1
  have hfun : (fun h : ℂ ↦ painleveISystem 0 (x, ∑ j ∈ Finset.range (n + 1), h ^ j • f j x)) =
      fun h : ℂ ↦ ![P1 h, 6 * P0 h ^ 2 + x] := by
    ext h i; fin_cases i <;> simp [P0, P1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hP0_an : AnalyticAt ℂ P0 0 :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).mul analyticAt_const
  have hP1_an : AnalyticAt ℂ P1 0 :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).mul analyticAt_const
  have hcd : ContDiffAt ℂ n (fun h : ℂ ↦ ![P1 h, 6 * P0 h ^ 2 + x]) 0 := by
    rw [show (fun h : ℂ ↦ ![P1 h, 6 * P0 h ^ 2 + x]) =
        fun h i ↦ if i = 0 then P1 h else 6 * P0 h ^ 2 + x by ext h i; fin_cases i <;> rfl]
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hP1_an.contDiffAt.of_le le_top
    · exact ((analyticAt_const.mul (hP0_an.pow 2)).add analyticAt_const).contDiffAt.of_le le_top
  ext i
  have hproj := (continuousLinearMap_iteratedDeriv_comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i) hcd).symm
  have hproj' : iteratedDeriv n (fun h ↦ (![P1 h, 6 * P0 h ^ 2 + x] : Fin 2 → ℂ)) 0 i =
      iteratedDeriv n (fun h ↦ (![P1 h, 6 * P0 h ^ 2 + x] : Fin 2 → ℂ) i) 0 := hproj
  rw [hfun, Pi.smul_apply, smul_eq_mul, hproj']
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  fin_cases i
  · simp only [Fin.mk_zero, Matrix.cons_val_zero]
    have hcd1 : ∀ j ∈ Finset.range (n + 1), ContDiffAt ℂ n (fun h : ℂ ↦ h ^ j * f j x 1) 0 :=
      fun j _ ↦ ((analyticAt_id.pow j).mul analyticAt_const).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sum hcd1, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun h : ℂ ↦ h ^ j * f j x 1) 0) =
          if j = n then f n x 1 else 0 := fun j _ ↦ by
      rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
      split_ifs with h1 h2
      · subst h2; simp [hfac]
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hP0_sq : (fun h : ℂ ↦ P0 h ^ 2) = fun h ↦ ∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1), h ^ (j + k) * (f j x 0 * f k x 0) := by
      ext h; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
    have hcd6 : ContDiffAt ℂ n (fun h ↦ 6 * P0 h ^ 2) 0 :=
      ((analyticAt_const (v := (6 : ℂ))).mul (hP0_an.pow 2)).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_add hcd6 (contDiffAt_const (c := x)),
      iteratedDeriv_const, iteratedDeriv_const_mul_field, hP0_sq]
    have hcd_j : ∀ j ∈ Finset.range (n + 1), ContDiffAt ℂ n
        (fun h : ℂ ↦ ∑ k ∈ Finset.range (n + 1), h ^ (j + k) * (f j x 0 * f k x 0)) 0 :=
      fun j _ ↦ (Finset.analyticAt_fun_sum _ fun k _ ↦
        ((analyticAt_id.pow (j + k)).mul analyticAt_const)).contDiffAt.of_le le_top
    have hcd_jk : ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1),
        ContDiffAt ℂ n (fun h : ℂ ↦ h ^ (j + k) * (f j x 0 * f k x 0)) 0 :=
      fun j _ k _ ↦ ((analyticAt_id.pow (j + k)).mul analyticAt_const).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sum hcd_j,
      Finset.sum_congr rfl fun j hj ↦ iteratedDeriv_fun_sum (hcd_jk j hj)]
    have hsum_eq : (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv n (fun h : ℂ ↦ h ^ (j + k) * (f j x 0 * f k x 0)) 0) =
        (n.factorial : ℂ) * ∑ j ∈ Finset.range (n + 1), f j x 0 * f (n - j) x 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hterm : ∀ k ∈ Finset.range (n + 1),
          iteratedDeriv n (fun h : ℂ ↦ h ^ (j + k) * (f j x 0 * f k x 0)) 0 =
            if j + k = n then (n.factorial : ℂ) * (f j x 0 * f (n - j) x 0) else 0 := fun k _ ↦ by
        rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
        split_ifs with h1 h2
        · subst h2; simp
        · omega
        · omega
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (n - j)
        (fun k _ hkne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hkne)
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
      simp [show j + (n - j) = n by omega]
    rw [hsum_eq]
    cases n with
    | zero => simp
    | succ _ =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      field_simp [hfac]

private lemma isPainleveIFormalSolution_of_isFormalSolution {U : Set ℂ} {f : ℕ → ℂ → Fin 2 → ℂ}
    (hf : IsFormalSolution U Set.univ painleveISystem f) :
    IsPainleveIFormalSolution U (fun n x ↦ f n x 0) := by
  refine ⟨hf.1, fun n ↦ (differentiableOn_pi.mp (hf.2.2.1 n)) 0, fun x hx ↦ ?_⟩
  have h0 := (hf.2.2.2.2 x hx).1
  rw [formalComposeCoeff_painleveISystem] at h0
  have hf0_1 : ∀ y ∈ U, f 0 y 1 = 0 := fun y hy ↦ by
    have hy0 := congrFun (hf.2.2.2.2 y hy).1 0
    rw [formalComposeCoeff_painleveISystem] at hy0
    simpa using hy0
  have hq0_sq : 6 * f 0 x 0 ^ 2 + x = 0 := by
    have hx1 := congrFun h0 1
    simpa [sq] using hx1
  have hq1_eq : 12 * f 0 x 0 * f 1 x 0 = 0 := by
    have h01 := congrFun ((hf.2.2.2.2 x hx).2 0) 1
    rw [formalComposeCoeff_painleveISystem] at h01
    have hderiv0 : deriv (fun u ↦ f 0 u 1) x = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hf.1.mem_nhds hx) hf0_1)]
      exact deriv_const x (0 : ℂ)
    have hpi : deriv (f 0) x 1 = deriv (fun u ↦ f 0 u 1) x :=
      (hasDerivAt_pi.mp ((hf.2.2.1 0).differentiableAt (hf.1.mem_nhds hx)).hasDerivAt 1).deriv.symm
    rw [hpi, hderiv0, Finset.sum_range_succ', Finset.sum_range_one] at h01
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h01
    simp [one_ne_zero] at h01
    linear_combination 6 * h01
  refine ⟨hq0_sq, hq1_eq, fun n ↦ ?_⟩
  have hfn_1 : ∀ y ∈ U, f (n + 1) y 1 = deriv (fun u ↦ f n u 0) y := fun y hy ↦ by
    have hy0 := congrFun ((hf.2.2.2.2 y hy).2 n) 0
    rw [formalComposeCoeff_painleveISystem] at hy0
    have hpi : deriv (f n) y 0 = deriv (fun u ↦ f n u 0) y :=
      (hasDerivAt_pi.mp ((hf.2.2.1 n).differentiableAt (hf.1.mem_nhds hy)).hasDerivAt 0).deriv.symm
    simpa [hpi] using hy0.symm
  have hderiv_1 : deriv (fun u ↦ f (n + 1) u 1) x = deriv (deriv (fun u ↦ f n u 0)) x :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hf.1.mem_nhds hx) hfn_1)
  have hsucc := congrFun ((hf.2.2.2.2 x hx).2 (n + 1)) 1
  rw [formalComposeCoeff_painleveISystem] at hsucc
  have hpi : deriv (f (n + 1)) x 1 = deriv (fun u ↦ f (n + 1) u 1) x :=
    (hasDerivAt_pi.mp ((hf.2.2.1 (n +
      1)).differentiableAt (hf.1.mem_nhds hx)).hasDerivAt 1).deriv.symm
  simpa [hpi, hderiv_1] using hsucc

/-- Explicit recursive formal solution `q_hat_±` of the Painlevé I equation
(`project.tex:1248-1252`). -/
noncomputable def piQHat (s : Bool) : ℕ → ℂ → ℂ
  | 0 => piQ s
  | n + 1 => fun x ↦
    ((if n = 0 then 0 else deriv (deriv (piQHat s (n - 1))) x) -
      6 * ∑ r ∈ Finset.range n,
        if _hr : r < n then piQHat s (r + 1) x * piQHat s (n - r) x else 0) /
      (12 * piQ s x)
termination_by n => n
decreasing_by all_goals omega

@[simp]
theorem piQHat_zero (s : Bool) : piQHat s 0 = piQ s := by rw [piQHat]

@[simp]
theorem piQHat_one (s : Bool) (x : ℂ) : piQHat s 1 x = 0 := by rw [piQHat]; simp

theorem piQHat_add_two (s : Bool) (n : ℕ) (x : ℂ) :
    piQHat s (n + 2) x =
      (deriv (deriv (piQHat s n)) x -
        6 * ∑ r ∈ Finset.range (n + 1), piQHat s (r + 1) x * piQHat s (n + 1 - r) x) /
        (12 * piQ s x) := by
  rw [piQHat]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  congr 3
  refine Finset.sum_congr rfl fun r hr ↦
    dite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h

theorem piQHat_rec (s : Bool) (n : ℕ) (x : ℂ) :
    piQHat s (n + 1) x =
      ((if n = 0 then 0 else deriv (deriv (piQHat s (n - 1))) x) -
        6 * ∑ r ∈ Finset.Icc 1 n, piQHat s r x * piQHat s (n + 1 - r) x) /
        (12 * piQ s x) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [piQHat_add_two, Nat.add_sub_cancel]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 3
    rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) from by
      ext k; simp [Finset.mem_Icc, Finset.mem_Ico]; omega,
      ← Finset.sum_Ico_add' _ 0 (m + 1) 1, Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun r _ ↦ by congr 2; omega

theorem differentiableOn_piQHat (s : Bool) (n : ℕ) :
    DifferentiableOn ℂ (piQHat s n) Complex.slitPlane := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases n with _ | _ | m
  · rw [piQHat_zero]; exact differentiableOn_piQ s
  · rw [show piQHat s 1 = 0 from funext (piQHat_one s)]; exact differentiableOn_const 0
  · have hm_d2 : DifferentiableOn ℂ (deriv (deriv (piQHat s m))) Complex.slitPlane :=
      ((ih m (by omega)).deriv Complex.isOpen_slitPlane).deriv Complex.isOpen_slitPlane
    have hsum_diff : DifferentiableOn ℂ
        (fun x ↦ ∑ r ∈ Finset.range (m + 1), piQHat s (r + 1) x * piQHat s (m + 1 - r) x)
        Complex.slitPlane :=
      DifferentiableOn.fun_sum fun r hr ↦
        have hr_lt : r < m + 1 := Finset.mem_range.mp hr
        (ih (r + 1) (by omega)).mul (ih (m + 1 - r) (by omega))
    exact ((hm_d2.sub (hsum_diff.const_mul 6)).div ((differentiableOn_piQ s).const_mul 12)
      fun x _ ↦ mul_ne_zero (by norm_num) (piQ_ne_zero s x)).congr fun x _ ↦ piQHat_add_two s m x

theorem piQHat_odd (s : Bool) (k : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    piQHat s (2 * k + 1) x = 0 := by
  induction k using Nat.strong_induction_on generalizing x with | ind k ih =>
  cases k with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, piQHat_add_two]
    have hd2 : deriv (deriv (piQHat s (2 * m + 1))) x = 0 := by
      have hev1 : deriv (piQHat s (2 * m + 1)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
          (Complex.isOpen_slitPlane.mem_nhds hu) fun v hv ↦ ih m (Nat.lt_succ_self m) hv),
          deriv_const]
      rw [hev1.deriv_eq, deriv_const]
    have hsum : (∑ r ∈ Finset.range (2 * m + 1 + 1),
        piQHat s (r + 1) x * piQHat s (2 * m + 1 + 1 - r) x) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr' : r ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j + 1 = 2 * j + 1 by omega, ih j (by omega) hx, zero_mul]
      · rw [show 2 * m + 1 + 1 - (2 * j + 1) = 2 * (m - j) + 1 by omega,
          ih (m - j) (by omega) hx, mul_zero]
    rw [hd2, hsum, mul_zero, sub_zero, zero_div]

theorem piQHat_two (s : Bool) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    piQHat s 2 x = -(1 / (48 * x ^ 2)) := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hd1 : deriv (piQ s) =ᶠ[𝓝 x] fun u ↦ (1 / 2 : ℂ) * piQ s u * u⁻¹ :=
    Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hx) fun u hu ↦
      (hasDerivAt_piQ s hu).deriv
  have hd2_at : HasDerivAt (fun u ↦ (1 / 2 : ℂ) * piQ s u * u⁻¹)
      (-(1 / 4 : ℂ) * piQ s x * x⁻¹ ^ 2) x :=
    (((hasDerivAt_piQ s hx).const_mul (1 / 2 : ℂ)).mul (hasDerivAt_inv hx0)).congr_deriv (by ring)
  rw [piQHat_add_two, piQHat_zero, hd1.deriv_eq, hd2_at.deriv, Finset.sum_range_one, piQHat_one,
    zero_mul, mul_zero, sub_zero]
  field_simp [piQ_ne_zero s x, hx0]; ring

private lemma sum_pi_prod_split (f : ℕ → ℂ) (m : ℕ) :
    (∑ r ∈ Finset.range (m + 3), f r * f (m + 2 - r)) =
      2 * f 0 * f (m + 2) + ∑ r ∈ Finset.range (m + 1), f (r + 1) * f (m + 1 - r) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self]
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [show m + 2 - (r + 1) = m + 1 - r by omega]]
  ring

theorem isPainleveIFormalSolution_piQHat (s : Bool) :
    IsPainleveIFormalSolution Complex.slitPlane (piQHat s) := by
  refine ⟨Complex.isOpen_slitPlane, differentiableOn_piQHat s, fun x hx ↦ ?_⟩
  refine ⟨by rw [piQHat_zero]; exact six_mul_piQ_sq_add s (Complex.slitPlane_ne_zero hx),
    by rw [piQHat_one, mul_zero], fun n ↦ ?_⟩
  have hmul : piQHat s (n + 2) x * (12 * piQ s x) =
      deriv (deriv (piQHat s n)) x -
        6 * ∑ r ∈ Finset.range (n + 1), piQHat s (r + 1) x * piQHat s (n + 1 - r) x :=
    (eq_div_iff (mul_ne_zero (by norm_num) (piQ_ne_zero s x))).mp (piQHat_add_two s n x)
  rw [sum_pi_prod_split (fun r ↦ piQHat s r x) n, piQHat_zero]
  linear_combination -hmul

theorem isFormalSolution_painleveISystem_piQHat (s : Bool) :
    IsFormalSolution Complex.slitPlane Set.univ painleveISystem
      (fun n x ↦ ![piQHat s n x, if n = 0 then 0 else deriv (piQHat s (n - 1)) x]) := by
  let f : ℕ → ℂ → Fin 2 → ℂ := fun n x ↦
    ![piQHat s n x, if n = 0 then 0 else deriv (piQHat s (n - 1)) x]
  have hf_diff : ∀ n, DifferentiableOn ℂ (f n) Complex.slitPlane := fun n ↦ by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact differentiableOn_piQHat s n
    · cases n with
      | zero => exact differentiableOn_const 0
      | succ m => simpa [f] using (differentiableOn_piQHat s m).deriv Complex.isOpen_slitPlane
  refine ⟨Complex.isOpen_slitPlane, isOpen_univ, hf_diff, fun _ _ ↦ trivial, fun x hx ↦ ?_⟩
  have hpi := isPainleveIFormalSolution_piQHat s
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [formalComposeCoeff_painleveISystem]
    ext i; fin_cases i <;> [simp; simpa [sq] using (hpi.2.2 x hx).1]
  · rw [formalComposeCoeff_painleveISystem]
    have hda := ((hf_diff n).differentiableAt (Complex.isOpen_slitPlane.mem_nhds hx)).hasDerivAt
    ext i; rw [(hasDerivAt_pi.mp hda i).deriv.symm]
    fin_cases i
    · simp [f]
    · cases n with
      | zero =>
        simp only [f, Fin.mk_one, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
        rw [deriv_const, Finset.sum_range_succ', Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, zero_add]
        have hq1 := (hpi.2.2 x hx).2.1
        linear_combination -hq1
      | succ m =>
        simp only [f, Fin.mk_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero, add_zero]
        simpa [add_assoc] using (hpi.2.2 x hx).2.2 m

theorem piQHat_unique (s : Bool) {U : Set ℂ} (hU : IsOpen U) (hU_sub : U ⊆ Complex.slitPlane)
    {q_hat : ℕ → ℂ → ℂ} (hq : IsPainleveIFormalSolution U q_hat)
    (hq0 : ∀ x ∈ U, q_hat 0 x = piQ s x) :
    ∀ n, Set.EqOn (q_hat n) (piQHat s n) U := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases n with _ | _ | m
  · exact fun x hx ↦ (hq0 x hx).trans (congrFun (piQHat_zero s) x).symm
  · intro x hx
    have h1 := (hq.2.2 x hx).2.1
    rw [hq0 x hx] at h1
    rw [piQHat_one]
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (piQ_ne_zero s x))
  · intro x hx
    have hev_dm : deriv (q_hat m) =ᶠ[𝓝 x] deriv (piQHat s m) := by
      filter_upwards [hU.mem_nhds hx] with u hu
      exact Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (hU.mem_nhds hu) fun v hv ↦ ih m (by omega) hv)
    have hrec_q := (hq.2.2 x hx).2.2 m
    have hrec_pi := ((isPainleveIFormalSolution_piQHat s).2.2 x (hU_sub hx)).2.2 m
    rw [hev_dm.deriv_eq, hrec_pi, sum_pi_prod_split (fun r ↦ q_hat r x) m,
      sum_pi_prod_split (fun r ↦ piQHat s r x) m, hq0 x hx, piQHat_zero] at hrec_q
    have hmid : (∑ r ∈ Finset.range (m + 1), q_hat (r + 1) x * q_hat (m + 1 - r) x) =
        ∑ r ∈ Finset.range (m + 1), piQHat s (r + 1) x * piQHat s (m + 1 - r) x :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hr_lt : r < m + 1 := Finset.mem_range.mp hr
        rw [ih (r + 1) (by omega) hx, ih (m + 1 - r) (by omega) hx]
    rw [hmid] at hrec_q
    have hdiff : (12 * piQ s x) * q_hat (m + 1 + 1) x =
        (12 * piQ s x) * piQHat s (m + 1 + 1) x := by
      linear_combination -hrec_q
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (piQ_ne_zero s x)) hdiff

end FormalPainleveI

section Proposition3

private lemma exists_shiftedUpperHalfPlane_of_relCompact (s : Bool) {U₀ : Set ℂ}
    (hU₀_cpt : IsCompact (closure U₀)) (hU₀_sub : closure U₀ ⊆ stokesSector s) :
    ∃ d > (0 : ℝ), ∀ x ∈ closure U₀, d < (piZ s x).im := by
  rcases (closure U₀).eq_empty_or_nonempty with h_emp | h_ne
  · exact ⟨1, one_pos, fun x hx ↦ by rw [h_emp] at hx; exact False.elim hx⟩
  · have hcont : ContinuousOn (fun x ↦ (piZ s x).im) (closure U₀) :=
      Complex.continuous_im.comp_continuousOn ((differentiableOn_piZ s).continuousOn.mono
        (hU₀_sub.trans (stokesSector_subset_slitPlane s)))
    obtain ⟨xₘ, hxₘ_mem, hxₘ_min⟩ := hU₀_cpt.exists_isMinOn h_ne hcont
    have hxₘ_im : 0 < (piZ s xₘ).im := piZ_mapsTo s (hU₀_sub hxₘ_mem)
    exact ⟨(piZ s xₘ).im / 2, half_pos hxₘ_im, fun x hx ↦
      (half_lt_self hxₘ_im).trans_le (hxₘ_min hx)⟩

private lemma painleveI_relCompact_resummation (s : Bool) {U₀ : Set ℂ}
    (hU₀_open : IsOpen U₀) (hU₀_cpt : IsCompact (closure U₀))
    (hU₀_sub : closure U₀ ⊆ stokesSector s) :
    IsUniformlyBorelSummable U₀ (piQHat s) ∧
      ∃ r₀ > (0 : ℝ),
        let q := borelResummation U₀ (piQHat s)
        DifferentiableOn ℂ (Function.uncurry q) (U₀ ×ˢ borelDisc 0 r₀) ∧
        (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀,
          ℏ ^ 2 * deriv (deriv (fun u ↦ q u ℏ)) x = 6 * q x ℏ ^ 2 + x) ∧
        HasUniformGevrey1Param U₀ (borelDisc 0 r₀) q (piQHat s) := by
  obtain ⟨d, hd, hU₀_im⟩ := exists_shiftedUpperHalfPlane_of_relCompact s hU₀_cpt hU₀_sub
  have hlam_diff : ∀ i : Fin 2, DifferentiableOn ℂ (piLamDiag i) upperHalfPlane := fun i ↦ by
    fin_cases i <;> exact differentiableOn_const _
  have hlam_ne : ∀ i : Fin 2, ∀ z ∈ upperHalfPlane, piLamDiag i z ≠ 0 := fun i _ _ ↦ by
    fin_cases i <;> [exact one_ne_zero; exact neg_ne_zero.mpr one_ne_zero]
  obtain ⟨_, r₁, hr₁, _, _, _, _, g, hg_diff, _, hg_pde, hg_U₀⟩ :=
    exact_common_forward_invariant_existence_and_uniqueness isOpen_upperHalfPlane isOpen_univ
      zero_lt_one (subset_univ _) zero_lt_one hlam_diff hlam_ne (differentiableOn_piG s)
      (differentiableOn_piGSer s) (shiftedUpperHalfPlane_isCommonForwardInvariantDomain hd)
      (piG_gevrey_bound s hd zero_lt_one)
  let g_ser := normalisedFormalCoeff (piGSer s) piLamDiag
  let W₀ : Set ℂ := piZ s '' U₀
  have hW₀_eq : W₀ = upperHalfPlane ∩ (piX s) ⁻¹' U₀ := by
    ext z
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ⟨piZ_mapsTo s (hU₀_sub (subset_closure hx)), by
      rwa [Set.mem_preimage, piZ_leftInvOn s (hU₀_sub (subset_closure hx))]⟩,
      fun ⟨hz, hx⟩ ↦ ⟨piX s z, hx, piZ_rightInvOn s hz⟩⟩
  have hW₀_open : IsOpen W₀ :=
    hW₀_eq ▸ (differentiableOn_piX s).continuousOn.isOpen_inter_preimage
      isOpen_upperHalfPlane hU₀_open
  have hW₀_cl_sub : closure W₀ ⊆ piZ s '' closure U₀ :=
    closure_minimal (Set.image_mono subset_closure) (hU₀_cpt.image_of_continuousOn
      ((differentiableOn_piZ s).continuousOn.mono
        (hU₀_sub.trans (stokesSector_subset_slitPlane s)))).isClosed
  have hW₀_cpt : IsCompact (closure W₀) :=
    (hU₀_cpt.image_of_continuousOn ((differentiableOn_piZ s).continuousOn.mono
      (hU₀_sub.trans (stokesSector_subset_slitPlane s)))).of_isClosed_subset isClosed_closure
      hW₀_cl_sub
  have hW₀_sub : closure W₀ ⊆ shiftedUpperHalfPlane d := fun z hz ↦
    let ⟨x, hx, hxz⟩ := hW₀_cl_sub hz; hxz ▸ hU₀_im x hx
  obtain ⟨_, hg_gev_W₀, _⟩ := hg_U₀ W₀ hW₀_open hW₀_cpt hW₀_sub
  let r_half : ℝ := r₁ / 2
  have hr_half : 0 < r_half := half_pos hr₁
  have hdisc_sub_r1 : borelDisc 0 r_half ⊆ borelDisc 0 r₁ :=
    borelDisc_mono hr_half (half_le_self hr₁.le)
  let q_loc : ℂ → ℂ → ℂ := fun x ℏ ↦ piQ s x + ℏ * (g (piZ s x) ℏ 0 + g (piZ s x) ℏ 1)
  let p_loc : ℂ → ℂ → ℂ :=
    fun x ℏ ↦ ℏ * deriv (piQ s) x + ℏ * piLam s x * (g (piZ s x) ℏ 0 - g (piZ s x) ℏ 1)
  have hU₀_slit : U₀ ⊆ Complex.slitPlane :=
    subset_closure.trans (hU₀_sub.trans (stokesSector_subset_slitPlane s))
  have hU₀_z : MapsTo (piZ s) U₀ (shiftedUpperHalfPlane d) := fun x hx ↦
    hU₀_im x (subset_closure hx)
  have hg_comp_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ g (piZ s p.1) p.2)
      (U₀ ×ˢ borelDisc 0 r₁) :=
    hg_diff.comp (((differentiableOn_piZ s).mono hU₀_slit).comp differentiableOn_fst
      (fun _ (hp : _ ∈ U₀ ×ˢ borelDisc 0 r₁) ↦ hp.1) |>.prodMk differentiableOn_snd)
      fun p hp ↦ ⟨hU₀_z hp.1, hp.2⟩
  have hq_diff_r1 : DifferentiableOn ℂ (Function.uncurry q_loc) (U₀ ×ˢ borelDisc 0 r₁) :=
    (((differentiableOn_piQ s).mono hU₀_slit).comp differentiableOn_fst
      fun _ (hp : _ ∈ U₀ ×ˢ borelDisc 0 r₁) ↦ hp.1).add
      (differentiableOn_snd.mul (((differentiableOn_pi.mp hg_comp_diff) 0).add
        ((differentiableOn_pi.mp hg_comp_diff) 1)))
  have hp_diff_r1 : DifferentiableOn ℂ (Function.uncurry p_loc) (U₀ ×ˢ borelDisc 0 r₁) :=
    (differentiableOn_snd.mul ((((differentiableOn_piQ s).deriv Complex.isOpen_slitPlane).mono
      hU₀_slit).comp differentiableOn_fst
      fun _ (hp : _ ∈ U₀ ×ˢ borelDisc 0 r₁) ↦ hp.1)).add ((differentiableOn_snd.mul
      (((differentiableOn_piLam s).mono hU₀_slit).comp differentiableOn_fst
        fun _ (hp : _ ∈ U₀ ×ˢ borelDisc 0 r₁) ↦ hp.1)).mul
      (((differentiableOn_pi.mp hg_comp_diff) 0).sub ((differentiableOn_pi.mp hg_comp_diff) 1)))
  have hode_q : ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₁,
      ℏ * deriv (fun u ↦ q_loc u ℏ) x = p_loc x ℏ := by
    intro x hx ℏ hh
    let z := piZ s x
    have hx_slit : x ∈ Complex.slitPlane := hU₀_slit hx
    have hz_shift : z ∈ shiftedUpperHalfPlane d := hU₀_z hx
    have hg_at : DifferentiableAt ℂ (fun w ↦ g w ℏ) z :=
      (hg_diff.differentiableAt (((isOpen_shiftedUpperHalfPlane d).prod
        (isOpen_borelDisc 0 r₁)).mem_nhds ⟨hz_shift, hh⟩)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const ℏ))
    have hg0_at := ((differentiableAt_pi.mp hg_at 0).hasDerivAt).comp x (hasDerivAt_piZ s hx_slit)
    have hg1_at := ((differentiableAt_pi.mp hg_at 1).hasDerivAt).comp x (hasDerivAt_piZ s hx_slit)
    have hq_at : HasDerivAt (fun u ↦ q_loc u ℏ)
        (deriv (piQ s) x + ℏ * (deriv (fun w ↦ g w ℏ 0) z * piLam s x +
          deriv (fun w ↦ g w ℏ 1) z * piLam s x)) x :=
      ((hasDerivAt_piQ s hx_slit).congr_deriv (hasDerivAt_piQ s hx_slit).deriv.symm).add
        ((hg0_at.add hg1_at).const_mul ℏ)
    have hpde0 := hg_pde z hz_shift ℏ hh 0
    have hpde1 := hg_pde z hz_shift ℏ hh 1
    simp only [piLamDiag_zero, piLamDiag_one, inv_one, inv_neg, mul_one, mul_neg] at hpde0 hpde1
    have hsum_eq : ℏ * deriv (fun w ↦ g w ℏ 0) z + ℏ * deriv (fun w ↦ g w ℏ 1) z =
        g z ℏ 0 - g z ℏ 1 := by
      have hG_eq : piG s (z, ℏ, g z ℏ) 0 = piG s (z, ℏ, g z ℏ) 1 := by rw [piG_apply, piG_apply]
      rw [hG_eq] at hpde0; linear_combination hpde0 - hpde1
    rw [hq_at.deriv]
    calc ℏ * (deriv (piQ s) x + ℏ * (deriv (fun w ↦ g w ℏ 0) z * piLam s x +
            deriv (fun w ↦ g w ℏ 1) z * piLam s x))
        = ℏ * deriv (piQ s) x + ℏ * piLam s x *
            (ℏ * deriv (fun w ↦ g w ℏ 0) z + ℏ * deriv (fun w ↦ g w ℏ 1) z) := by ring
      _ = p_loc x ℏ := by rw [hsum_eq]
  have hode_p : ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₁,
      ℏ * deriv (fun u ↦ p_loc u ℏ) x = 6 * q_loc x ℏ ^ 2 + x := by
    intro x hx ℏ hh
    let z := piZ s x
    have hx_stokes : x ∈ stokesSector s := hU₀_sub (subset_closure hx)
    have hx_slit : x ∈ Complex.slitPlane := stokesSector_subset_slitPlane s hx_stokes
    have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx_slit
    have hz_shift : z ∈ shiftedUpperHalfPlane d := hU₀_z hx
    have hz_upper : z ∈ upperHalfPlane := shiftedUpperHalfPlane_subset_upperHalfPlane hd hz_shift
    have hxz : piX s z = x := piZ_leftInvOn s hx_stokes
    have hg_at : DifferentiableAt ℂ (fun w ↦ g w ℏ) z :=
      (hg_diff.differentiableAt (((isOpen_shiftedUpperHalfPlane d).prod
        (isOpen_borelDisc 0 r₁)).mem_nhds ⟨hz_shift, hh⟩)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const ℏ))
    have hg0_at := ((differentiableAt_pi.mp hg_at 0).hasDerivAt).comp x (hasDerivAt_piZ s hx_slit)
    have hg1_at := ((differentiableAt_pi.mp hg_at 1).hasDerivAt).comp x (hasDerivAt_piZ s hx_slit)
    have hdQ_eq : deriv (piQ s) =ᶠ[𝓝 x] fun u ↦ (1 / 2 : ℂ) * piQ s u * u⁻¹ :=
      Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hx_slit) fun u hu ↦
        (hasDerivAt_piQ s hu).deriv
    have hd2Q_at : HasDerivAt (deriv (piQ s)) (-(1 / 4 : ℂ) * piQ s x * x⁻¹ ^ 2) x :=
      ((((hasDerivAt_piQ s hx_slit).const_mul (1 / 2 : ℂ)).mul (hasDerivAt_inv hx0)).congr_deriv
        (by ring)).congr_of_eventuallyEq hdQ_eq
    have hp_at : HasDerivAt (fun u ↦ p_loc u ℏ)
        (ℏ * (-(1 / 4 : ℂ) * piQ s x * x⁻¹ ^ 2) +
          (ℏ * ((1 / 4 : ℂ) * piLam s x * x⁻¹) * (g z ℏ 0 - g z ℏ 1) +
          ℏ * piLam s x * (deriv (fun w ↦ g w ℏ 0) z * piLam s x -
            deriv (fun w ↦ g w ℏ 1) z * piLam s x))) x :=
      (hd2Q_at.const_mul ℏ).add (((hasDerivAt_piLam s hx_slit).const_mul ℏ).mul (hg0_at.sub hg1_at))
    have hpde0 := hg_pde z hz_shift ℏ hh 0
    have hpde1 := hg_pde z hz_shift ℏ hh 1
    simp only [piLamDiag_zero, piLamDiag_one, inv_one, inv_neg, mul_one, mul_neg] at hpde0 hpde1
    have hdiff_eq : ℏ * deriv (fun w ↦ g w ℏ 0) z - ℏ * deriv (fun w ↦ g w ℏ 1) z =
        g z ℏ 0 + g z ℏ 1 + 2 * ℏ * (piC s z * (g z ℏ 0 + g z ℏ 1) ^ 2 -
          piA z * (g z ℏ 0 - g z ℏ 1) + 4 * piA z * piB s z) := by
      have hG0 : piG s (z, ℏ, g z ℏ) 0 =
          piC s z * (g z ℏ 0 + g z ℏ 1) ^ 2 - piA z * (g z ℏ 0 - g z ℏ 1) +
            4 * piA z * piB s z := piG_apply s _ 0
      have hG1 : piG s (z, ℏ, g z ℏ) 1 = piG s (z, ℏ, g z ℏ) 0 := by rw [piG_apply, piG_apply]
      rw [hG1, hG0] at hpde1
      rw [hG0] at hpde0
      linear_combination hpde0 + hpde1
    have hA_val : piA z = ((1 / 4 : ℂ) * piLam s x * x⁻¹) / (2 * piLam s x ^ 2) := by
      have := piA_eq_deriv_piLam s hz_upper
      rwa [hxz, (hasDerivAt_piLam s hx_slit).deriv] at this
    have hC_val : piC s z = 3 / piLam s x ^ 2 := by rw [piC_apply, hxz]
    have hAB_val : 4 * piA z * piB s z = 1 / (96 * x ^ 2) := by
      have := four_mul_piA_mul_piB s hz_upper; rwa [hxz] at this
    have hlam_sq := piLam_sq s x
    have hq_sq := six_mul_piQ_sq_add s hx0
    rw [hp_at.deriv]
    calc ℏ * (ℏ * (-(1 / 4 : ℂ) * piQ s x * x⁻¹ ^ 2) +
            (ℏ * ((1 / 4 : ℂ) * piLam s x * x⁻¹) * (g z ℏ 0 - g z ℏ 1) +
            ℏ * piLam s x * (deriv (fun w ↦ g w ℏ 0) z * piLam s x -
              deriv (fun w ↦ g w ℏ 1) z * piLam s x)))
        = ℏ ^ 2 * (-(1 / 4 : ℂ) * piQ s x * x⁻¹ ^ 2) +
            ℏ ^ 2 * ((1 / 4 : ℂ) * piLam s x * x⁻¹) * (g z ℏ 0 - g z ℏ 1) +
            ℏ * piLam s x ^ 2 * (ℏ * deriv (fun w ↦ g w ℏ 0) z -
              ℏ * deriv (fun w ↦ g w ℏ 1) z) := by ring
      _ = 6 * (piQ s x + ℏ * (g z ℏ 0 + g z ℏ 1)) ^ 2 + x := by
          rw [hdiff_eq, hAB_val, hA_val, hC_val]
          field_simp [piLam_ne_zero s x, hx0, piQ_ne_zero s x]
          rw [hlam_sq]
          linear_combination -384 * x ^ 2 * hq_sq
  have hpde2_r1 : ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₁,
      ℏ ^ 2 * deriv (deriv (fun u ↦ q_loc u ℏ)) x = 6 * q_loc x ℏ ^ 2 + x := by
    intro x hx ℏ hh
    have hh0 : ℏ ≠ 0 := (mem_borelDisc_iff.mp hh).1
    have hev : (fun u ↦ deriv (fun v ↦ q_loc v ℏ) u) =ᶠ[𝓝 x] fun u ↦ ℏ⁻¹ * p_loc u ℏ := by
      filter_upwards [hU₀_open.mem_nhds hx] with u hu
      exact eq_inv_mul_iff_mul_eq₀ hh0 |>.mpr (hode_q u hu ℏ hh)
    have hp_at : DifferentiableAt ℂ (fun u ↦ p_loc u ℏ) x :=
      (hp_diff_r1.differentiableAt ((hU₀_open.prod (isOpen_borelDisc 0 r₁)).mem_nhds
        ⟨hx, hh⟩)).comp x (differentiableAt_id.prodMk (differentiableAt_const ℏ))
    rw [hev.deriv_eq, deriv_const_mul _ hp_at]
    calc ℏ ^ 2 * (ℏ⁻¹ * deriv (fun u ↦ p_loc u ℏ) x) = ℏ * deriv (fun u ↦ p_loc u ℏ) x := by
          field_simp [hh0]
      _ = 6 * q_loc x ℏ ^ 2 + x := hode_p x hx ℏ hh
  have hg_comp_gev : HasUniformGevrey1Param U₀ (borelDisc 0 r₁)
      (fun x ℏ ↦ g (piZ s x) ℏ) (fun n x ↦ g_ser n (piZ s x)) :=
    hg_gev_W₀.comp_left (Ψ := piZ s) fun x hx ↦ Set.mem_image_of_mem (piZ s) hx
  obtain ⟨B_Q, hBQ⟩ := hU₀_cpt.exists_bound_of_continuousOn
    ((differentiableOn_piQ s).continuousOn.mono (hU₀_sub.trans (stokesSector_subset_slitPlane s)))
  obtain ⟨B_dQ, hBdQ⟩ := hU₀_cpt.exists_bound_of_continuousOn
    (((differentiableOn_piQ s).deriv Complex.isOpen_slitPlane).continuousOn.mono
      (hU₀_sub.trans (stokesSector_subset_slitPlane s)))
  obtain ⟨B_lam, hBlam⟩ := hU₀_cpt.exists_bound_of_continuousOn
    ((differentiableOn_piLam s).continuousOn.mono (hU₀_sub.trans (stokesSector_subset_slitPlane s)))
  let q_tilde : ℕ → ℂ → ℂ := fun k x ↦
    (if k = 0 then piQ s x else 0) +
      (if k = 0 then 0 else g_ser (k - 1) (piZ s x) 0 + g_ser (k - 1) (piZ s x) 1)
  let p_tilde : ℕ → ℂ → ℂ := fun k x ↦
    (if k = 0 then 0 else if k - 1 = 0 then deriv (piQ s) x else 0) +
      (if k = 0 then 0 else piLam s x * (g_ser (k - 1) (piZ s x) 0 - g_ser (k - 1) (piZ s x) 1))
  have hq_loc_gev : HasUniformGevrey1Param U₀ (borelDisc 0 r₁) q_loc q_tilde :=
    (HasUniformGevrey1Param.of_indep fun x hx ↦ hBQ x (subset_closure hx)).add
      (((hg_comp_gev.pi_coord 0).add (hg_comp_gev.pi_coord 1)).id_smul_borelDisc hr₁)
  have hp_loc_gev : HasUniformGevrey1Param U₀ (borelDisc 0 r₁) p_loc p_tilde := by
    have hp_raw :=
      ((HasUniformGevrey1Param.of_indep fun x hx ↦ hBdQ x (subset_closure hx)).id_smul_borelDisc
        hr₁).add (((((hg_comp_gev.pi_coord 0).sub (hg_comp_gev.pi_coord 1)).scalar_smul_of_norm_le
          fun x hx ↦ hBlam x (subset_closure hx))).id_smul_borelDisc hr₁)
    have hfn : (fun x ℏ ↦ ℏ • deriv (piQ s) x +
        ℏ • piLam s x • (g (piZ s x) ℏ 0 - g (piZ s x) ℏ 1)) = p_loc := by
      funext x ℏ; simp only [p_loc, smul_eq_mul, mul_assoc]
    have hser : (fun k x ↦ (if k = 0 then (0 : ℂ) else if k - 1 = 0 then deriv (piQ s) x else 0) +
        if k = 0 then (0 : ℂ) else
          piLam s x • (g_ser (k - 1) (piZ s x) 0 - g_ser (k - 1) (piZ s x) 1)) = p_tilde := by
      funext k x; simp only [p_tilde, smul_eq_mul]
    rw [hfn, hser] at hp_raw
    exact hp_raw
  let qp_loc : ℂ → ℂ → Fin 2 → ℂ := fun x ℏ ↦ ![q_loc x ℏ, p_loc x ℏ]
  let qp_tilde : ℕ → ℂ → Fin 2 → ℂ := fun k x ↦ ![q_tilde k x, p_tilde k x]
  have hqp_diff : DifferentiableOn ℂ (Function.uncurry qp_loc) (U₀ ×ˢ borelDisc 0 r₁) :=
    differentiableOn_pi.mpr fun i ↦ by fin_cases i <;> [exact hq_diff_r1; exact hp_diff_r1]
  have hqp_gev : HasUniformGevrey1Param U₀ (borelDisc 0 r₁) qp_loc qp_tilde :=
    hasUniformGevrey1Param_pi.mpr fun i ↦ by fin_cases i <;> [exact hq_loc_gev; exact hp_loc_gev]
  let F_an_PI : ℂ × ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ := fun p ↦ painleveISystem 0 (p.1, p.2.2)
  have hF_an_diff : DifferentiableOn ℂ F_an_PI (U₀ ×ˢ borelDisc 0 r₁ ×ˢ Set.univ) := by
    let S3 : Set (ℂ × ℂ × (Fin 2 → ℂ)) := U₀ ×ˢ borelDisc 0 r₁ ×ˢ Set.univ
    have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2) S3 :=
      (differentiable_snd.comp differentiable_snd).differentiableOn
    exact differentiableOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (differentiableOn_pi.mp hy) 1
      · exact ((((differentiableOn_pi.mp hy) 0).pow 2).const_mul 6).add differentiableOn_fst
  have hF_ser_diff : ∀ k, DifferentiableOn ℂ (painleveISystem k) (U₀ ×ˢ Set.univ) := fun k ↦ by
    cases k with
    | zero =>
      refine differentiableOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact (differentiableOn_pi.mp (differentiableOn_snd (s := U₀ ×ˢ Set.univ))) 1
        · exact ((((differentiableOn_pi.mp (differentiableOn_snd (s := U₀ ×ˢ Set.univ))) 0).pow
            2).const_mul 6).add differentiableOn_fst
    | succ _ => exact differentiableOn_const 0
  have hF_gev : ∀ x ∈ U₀, ∀ y₀ ∈ (Set.univ : Set (Fin 2 → ℂ)),
      ∃ δ_y > 0, Metric.ball y₀ δ_y ⊆ Set.univ ∧ ∀ n : ℕ, ∃ C_F M_F : ℝ, 0 < C_F ∧ 0 < M_F ∧
        ∀ y ∈ Metric.ball y₀ δ_y, ∀ h ∈ borelDisc 0 r₁,
          ‖F_an_PI (x, h, y) - ∑ k ∈ Finset.range n, h ^ k • painleveISystem k (x, y)‖ ≤
            C_F * M_F ^ n * (n.factorial : ℝ) * ‖h‖ ^ n := by
    intro x _ y₀ _
    let C_F : ℝ := 6 * (‖y₀‖ + 1) ^ 2 + ‖x‖ + (‖y₀‖ + 1) + 1
    refine ⟨1, one_pos, subset_univ _, fun n ↦ ⟨C_F, 1, by positivity, one_pos, fun y hy h _ ↦ ?_⟩⟩
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, pow_zero]
      have hy_lt : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_bd : ‖y‖ ≤ ‖y₀‖ + 1 := by have := norm_sub_norm_le y y₀; linarith
      have hy0 : ‖y 0‖ ≤ ‖y₀‖ + 1 := (norm_le_pi_norm y 0).trans hy_bd
      have hy1 : ‖y 1‖ ≤ ‖y₀‖ + 1 := (norm_le_pi_norm y 1).trans hy_bd
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      · exact hy1.trans (by dsimp [C_F]; nlinarith [sq_nonneg (‖y₀‖ + 1), norm_nonneg x])
      · calc ‖6 * y 0 ^ 2 + x‖ ≤ ‖6 * y 0 ^ 2‖ + ‖x‖ := norm_add_le _ _
          _ = 6 * ‖y 0‖ ^ 2 + ‖x‖ := by rw [norm_mul, Complex.norm_ofNat, norm_pow]
          _ ≤ 6 * (‖y₀‖ + 1) ^ 2 + ‖x‖ := by gcongr
          _ ≤ C_F := by dsimp [C_F]; linarith [norm_nonneg y₀]
    | succ m =>
      have hsum : ∑ k ∈ Finset.range (m + 1), h ^ k • painleveISystem k (x, y) =
          F_an_PI (x, h, y) := by
        rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
          rw [painleveISystem_succ, smul_zero]), zero_add, pow_zero, one_smul]
      rw [hsum, sub_self, norm_zero]; positivity
  have hqp_pde : ∀ x ∈ U₀, ∀ h ∈ borelDisc 0 r₁,
      h • deriv (fun u ↦ qp_loc u h) x = F_an_PI (x, h, qp_loc x h) := by
    intro x hx h hh
    have hq_at : DifferentiableAt ℂ (fun u ↦ q_loc u h) x :=
      (hq_diff_r1.differentiableAt ((hU₀_open.prod (isOpen_borelDisc 0 r₁)).mem_nhds
        ⟨hx, hh⟩)).comp x (differentiableAt_id.prodMk (differentiableAt_const h))
    have hp_at : DifferentiableAt ℂ (fun u ↦ p_loc u h) x :=
      (hp_diff_r1.differentiableAt ((hU₀_open.prod (isOpen_borelDisc 0 r₁)).mem_nhds
        ⟨hx, hh⟩)).comp x (differentiableAt_id.prodMk (differentiableAt_const h))
    have hqp_at : HasDerivAt (fun u ↦ qp_loc u h)
        ![deriv (fun u ↦ q_loc u h) x, deriv (fun u ↦ p_loc u h) x] x :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hq_at.hasDerivAt; exact hp_at.hasDerivAt]
    rw [hqp_at.deriv]
    ext i; fin_cases i <;> [simpa [qp_loc, F_an_PI] using hode_q x hx h hh;
      simpa [qp_loc, F_an_PI] using hode_p x hx h hh]
  have hformal_q := isPainleveIFormalSolution_of_isFormalSolution
    (isFormalSolution_of_ODE_PDE hU₀_open isOpen_univ hr₁ hF_an_diff hF_ser_diff hF_gev hqp_diff
      hqp_gev (fun _ _ ↦ trivial) hqp_pde)
  have hq_eq_hat : ∀ n, Set.EqOn (q_tilde n) (piQHat s n) U₀ :=
    piQHat_unique s hU₀_open hU₀_slit hformal_q fun x _ ↦ by simp [q_tilde]
  have hq_gev_hat : HasUniformGevrey1Param U₀ (borelDisc 0 r₁) q_loc (piQHat s) := by
    obtain ⟨C, hC, M, hM, hb⟩ := hasUniformGevrey1Param_iff.mp hq_loc_gev
    refine hasUniformGevrey1Param_iff.mpr ⟨C, hC, M, hM, fun n x hx ℏ hh ↦ ?_⟩
    have hsum_eq : ∑ k ∈ Finset.range n, ℏ ^ k • piQHat s k x =
        ∑ k ∈ Finset.range n, ℏ ^ k • q_tilde k x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hq_eq_hat k hx]
    rw [hsum_eq]
    exact hb n x hx ℏ hh
  have heq_res : ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r_half,
      q_loc x ℏ = borelResummation U₀ (piQHat s) x ℏ := fun x hx ℏ hh ↦ by
    rw [borelResummation_eq_dir]
    exact eq_borelResummationDir_of_hasUniformGevrey1Param hU₀_open hr₁ hq_diff_r1 hq_gev_hat x hx
      ℏ hh
  let q_res := borelResummation U₀ (piQHat s)
  have hq_res_pde : ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r_half,
      ℏ ^ 2 * deriv (deriv (fun u ↦ q_res u ℏ)) x = 6 * q_res x ℏ ^ 2 + x := by
    intro x hx ℏ hh
    have hev2 : deriv (fun u ↦ q_res u ℏ) =ᶠ[𝓝 x] deriv (fun u ↦ q_loc u ℏ) := by
      filter_upwards [hU₀_open.mem_nhds hx] with u hu
      exact Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (hU₀_open.mem_nhds hu) fun v hv ↦ (heq_res v hv ℏ hh).symm)
    dsimp only [q_res]
    rw [hev2.deriv_eq, ← heq_res x hx ℏ hh]
    exact hpde2_r1 x hx ℏ (hdisc_sub_r1 hh)
  refine ⟨isUniformlyBorelSummable_iff.mpr
      (isUniformlyBorelSummableDir_of_hasUniformGevrey1Param hU₀_open hr₁ hq_diff_r1 hq_gev_hat),
    r_half, hr_half, (hq_diff_r1.mono (prod_mono Subset.rfl hdisc_sub_r1)).congr fun p hp ↦
      (heq_res p.1 hp.1 p.2 hp.2).symm, hq_res_pde, ?_⟩
  obtain ⟨C, hC, M, hM, hb⟩ := hasUniformGevrey1Param_iff.mp hq_gev_hat
  exact hasUniformGevrey1Param_iff.mpr ⟨C, hC, M, hM, fun n x hx ℏ hh ↦ by
    rw [← heq_res x hx ℏ hh]; exact hb n x hx ℏ (hdisc_sub_r1 hh)⟩

theorem piQHat_isLocallyUniformlyBorelSummable (s : Bool) :
    IsLocallyUniformlyBorelSummable (stokesSector s) (piQHat s) := by
  rw [isLocallyUniformlyBorelSummable_iff, isLocallyUniformlyBorelSummableDir_iff]
  exact fun _ hU₀_open hU₀_cpt hU₀_sub ↦
    isUniformlyBorelSummable_iff.mp
      (painleveI_relCompact_resummation s hU₀_open hU₀_cpt hU₀_sub).1

/-- **Proposition 3** (, `project.tex:1143-1149`):
For each sign `s ∈ {true, false}` (`±`):
1. `piQHat s` is the unique formal perturbative solution of `ℏ^2 ∂_x^2 q = 6 q^2 + x` on
   `stokesSector s` with leading-order term `piQ s`;
2. `piQHat s` is locally uniformly Borel summable on `stokesSector s`;
3. On every relatively compact open `U₀ ⋐ stokesSector s`, there exists `r₀ > 0` such that
   `q_± = borelResummation U₀ (piQHat s)` is holomorphic on `U₀ ×ˢ borelDisc 0 r₀`, solves
   `ℏ^2 ∂_x^2 q = 6 q^2 + x` there, admits `piQHat s` as uniform Gevrey-1 expansion, and is the
   unique holomorphic function on `U₀ ×ˢ borelDisc 0 r₀` admitting `piQHat s` as uniform
   Gevrey-1 asymptotic expansion;
4. Solutions for two choices `U₀, U₀' ⋐ stokesSector s` agree on `(U₀ ∩ U₀') ×ˢ borelDisc 0
   (min r₀ r₀')`. -/
theorem painleveI_exact_existence_and_uniqueness (s : Bool) :
    (IsPainleveIFormalSolution (stokesSector s) (piQHat s) ∧
      (∀ x ∈ stokesSector s, piQHat s 0 x = piQ s x) ∧
      (∀ q_hat : ℕ → ℂ → ℂ, IsPainleveIFormalSolution (stokesSector s) q_hat →
        (∀ x ∈ stokesSector s, q_hat 0 x = piQ s x) →
        ∀ n, Set.EqOn (q_hat n) (piQHat s n) (stokesSector s))) ∧
    IsLocallyUniformlyBorelSummable (stokesSector s) (piQHat s) ∧
    (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ stokesSector s →
      IsUniformlyBorelSummable U₀ (piQHat s) ∧
      ∃ r₀ > (0 : ℝ),
        let q := borelResummation U₀ (piQHat s)
        DifferentiableOn ℂ (Function.uncurry q) (U₀ ×ˢ borelDisc 0 r₀) ∧
        (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀,
          ℏ ^ 2 * deriv (deriv (fun u ↦ q u ℏ)) x = 6 * q x ℏ ^ 2 + x) ∧
        HasUniformGevrey1Param U₀ (borelDisc 0 r₀) q (piQHat s) ∧
        (∀ q' : ℂ → ℂ → ℂ,
          DifferentiableOn ℂ (Function.uncurry q') (U₀ ×ˢ borelDisc 0 r₀) →
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) q' (piQHat s) →
          ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, q' x ℏ = q x ℏ)) ∧
    (∀ U₀ U₀' : Set ℂ, ∀ r₀ r₀' : ℝ, 0 < r₀ → 0 < r₀' →
      DifferentiableOn ℂ (Function.uncurry (borelResummation U₀ (piQHat s)))
        (U₀ ×ˢ borelDisc 0 r₀) →
      DifferentiableOn ℂ (Function.uncurry (borelResummation U₀' (piQHat s)))
        (U₀' ×ˢ borelDisc 0 r₀') →
      HasUniformGevrey1Param U₀ (borelDisc 0 r₀) (borelResummation U₀ (piQHat s)) (piQHat s) →
      HasUniformGevrey1Param U₀' (borelDisc 0 r₀') (borelResummation U₀' (piQHat s)) (piQHat s) →
      ∀ x ∈ U₀ ∩ U₀', ∀ ℏ ∈ borelDisc 0 (min r₀ r₀'),
        borelResummation U₀ (piQHat s) x ℏ = borelResummation U₀' (piQHat s) x ℏ) := by
  have hsol : IsPainleveIFormalSolution (stokesSector s) (piQHat s) := by
    have h0 := isPainleveIFormalSolution_piQHat s
    exact ⟨isOpen_stokesSector s, fun n ↦ (h0.2.1 n).mono (stokesSector_subset_slitPlane s),
      fun x hx ↦ h0.2.2 x (stokesSector_subset_slitPlane s hx)⟩
  refine ⟨⟨hsol, fun _ _ ↦ by simp, fun q_hat hq hq0 ↦
      piQHat_unique s (isOpen_stokesSector s) (stokesSector_subset_slitPlane s) hq hq0⟩,
    piQHat_isLocallyUniformlyBorelSummable s, fun U₀ hU₀_open hU₀_cpt hU₀_sub ↦ ?_,
    fun U₀ U₀' r₀ r₀' hr₀ hr₀' hd hd' hg hg' x hx ℏ hh ↦ ?_⟩
  · obtain ⟨hsumm, r₀, hr₀, hq_diff, hq_pde, hq_gev⟩ :=
      painleveI_relCompact_resummation s hU₀_open hU₀_cpt hU₀_sub
    exact ⟨hsumm, r₀, hr₀, hq_diff, hq_pde, hq_gev, fun q' hq'_diff hq'_gev x hx ℏ hh ↦
      nevanlinna_uniqueness_param_prod hr₀ hq'_diff hq_diff hq'_gev hq_gev x hx ℏ hh⟩
  · have hr_min : 0 < min r₀ r₀' := lt_min hr₀ hr₀'
    exact nevanlinna_uniqueness_param_prod hr_min
      (hd.mono (prod_mono Set.inter_subset_left (borelDisc_mono hr_min (min_le_left _ _))))
      (hd'.mono (prod_mono Set.inter_subset_right (borelDisc_mono hr_min (min_le_right _ _))))
      (hg.mono Set.inter_subset_left (borelDisc_mono hr_min (min_le_left _ _)))
      (hg'.mono Set.inter_subset_right (borelDisc_mono hr_min (min_le_right _ _))) x hx ℏ hh

end Proposition3

section NonVacuityWitness

/-- Concrete non-vacuity witness for Proposition 3: `U₀ = Metric.ball 1 (1 / 2)` is nonempty and
relatively compact inside both Stokes sectors `U_+ ∩ U_-`, so `piQHat s` is uniformly Borel
summable on `U₀` for both signs `s ∈ {true, false}` with `piQHat s 2 1 = -(1 / 48)`. -/
theorem painleveI_unitBall_nonvacuity (s : Bool) :
    let U₀ : Set ℂ := Metric.ball (1 : ℂ) (1 / 2)
    U₀.Nonempty ∧ IsOpen U₀ ∧ IsCompact (closure U₀) ∧ closure U₀ ⊆ stokesSector s ∧
      IsUniformlyBorelSummable U₀ (piQHat s) ∧
      piQHat s 2 1 = -(1 / 48 : ℂ) ∧
      (∃ r₀ > (0 : ℝ),
        let q := borelResummation U₀ (piQHat s)
        DifferentiableOn ℂ (Function.uncurry q) (U₀ ×ˢ borelDisc 0 r₀) ∧
        ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀,
          ℏ ^ 2 * deriv (deriv (fun u ↦ q u ℏ)) x = 6 * q x ℏ ^ 2 + x) := by
  intro U₀
  have hcl_eq : closure U₀ = Metric.closedBall (1 : ℂ) (1 / 2) :=
    closure_ball (1 : ℂ) (by norm_num)
  have hsub : closure U₀ ⊆ stokesSector s := by
    intro x hx
    rw [hcl_eq, Metric.mem_closedBall, dist_eq_norm] at hx
    have hre_sub : 1 - x.re ≤ ‖x - 1‖ := by
      have h1 : (1 - x).re ≤ ‖1 - x‖ := Complex.re_le_norm (1 - x)
      rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at h1; exact h1
    have hx_re : (1 / 2 : ℝ) ≤ x.re := by linarith
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hx_re; linarith
    have hx_norm_gt : (1 / 2 : ℝ) ≤ ‖x‖ := hx_re.trans (Complex.re_le_norm x)
    have him_sq : 4 * x.im ^ 2 ≤ ‖x‖ ^ 2 := by
      have hns := Complex.normSq_apply (x - 1)
      rw [Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero] at hns
      have hdisk : (x.re - 1) ^ 2 + x.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2]
      have hnorm_sq : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      nlinarith [sq_nonneg (2 * x.re - 3 / 2)]
    have harg_bd : |x.arg| < Real.pi / 5 := by
      have harcsin : x.arg = Real.arcsin (x.im / ‖x‖) := Complex.arg_of_re_nonneg (by linarith)
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx_norm_gt
      have hdiv_le : |x.im / ‖x‖| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos,
          ← sq_le_sq₀ (by positivity) (by positivity)]
        nlinarith [sq_abs x.im]
      have hsin_lt : (1 / 2 : ℝ) < Real.sin (Real.pi / 5) := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rcases abs_lt.mp (hdiv_le.trans_lt hsin_lt) with ⟨hlo, hhi⟩
      rw [harcsin, abs_lt]
      have hdiv_abs1 : |x.im / ‖x‖| ≤ 1 := hdiv_le.trans (by norm_num)
      have hdiv_le1 : -1 ≤ x.im / ‖x‖ ∧ x.im / ‖x‖ ≤ 1 := abs_le.mp hdiv_abs1
      refine ⟨?_, ?_⟩
      · rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ -(Real.pi / 5))
          (by linarith [Real.pi_pos] : -(Real.pi / 5) ≤ Real.pi / 2), Real.sin_neg]
        exact Real.arcsin_lt_arcsin (by linarith [Real.sin_le_one (Real.pi / 5)]) hlo hdiv_le1.2
      · rw [← Real.arcsin_sin (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos] : Real.pi / 5 ≤ Real.pi / 2)]
        exact Real.arcsin_lt_arcsin hdiv_le1.1 hhi (Real.sin_le_one (Real.pi / 5))
    cases s <;> refine ⟨hx0, ?_, ?_⟩ <;>
      linarith [(abs_lt.mp harg_bd).1, (abs_lt.mp harg_bd).2, Real.pi_pos]
  obtain ⟨hsumm, r₀, hr₀, hq_diff, hq_pde, _⟩ :=
    (painleveI_exact_existence_and_uniqueness s).2.2.1 U₀ Metric.isOpen_ball
      (hcl_eq ▸ isCompact_closedBall 1 (1 / 2)) hsub
  exact ⟨⟨1, Metric.mem_ball_self (by norm_num)⟩, Metric.isOpen_ball,
    hcl_eq ▸ isCompact_closedBall 1 (1 / 2), hsub, hsumm,
    by simpa using piQHat_two s (by simp : (1 : ℂ) ∈ Complex.slitPlane), r₀, hr₀, hq_diff, hq_pde⟩

end NonVacuityWitness

end Papers.arxiv_2201_04526
