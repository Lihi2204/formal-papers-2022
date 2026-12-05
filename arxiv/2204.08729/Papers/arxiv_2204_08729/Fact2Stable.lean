module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Fact2Kernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fact 2(i): Linearized Exponential Stability for Nonlinear Delay Systems

Formal proof of the stable branch of Fact 2 (`\label{eq:characteristic_equation_general_linearized}`
part (i), L149) of Kapica and Zawiski, *Conditions for asymptotic stability of first order scalar
differential-difference equation with complex coefficients*, `arXiv:2204.08729` (2022-10-24).

## Main declarations

* `duhamel_variation_of_constants`: Duhamel variation-of-constants representation for solutions of
  $x'(t) = f(x(t), x(t - \tau))$ in terms of the retarded fundamental matrix `fundMat A B τ` and
  nonlinear remainder `nonlinearRemainder f x₀`.
* `fact2_exponentiallyStable`: if $x_0$ is an equilibrium of a $C^1$ delay system and all roots of
  `characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ` lie in `cMinus`, then
  `IsExponentiallyStable f τ x₀` holds.
* `fact2_exponentiallyStable_nonvacuous`: non-vacuity witness on a nonlinear scalar DDE.

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - `\label{eq:characteristic_equation_general_linearized}` part (i) (L142-150):
    `duhamel_variation_of_constants`, `fact2_exponentiallyStable`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2204_08729

/-! ### 1. Matrix Action Continuity, Integrability, and Norm Bounds -/

section Helpers

private lemma toEuclideanLin_apply_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanLin X v i = ∑ j : Fin n, X i j * v j := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rfl

private lemma toEuclideanLin_mul_apply {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (X * Y) v = Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rfl

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  simp [Matrix.toEuclideanLin]

private lemma continuousOn_matrix_entry {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) (i j : Fin n) :
    ContinuousOn (fun u ↦ M u i j) s :=
  continuousOn_pi.mp (continuousOn_pi.mp hM i) j

private lemma continuousOn_matrix_mul_const {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} (hM : ContinuousOn M s) (B : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn (fun u ↦ M u * B) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuousOn_matrix_entry hM i k).mul continuousOn_const

private lemma continuousOn_toEuclideanLin_comp {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun u ↦ Matrix.toEuclideanLin (M u) (v u)) s := by
  let coords : ℝ → Fin n → ℝ := fun u i ↦ ∑ j : Fin n, M u i j * v u j
  have hcoords : ContinuousOn coords s := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hvj : ContinuousOn (fun u ↦ v u j) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hv
    exact (continuousOn_matrix_entry hM i j).mul hvj
  have hcomp : (fun u ↦ Matrix.toEuclideanLin (M u) (v u)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ coords := by
    funext u
    ext i
    exact toEuclideanLin_apply_entry (M u) (v u) i
  rw [hcomp]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn hcoords

private lemma intervalIntegrable_toEuclideanLin_comp {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {h : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hM : ContinuousOn M (uIcc a b)) (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun u ↦ Matrix.toEuclideanLin (M u) (h u)) volume a b := by
  have heq : (fun u ↦ Matrix.toEuclideanLin (M u) (h u)) =
      ∑ i : Fin n, ∑ j : Fin n,
        fun u : ℝ ↦ (M u i j * h u j) • EuclideanSpace.single i (1 : ℝ) := by
    funext u
    ext k
    simp only [toEuclideanLin_apply_entry, Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply,
      smul_eq_mul]
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
        (M u i j * (h u).ofLp j) * (EuclideanSpace.single i (1 : ℝ)).ofLp k) =
        ∑ i : Fin n, (∑ j : Fin n, M u i j * (h u).ofLp j) *
          (EuclideanSpace.single i (1 : ℝ)).ofLp k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    simp
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hhj : IntervalIntegrable (fun u ↦ h u j) volume a b :=
    intervalIntegrable_iff.2 <| (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hh.def'
  have hMij : ContinuousOn (fun u ↦ M u i j) (uIcc a b) :=
    continuousOn_matrix_entry hM i j
  exact (hhj.continuousOn_mul hMij).smul_continuousOn continuousOn_const

private lemma norm_toEuclideanLin_le_sum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin X v‖ ≤
      (n : ℝ) ^ 2 * (∑ a : Fin n, ∑ b : Fin n, |X a b|) * ‖v‖ := by
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, |X a b|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcoord : ∀ i : Fin n, ‖Matrix.toEuclideanLin X v i‖ ≤ (n : ℝ) * S * ‖v‖ := by
    intro i
    rw [toEuclideanLin_apply_entry, Real.norm_eq_abs]
    calc |∑ j : Fin n, X i j * v j|
        ≤ ∑ j : Fin n, |X i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |X i j| * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, S * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hXij : |X i j| ≤ S :=
            (Finset.single_le_sum (fun b _ ↦ abs_nonneg (X i b)) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (fun a _ ↦
                Finset.sum_nonneg fun b _ ↦ abs_nonneg (X a b)) (Finset.mem_univ i))
          exact mul_le_mul hXij (PiLp.norm_apply_le v j) (norm_nonneg _) hS
      _ = (n : ℝ) * S * ‖v‖ := by simp [mul_assoc]
  have hn : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    rcases n with _ | n
    · norm_num
    · exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ((by ring : (n : ℝ) * ((n : ℝ) * S * ‖v‖) ^ 2 =
      (n : ℝ) ^ 3 * (S ^ 2 * ‖v‖ ^ 2)).trans_le
    (mul_le_mul_of_nonneg_right hn (by positivity))).trans_eq (by ring)

end Helpers

/-! ### 2. Duhamel Variation-of-Constants Formula -/

section Duhamel

private lemma duhamel_integrand_deriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix (jacobianFst f x₀))
      (toComplexMatrix (jacobianSnd f x₀)) τ s = 0 → s.re < 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsDDESolution f τ x)
    {t s : ℝ} (hs_pos : 0 < s) (hs_lt : s < t) (hs_ne : s ≠ t - τ) :
    let A := jacobianFst f x₀
    let B := jacobianSnd f x₀
    let g := nonlinearRemainder f x₀
    let y : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x r - x₀
    HasDerivAt (fun r ↦ Matrix.toEuclideanLin (fundMat A B τ (t - r)) (y r))
      (Matrix.toEuclideanLin (fundMat A B τ (t - s) * B) (y (s - τ)) -
        Matrix.toEuclideanLin (fundMat A B τ (t - τ - s) * B) (y s) +
        Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ)))) s := by
  intro A B g y
  rw [isDDESolution_iff] at hx
  have hts_pos : 0 < t - s := sub_pos.mpr hs_lt
  have hts_ne : t - s ≠ τ := fun h ↦ hs_ne (by linarith)
  have hy_deriv : HasDerivAt y (f (x s) (x (s - τ))) s :=
    ((hx.2 s hs_pos.le).hasDerivAt (Ici_mem_nhds hs_pos)).sub_const x₀
  have hf_decomp : f (x s) (x (s - τ)) =
      Matrix.toEuclideanLin A (y s) + Matrix.toEuclideanLin B (y (s - τ)) +
        g (y s) (y (s - τ)) := by
    have hrem : g (y s) (y (s - τ)) = f (x s) (x (s - τ)) -
        Matrix.toEuclideanLin A (y s) - Matrix.toEuclideanLin B (y (s - τ)) := by
      simp only [g, y, nonlinearRemainder_apply, add_sub_cancel, A, B]
    rw [hrem]
    abel
  have hcoord : ∀ i : Fin n, HasDerivAt
      (fun r ↦ Matrix.toEuclideanLin (fundMat A B τ (t - r)) (y r) i)
      ((Matrix.toEuclideanLin (fundMat A B τ (t - s) * B) (y (s - τ)) -
        Matrix.toEuclideanLin (fundMat A B τ (t - τ - s) * B) (y s) +
        Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ)))) i) s := by
    intro i
    have hterm : ∀ j : Fin n, HasDerivAt
        (fun r ↦ fundMat A B τ (t - r) i j * y r j)
        (-((fundMat A B τ (t - s) * A + fundMat A B τ (t - s - τ) * B) i j) * y s j +
          fundMat A B τ (t - s) i j * f (x s) (x (s - τ)) j) s := by
      intro j
      have hM_u := hasDerivAt_fundMat A B hτ hroots hts_pos hts_ne i j
      have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
      have hM_r : HasDerivAt (fun r ↦ fundMat A B τ (t - r) i j)
          (-((fundMat A B τ (t - s) * A + fundMat A B τ (t - s - τ) * B) i j)) s :=
        ((hM_u.comp s hsub).congr_deriv (by ring))
      have hyj : HasDerivAt (fun r ↦ y r j) (f (x s) (x (s - τ)) j) s :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hy_deriv
      exact hM_r.mul hyj
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    have hfn : (fun r ↦ Matrix.toEuclideanLin (fundMat A B τ (t - r)) (y r) i) =
        fun r ↦ ∑ j : Fin n, fundMat A B τ (t - r) i j * y r j := by
      funext r
      exact toEuclideanLin_apply_entry (fundMat A B τ (t - r)) (y r) i
    rw [hfn]
    refine hsum.congr_deriv ?_
    simp only [hf_decomp, PiLp.add_apply, Finset.sum_add_distrib, neg_mul,
      Matrix.add_apply, add_mul, toEuclideanLin_mul_apply]
    have hA_eq : ∑ j : Fin n, (fundMat A B τ (t - s) * A) i j * y s j =
        ∑ j : Fin n, fundMat A B τ (t - s) i j * Matrix.toEuclideanLin A (y s) j := by
      rw [← toEuclideanLin_apply_entry (fundMat A B τ (t - s) * A) (y s) i,
        toEuclideanLin_mul_apply, toEuclideanLin_apply_entry]
    have hB1_eq : ∑ j : Fin n, (fundMat A B τ (t - s) * B) i j * y (s - τ) j =
        ∑ j : Fin n, fundMat A B τ (t - s) i j * Matrix.toEuclideanLin B (y (s - τ)) j := by
      rw [← toEuclideanLin_apply_entry (fundMat A B τ (t - s) * B) (y (s - τ)) i,
        toEuclideanLin_mul_apply, toEuclideanLin_apply_entry]
    have hB2_eq : ∑ j : Fin n, (fundMat A B τ (t - s - τ) * B) i j * y s j =
        Matrix.toEuclideanLin (fundMat A B τ (t - τ - s) * B) (y s) i := by
      rw [← toEuclideanLin_apply_entry (fundMat A B τ (t - s - τ) * B) (y s) i,
        show t - s - τ = t - τ - s by ring]
    have hg_eq : ∑ j : Fin n, fundMat A B τ (t - s) i j * g (y s) (y (s - τ)) j =
        Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ))) i :=
      (toEuclideanLin_apply_entry (fundMat A B τ (t - s)) (g (y s) (y (s - τ))) i).symm
    have hB_lin : ∑ j : Fin n, (fundMat A B τ (t - s) * B) i j * y (s - τ) j =
        Matrix.toEuclideanLin (fundMat A B τ (t - s) * B) (y (s - τ)) i :=
      (toEuclideanLin_apply_entry (fundMat A B τ (t - s) * B) (y (s - τ)) i).symm
    simp only [mul_add, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hA_eq, ← hB1_eq, hB_lin, hB2_eq, hg_eq]
    simp only [toEuclideanLin_mul_apply, PiLp.sub_apply]
    ring
  have hpi := hasDerivAt_pi.mpr hcoord
  have hcomp :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi
  convert hcomp using 1
  · funext r
    ext i
    rfl
  · ext i
    rfl

private lemma intervalIntegrable_fundMat_delayed_B {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (hy_cont : ContinuousOn y (Ici (-τ)))
    {t : ℝ} (ht : 0 ≤ t) :
    let H : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)
    IntervalIntegrable H volume (-τ) 0 ∧
      IntervalIntegrable H volume 0 t ∧
      (∫ u in (-τ)..(t - τ), H u) - (∫ u in (0 : ℝ)..t, H u) = ∫ u in (-τ)..0, H u := by
  intro H
  have hM_cont := continuousOn_fundMat_Ici A B hτ hroots
  have hH_cont_on : ∀ a b : ℝ, -τ ≤ a → a ≤ b → b ≤ t - τ →
      ContinuousOn H (Icc a b) := by
    intro a b ha _ hb
    have hMB : ContinuousOn (fun u ↦ fundMat A B τ (t - τ - u) * B) (Icc a b) := by
      have hM_comp : ContinuousOn (fun u ↦ fundMat A B τ (t - τ - u)) (Icc a b) :=
        hM_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun u hu ↦ show 0 ≤ t - τ - u by linarith [hu.2]
      exact continuousOn_matrix_mul_const hM_comp B
    have hy_sub : ContinuousOn y (Icc a b) :=
      hy_cont.mono fun u hu ↦ show -τ ≤ u by linarith [hu.1]
    exact continuousOn_toEuclideanLin_comp hMB hy_sub
  have hH_zero_above : ∀ a b : ℝ, t - τ ≤ a → a ≤ b →
      (∀ u ∈ Ioc a b, H u = 0) ∧ IntervalIntegrable H volume a b ∧ ∫ u in a..b, H u = 0 := by
    intro a b ha hab
    have hz : ∀ u ∈ Ioc a b, H u = 0 := by
      intro u hu
      have hneg : t - τ - u < 0 := by linarith [hu.1]
      simp [H, fundMat_of_neg A B τ hneg]
    have hint : IntervalIntegrable H volume a b := by
      refine (intervalIntegrable_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun u hu ↦ ?_
      rw [uIoc_of_le hab] at hu
      exact (hz u hu).symm
    have hval : ∫ u in a..b, H u = 0 := by
      rw [intervalIntegral.integral_of_le hab, setIntegral_eq_zero_of_forall_eq_zero hz]
    exact ⟨hz, hint, hval⟩
  by_cases hτt : t ≤ τ
  · have hmτ_le : -τ ≤ t - τ := by linarith
    have htτ_le0 : t - τ ≤ 0 := by linarith
    have h1 : IntervalIntegrable (fun u ↦ H u) volume (-τ) (t - τ) :=
      (hH_cont_on (-τ) (t - τ) le_rfl hmτ_le le_rfl).intervalIntegrable_of_Icc hmτ_le
    obtain ⟨_, h2, hz2⟩ := hH_zero_above (t - τ) 0 le_rfl htτ_le0
    obtain ⟨_, h3, hz3⟩ := hH_zero_above 0 t htτ_le0 ht
    have hmτ0 : IntervalIntegrable (fun u ↦ H u) volume (-τ) 0 := h1.trans h2
    refine ⟨hmτ0, h3, ?_⟩
    have hadj : (∫ u in (-τ)..(t - τ), H u) + (∫ u in (t - τ)..0, H u) =
        ∫ u in (-τ)..0, H u :=
      intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [hz2, add_zero] at hadj
    rw [hadj, hz3, sub_zero]
  · push Not at hτt
    have htτ_pos : 0 < t - τ := sub_pos.mpr hτt
    have hmτ0 : IntervalIntegrable (fun u ↦ H u) volume (-τ) 0 :=
      (hH_cont_on (-τ) 0 le_rfl (by linarith) htτ_pos.le).intervalIntegrable_of_Icc (by linarith)
    have h0tτ : IntervalIntegrable (fun u ↦ H u) volume 0 (t - τ) :=
      (hH_cont_on 0 (t - τ) (by linarith) htτ_pos.le le_rfl).intervalIntegrable_of_Icc
        htτ_pos.le
    obtain ⟨_, htτt, hztτt⟩ := hH_zero_above (t - τ) t le_rfl (sub_le_self t hτ.le)
    have h0t : IntervalIntegrable (fun u ↦ H u) volume 0 t := h0tτ.trans htτt
    refine ⟨hmτ0, h0t, ?_⟩
    have hadj1 : (∫ u in (-τ)..0, H u) + (∫ u in (0 : ℝ)..(t - τ), H u) =
        ∫ u in (-τ)..(t - τ), H u :=
      intervalIntegral.integral_add_adjacent_intervals hmτ0 h0tτ
    have hadj2 : (∫ u in (0 : ℝ)..(t - τ), H u) + (∫ u in (t - τ)..t, H u) =
        ∫ u in (0 : ℝ)..t, H u :=
      intervalIntegral.integral_add_adjacent_intervals h0tτ htτt
    rw [hztτt, add_zero] at hadj2
    rw [← hadj1, ← hadj2]
    abel

/-- **Duhamel variation-of-constants formula** for a global retarded DDE solution `IsDDESolution`
in the stable spectral regime: expresses `y t = x t - x₀` (`t ≥ 0`) via the fundamental matrix
`fundMat A B τ`, the initial history on `[-τ, 0]`, and the nonlinear remainder
`g (y s) (y (s - τ))`. -/
theorem duhamel_variation_of_constants {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 0 < τ)
    (hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 → s ∈ cMinus)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsDDESolution f τ x)
    {t : ℝ} (ht : 0 ≤ t)
    (hg_int : IntervalIntegrable
      (fun s ↦ nonlinearRemainder f x₀ (x s - x₀) (x (s - τ) - x₀)) volume 0 t) :
    let A := jacobianFst f x₀
    let B := jacobianSnd f x₀
    let g := nonlinearRemainder f x₀
    let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x s - x₀
    y t = Matrix.toEuclideanLin (fundMat A B τ t) (y 0) +
      (∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)) +
      ∫ s in (0 : ℝ)..t, Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ))) := by
  intro A B g y
  have hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0 := by
    intro s hs
    rw [← jacobianFstC_def, ← jacobianSndC_def] at hs
    exact (mem_cMinus_iff s).mp (hspec s hs)
  have hx' := hx
  rw [isDDESolution_iff] at hx'
  have hy_cont : ContinuousOn y (Ici (-τ)) := hx'.1.sub continuousOn_const
  have hM_cont := continuousOn_fundMat_Ici A B hτ hroots
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hM0 : fundMat A B τ 0 = 1 := fundMat_zero A B hτ hroots
    have hhist0 :
        (∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (0 - τ - u) * B) (y u)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hneg : 0 - τ - u < 0 := by linarith [hu.1]
      rw [toEuclideanLin_mul_apply, fundMat_of_neg A B τ hneg]
      simp
    rw [hM0, toEuclideanLin_one_apply, hhist0, intervalIntegral.integral_same, add_zero, add_zero]
  · let Φ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ Matrix.toEuclideanLin (fundMat A B τ (t - s)) (y s)
    let termA : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ Matrix.toEuclideanLin (fundMat A B τ (t - s) * B) (y (s - τ))
    let termB : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ Matrix.toEuclideanLin (fundMat A B τ (t - τ - s) * B) (y s)
    let termC : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ)))
    let Φ' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ termA s - termB s + termC s
    have hM_sub_cont : ContinuousOn (fun s ↦ fundMat A B τ (t - s)) (Icc 0 t) :=
      hM_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ show 0 ≤ t - s by linarith [hs.2]
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
      continuousOn_toEuclideanLin_comp hM_sub_cont
        (hy_cont.mono fun s hs ↦ show -τ ≤ s by linarith [hs.1])
    have hA_cont : ContinuousOn termA (Icc 0 t) := by
      have hMB : ContinuousOn (fun s ↦ fundMat A B τ (t - s) * B) (Icc 0 t) :=
        continuousOn_matrix_mul_const hM_sub_cont B
      have hy_del : ContinuousOn (fun s ↦ y (s - τ)) (Icc 0 t) :=
        hy_cont.comp (continuous_id.sub continuous_const).continuousOn
          fun s hs ↦ show -τ ≤ s - τ by linarith [hs.1]
      exact continuousOn_toEuclideanLin_comp hMB hy_del
    have hA_int : IntervalIntegrable termA volume 0 t :=
      hA_cont.intervalIntegrable_of_Icc ht
    obtain ⟨_, hB_int, hAB_eq⟩ :=
      intervalIntegrable_fundMat_delayed_B A B hτ hroots y hy_cont ht
    have hC_int : IntervalIntegrable termC volume 0 t :=
      intervalIntegrable_toEuclideanLin_comp (by rwa [uIcc_of_le ht]) hg_int
    have hΦ'_int : IntervalIntegrable Φ' volume 0 t := (hA_int.sub hB_int).add hC_int
    have hftc : ∫ s in (0 : ℝ)..t, Φ' s = Φ t - Φ 0 := by
      by_cases hτt : t ≤ τ
      · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hΦ_cont (fun s hs ↦ ?_)
          hΦ'_int
        exact duhamel_integrand_deriv f τ x₀ hτ hroots hx hs.1 hs.2 (by linarith [hs.1])
      · push Not at hτt
        have htτ_pos : 0 < t - τ := sub_pos.mpr hτt
        have htτ_mem : t - τ ∈ uIcc (0 : ℝ) t := by
          rw [uIcc_of_le ht_pos.le]
          exact ⟨htτ_pos.le, sub_le_self t hτ.le⟩
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htτ_pos.le
          (hΦ_cont.mono (Icc_subset_Icc_right (sub_le_self t hτ.le)))
          (fun s hs ↦ duhamel_integrand_deriv f τ x₀ hτ hroots hx hs.1
            (lt_trans hs.2 (by linarith)) hs.2.ne)
          (hΦ'_int.mono_set (uIcc_subset_uIcc_left htτ_mem))
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_le_self t hτ.le)
          (hΦ_cont.mono (Icc_subset_Icc_left htτ_pos.le))
          (fun s hs ↦ duhamel_integrand_deriv f τ x₀ hτ hroots hx
            (lt_trans htτ_pos hs.1) hs.2 hs.1.ne')
          (hΦ'_int.mono_set (uIcc_subset_uIcc_right htτ_mem))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hΦ'_int.mono_set (uIcc_subset_uIcc_left htτ_mem))
          (hΦ'_int.mono_set (uIcc_subset_uIcc_right htτ_mem))
        change ∫ s in (0 : ℝ)..(t - τ), Φ' s = Φ (t - τ) - Φ 0 at h1
        change ∫ s in (t - τ)..t, Φ' s = Φ t - Φ (t - τ) at h2
        rw [← hsplit, h1, h2]
        abel
    have hΦt : Φ t = y t := by
      simp only [Φ, sub_self, fundMat_zero A B hτ hroots, toEuclideanLin_one_apply]
    have hΦ0 : Φ 0 = Matrix.toEuclideanLin (fundMat A B τ t) (y 0) := by
      simp only [Φ, sub_zero]
    have hsplit_int : ∫ s in (0 : ℝ)..t, Φ' s =
        ((∫ s in (0 : ℝ)..t, termA s) - (∫ s in (0 : ℝ)..t, termB s)) +
          ∫ s in (0 : ℝ)..t, termC s := by
      simp only [Φ']
      rw [intervalIntegral.integral_add (hA_int.sub hB_int) hC_int,
        intervalIntegral.integral_sub hA_int hB_int]
    have hA_shift : ∫ s in (0 : ℝ)..t, termA s =
        ∫ u in (-τ)..(t - τ), Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u) := by
      have htermA_eq : termA =
          fun s ↦ (fun u ↦ Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)) (s - τ) :=
        funext fun s ↦ by simp only [termA, show t - τ - (s - τ) = t - s by ring]
      rw [htermA_eq, intervalIntegral.integral_comp_sub_right _ τ, zero_sub]
    have hAB_eq' : (∫ u in (-τ)..(t - τ),
          Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)) -
        (∫ s in (0 : ℝ)..t, termB s) =
        ∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u) := hAB_eq
    rw [hΦt, hΦ0, hsplit_int, hA_shift, hAB_eq'] at hftc
    rw [add_assoc]
    exact eq_add_of_sub_eq' hftc.symm

end Duhamel

/-! ### 3. Fact 2(i): Linearized Exponential Stability and Bootstrap -/

section ExponentialStability

private lemma continuousOn_remainder_of_lipschitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ε r : ℝ} (hε : 0 < ε)
    (hlip : ∀ u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n),
      ‖u₁‖ < r → ‖v₁‖ < r → ‖u₂‖ < r → ‖v₂‖ < r →
      ‖nonlinearRemainder f x₀ u₁ v₁ - nonlinearRemainder f x₀ u₂ v₂‖ ≤
        ε * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {τ T : ℝ} (hτ : 0 < τ)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Ici (-τ)))
    (hy_ball : ∀ s ∈ Icc (-τ) T, ‖y s‖ < r) :
    ContinuousOn (fun s ↦ nonlinearRemainder f x₀ (y s) (y (s - τ))) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro s hs η hη
  have hs_mem : s ∈ Ici (-τ) := mem_Ici.mpr (by linarith [hs.1, hτ])
  have hsτ_mem : s - τ ∈ Ici (-τ) := mem_Ici.mpr (by linarith [hs.1])
  have hcont1 := (Metric.continuousOn_iff.mp hy_cont) s hs_mem (η / (2 * ε)) (by positivity)
  have hcont2 := (Metric.continuousOn_iff.mp hy_cont) (s - τ) hsτ_mem (η / (2 * ε)) (by positivity)
  obtain ⟨δ₁, hδ₁, hd₁⟩ := hcont1
  obtain ⟨δ₂, hδ₂, hd₂⟩ := hcont2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hdist ↦ ?_⟩
  have h1 : ‖y s' - y s‖ < η / (2 * ε) := by
    simpa [dist_eq_norm] using
      hd₁ s' (mem_Ici.mpr (by linarith [hs'.1, hτ])) (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 : ‖y (s' - τ) - y (s - τ)‖ < η / (2 * ε) := by
    have hdist_sub : dist (s' - τ) (s - τ) = dist s' s := by simp [Real.dist_eq]
    simpa [dist_eq_norm] using hd₂ (s' - τ) (mem_Ici.mpr (by linarith [hs'.1]))
      (hdist_sub ▸ lt_of_lt_of_le hdist (min_le_right _ _))
  have hbound := hlip (y s') (y (s' - τ)) (y s) (y (s - τ))
    (hy_ball s' ⟨by linarith [hs'.1, hτ], hs'.2⟩)
    (hy_ball (s' - τ) ⟨by linarith [hs'.1], by linarith [hs'.2, hτ]⟩)
    (hy_ball s ⟨by linarith [hs.1, hτ], hs.2⟩)
    (hy_ball (s - τ) ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩)
  rw [dist_eq_norm]
  calc ‖nonlinearRemainder f x₀ (y s') (y (s' - τ)) -
          nonlinearRemainder f x₀ (y s) (y (s - τ))‖
      ≤ ε * (‖y s' - y s‖ + ‖y (s' - τ) - y (s - τ)‖) := hbound
    _ < ε * (η / (2 * ε) + η / (2 * ε)) := by gcongr
    _ = η := by
        have h12 : η / (2 * ε) + η / (2 * ε) = η / ε := by ring
        rw [h12, mul_div_cancel₀ _ hε.ne']

private lemma integral_exp_pos_mul_le {a t : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..t, Real.exp (a * s) ≤ Real.exp (a * t) / a := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (a * u) / a) (Real.exp (a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (Real.exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).exp
    exact (h1.div_const a).congr_deriv (by field_simp [ha.ne'])
  have hcont : Continuous fun s : ℝ ↦ Real.exp (a * s) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  have hpos : 0 ≤ 1 / a := by positivity
  linarith

private lemma dde_bootstrap_bound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 0 < τ)
    (heq : IsEquilibrium f x₀)
    (hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 → s ∈ cMinus)
    {M₀ ω₀ : ℝ} (hM₀ : 0 < M₀) (hω₀ : 0 < ω₀)
    (hfund : ∀ t ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (fundMat (jacobianFst f x₀) (jacobianSnd f x₀) τ t) v‖ ≤
        M₀ * Real.exp (-ω₀ * t) * ‖v‖)
    {ε r_ε : ℝ} (hε : 0 < ε)
    (hlip : ∀ u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n),
      ‖u₁‖ < r_ε → ‖v₁‖ < r_ε → ‖u₂‖ < r_ε → ‖v₂‖ < r_ε →
      ‖nonlinearRemainder f x₀ u₁ v₁ - nonlinearRemainder f x₀ u₂ v₂‖ ≤
        ε * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hsmall : M₀ * ε * (1 + Real.exp ((ω₀ / 2) * τ)) / (ω₀ - ω₀ / 2) ≤ 1 / 2)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsDDESolution f τ x)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (hinit : ∀ u ∈ Icc (-τ) 0, ‖x u - x₀‖ < δ)
    (hball : ∀ s ∈ Icc (-τ) T, ‖x s - x₀‖ < r_ε) :
    let B := jacobianSnd f x₀
    let K_B := (n : ℝ) ^ 2 * (∑ a : Fin n, ∑ b : Fin n, |B a b|)
    let C_init := 1 + M₀ + M₀ * K_B * τ * Real.exp (ω₀ * τ)
    ∀ t ∈ Icc (0 : ℝ) T, Real.exp ((ω₀ / 2) * t) * ‖x t - x₀‖ ≤ 2 * C_init * δ := by
  intro B K_B C_init
  let A := jacobianFst f x₀
  let g := nonlinearRemainder f x₀
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x s - x₀
  let ω := ω₀ / 2
  have hω : 0 < ω := half_pos hω₀
  have hω_diff : 0 < ω₀ - ω := by dsimp [ω]; linarith
  have hKB_nonneg : 0 ≤ K_B := by dsimp [K_B]; positivity
  have hC_ge1 : 1 ≤ C_init := by
    have hnonneg : 0 ≤ M₀ + M₀ * K_B * τ * Real.exp (ω₀ * τ) := by positivity
    dsimp [C_init]
    linarith
  have hx' := hx
  rw [isDDESolution_iff] at hx'
  have hy_cont : ContinuousOn y (Ici (-τ)) := hx'.1.sub continuousOn_const
  have hg_cont : ContinuousOn (fun s ↦ g (y s) (y (s - τ))) (Icc 0 T) :=
    continuousOn_remainder_of_lipschitz hε hlip hτ hy_cont hball
  let z : ℝ → ℝ := fun s ↦ Real.exp (ω * s) * ‖y s‖
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (hy_cont.mono fun s hs ↦ show -τ ≤ s by linarith [hs.1]).norm
  obtain ⟨t_m, ht_m_mem, ht_m_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hz_cont
  let Z : ℝ := z t_m
  have hZ_nonneg : 0 ≤ Z := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hg_norm : ∀ s ∈ Icc (0 : ℝ) T, ‖g (y s) (y (s - τ))‖ ≤ ε * (‖y s‖ + ‖y (s - τ)‖) := by
    intro s hs
    have hr0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < r_ε := by
      have : 0 ≤ ‖y 0‖ := norm_nonneg _
      have hy0 := hball 0 ⟨by linarith, hT⟩
      simpa using this.trans_lt hy0
    have hrem := hlip (y s) (y (s - τ)) 0 0
      (hball s ⟨by linarith [hs.1], hs.2⟩)
      (hball (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩) hr0 hr0
    have h00 : g 0 0 = 0 := nonlinearRemainder_zero_zero heq
    change ‖g (y s) (y (s - τ)) - g 0 0‖ ≤ ε * (‖y s - 0‖ + ‖y (s - τ) - 0‖) at hrem
    simpa only [h00, sub_zero] using hrem
  have hz_bound : ∀ t ∈ Icc (0 : ℝ) T, z t ≤ C_init * δ + (1 / 2) * max Z δ := by
    intro t ht
    have hg_int_t : IntervalIntegrable (fun s ↦ g (y s) (y (s - τ))) volume 0 t :=
      (hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hduh := duhamel_variation_of_constants f τ x₀ hτ hspec hx ht.1 hg_int_t
    have hterm1 : ‖Matrix.toEuclideanLin (fundMat A B τ t) (y 0)‖ ≤
        M₀ * δ * Real.exp (-ω₀ * t) := by
      have hy0_lt : ‖y 0‖ < δ := hinit 0 ⟨by linarith, le_rfl⟩
      calc ‖Matrix.toEuclideanLin (fundMat A B τ t) (y 0)‖
          ≤ M₀ * Real.exp (-ω₀ * t) * ‖y 0‖ := hfund t ht.1 (y 0)
        _ ≤ M₀ * Real.exp (-ω₀ * t) * δ := by gcongr
        _ = M₀ * δ * Real.exp (-ω₀ * t) := by ring
    have hterm2 : ‖∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)‖ ≤
        (M₀ * K_B * τ * Real.exp (ω₀ * τ)) * δ * Real.exp (-ω₀ * t) := by
      have hconst_bd : ∀ u ∈ Ι (-τ) 0,
          ‖Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)‖ ≤
            M₀ * K_B * Real.exp (ω₀ * τ) * δ * Real.exp (-ω₀ * t) := by
        intro u hu
        rw [uIoc_of_le (by linarith)] at hu
        have hu_mem : u ∈ Icc (-τ) 0 := ⟨hu.1.le, hu.2⟩
        have hyu_le : ‖y u‖ ≤ δ := (hinit u hu_mem).le
        have hBu : ‖Matrix.toEuclideanLin B (y u)‖ ≤ K_B * δ :=
          (norm_toEuclideanLin_le_sum B (y u)).trans (by dsimp [K_B]; gcongr)
        rw [toEuclideanLin_mul_apply]
        by_cases hneg : t - τ - u < 0
        · rw [fundMat_of_neg A B τ hneg]
          simp only [map_zero, LinearMap.zero_apply, norm_zero]
          positivity
        · push Not at hneg
          have hexp_u : Real.exp (ω₀ * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hω₀.le hu.2)
          have hexp_eq : Real.exp (-ω₀ * (t - τ - u)) =
              Real.exp (ω₀ * τ) * Real.exp (ω₀ * u) * Real.exp (-ω₀ * t) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc ‖Matrix.toEuclideanLin (fundMat A B τ (t - τ - u)) (Matrix.toEuclideanLin B (y u))‖
              ≤ M₀ * Real.exp (-ω₀ * (t - τ - u)) * ‖Matrix.toEuclideanLin B (y u)‖ :=
                  hfund (t - τ - u) hneg _
            _ ≤ M₀ * (Real.exp (ω₀ * τ) * 1 * Real.exp (-ω₀ * t)) * (K_B * δ) := by
                  rw [hexp_eq]
                  gcongr
            _ = M₀ * K_B * Real.exp (ω₀ * τ) * δ * Real.exp (-ω₀ * t) := by ring
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const hconst_bd
      have hlen : |(0 : ℝ) - -τ| = τ := by rw [sub_neg_eq_add, zero_add, abs_of_pos hτ]
      rw [hlen] at hni
      exact hni.trans_eq (by ring)
    have hterm3 :
        ‖∫ s in (0 : ℝ)..t, Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ)))‖ ≤
          (1 / 2) * max Z δ * Real.exp (-ω * t) := by
      let C₃ : ℝ := M₀ * ε * (1 + Real.exp (ω * τ)) * max Z δ * Real.exp (-ω₀ * t)
      have hC₃_nonneg : 0 ≤ C₃ := by
        have : 0 ≤ max Z δ := le_trans hδ.le (le_max_right _ _)
        dsimp [C₃]
        positivity
      have hpoint : ∀ s ∈ Ioc (0 : ℝ) t,
          ‖Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ)))‖ ≤
            C₃ * Real.exp ((ω₀ - ω) * s) := by
        intro s hs
        have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hys : ‖y s‖ ≤ max Z δ * Real.exp (-ω * s) := by
          have hz_le : z s ≤ Z := ht_m_max hs_mem
          have h1 : ‖y s‖ ≤ Z * Real.exp (-ω * s) := by
            dsimp [z] at hz_le
            calc ‖y s‖ = (Real.exp (ω * s) * ‖y s‖) * Real.exp (-ω * s) := by
                  rw [mul_comm (Real.exp (ω * s)) ‖y s‖, mul_assoc, ← Real.exp_add,
                    show ω * s + -ω * s = 0 by ring, Real.exp_zero, mul_one]
              _ ≤ Z * Real.exp (-ω * s) := by gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        have hysτ : ‖y (s - τ)‖ ≤ max Z δ * Real.exp (-ω * (s - τ)) := by
          by_cases hsτ : s - τ < 0
          · have hy_lt : ‖y (s - τ)‖ < δ := hinit (s - τ) ⟨by linarith [hs.1], hsτ.le⟩
            have hexp_ge : 1 ≤ Real.exp (-ω * (s - τ)) :=
              Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hω.le) hsτ.le)
            calc ‖y (s - τ)‖ ≤ δ := hy_lt.le
              _ ≤ max Z δ := le_max_right _ _
              _ ≤ max Z δ * Real.exp (-ω * (s - τ)) :=
                  le_mul_of_one_le_right (le_trans hδ.le (le_max_right _ _)) hexp_ge
          · push Not at hsτ
            have hsτ_mem : s - τ ∈ Icc (0 : ℝ) T := ⟨hsτ, by linarith [hs_mem.2]⟩
            have hz_le : z (s - τ) ≤ Z := ht_m_max hsτ_mem
            have h1 : ‖y (s - τ)‖ ≤ Z * Real.exp (-ω * (s - τ)) := by
              dsimp [z] at hz_le
              calc ‖y (s - τ)‖ = (Real.exp (ω * (s - τ)) * ‖y (s - τ)‖) *
                    Real.exp (-ω * (s - τ)) := by
                      rw [mul_comm (Real.exp (ω * (s - τ))) ‖y (s - τ)‖, mul_assoc,
                        ← Real.exp_add, show ω * (s - τ) + -ω * (s - τ) = 0 by ring,
                        Real.exp_zero, mul_one]
                _ ≤ Z * Real.exp (-ω * (s - τ)) := by gcongr
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        have hsum_y : ‖y s‖ + ‖y (s - τ)‖ ≤
            max Z δ * (1 + Real.exp (ω * τ)) * Real.exp (-ω * s) := by
          have hexp_τ : Real.exp (-ω * (s - τ)) = Real.exp (ω * τ) * Real.exp (-ω * s) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc ‖y s‖ + ‖y (s - τ)‖
              ≤ max Z δ * Real.exp (-ω * s) + max Z δ * Real.exp (-ω * (s - τ)) := by gcongr
            _ = max Z δ * (1 + Real.exp (ω * τ)) * Real.exp (-ω * s) := by
                rw [hexp_τ]; ring
        have hexp_comb : Real.exp (-ω₀ * (t - s)) * Real.exp (-ω * s) =
            Real.exp (-ω₀ * t) * Real.exp ((ω₀ - ω) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc ‖Matrix.toEuclideanLin (fundMat A B τ (t - s)) (g (y s) (y (s - τ)))‖
            ≤ M₀ * Real.exp (-ω₀ * (t - s)) * ‖g (y s) (y (s - τ))‖ :=
                hfund (t - s) (sub_nonneg.mpr hs.2) _
          _ ≤ M₀ * Real.exp (-ω₀ * (t - s)) * (ε * (‖y s‖ + ‖y (s - τ)‖)) := by
                gcongr
                exact hg_norm s hs_mem
          _ ≤ M₀ * Real.exp (-ω₀ * (t - s)) *
                (ε * (max Z δ * (1 + Real.exp (ω * τ)) * Real.exp (-ω * s))) := by gcongr
          _ = M₀ * ε * (1 + Real.exp (ω * τ)) * max Z δ *
                (Real.exp (-ω₀ * (t - s)) * Real.exp (-ω * s)) := by ring
          _ = C₃ * Real.exp ((ω₀ - ω) * s) := by
                rw [hexp_comb]
                dsimp [C₃]
                ring
      have hbound_int : IntervalIntegrable (fun s ↦ C₃ * Real.exp ((ω₀ - ω) * s)) volume 0 t :=
        (by fun_prop : Continuous fun s ↦ C₃ * Real.exp ((ω₀ - ω) * s)).intervalIntegrable 0 t
      have hni := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall hpoint) hbound_int
      rw [intervalIntegral.integral_const_mul] at hni
      have hint_exp := integral_exp_pos_mul_le (t := t) hω_diff
      have hC₃_int : C₃ * (∫ s in (0 : ℝ)..t, Real.exp ((ω₀ - ω) * s)) ≤
          (M₀ * ε * (1 + Real.exp (ω * τ)) / (ω₀ - ω)) * max Z δ * Real.exp (-ω * t) := by
        calc C₃ * (∫ s in (0 : ℝ)..t, Real.exp ((ω₀ - ω) * s))
            ≤ C₃ * (Real.exp ((ω₀ - ω) * t) / (ω₀ - ω)) := by gcongr
          _ = (M₀ * ε * (1 + Real.exp (ω * τ)) / (ω₀ - ω)) * max Z δ *
                (Real.exp (-ω₀ * t) * Real.exp ((ω₀ - ω) * t)) := by
                dsimp [C₃]; ring
          _ = (M₀ * ε * (1 + Real.exp (ω * τ)) / (ω₀ - ω)) * max Z δ * Real.exp (-ω * t) := by
                rw [← Real.exp_add]
                congr 2
                ring
      have hmax_nonneg : 0 ≤ max Z δ := le_trans hδ.le (le_max_right _ _)
      have hsmall' : M₀ * ε * (1 + Real.exp (ω * τ)) / (ω₀ - ω) ≤ 1 / 2 := hsmall
      exact hni.trans (hC₃_int.trans (by gcongr))
    have hnorm_y : ‖y t‖ ≤ (C_init * δ + (1 / 2) * max Z δ) * Real.exp (-ω * t) := by
      have htri : ‖y t‖ ≤ ‖Matrix.toEuclideanLin (fundMat A B τ t) (y 0)‖ +
          ‖∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)‖ +
          ‖∫ s in (0 : ℝ)..t, Matrix.toEuclideanLin (fundMat A B τ (t - s))
            (g (y s) (y (s - τ)))‖ := by
        dsimp only [A, B, g, y] at hduh ⊢
        rw [hduh]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
      have hexp_mono : Real.exp (-ω₀ * t) ≤ Real.exp (-ω * t) :=
        Real.exp_le_exp.mpr (by dsimp [ω]; nlinarith [ht.1])
      have h12 : ‖Matrix.toEuclideanLin (fundMat A B τ t) (y 0)‖ +
          ‖∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)‖ ≤
            C_init * δ * Real.exp (-ω * t) := by
        calc ‖Matrix.toEuclideanLin (fundMat A B τ t) (y 0)‖ +
              ‖∫ u in (-τ)..0, Matrix.toEuclideanLin (fundMat A B τ (t - τ - u) * B) (y u)‖
            ≤ (M₀ + M₀ * K_B * τ * Real.exp (ω₀ * τ)) * δ * Real.exp (-ω₀ * t) := by
                linarith [hterm1, hterm2]
          _ ≤ C_init * δ * Real.exp (-ω₀ * t) := by
                have : M₀ + M₀ * K_B * τ * Real.exp (ω₀ * τ) ≤ C_init := by
                  dsimp [C_init]; linarith
                gcongr
          _ ≤ C_init * δ * Real.exp (-ω * t) := by gcongr
      calc ‖y t‖ ≤ C_init * δ * Real.exp (-ω * t) + (1 / 2) * max Z δ * Real.exp (-ω * t) :=
            by linarith [htri, h12, hterm3]
        _ = (C_init * δ + (1 / 2) * max Z δ) * Real.exp (-ω * t) := by ring
    dsimp [z]
    calc Real.exp (ω * t) * ‖y t‖
        ≤ Real.exp (ω * t) * ((C_init * δ + (1 / 2) * max Z δ) * Real.exp (-ω * t)) := by gcongr
      _ = (C_init * δ + (1 / 2) * max Z δ) * (Real.exp (ω * t) * Real.exp (-ω * t)) := by ring
      _ = C_init * δ + (1 / 2) * max Z δ := by
          rw [← Real.exp_add, show ω * t + -ω * t = 0 by ring, Real.exp_zero, mul_one]
  have hZm : Z ≤ C_init * δ + (1 / 2) * max Z δ := hz_bound t_m ht_m_mem
  have hZ_le : Z ≤ 2 * C_init * δ := by
    rcases le_total Z δ with hle | hle
    · calc Z ≤ 1 * δ := by linarith
        _ ≤ C_init * δ := by gcongr
        _ ≤ 2 * C_init * δ := by nlinarith [hC_ge1, hδ]
    · rw [max_eq_left hle] at hZm
      linarith
  intro t ht
  exact (ht_m_max ht).trans hZ_le

/-- **Fact 2(i)** (`\label{eq:characteristic_equation_general_linearized}`, L149): if $x_0$ is an
equilibrium of a $C^1$ retarded DDE $x'(t) = f(x(t), x(t - \tau))$ (`\tau > 0`) and all roots of
the linearized characteristic equation $\det[sI - A - B e^{-s\tau}] = 0$ lie in $\mathbb{C}_-$,
then $x_0$ is exponentially stable. -/
theorem fact2_exponentiallyStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (hτ : 0 < τ) (heq : IsEquilibrium f x₀)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀))
    (hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 → s ∈ cMinus) :
    IsExponentiallyStable f τ x₀ := by
  rw [isExponentiallyStable_iff]
  let A := jacobianFst f x₀
  let B := jacobianSnd f x₀
  have hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0 := by
    intro s hs
    rw [← jacobianFstC_def, ← jacobianSndC_def] at hs
    exact (mem_cMinus_iff s).mp (hspec s hs)
  obtain ⟨M₀, hM₀, ω₀, hω₀, hfund⟩ := norm_fundMat_mul_le A B hτ hroots
  let ω : ℝ := ω₀ / 2
  have hω : 0 < ω := half_pos hω₀
  let ε : ℝ := ω / (2 * M₀ * (1 + Real.exp (ω * τ)))
  have hε : 0 < ε := by positivity
  have hsmall : M₀ * ε * (1 + Real.exp (ω * τ)) / (ω₀ - ω) ≤ 1 / 2 := by
    have hden : ω₀ - ω = ω := by dsimp [ω]; ring
    have hpos_den : 0 < 1 + Real.exp (ω * τ) := by positivity
    have hcalc : M₀ * (ω / (2 * M₀ * (1 + Real.exp (ω * τ)))) * (1 + Real.exp (ω * τ)) / ω =
        1 / 2 := by
      field_simp [hM₀.ne', hω.ne', hpos_den.ne']
    rw [hden]
    dsimp [ε]
    exact hcalc.le
  obtain ⟨r_ε, hr_ε, hlip⟩ := exists_ball_lipschitz_remainder hf hε
  let K_B : ℝ := (n : ℝ) ^ 2 * (∑ a : Fin n, ∑ b : Fin n, |B a b|)
  let C_init : ℝ := 1 + M₀ + M₀ * K_B * τ * Real.exp (ω₀ * τ)
  have hC_ge1 : 1 ≤ C_init := by
    have hnonneg : 0 ≤ M₀ + M₀ * K_B * τ * Real.exp (ω₀ * τ) := by positivity
    dsimp [C_init]
    linarith
  let δ : ℝ := r_ε / (4 * C_init)
  have hδ : 0 < δ := by positivity
  let M : ℝ := 2 * C_init * δ
  have hM : 0 < M := by positivity
  refine ⟨M, hM, ω, hω, δ, hδ, fun x hx hinit t ht ↦ ?_⟩
  have hx' := hx
  rw [isDDESolution_iff] at hx'
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x s - x₀
  have hy_cont : ContinuousOn y (Ici (-τ)) := hx'.1.sub continuousOn_const
  let T_bad : Set ℝ := {s : ℝ | 0 ≤ s ∧ 3 * r_ε / 4 ≤ ‖y s‖}
  have hT_bad_empty : T_bad = ∅ := by
    by_contra hne
    have hne' : T_bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hclosed : IsClosed T_bad := by
      have hsub : T_bad = Ici (0 : ℝ) ∩ (fun s ↦ ‖y s‖) ⁻¹' Ici (3 * r_ε / 4) := rfl
      rw [hsub]
      exact (hy_cont.mono fun _ hs ↦
        mem_Ici.mpr (by linarith [mem_Ici.mp hs, hτ])).norm.preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Ici
    have hbdd : BddBelow T_bad := ⟨0, fun _ hs ↦ hs.1⟩
    let t_star : ℝ := sInf T_bad
    have ht_star_mem : t_star ∈ T_bad := hclosed.csInf_mem hne' hbdd
    have ht_star_nonneg : 0 ≤ t_star := ht_star_mem.1
    have ht_star_ge : 3 * r_ε / 4 ≤ ‖y t_star‖ := ht_star_mem.2
    have h0_lt : ‖y 0‖ < 3 * r_ε / 4 := by
      have h0 : ‖y 0‖ < δ := hinit 0 ⟨by linarith, le_rfl⟩
      have hδ_lt : δ < 3 * r_ε / 4 := by
        dsimp [δ]
        have : r_ε / (4 * C_init) ≤ r_ε / 4 :=
          div_le_div_of_nonneg_left hr_ε.le (by norm_num) (by linarith)
        linarith
      exact h0.trans hδ_lt
    have ht_star_pos : 0 < t_star := by
      refine lt_of_le_of_ne ht_star_nonneg ?_
      intro h0
      rw [← h0] at ht_star_ge
      linarith
    have hlt_before : ∀ s ∈ Ico 0 t_star, ‖y s‖ < 3 * r_ε / 4 := by
      intro s hs
      by_contra hge
      push Not at hge
      exact absurd (csInf_le hbdd ⟨hs.1, hge⟩) (not_le.mpr hs.2)
    have hcont_at : ContinuousAt (fun s ↦ ‖y s‖) t_star :=
      hy_cont.norm.continuousAt (Ici_mem_nhds (by linarith : -τ < t_star))
    have hlt_tendsto : Tendsto (fun s ↦ ‖y s‖) (𝓝[<] t_star) (𝓝 ‖y t_star‖) :=
      hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have ht_star_le : ‖y t_star‖ ≤ 3 * r_ε / 4 := by
      refine le_of_tendsto hlt_tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with s hs
      exact (hlt_before s ⟨hs.1.le, hs.2⟩).le
    have hball_star : ∀ s ∈ Icc (-τ) t_star, ‖y s‖ < r_ε := by
      intro s hs
      by_cases hs0 : s ≤ 0
      · have hys : ‖y s‖ < δ := hinit s ⟨hs.1, hs0⟩
        have hδ_lt : δ < r_ε := by
          dsimp [δ]
          have : r_ε / (4 * C_init) ≤ r_ε / 4 :=
            div_le_div_of_nonneg_left hr_ε.le (by norm_num) (by linarith)
          linarith
        exact hys.trans hδ_lt
      · push Not at hs0
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · linarith
        · exact (hlt_before s ⟨hs0.le, hslt⟩).trans (by linarith)
    have hboot := dde_bootstrap_bound f τ x₀ hτ heq hspec hM₀ hω₀ hfund hε hlip hsmall hx
      hδ ht_star_nonneg hinit hball_star t_star ⟨ht_star_nonneg, le_rfl⟩
    have hexp_ge1 : 1 ≤ Real.exp (ω * t_star) := Real.one_le_exp (mul_nonneg hω.le ht_star_nonneg)
    have hy_star_le : ‖y t_star‖ ≤ r_ε / 2 := by
      have h1 : ‖y t_star‖ ≤ Real.exp (ω * t_star) * ‖y t_star‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hexp_ge1
      have h2 : 2 * C_init * δ = r_ε / 2 := by
        dsimp [δ]
        have : C_init ≠ 0 := by linarith
        field_simp [this]
        ring
      exact h1.trans (hboot.trans_eq h2)
    linarith
  have hball_t : ∀ s ∈ Icc (-τ) t, ‖y s‖ < r_ε := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · have hys : ‖y s‖ < δ := hinit s ⟨hs.1, hs0⟩
      have hδ_lt : δ < r_ε := by
        dsimp [δ]
        have : r_ε / (4 * C_init) ≤ r_ε / 4 :=
          div_le_div_of_nonneg_left hr_ε.le (by norm_num) (by linarith)
        linarith
      exact hys.trans hδ_lt
    · push Not at hs0
      have hnot : s ∉ T_bad := by rw [hT_bad_empty]; exact notMem_empty s
      have hlt : ‖y s‖ < 3 * r_ε / 4 := by
        by_contra hge
        push Not at hge
        exact hnot ⟨hs0.le, hge⟩
      exact hlt.trans (by linarith)
  have hboot := dde_bootstrap_bound f τ x₀ hτ heq hspec hM₀ hω₀ hfund hε hlip hsmall hx
    hδ ht hinit hball_t t ⟨ht, le_rfl⟩
  calc ‖x t - x₀‖ = (Real.exp (ω * t) * ‖y t‖) * Real.exp (-ω * t) := by
        dsimp [y]
        rw [mul_comm (Real.exp (ω * t)) ‖x t - x₀‖, mul_assoc, ← Real.exp_add,
          show ω * t + -ω * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ M * Real.exp (-ω * t) := by
        dsimp [M]
        gcongr

/-- Non-vacuity witness for `fact2_exponentiallyStable` on the nonlinear scalar delay system
$x'(t) = -x(t) - \|x(t)\|^2 x(t)$ with delay $\tau = 1$ at equilibrium $x_0 = 0$. -/
theorem fact2_exponentiallyStable_nonvacuous :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ -x - (‖x‖ ^ 2) • x
    0 < (1 : ℝ) ∧ IsEquilibrium f 0 ∧ ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) ∧
      (∀ s : ℂ, characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) 1 s = 0 → s ∈ cMinus) ∧
      IsExponentiallyStable f 1 0 := by
  intro f
  have heq : IsEquilibrium f 0 := by simp [f]
  have hf : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ -p.1 - (‖p.1‖ ^ 2) • p.1 :=
      rfl
    rw [hfun]
    exact (contDiff_fst.neg.sub ((contDiff_norm_sq ℝ).comp contDiff_fst |>.smul
      contDiff_fst)).contDiffAt
  have hfst : jacobianFst f 0 = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hcubic : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (‖u‖ ^ 2) • u)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_smul, sub_zero, zero_apply]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      refine Metric.eventually_nhds_iff_ball.mpr
        ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun y hy ↦ ?_⟩
      rw [mem_ball_zero_iff] at hy
      have hy_sq : ‖y‖ ^ 2 ≤ c := by
        have hsq : ‖y‖ ^ 2 < (Real.sqrt c) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg y, Real.sqrt_nonneg c]) hy
        linarith [Real.sq_sqrt hc.le]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hy_sq (norm_nonneg y)
    have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ f u 0)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
      have hid : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ u)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 := hasFDerivAt_id 0
      dsimp only [f]
      have h := hid.fun_neg.fun_sub hcubic
      rwa [sub_zero] at h
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianFst, hlin.fderiv]
    ext v i
    simp [Matrix.toEuclideanLin]
  have hsnd : jacobianSnd f 0 = 0 := by
    have hconst : (fun v : EuclideanSpace ℝ (Fin 1) ↦ f 0 v) = fun _ ↦ 0 := by
      funext v; simp [f]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianSnd, hconst, fderiv_const_apply]
    ext v i
    simp [Matrix.toEuclideanLin]
  have hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) 1 s = 0 → s ∈ cMinus := by
    intro s hs
    have hA : jacobianFstC f 0 = -(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [jacobianFstC_apply, hfst]
      by_cases hij : i = j <;> simp [hij]
    have hB : jacobianSndC f 0 = 0 := by
      ext i j
      rw [jacobianSndC_apply, hsnd]
      simp
    rw [characteristicDet_apply, characteristicMatrix_apply, hA, hB, smul_zero, sub_zero,
      sub_neg_eq_add] at hs
    have hdet : (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1).det = s + 1 := by simp
    rw [hdet] at hs
    have hs_eq : s = -1 := by linear_combination hs
    rw [mem_cMinus_iff, hs_eq]
    norm_num
  exact ⟨one_pos, heq, hf, hspec, fact2_exponentiallyStable f 1 0 one_pos heq hf hspec⟩

end ExponentialStability

end Papers.arxiv_2204_08729
