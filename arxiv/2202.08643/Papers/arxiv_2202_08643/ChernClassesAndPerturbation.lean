module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Second Chern Class, Chern-Simons Divergence, and Perturbative Berry Curvature

Formalization of the 4D second Chern / Chern-Simons divergence identity and the eigenstate
Berry curvature perturbation / band-sum conservation theorems of Section V of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean
axioms.

## Main declarations

* `leviCivita4_quartic_trace_eq_zero`, `secondChernDensity_eq_div_chernSimonsCurrent`.
* `hermitianInner_coordDeriv_eigenvector`, `abelianBerryCurvature_eq_sum_offDiag_coordDeriv`,
  `abelianBerryCurvature_eq_perturbation_sum`, `sum_perturbation_numerator_eq_zero`,
  `sum_abelianBerryCurvature_eigenbasis_eq_zero`, `sum_firstChernDensity_eigenbasis_eq_zero`,
  `sum_integral_firstChernDensity_eigenbasis_eq_zero`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section V:
* , , .
* , , ,
  , , .
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix Electromagnetism Filter MeasureTheory
open scoped ContDiff Matrix Topology

/-! ### 1. Second Chern Density and Chern-Simons Divergence Identity -/

private lemma leviCivita4_perm (v : Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 4)) :
    leviCivita4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      (Equiv.Perm.sign σ : ℤ) * leviCivita4 (v 0) (v 1) (v 2) (v 3) := by
  simp only [leviCivita4_def]
  have hcomp : ![v (σ 0), v (σ 1), v (σ 2), v (σ 3)] = v ∘ σ := by
    ext k; fin_cases k <;> rfl
  have hv : ![v 0, v 1, v 2, v 3] = v := by
    ext k; fin_cases k <;> rfl
  rw [hcomp, hv]
  by_cases hinj : Function.Injective v
  · have hbij : Function.Bijective v := (Fintype.bijective_iff_injective_and_card v).2 ⟨hinj, rfl⟩
    let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective v hbij
    have hτ : v = τ := rfl
    have hinj' : Function.Injective (v ∘ σ) := hinj.comp σ.injective
    have hbij' : Function.Bijective (v ∘ σ) :=
      (Fintype.bijective_iff_injective_and_card (v ∘ σ)).2 ⟨hinj', rfl⟩
    let τ' : Equiv.Perm (Fin 4) := Equiv.ofBijective (v ∘ σ) hbij'
    have hτ' : τ' = τ * σ := by ext k; rfl
    simp only [hinj, ↓reduceDIte, hinj']
    change ((Equiv.Perm.sign τ' : ℤ)) = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)
    rw [hτ', Equiv.Perm.sign_mul, mul_comm]; norm_cast
  · have hinj' : ¬Function.Injective (v ∘ σ) := fun h ↦
      hinj fun a b hab ↦ σ.symm.injective (h (by simpa [Function.comp_apply] using hab))
    simp [hinj, hinj']

private lemma sum_leviCivita4_perm (σ : Equiv.Perm (Fin 4))
    (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (leviCivita4 i j k l : ℂ) * g i j k l) =
      (Equiv.Perm.sign σ : ℤ) *
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          (leviCivita4 i j k l : ℂ) *
            g (![i, j, k, l] (σ 0)) (![i, j, k, l] (σ 1))
              (![i, j, k, l] (σ 2)) (![i, j, k, l] (σ 3)) := by
  let eTuple : (((Fin 4 × Fin 4) × Fin 4) × Fin 4) ≃ (Fin 4 → Fin 4) :=
    { toFun := fun p ↦ ![p.1.1.1, p.1.1.2, p.1.2, p.2]
      invFun := fun v ↦ (((v 0, v 1), v 2), v 3)
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext m; fin_cases m <;> rfl }
  have hflat : ∀ h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∑ i, ∑ j, ∑ k, ∑ l, h i j k l) = ∑ v : Fin 4 → Fin 4, h (v 0) (v 1) (v 2) (v 3) := by
    intro h
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    simp only [Finset.univ_product_univ]
    exact Fintype.sum_equiv eTuple (fun p ↦ h p.1.1.1 p.1.1.2 p.1.2 p.2)
      (fun v ↦ h (v 0) (v 1) (v 2) (v 3)) (fun _ ↦ rfl)
  rw [hflat, hflat]
  let ePerm : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
    { toFun := fun v ↦ v ∘ σ, invFun := fun v ↦ v ∘ σ.symm,
      left_inv := fun v ↦ by ext m; simp, right_inv := fun v ↦ by ext m; simp }
  rw [← Fintype.sum_equiv ePerm
    (fun v ↦ (leviCivita4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) : ℂ) *
      g (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)))
    (fun v ↦ (leviCivita4 (v 0) (v 1) (v 2) (v 3) : ℂ) * g (v 0) (v 1) (v 2) (v 3))
    (fun _ ↦ rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hp : (leviCivita4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) : ℂ) =
      (Equiv.Perm.sign σ : ℤ) * (leviCivita4 (v 0) (v 1) (v 2) (v 3) : ℂ) := by
    exact_mod_cast leviCivita4_perm v σ
  have hv : ![v 0, v 1, v 2, v 3] = v := by ext m; fin_cases m <;> rfl
  rw [hv, hp, mul_assoc]

/-- Quartic cyclic-trace vanishing identity: for any four $N \times N$ complex matrices $B_i$,
$\sum_{i,j,k,l} \varepsilon_{ijkl} \mathrm{tr}(B_i B_j B_k B_l) = 0$. -/
theorem leviCivita4_quartic_trace_eq_zero {N : ℕ}
    (B : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (leviCivita4 i j k l : ℂ) * (B i * B j * B k * B l).trace = 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hs : Equiv.Perm.sign σ = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have h := sum_leviCivita4_perm σ fun i j k l ↦ (B i * B j * B k * B l).trace
  rw [hs, (by decide : σ 0 = 1), (by decide : σ 1 = 2), (by decide : σ 2 = 3),
    (by decide : σ 3 = 0)] at h
  have hrhs : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (B (![i, j, k, l] 1) * B (![i, j, k, l] 2) *
          B (![i, j, k, l] 3) * B (![i, j, k, l] 0)).trace) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (B i * B j * B k * B l).trace := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change _ * (B j * B k * B l * B i).trace = _ * (B i * B j * B k * B l).trace
    rw [← Matrix.trace_mul_comm (B i) (B j * B k * B l)]; simp [Matrix.mul_assoc]
  rw [hrhs] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h

/-- Exact four-dimensional Chern-Simons divergence identity for arbitrary matrix rank $N$:
$c_2(x) = \frac{1}{8\pi^2} \sum_{i=0}^3 \partial_i \mathrm{tr}[S_i(x)]$ for any entrywise $C^2$
non-abelian connection $A_\mu : \mathbb{R}^4 \to \mathbb{C}^{N \times N}$. -/
theorem secondChernDensity_eq_div_chernSimonsCurrent {N : ℕ}
    {A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ} {x : Vec4R}
    (hA : ∀ m a b, ContDiffAt ℝ 2 (fun y ↦ A m y a b) x) :
    secondChernDensity A x =
      ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin 4, coordDeriv i (fun y ↦ (chernSimonsCurrent A i y).trace) x := by
  rw [secondChernDensity_apply]; congr 1
  have hA1 : ∀ m a b, DifferentiableAt ℝ (fun y ↦ A m y a b) x :=
    fun m a b ↦ (hA m a b).differentiableAt (by norm_num)
  have hdA1 : ∀ k l a b, DifferentiableAt ℝ (fun y ↦ matCoordDeriv k (A l) y a b) x :=
    fun k l a b ↦ differentiableAt_matCoordDeriv_entry k (hA l) a b
  set D : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun i j ↦ matCoordDeriv i (A j) x
  set C : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun i j ↦ A i x * A j x
  set P : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun i j ↦ D i j + Complex.I • C i j
  have hcurv_P : ∀ i j : Fin 4, nonabelianCurvature A i j x = (2 : ℂ)⁻¹ • (P i j - P j i) := by
    intro i j; rw [nonabelianCurvature_apply]; ext a b; simp [P, D, C]; ring
  have hswap01 : ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g j i k l) =
      -∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g i j k l := by
    intro g
    have h := sum_leviCivita4_perm (Equiv.swap 0 1) fun i j k l ↦ g j i k l
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      (by decide : Equiv.swap (0 : Fin 4) 1 0 = 1),
      (by decide : Equiv.swap (0 : Fin 4) 1 1 = 0),
      (by decide : Equiv.swap (0 : Fin 4) 1 2 = 2),
      (by decide : Equiv.swap (0 : Fin 4) 1 3 = 3)] at h
    push_cast at h; simpa using h
  have hswap23 : ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g i j l k) =
      -∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g i j k l := by
    intro g
    have h := sum_leviCivita4_perm (Equiv.swap 2 3) fun i j k l ↦ g i j l k
    rw [Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
      (by decide : Equiv.swap (2 : Fin 4) 3 0 = 0),
      (by decide : Equiv.swap (2 : Fin 4) 3 1 = 1),
      (by decide : Equiv.swap (2 : Fin 4) 3 2 = 3),
      (by decide : Equiv.swap (2 : Fin 4) 3 3 = 2)] at h
    push_cast at h; simpa using h
  have hLHS : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (nonabelianCurvature A i j x * nonabelianCurvature A k l x).trace) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (P i j * P k l).trace := by
    have hexp : ∀ i j k l : Fin 4,
        (nonabelianCurvature A i j x * nonabelianCurvature A k l x).trace =
          (4 : ℂ)⁻¹ * (P i j * P k l).trace - (4 : ℂ)⁻¹ * (P j i * P k l).trace -
            (4 : ℂ)⁻¹ * (P i j * P l k).trace + (4 : ℂ)⁻¹ * (P j i * P l k).trace := by
      intro i j k l
      rw [hcurv_P i j, hcurv_P k l, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_sub, smul_eq_mul]; ring
    simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hswap01 fun i j k l ↦ (4 : ℂ)⁻¹ * (P i j * P k l).trace,
      hswap23 fun i j k l ↦ (4 : ℂ)⁻¹ * (P i j * P k l).trace,
      hswap01 fun i j k l ↦ (4 : ℂ)⁻¹ * (P i j * P l k).trace,
      hswap23 fun i j k l ↦ (4 : ℂ)⁻¹ * (P i j * P k l).trace]
    have h4 : (4 : ℂ) * ∑ i, ∑ j, ∑ k, ∑ l,
        (leviCivita4 i j k l : ℂ) * ((4 : ℂ)⁻¹ * (P i j * P k l).trace) =
        ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (P i j * P k l).trace := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    linear_combination h4
  rw [hLHS]
  have hexp_P : ∀ i j k l : Fin 4, (P i j * P k l).trace =
      (D i j * D k l).trace + Complex.I * (D i j * C k l).trace +
        Complex.I * (C i j * D k l).trace - (A i x * A j x * A k x * A l x).trace := by
    intro i j k l
    have hII : (Complex.I • C i j) * (Complex.I • C k l) = -(A i x * A j x * A k x * A l x) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp [C, Matrix.mul_assoc]
    have hmat : P i j * P k l = D i j * D k l + Complex.I • (D i j * C k l) +
        Complex.I • (C i j * D k l) + (Complex.I • C i j) * (Complex.I • C k l) := by
      simp only [P, Matrix.add_mul, Matrix.mul_add]; rw [Matrix.mul_smul, Matrix.smul_mul]; abel
    rw [hmat, hII, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_neg]; simp [smul_eq_mul, sub_eq_add_neg]
  simp_rw [hexp_P, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [leviCivita4_quartic_trace_eq_zero fun m ↦ A m x, sub_zero]
  have heven : ∀ (σ : Equiv.Perm (Fin 4)), Equiv.Perm.sign σ = 1 →
      ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * g i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        g (![i, j, k, l] (σ 0)) (![i, j, k, l] (σ 1))
          (![i, j, k, l] (σ 2)) (![i, j, k, l] (σ 3)) := by
    intro σ hσ g; have h := sum_leviCivita4_perm σ g; rw [hσ] at h; simpa using h
  have hDC : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (Complex.I * (D i j * C k l).trace)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) * (Complex.I * (C i j * D k l).trace) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    rw [heven σ (by simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)])
      fun i j k l ↦ Complex.I * (D i j * C k l).trace]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(by decide : σ 0 = 2), (by decide : σ 1 = 3), (by decide : σ 2 = 0), (by decide : σ 3 = 1)]
    change _ * (Complex.I * (D k l * C i j).trace) = _ * (Complex.I * (C i j * D k l).trace)
    rw [Matrix.trace_mul_comm (D k l) (C i j)]
  rw [hDC]
  have hAjAk : ∀ j k a b, DifferentiableAt ℝ (fun y ↦ (A j y * A k y) a b) x := fun j k a b ↦ by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_mul (hA1 j a m) (hA1 k m b)
  have h1d : ∀ j k l a b, DifferentiableAt ℝ (fun y ↦ (A j y * matCoordDeriv k (A l) y) a b) x :=
    fun j k l a b ↦ by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_mul (hA1 j a m) (hdA1 k l m b)
  have h2d : ∀ j k l a b, DifferentiableAt ℝ (fun y ↦ (A j y * A k y * A l y) a b) x :=
    fun j k l a b ↦ by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_mul (hAjAk j k a m) (hA1 l m b)
  have h2ds : ∀ j k l a b,
      DifferentiableAt ℝ (fun y ↦ ((2 * Complex.I / 3 : ℂ) • (A j y * A k y * A l y)) a b) x :=
    fun j k l a b ↦ (h2d j k l a b).const_mul _
  have haddd : ∀ j k l a b, DifferentiableAt ℝ (fun y ↦ (A j y * matCoordDeriv k (A l) y +
      (2 * Complex.I / 3 : ℂ) • (A j y * A k y * A l y)) a b) x :=
    fun j k l a b ↦ (h1d j k l a b).add (h2ds j k l a b)
  have htd : ∀ i j k l a b, DifferentiableAt ℝ (fun y ↦ ((leviCivita4 i j k l : ℂ) •
      (A j y * matCoordDeriv k (A l) y + (2 * Complex.I / 3 : ℂ) • (A j y * A k y * A l y))) a b)
      x := fun i j k l a b ↦ (haddd j k l a b).const_mul _
  have hRHS_expand : ∀ i : Fin 4, coordDeriv i (fun y ↦ (chernSimonsCurrent A i y).trace) x =
      ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((D i j * D k l).trace + (A j x * matCoordDeriv i (matCoordDeriv k (A l)) x).trace +
          ((2 * Complex.I / 3 : ℂ) * (D i j * A k x * A l x).trace +
            ((2 * Complex.I / 3 : ℂ) * (A j x * D i k * A l x).trace +
              (2 * Complex.I / 3 : ℂ) * (A j x * A k x * D i l).trace))) := by
    intro i
    have hcs_d : ∀ a b, DifferentiableAt ℝ (fun y ↦ chernSimonsCurrent A i y a b) x := by
      intro a b; simp only [chernSimonsCurrent_apply, Matrix.sum_apply]
      exact DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
        DifferentiableAt.fun_sum fun l _ ↦ htd i j k l a b
    rw [coordDeriv_matrix_trace i hcs_d, chernSimonsCurrent_def,
      matCoordDeriv_finset_sum Finset.univ i fun j _ a b ↦ by
        simp only [Matrix.sum_apply]
        exact DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ htd i j k l a b,
      Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matCoordDeriv_finset_sum Finset.univ i fun k _ a b ↦ by
        simp only [Matrix.sum_apply]
        exact DifferentiableAt.fun_sum fun l _ ↦ htd i j k l a b, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [matCoordDeriv_finset_sum Finset.univ i fun l _ ↦ htd i j k l, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [matCoordDeriv_smul i _ (haddd j k l), matCoordDeriv_add i (h1d j k l) (h2ds j k l),
      matCoordDeriv_smul i _ (h2d j k l), matCoordDeriv_mul i (hA1 j) (hdA1 k l),
      matCoordDeriv_mul i (hAjAk j k) (hA1 l), matCoordDeriv_mul i (hA1 j) (hA1 k)]
    simp only [Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, D]; ring
  simp_rw [hRHS_expand, mul_add, Finset.sum_add_distrib]
  have h2nd_zero : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
      (A j x * matCoordDeriv i (matCoordDeriv k (A l)) x).trace) = 0 := by
    have h := sum_leviCivita4_perm (Equiv.swap 0 2)
      fun i j k l ↦ (A j x * matCoordDeriv i (matCoordDeriv k (A l)) x).trace
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      (by decide : Equiv.swap (0 : Fin 4) 2 0 = 2),
      (by decide : Equiv.swap (0 : Fin 4) 2 1 = 1),
      (by decide : Equiv.swap (0 : Fin 4) 2 2 = 0),
      (by decide : Equiv.swap (0 : Fin 4) 2 3 = 3)] at h
    have hrhs : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        (A (![i, j, k, l] 1) x * matCoordDeriv (![i, j, k, l] 2)
            (matCoordDeriv (![i, j, k, l] 0) (A (![i, j, k, l] 3))) x).trace) =
        ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
          (A j x * matCoordDeriv i (matCoordDeriv k (A l)) x).trace := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change _ * (A j x * matCoordDeriv k (matCoordDeriv i (A l)) x).trace = _
      rw [matCoordDeriv_comm k i (hA l)]
    rw [hrhs] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h
  rw [h2nd_zero, add_zero]
  have hcub1 : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((2 * Complex.I / 3 : ℂ) * (D i j * A k x * A l x).trace)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((2 * Complex.I / 3 : ℂ) * (C i j * D k l).trace) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    rw [heven σ (by simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)])
      fun i j k l ↦ (2 * Complex.I / 3 : ℂ) * (D i j * A k x * A l x).trace]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(by decide : σ 0 = 2), (by decide : σ 1 = 3), (by decide : σ 2 = 0), (by decide : σ 3 = 1)]
    change _ * (_ * (D k l * A i x * A j x).trace) = _ * (_ * (C i j * D k l).trace)
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hcub2 : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((2 * Complex.I / 3 : ℂ) * (A j x * D i k * A l x).trace)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((2 * Complex.I / 3 : ℂ) * (C i j * D k l).trace) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3
    rw [heven σ (by simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)])
      fun i j k l ↦ (2 * Complex.I / 3 : ℂ) * (A j x * D i k * A l x).trace]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(by decide : σ 0 = 2), (by decide : σ 1 = 1), (by decide : σ 2 = 3), (by decide : σ 3 = 0)]
    change _ * (_ * (A j x * D k l * A i x).trace) = _ * (_ * (C i j * D k l).trace)
    rw [Matrix.trace_mul_comm (A j x * D k l) (A i x)]; simp [C, Matrix.mul_assoc]
  have hcub3 : (∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((2 * Complex.I / 3 : ℂ) * (A j x * A k x * D i l).trace)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leviCivita4 i j k l : ℂ) *
        ((2 * Complex.I / 3 : ℂ) * (C i j * D k l).trace) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
    rw [heven σ (by simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)])
      fun i j k l ↦ (2 * Complex.I / 3 : ℂ) * (A j x * A k x * D i l).trace]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(by decide : σ 0 = 2), (by decide : σ 1 = 0), (by decide : σ 2 = 1), (by decide : σ 3 = 3)]
    rfl
  rw [hcub1, hcub2, hcub3, add_assoc]; congr 1
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### 2. Eigenstate Berry Curvature Perturbation Formula and Band-Sum Conservation -/

/-- Off-diagonal eigenstate derivative identity: for a differentiable eigenvector family
$\hat{L}(y) |\psi(y)\rangle = \lambda(y) |\psi(y)\rangle$ near $x$ with $\hat{L}(x)$ Hermitian,
and an orthogonal eigenvector $|u\rangle$ at $x$ with eigenvalue $\lambda_u \neq \lambda(x)$,
$\langle u \mid \partial_j \psi(x)\rangle = \langle u \mid (\partial_j \hat{L}(x)) \psi(x)\rangle
/ (\lambda(x) - \lambda_u)$. -/
theorem hermitianInner_coordDeriv_eigenvector {N : ℕ}
    {L : Vec2R → Matrix (Fin N) (Fin N) ℂ} {ψ : Vec2R → Fin N → ℂ} {lam : Vec2R → ℝ}
    {u : Fin N → ℂ} {lam_u : ℝ} {x : Vec2R} (j : Fin 2)
    (hL_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) x)
    (hL_herm : (L x).IsHermitian) (hψ_diff : DifferentiableAt ℝ ψ x) (hψ_ne : ψ x ≠ 0)
    (heig_ψ : (fun y ↦ L y *ᵥ ψ y) =ᶠ[𝓝 x] fun y ↦ (lam y : ℂ) • ψ y)
    (heig_u : L x *ᵥ u = (lam_u : ℂ) • u) (horth : hermitianInner u (ψ x) = 0)
    (hne : lam x ≠ lam_u) :
    hermitianInner u (coordDeriv j ψ x) =
      hermitianInner u (matCoordDeriv j L x *ᵥ ψ x) / ((lam x - lam_u : ℝ) : ℂ) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, ψ x k ≠ 0 := by
    by_contra h; push Not at h; exact hψ_ne (funext h)
  have hψ_k : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ ψ y k) x :=
    fun k ↦ (differentiableAt_pi.mp hψ_diff) k
  have hLψ_k : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (L y *ᵥ ψ y) k) x := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_mul (hL_diff k l) (hψ_k l)
  have hlam_eq : (fun y ↦ (lam y : ℂ)) =ᶠ[𝓝 x] fun y ↦ (L y *ᵥ ψ y) k₀ * (ψ y k₀)⁻¹ := by
    filter_upwards [heig_ψ, (hψ_k k₀).continuousAt.eventually_ne hk₀] with y hy hne_y
    have hk := congr_fun hy k₀; simp only [Pi.smul_apply, smul_eq_mul] at hk
    rw [hk, mul_assoc, mul_inv_cancel₀ hne_y, mul_one]
  have hlam_diff : DifferentiableAt ℝ (fun y ↦ (lam y : ℂ)) x :=
    ((hLψ_k k₀).mul ((hψ_k k₀).inv hk₀)).congr_of_eventuallyEq hlam_eq
  have hd_eq : matCoordDeriv j L x *ᵥ ψ x + L x *ᵥ coordDeriv j ψ x =
      coordDeriv j (fun y ↦ (lam y : ℂ)) x • ψ x + (lam x : ℂ) • coordDeriv j ψ x := by
    ext k
    have hderiv_eq := coordDeriv_congr_nhds j (heig_ψ.mono fun y hy ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hy k)
    simp only [Matrix.mulVec, dotProduct] at hderiv_eq
    rw [coordDeriv_finset_sum Finset.univ j fun l _ ↦
        DifferentiableAt.fun_mul (hL_diff k l) (hψ_k l),
      coordDeriv_mul_complex j hlam_diff (hψ_k k), coordDeriv_pi_apply j hψ_diff k] at hderiv_eq
    have hlhs : ∑ l : Fin N, coordDeriv j (fun y ↦ L y k l * ψ y l) x =
        (matCoordDeriv j L x *ᵥ ψ x + L x *ᵥ coordDeriv j ψ x) k := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, matCoordDeriv_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [coordDeriv_mul_complex j (hL_diff k l) (hψ_k l), coordDeriv_pi_apply j hψ_diff l]
    rw [hlhs] at hderiv_eq
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hderiv_eq
  have hinner := congr_arg (hermitianInner u) hd_eq
  have hadd : ∀ v w : Fin N → ℂ,
      hermitianInner u (v + w) = hermitianInner u v + hermitianInner u w := fun v w ↦ by
    simp only [hermitianInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsmul_r : ∀ (c : ℂ) (v : Fin N → ℂ), hermitianInner u (c • v) = c * hermitianInner u v :=
    fun c v ↦ by
      simp only [hermitianInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsmul_l : ∀ (c : ℂ) (v : Fin N → ℂ),
      hermitianInner (c • u) v = starRingEnd ℂ c * hermitianInner u v := fun c v ↦ by
    simp only [hermitianInner_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hadd, hadd, hsmul_r, hsmul_r, horth, mul_zero, zero_add,
    hermitianInner_hermitian_mulVec hL_herm, heig_u, hsmul_l, Complex.conj_ofReal] at hinner
  have hsub : ((lam x - lam_u : ℝ) : ℂ) * hermitianInner u (coordDeriv j ψ x) =
      hermitianInner u (matCoordDeriv j L x *ᵥ ψ x) := by push_cast; linear_combination -hinner
  exact eq_div_of_mul_eq (by exact_mod_cast sub_ne_zero.mpr hne) (by rw [mul_comm, hsub])

/-- Expansion of the abelian Berry curvature in an orthonormal basis via off-diagonal derivative
overlaps: $\partial_0 A_{m,1} - \partial_1 A_{m,0} = -i \sum_{n \neq m}
(\langle \partial_0 \psi_m \mid \psi_n \rangle \langle \psi_n \mid \partial_1 \psi_m \rangle -
\langle \partial_1 \psi_m \mid \psi_n \rangle \langle \psi_n \mid \partial_0 \psi_m \rangle)$. -/
theorem abelianBerryCurvature_eq_sum_offDiag_coordDeriv {N : ℕ}
    {ψ : Fin N → Vec2R → Fin N → ℂ} {x : Vec2R} (m : Fin N)
    (hψ_c2 : ContDiffAt ℝ 2 (ψ m) x)
    (horth : ∀ a b, hermitianInner (ψ a x) (ψ b x) = if a = b then 1 else 0)
    (hnorm : (fun y ↦ hermitianInner (ψ m y) (ψ m y)) =ᶠ[𝓝 x] fun _ ↦ 1) :
    abelianBerryCurvature (ψ m) x =
      -Complex.I * ∑ n ∈ Finset.univ.erase m,
        (hermitianInner (coordDeriv 0 (ψ m) x) (ψ n x) *
            hermitianInner (ψ n x) (coordDeriv 1 (ψ m) x) -
          hermitianInner (coordDeriv 1 (ψ m) x) (ψ n x) *
            hermitianInner (ψ n x) (coordDeriv 0 (ψ m) x)) := by
  have hψ_diff : DifferentiableAt ℝ (ψ m) x := hψ_c2.differentiableAt (by norm_num)
  have hψ_k_d1 : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ ψ m y k) x :=
    fun k ↦ (differentiableAt_pi.mp hψ_diff) k
  have hψ_k_star : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (ψ m y k)) x :=
    fun k ↦ DifferentiableAt.star (hψ_k_d1 k)
  have hdψ_k_d1 : ∀ j : Fin 2, ∀ k : Fin N,
      DifferentiableAt ℝ (fun y ↦ coordDeriv j (ψ m) y k) x := fun j k ↦ by
    have hproj : (fun y ↦ coordDeriv j (ψ m) y k) = fun y ↦ fderiv ℝ (ψ m) y (stdBasis j) k := by
      ext y; simp [coordDeriv_apply]
    rw [hproj]
    let hL : (Vec2R →L[ℝ] (Fin N → ℂ)) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k).comp
        (ContinuousLinearMap.apply ℝ (Fin N → ℂ) (stdBasis j))
    exact hL.differentiableAt.comp x ((hψ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  have hd_A : ∀ i j : Fin 2, coordDeriv i (abelianBerryConnection (ψ m) j) x =
      -Complex.I * (hermitianInner (coordDeriv i (ψ m) x) (coordDeriv j (ψ m) x) +
        hermitianInner (ψ m x) (coordDeriv i (coordDeriv j (ψ m)) x)) := fun i j ↦ by
    rw [abelianBerryConnection_def]
    have hinner_d : DifferentiableAt ℝ (fun y ↦ hermitianInner (ψ m y) (coordDeriv j (ψ m) y)) x :=
      by
        simp only [hermitianInner_apply]
        exact DifferentiableAt.fun_sum fun k _ ↦
          DifferentiableAt.fun_mul (hψ_k_star k) (hdψ_k_d1 j k)
    rw [coordDeriv_const_mul i (-Complex.I) hinner_d]; congr 1
    simp only [hermitianInner_apply]
    rw [coordDeriv_finset_sum Finset.univ i fun k _ ↦
        DifferentiableAt.fun_mul (hψ_k_star k) (hdψ_k_d1 j k), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordDeriv_mul_complex i (hψ_k_star k) (hdψ_k_d1 j k),
      coordDeriv_star i (fun y ↦ ψ m y k) x, coordDeriv_pi_apply i hψ_diff k,
      coordDeriv_pi_apply i (differentiableAt_pi.mpr (hdψ_k_d1 j)) k]
  rw [abelianBerryCurvature_apply, hd_A 0 1, hd_A 1 0, coordDeriv_comm 0 1 hψ_c2]
  have hsub : -Complex.I * (hermitianInner (coordDeriv 0 (ψ m) x) (coordDeriv 1 (ψ m) x) +
        hermitianInner (ψ m x) (coordDeriv 1 (coordDeriv 0 (ψ m)) x)) -
      -Complex.I * (hermitianInner (coordDeriv 1 (ψ m) x) (coordDeriv 0 (ψ m) x) +
        hermitianInner (ψ m x) (coordDeriv 1 (coordDeriv 0 (ψ m)) x)) =
      -Complex.I * (hermitianInner (coordDeriv 0 (ψ m) x) (coordDeriv 1 (ψ m) x) -
        hermitianInner (coordDeriv 1 (ψ m) x) (coordDeriv 0 (ψ m) x)) := by ring
  rw [hsub]; congr 1
  have hcomp : ∀ u v : Fin N → ℂ,
      hermitianInner u v = ∑ n : Fin N, hermitianInner u (ψ n x) * hermitianInner (ψ n x) v := by
    intro u v; conv_lhs => rw [← orthonormal_basis_complete horth v]
    rw [hermitianInner_sum_right]; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hcomp (coordDeriv 0 (ψ m) x) (coordDeriv 1 (ψ m) x),
    hcomp (coordDeriv 1 (ψ m) x) (coordDeriv 0 (ψ m) x), ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  have hdiag : ∀ j : Fin 2, hermitianInner (coordDeriv j (ψ m) x) (ψ m x) =
      -hermitianInner (ψ m x) (coordDeriv j (ψ m) x) := fun j ↦ by
    have hd0 : coordDeriv j (fun y ↦ hermitianInner (ψ m y) (ψ m y)) x = 0 := by
      rw [coordDeriv_congr_nhds j hnorm, coordDeriv_const]
    simp only [hermitianInner_apply] at hd0
    rw [coordDeriv_finset_sum Finset.univ j fun k _ ↦
        DifferentiableAt.fun_mul (hψ_k_star k) (hψ_k_d1 k)] at hd0
    have hsplit : ∑ k : Fin N, coordDeriv j (fun y ↦ starRingEnd ℂ (ψ m y k) * ψ m y k) x =
        hermitianInner (coordDeriv j (ψ m) x) (ψ m x) +
          hermitianInner (ψ m x) (coordDeriv j (ψ m) x) := by
      simp only [hermitianInner_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [coordDeriv_mul_complex j (hψ_k_star k) (hψ_k_d1 k),
          coordDeriv_star j (fun y ↦ ψ m y k) x, coordDeriv_pi_apply j hψ_diff k]
    rw [hsplit] at hd0; exact eq_neg_of_add_eq_zero_left hd0
  rw [hdiag 0, hdiag 1]; ring

/-- Perturbative Berry curvature formula in terms of derivatives of the Hermitian operator
$\hat{L}$: for a $C^2$ eigenmode $|\psi_m\rangle$ of a locally Hermitian eigenbasis with distinct
eigenvalues at $x$,
$\Omega_m(x) = -i \sum_{n \neq m} \frac{\langle \psi_m \mid \partial_0 \hat{L} \mid \psi_n \rangle
\langle \psi_n \mid \partial_1 \hat{L} \mid \psi_m \rangle -
\langle \psi_m \mid \partial_1 \hat{L} \mid \psi_n \rangle
\langle \psi_n \mid \partial_0 \hat{L} \mid \psi_m \rangle}{(\lambda_m - \lambda_n)^2}$. -/
theorem abelianBerryCurvature_eq_perturbation_sum {N : ℕ}
    {L : Vec2R → Matrix (Fin N) (Fin N) ℂ} {ψ : Fin N → Vec2R → Fin N → ℂ}
    {lam : Fin N → Vec2R → ℝ} {x : Vec2R} (m : Fin N)
    (hL_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) x)
    (hL_herm : (fun y ↦ (L y)ᴴ) =ᶠ[𝓝 x] L) (hψ_c2 : ContDiffAt ℝ 2 (ψ m) x)
    (horth : ∀ a b, hermitianInner (ψ a x) (ψ b x) = if a = b then 1 else 0)
    (hnorm : (fun y ↦ hermitianInner (ψ m y) (ψ m y)) =ᶠ[𝓝 x] fun _ ↦ 1)
    (heig_m : (fun y ↦ L y *ᵥ ψ m y) =ᶠ[𝓝 x] fun y ↦ (lam m y : ℂ) • ψ m y)
    (heig_x : ∀ n, L x *ᵥ ψ n x = (lam n x : ℂ) • ψ n x)
    (hdist : ∀ n, n ≠ m → lam m x ≠ lam n x) :
    abelianBerryCurvature (ψ m) x =
      -Complex.I * ∑ n ∈ Finset.univ.erase m,
        (hermitianInner (ψ m x) (matCoordDeriv 0 L x *ᵥ ψ n x) *
            hermitianInner (ψ n x) (matCoordDeriv 1 L x *ᵥ ψ m x) -
          hermitianInner (ψ m x) (matCoordDeriv 1 L x *ᵥ ψ n x) *
            hermitianInner (ψ n x) (matCoordDeriv 0 L x *ᵥ ψ m x)) /
          ((lam m x - lam n x : ℝ) : ℂ) ^ 2 := by
  rw [abelianBerryCurvature_eq_sum_offDiag_coordDeriv m hψ_c2 horth hnorm]; congr 1
  have hLx_herm : (L x).IsHermitian := hL_herm.self_of_nhds
  have hdL_herm : ∀ j : Fin 2, (matCoordDeriv j L x).IsHermitian := fun j ↦ by
    change (matCoordDeriv j L x)ᴴ = matCoordDeriv j L x
    rw [← matCoordDeriv_conjTranspose j L x, matCoordDeriv_congr_nhds j hL_herm]
  have hψ_ne : ψ m x ≠ 0 := fun h0 ↦ by
    have h1 := horth m m; rw [h0] at h1; simp [hermitianInner_apply] at h1
  have hψ_diff : DifferentiableAt ℝ (ψ m) x := hψ_c2.differentiableAt (by norm_num)
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≠ m := (Finset.mem_erase.mp hn).1
  have hid : ∀ j : Fin 2, hermitianInner (ψ n x) (coordDeriv j (ψ m) x) =
      hermitianInner (ψ n x) (matCoordDeriv j L x *ᵥ ψ m x) / ((lam m x - lam n x : ℝ) : ℂ) :=
    fun j ↦ hermitianInner_coordDeriv_eigenvector j hL_diff hLx_herm hψ_diff hψ_ne heig_m
      (heig_x n) (by simpa [hnm] using horth n m) (hdist n hnm)
  have hconj : ∀ j : Fin 2, hermitianInner (coordDeriv j (ψ m) x) (ψ n x) =
      hermitianInner (ψ m x) (matCoordDeriv j L x *ᵥ ψ n x) / ((lam m x - lam n x : ℝ) : ℂ) :=
    fun j ↦ by
      rw [← hermitianInner_conj_symm (ψ n x) (coordDeriv j (ψ m) x), hid j, map_div₀,
        Complex.conj_ofReal, hermitianInner_conj_symm,
        hermitianInner_hermitian_mulVec (hdL_herm j)]
  rw [hid 0, hid 1, hconj 0, hconj 1]; ring

/-- Pure algebraic antisymmetry identity behind total first Chern number conservation: for
distinct eigenvalues $\lambda_m \neq \lambda_n$ ($m \neq n$), summing
$(\langle v_m \mid L_0 v_n \rangle \langle v_n \mid L_1 v_m \rangle -
\langle v_m \mid L_1 v_n \rangle \langle v_n \mid L_0 v_m \rangle) / (\lambda_m - \lambda_n)^2$
over all distinct pairs $m \neq n$ vanishes identically. -/
theorem sum_perturbation_numerator_eq_zero {N : ℕ}
    (L₀ L₁ : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → Fin N → ℂ) (lam : Fin N → ℝ)
    (hdist : ∀ m n : Fin N, m ≠ n → lam m ≠ lam n) :
    -Complex.I * ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
      (hermitianInner (v m) (L₀ *ᵥ v n) * hermitianInner (v n) (L₁ *ᵥ v m) -
        hermitianInner (v m) (L₁ *ᵥ v n) * hermitianInner (v n) (L₀ *ᵥ v m)) /
        ((lam m - lam n : ℝ) : ℂ) ^ 2 = 0 := by
  let F : Fin N → Fin N → ℂ := fun m n ↦
    if m ≠ n then
      (hermitianInner (v m) (L₀ *ᵥ v n) * hermitianInner (v n) (L₁ *ᵥ v m) -
        hermitianInner (v m) (L₁ *ᵥ v n) * hermitianInner (v n) (L₀ *ᵥ v m)) /
        ((lam m - lam n : ℝ) : ℂ) ^ 2
    else 0
  have hrew : (∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
      (hermitianInner (v m) (L₀ *ᵥ v n) * hermitianInner (v n) (L₁ *ᵥ v m) -
        hermitianInner (v m) (L₁ *ᵥ v n) * hermitianInner (v n) (L₀ *ᵥ v m)) /
        ((lam m - lam n : ℝ) : ℂ) ^ 2) = ∑ m : Fin N, ∑ n : Fin N, F m n := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    have hdiag : F m m = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (h rfl)
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hmn : m ≠ n := (Finset.mem_erase.mp hn).1.symm
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hmn)).symm
  have hanti : ∀ m n : Fin N, F m n = -F n m := by
    intro m n
    dsimp only [F]
    split_ifs with hmn hnm hnm
    · have hne : ((lam m - lam n : ℝ) : ℂ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (by exact_mod_cast sub_ne_zero.mpr (hdist m n hmn))
      have hsq : ((lam n - lam m : ℝ) : ℂ) ^ 2 = ((lam m - lam n : ℝ) : ℂ) ^ 2 := by
        push_cast; ring
      rw [hsq, ← neg_div, eq_div_iff hne, div_mul_cancel₀ _ hne]
      ring
    · exact False.elim (hnm hmn.symm)
    · exact False.elim (hmn hnm.symm)
    · exact neg_zero.symm
  have hsum : (∑ m : Fin N, ∑ n : Fin N, F m n) = 0 := by
    have hself : (∑ m : Fin N, ∑ n : Fin N, F m n) = -(∑ m : Fin N, ∑ n : Fin N, F m n) := by
      calc (∑ m : Fin N, ∑ n : Fin N, F m n)
          = ∑ n : Fin N, ∑ m : Fin N, F m n := Finset.sum_comm
        _ = ∑ n : Fin N, ∑ m : Fin N, (-F n m) :=
            Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ hanti m n
        _ = -(∑ n : Fin N, ∑ m : Fin N, F n m) := by simp [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ m : Fin N, ∑ n : Fin N, F m n) = 0 := by
      calc (2 : ℂ) * _ = _ + _ := two_mul _
        _ = _ + -_ := by rw [← hself]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hrew, hsum, mul_zero]

private example :
    let L₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let L₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
    let v : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
    let lam : Fin 2 → ℝ := ![1, 2]
    L₀ ≠ 0 ∧ L₁ ≠ 0 ∧ L₀.IsHermitian ∧ L₁.IsHermitian ∧
      (∀ a b : Fin 2, hermitianInner (v a) (v b) = if a = b then 1 else 0) ∧
      -Complex.I * ∑ m : Fin 2, ∑ n ∈ Finset.univ.erase m,
        (hermitianInner (v m) (L₀ *ᵥ v n) * hermitianInner (v n) (L₁ *ᵥ v m) -
          hermitianInner (v m) (L₁ *ᵥ v n) * hermitianInner (v n) (L₀ *ᵥ v m)) /
          ((lam m - lam n : ℝ) : ℂ) ^ 2 = 0 := by
  intro L₀ L₁ v lam
  have hL₀_ne : L₀ ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [L₀] at h01
  have hL₁_ne : L₁ ≠ 0 := fun h ↦ by
    have h10 := congr_fun (congr_fun h 1) 0
    simp [L₁] at h10
  have hL₀_herm : L₀.IsHermitian := by
    change L₀ᴴ = L₀
    ext i j; fin_cases i <;> fin_cases j <;> simp [L₀, Matrix.conjTranspose_apply]
  have hL₁_herm : L₁.IsHermitian := by
    change L₁ᴴ = L₁
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L₁, Matrix.conjTranspose_apply, Complex.conj_I]
  have hv_orth : ∀ a b : Fin 2, hermitianInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [v, hermitianInner_apply, Fin.sum_univ_two]
  have hdist : ∀ m n : Fin 2, m ≠ n → lam m ≠ lam n := by
    intro m n hmn
    fin_cases m <;> fin_cases n <;> simp_all [lam]
  exact ⟨hL₀_ne, hL₁_ne, hL₀_herm, hL₁_herm, hv_orth,
    sum_perturbation_numerator_eq_zero L₀ L₁ v lam hdist⟩

/-- Vanishing sum of Berry curvatures over all non-degenerate eigenbands at a point $x$. -/
theorem sum_abelianBerryCurvature_eigenbasis_eq_zero {N : ℕ}
    {L : Vec2R → Matrix (Fin N) (Fin N) ℂ} {ψ : Fin N → Vec2R → Fin N → ℂ}
    {lam : Fin N → Vec2R → ℝ} {x : Vec2R}
    (hL_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) x)
    (hL_herm : (fun y ↦ (L y)ᴴ) =ᶠ[𝓝 x] L) (hψ_c2 : ∀ m, ContDiffAt ℝ 2 (ψ m) x)
    (horth : ∀ a b, hermitianInner (ψ a x) (ψ b x) = if a = b then 1 else 0)
    (hnorm : ∀ m, (fun y ↦ hermitianInner (ψ m y) (ψ m y)) =ᶠ[𝓝 x] fun _ ↦ 1)
    (heig : ∀ m, (fun y ↦ L y *ᵥ ψ m y) =ᶠ[𝓝 x] fun y ↦ (lam m y : ℂ) • ψ m y)
    (hdist : ∀ m n, m ≠ n → lam m x ≠ lam n x) :
    ∑ m : Fin N, abelianBerryCurvature (ψ m) x = 0 := by
  have hrew : ∀ m : Fin N, abelianBerryCurvature (ψ m) x =
      -Complex.I * ∑ n ∈ Finset.univ.erase m,
        (hermitianInner (ψ m x) (matCoordDeriv 0 L x *ᵥ ψ n x) *
            hermitianInner (ψ n x) (matCoordDeriv 1 L x *ᵥ ψ m x) -
          hermitianInner (ψ m x) (matCoordDeriv 1 L x *ᵥ ψ n x) *
            hermitianInner (ψ n x) (matCoordDeriv 0 L x *ᵥ ψ m x)) /
          ((lam m x - lam n x : ℝ) : ℂ) ^ 2 :=
    fun m ↦ abelianBerryCurvature_eq_perturbation_sum m hL_diff hL_herm (hψ_c2 m) horth (hnorm m)
      (heig m) (fun n ↦ (heig n).self_of_nhds) fun n hnm ↦ hdist m n hnm.symm
  simp_rw [hrew, ← Finset.mul_sum]
  exact sum_perturbation_numerator_eq_zero (matCoordDeriv 0 L x) (matCoordDeriv 1 L x)
    (fun n ↦ ψ n x) (fun n ↦ lam n x) hdist

/-- Vanishing sum of first Chern densities over all non-degenerate eigenbands at $x$. -/
theorem sum_firstChernDensity_eigenbasis_eq_zero {N : ℕ}
    {L : Vec2R → Matrix (Fin N) (Fin N) ℂ} {ψ : Fin N → Vec2R → Fin N → ℂ}
    {lam : Fin N → Vec2R → ℝ} {x : Vec2R}
    (hL_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) x)
    (hL_herm : (fun y ↦ (L y)ᴴ) =ᶠ[𝓝 x] L) (hψ_c2 : ∀ m, ContDiffAt ℝ 2 (ψ m) x)
    (horth : ∀ a b, hermitianInner (ψ a x) (ψ b x) = if a = b then 1 else 0)
    (hnorm : ∀ m, (fun y ↦ hermitianInner (ψ m y) (ψ m y)) =ᶠ[𝓝 x] fun _ ↦ 1)
    (heig : ∀ m, (fun y ↦ L y *ᵥ ψ m y) =ᶠ[𝓝 x] fun y ↦ (lam m y : ℂ) • ψ m y)
    (hdist : ∀ m n, m ≠ n → lam m x ≠ lam n x) :
    ∑ m : Fin N, firstChernDensity (ψ m) x = 0 := by
  simp_rw [firstChernDensity_apply, ← Finset.mul_sum]
  rw [sum_abelianBerryCurvature_eigenbasis_eq_zero hL_diff hL_herm hψ_c2 horth hnorm heig hdist,
    mul_zero]

/-- Conservation of total first Chern number: integrating the first Chern density of each band
over any domain $S \subseteq \mathbb{R}^2$ on which the eigenbasis is non-degenerate and
integrable gives $\sum_m \int_S c_{1,m}(x)\,d\mu(x) = 0$. -/
theorem sum_integral_firstChernDensity_eigenbasis_eq_zero {N : ℕ}
    {L : Vec2R → Matrix (Fin N) (Fin N) ℂ} {ψ : Fin N → Vec2R → Fin N → ℂ}
    {lam : Fin N → Vec2R → ℝ} {S : Set Vec2R} {μ : Measure Vec2R}
    (hint : ∀ m, IntegrableOn (firstChernDensity (ψ m)) S μ)
    (hL_diff : ∀ x ∈ S, ∀ a b, DifferentiableAt ℝ (fun y ↦ L y a b) x)
    (hL_herm : ∀ x ∈ S, (fun y ↦ (L y)ᴴ) =ᶠ[𝓝 x] L)
    (hψ_c2 : ∀ x ∈ S, ∀ m, ContDiffAt ℝ 2 (ψ m) x)
    (horth : ∀ x ∈ S, ∀ a b, hermitianInner (ψ a x) (ψ b x) = if a = b then 1 else 0)
    (hnorm : ∀ x ∈ S, ∀ m, (fun y ↦ hermitianInner (ψ m y) (ψ m y)) =ᶠ[𝓝 x] fun _ ↦ 1)
    (heig : ∀ x ∈ S, ∀ m, (fun y ↦ L y *ᵥ ψ m y) =ᶠ[𝓝 x] fun y ↦ (lam m y : ℂ) • ψ m y)
    (hdist : ∀ x ∈ S, ∀ m n, m ≠ n → lam m x ≠ lam n x) :
    ∑ m : Fin N, ∫ x in S, firstChernDensity (ψ m) x ∂μ = 0 := by
  rw [← integral_finsetSum Finset.univ fun m _ ↦ hint m]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
    sum_firstChernDensity_eigenbasis_eq_zero (hL_diff x hx) (hL_herm x hx) (hψ_c2 x hx)
      (horth x hx) (hnorm x hx) (heig x hx) (hdist x hx)

end Papers.arxiv_2202_08643
