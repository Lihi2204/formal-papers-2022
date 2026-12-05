/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.PoissonKernelEstimates
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Growth and Closed-Ball Hölder Estimates for the Ball Dirichlet Problem

This module proves harmonic polynomial extension of shifted multi-index monomials from the unit
sphere $\mathcal{S}$ to $\mathbb{R}^N$, establishes the boundary-distance derivative growth
estimate for solutions of `IsBallDirichletSolution` when $|\beta| > k + \alpha$, and deduces
closed-ball $C^{k+\alpha}(\overline{B})$ regularity and a priori norm bounds for all
$k \in \mathbb{N}$ and $\alpha \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2212_00413.exists_harmonic_poly_eq_multiMonomial_on_sphere`,
  `Papers.arxiv_2212_00413.multiDeriv_ballPoissonIntegral_multiMonomial_eq_zero`.
* `Papers.arxiv_2212_00413.exists_multiDeriv_ballDirichlet_le`.
* `Papers.arxiv_2212_00413.exists_ckHolderNorm_ballDirichlet_le`,
  `Papers.arxiv_2212_00413.exists_ckHolderNorm_one_ballDirichlet_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 2.1
, ,
, , and Section 3.1
.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_00413

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian NNReal

variable {N : ℕ}

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Harmonic Polynomial Extension of Monomials on the Unit Sphere -/

private def polyDegSubmodule (N d : ℕ) : Submodule ℝ (Euc N → ℝ) where
  carrier := {p | ContDiff ℝ (⊤ : ℕ∞) p ∧ ∀ x, iteratedFDeriv ℝ (d + 1) p x = 0}
  zero_mem' := ⟨contDiff_const, fun _ ↦ by simp⟩
  add_mem' {u v} hu hv := ⟨hu.1.add hv.1, fun x ↦ by
    rw [iteratedFDeriv_add_apply (hu.1.contDiffAt.of_le (by simp))
      (hv.1.contDiffAt.of_le (by simp)), hu.2 x, hv.2 x, add_zero]⟩
  smul_mem' c {u} hu := ⟨show ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c • u y) from
    ContDiff.const_smul c hu.1, fun x ↦ by
      rw [iteratedFDeriv_const_smul_apply (hu.1.contDiffAt.of_le (by simp)), hu.2 x, smul_zero]⟩

private theorem iteratedFDeriv_eq_zero_of_ge {m : ℕ} {f : Euc N → ℝ}
    (h0 : ∀ x, iteratedFDeriv ℝ m f x = 0) {n : ℕ} (hmn : m ≤ n) :
    ∀ x, iteratedFDeriv ℝ n f x = 0 := by
  induction hmn with
  | refl => exact h0
  | @step _ _ ih =>
    intro x; rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih,
      fderiv_const_apply 0, map_zero]

private theorem polyDegSubmodule_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    polyDegSubmodule N d₁ ≤ polyDegSubmodule N d₂ := fun _ hp ↦
  ⟨hp.1, iteratedFDeriv_eq_zero_of_ge hp.2 (Nat.succ_le_succ h)⟩

private theorem multiDeriv_eq_zero_of_mem_polyDeg {d : ℕ} {p : Euc N → ℝ}
    (hp : p ∈ polyDegSubmodule N d) {β : Fin N → ℕ} (hβ : d < multiOrder β) : multiDeriv β p = 0 :=
  funext fun x ↦ by rw [multiDeriv_def, iteratedFDeriv_eq_zero_of_ge hp.2 hβ x]; rfl

private theorem mul_mem_polyDegSubmodule {d₁ d₂ : ℕ} {p q : Euc N → ℝ}
    (hp : p ∈ polyDegSubmodule N d₁) (hq : q ∈ polyDegSubmodule N d₂) :
    (fun x ↦ p x * q x) ∈ polyDegSubmodule N (d₁ + d₂) := by
  refine ⟨hp.1.mul hq.1, fun x ↦ norm_le_zero_iff.mp <|
    (norm_iteratedFDeriv_mul_le hp.1 hq.1 x (n := d₁ + d₂ + 1) (by simp)).trans ?_⟩
  rw [Finset.sum_eq_zero]; intro i _
  by_cases hi : d₁ + 1 ≤ i
  · simp [iteratedFDeriv_eq_zero_of_ge hp.2 hi x]
  · simp [iteratedFDeriv_eq_zero_of_ge hq.2 (show d₂ + 1 ≤ d₁ + d₂ + 1 - i by omega) x]

private theorem const_mem_polyDegSubmodule (c : ℝ) : (fun _ ↦ c) ∈ polyDegSubmodule N 0 :=
  ⟨contDiff_const, fun _ ↦ by rw [iteratedFDeriv_succ_const]; rfl⟩

private theorem sub_coord_pow_mem_polyDegSubmodule (i : Fin N) (c : ℝ) :
    ∀ m : ℕ, (fun x : Euc N ↦ (x i - c) ^ m) ∈ polyDegSubmodule N m
  | 0 => by simpa using const_mem_polyDegSubmodule (N := N) 1
  | m + 1 => by
    let L : Euc N →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i
    let e0 := (continuousMultilinearCurryFin0 ℝ (Euc N) ℝ).symm
    have h1 : (fun x : Euc N ↦ x i - c) ∈ polyDegSubmodule N 1 := by
      refine ⟨L.contDiff.sub contDiff_const, fun x ↦ ?_⟩
      have hf0 : fderiv ℝ (iteratedFDeriv ℝ 0 (fun y ↦ L y - c)) =
          fun _ ↦ e0.toContinuousLinearMap.comp L := funext fun y ↦
        (e0.toContinuousLinearMap.hasFDerivAt.comp y (L.hasFDerivAt.sub_const c)).fderiv
      change iteratedFDeriv ℝ 2 (fun y ↦ L y - c) x = 0
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        iteratedFDeriv_succ_eq_comp_left, hf0, Function.comp_def, fderiv_const_apply, map_zero]
    simpa [pow_succ] using mul_mem_polyDegSubmodule (sub_coord_pow_mem_polyDegSubmodule i c m) h1

private theorem shifted_multiMonomial_mem_polyDeg (x₀ : Euc N) (γ : Fin N → ℕ) :
    (fun y ↦ multiMonomial (y - x₀) γ) ∈ polyDegSubmodule N (multiOrder γ) := by
  suffices ∀ s : Finset (Fin N), (fun y : Euc N ↦ ∏ i ∈ s, (y i - x₀ i) ^ γ i) ∈
      polyDegSubmodule N (∑ i ∈ s, γ i) by
    rw [funext fun y ↦ multiMonomial_def (y - x₀) γ, multiOrder_def]; exact this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_polyDegSubmodule (N := N) 1
  | @insert i s hi ih =>
    simpa [Finset.prod_insert hi, Finset.sum_insert hi] using
      mul_mem_polyDegSubmodule (sub_coord_pow_mem_polyDegSubmodule i (x₀ i) (γ i)) ih

private theorem norm_sq_sub_one_mul_mem_polyDeg {d : ℕ} {q : Euc N → ℝ}
    (hq : q ∈ polyDegSubmodule N d) :
    (fun x ↦ (‖x‖ ^ 2 - 1) * q x) ∈ polyDegSubmodule N (d + 2) := by
  have hsq : (fun x : Euc N ↦ ‖x‖ ^ 2 - 1) ∈ polyDegSubmodule N 2 := by
    rw [show (fun x : Euc N ↦ ‖x‖ ^ 2 - 1) =
      (∑ i : Fin N, fun x ↦ (x i - 0) ^ 2) - fun _ ↦ (1 : ℝ) from
      funext fun x ↦ by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] ]
    exact (polyDegSubmodule N 2).sub_mem
      ((polyDegSubmodule N 2).sum_mem fun i _ ↦ sub_coord_pow_mem_polyDegSubmodule i 0 2)
      (polyDegSubmodule_mono (Nat.zero_le 2) (const_mem_polyDegSubmodule 1))
  simpa [Nat.add_comm] using mul_mem_polyDegSubmodule hsq hq

private theorem contDiff_multiDeriv (γ : Fin N → ℕ) {p : Euc N → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) : ContDiff ℝ (⊤ : ℕ∞) (multiDeriv γ p) := by
  rw [funext fun x ↦ multiDeriv_def γ p x]
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ (multiIndexTuple γ)).contDiff.comp
    (hp.iteratedFDeriv_right (by simp))

private theorem multiDeriv_multiDeriv :
    ∀ (m : ℕ) {γ : Fin N → ℕ}, multiOrder γ = m → ∀ (β : Fin N → ℕ) {p : Euc N → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) p → multiDeriv γ (multiDeriv β p) = multiDeriv (β + γ) p
  | 0, γ, hγ, _, _, _ => by
    have hγ0 : γ = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
        (multiOrder_def γ ▸ hγ))
    subst hγ0; simp [funext (multiDeriv_zero _)]
  | m + 1, γ, hγ, β, p, hp => by
    have hex : ∃ i : Fin N, 0 < γ i := by
      by_contra! h
      have h0 : multiOrder γ = 0 := by
        rw [multiOrder_def]; exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨i, hi⟩ := hex; set γ' := Function.update γ i (γ i - 1)
    have hdecomp : γ = γ' + Pi.single i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp [γ']; omega
      · simp [γ', hj]
    have hord' : multiOrder γ' = m := by
      have := congrArg multiOrder hdecomp; rw [multiOrder_add, multiOrder_single, hγ] at this; omega
    rw [hdecomp, ← add_assoc]; funext x
    rw [multiDeriv_add_single γ' i ((contDiff_multiDeriv β hp).contDiffAt.of_le (by simp)),
      multiDeriv_multiDeriv m hord' β hp,
      multiDeriv_add_single (β + γ') i (hp.contDiffAt.of_le (by simp))]

private theorem multiOrder_two_smul_single (i : Fin N) :
    multiOrder (2 • (Pi.single i 1 : Fin N → ℕ)) = 2 := by
  rw [show (2 • (Pi.single i 1 : Fin N → ℕ)) = Pi.single i 2 by
    ext j; by_cases hj : j = i <;> simp [hj], multiOrder_single]

private theorem laplacian_mem_polyDeg {d : ℕ} {p : Euc N → ℝ}
    (hp : p ∈ polyDegSubmodule N (d + 2)) : (fun x ↦ Δ p x) ∈ polyDegSubmodule N d := by
  rw [funext fun x ↦ laplacian_eq_sum_multiDeriv p x,
    show (fun x ↦ ∑ i : Fin N, multiDeriv (2 • (Pi.single i 1 : Fin N → ℕ)) p x) =
      ∑ i : Fin N, multiDeriv (2 • (Pi.single i 1 : Fin N → ℕ)) p from
      funext fun x ↦ (Finset.sum_apply x Finset.univ _).symm]
  refine (polyDegSubmodule N d).sum_mem fun i _ ↦ ⟨contDiff_multiDeriv _ hp.1, fun x ↦ ?_⟩
  rw [iteratedFDeriv_eq_multiIndexReconstruct
    ((contDiff_multiDeriv _ hp.1).contDiffAt.of_le (by simp))]
  ext v; rw [multiIndexReconstruct_apply]; refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [congrFun (multiDeriv_multiDeriv (d + 1) (multiOrder_coordHist f) _ hp.1) x,
    congrFun (multiDeriv_eq_zero_of_mem_polyDeg hp ?_) x, Pi.zero_apply, zero_mul]
  rw [multiOrder_add, multiOrder_two_smul_single, multiOrder_coordHist]; omega

private theorem laplacian_add_of_contDiffAt {u v : Euc N → ℝ} {x : Euc N}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) : Δ (u + v) x = Δ u x + Δ v x := by
  simp_rw [laplacian_eq_sum_multiDeriv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦
    multiDeriv_add _ (by rwa [multiOrder_two_smul_single]) (by rwa [multiOrder_two_smul_single])

private theorem laplacian_smul_of_contDiffAt (c : ℝ) {u : Euc N → ℝ} {x : Euc N}
    (hu : ContDiffAt ℝ 2 u x) : Δ (c • u) x = c * Δ u x := by
  simp_rw [laplacian_eq_sum_multiDeriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ multiDeriv_smul _ c (by rwa [multiOrder_two_smul_single])

private theorem multiDeriv_sub_smooth (β : Fin N → ℕ) {u v : Euc N → ℝ} {x : Euc N}
    (hu : ContDiffAt ℝ (multiOrder β) u x) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    multiDeriv β (u - v) x = multiDeriv β u x - multiDeriv β v x := by
  have hnv : ContDiff ℝ (⊤ : ℕ∞) ((-1 : ℝ) • v) := ContDiff.const_smul (-1 : ℝ) (f := v) hv
  rw [show u - v = u + (-1 : ℝ) • v by ext; simp [sub_eq_add_neg],
    multiDeriv_add β hu (hnv.contDiffAt.of_le (by simp)),
    multiDeriv_smul β (-1) (hv.contDiffAt.of_le (by simp))]; ring

private theorem laplacian_sub_smooth {u v : Euc N → ℝ} {x : Euc N}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiff ℝ (⊤ : ℕ∞) v) : Δ (u - v) x = Δ u x - Δ v x := by
  simp_rw [laplacian_eq_sum_multiDeriv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦
    multiDeriv_sub_smooth _ (by rwa [multiOrder_two_smul_single]) hv

private theorem eq_zero_of_mem_polyDeg_of_multiDeriv_zero {d : ℕ} {q : Euc N → ℝ}
    (hq : q ∈ polyDegSubmodule N d) (h0 : ∀ γ ∈ multiIndicesLe N d, multiDeriv γ q 0 = 0) :
    q = 0 := by
  funext x
  have htay := taylor_integral_ball d (hq.1.contDiffOn.of_le (by simp))
    (mem_ball_self (show (0 : ℝ) < ‖x‖ + 1 by positivity))
    (by simp : x ∈ Metric.ball (0 : Euc N) (‖x‖ + 1))
  rw [htay, Finset.sum_eq_zero (fun γ hγ ↦ by simp [h0 γ hγ]), zero_add,
    Finset.sum_eq_zero (fun γ hγ ↦ ?_), mul_zero, Pi.zero_apply]
  simp [congrFun (multiDeriv_eq_zero_of_mem_polyDeg hq
    (by rw [mem_multiIndicesEq.mp hγ]; exact Nat.lt_succ_self d)) _]

private theorem finiteDimensional_polyDegSubmodule (N d : ℕ) :
    FiniteDimensional ℝ (polyDegSubmodule N d) := by
  let jet0 : polyDegSubmodule N d →ₗ[ℝ] (multiIndicesLe N d → ℝ) :=
    { toFun := fun q γ ↦ multiDeriv γ.1 q.1 0
      map_add' := fun q₁ q₂ ↦ funext fun γ ↦ multiDeriv_add γ.1
        (q₁.2.1.contDiffAt.of_le (by simp)) (q₂.2.1.contDiffAt.of_le (by simp))
      map_smul' := fun c q ↦ funext fun γ ↦ multiDeriv_smul γ.1 c
        (q.2.1.contDiffAt.of_le (by simp)) }
  refine FiniteDimensional.of_injective jet0 fun q₁ q₂ h ↦ ?_
  rw [← sub_eq_zero] at h ⊢; rw [← map_sub] at h
  exact Subtype.ext <| eq_zero_of_mem_polyDeg_of_multiDeriv_zero (q₁ - q₂).2 fun γ hγ ↦
    congrFun h ⟨γ, hγ⟩

private theorem exists_harmonic_poly_eq_on_sphere (hN : 2 ≤ N) (m : ℕ) {p : Euc N → ℝ}
    (hp : p ∈ polyDegSubmodule N m) :
    ∃ h ∈ polyDegSubmodule N m,
      (∀ x, Δ h x = 0) ∧ (∀ y ∈ Metric.sphere (0 : Euc N) 1, h y = p y) := by
  by_cases hm : m < 2
  · refine ⟨p, hp, fun x ↦ ?_, fun _ _ ↦ rfl⟩
    rw [laplacian_eq_sum_multiDeriv]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact congrFun (multiDeriv_eq_zero_of_mem_polyDeg hp
      (by rw [multiOrder_two_smul_single]; exact hm)) x
  · set d := m - 2; rw [show m = d + 2 by omega] at hp ⊢
    have : FiniteDimensional ℝ (polyDegSubmodule N d) := finiteDimensional_polyDegSubmodule N d
    let mulQ : (Euc N → ℝ) → (Euc N → ℝ) := fun q z ↦ (‖z‖ ^ 2 - 1) * q z
    let T : polyDegSubmodule N d →ₗ[ℝ] polyDegSubmodule N d :=
      { toFun := fun q ↦ ⟨fun x ↦ Δ (mulQ q.1) x,
          laplacian_mem_polyDeg (norm_sq_sub_one_mul_mem_polyDeg q.2)⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext <| funext fun x ↦ by
          change Δ (mulQ (q₁.1 + q₂.1)) x = Δ (mulQ q₁.1) x + Δ (mulQ q₂.1) x
          rw [show mulQ (q₁.1 + q₂.1) = mulQ q₁.1 + mulQ q₂.1 from funext fun _ ↦ mul_add _ _ _,
            laplacian_add_of_contDiffAt
              ((norm_sq_sub_one_mul_mem_polyDeg q₁.2).1.contDiffAt.of_le (by simp))
              ((norm_sq_sub_one_mul_mem_polyDeg q₂.2).1.contDiffAt.of_le (by simp))]
        map_smul' := fun c q ↦ Subtype.ext <| funext fun x ↦ by
          change Δ (mulQ (c • q.1)) x = c * Δ (mulQ q.1) x
          rw [show mulQ (c • q.1) = c • mulQ q.1 from funext fun _ ↦ by simp [mulQ, mul_left_comm],
            laplacian_smul_of_contDiffAt c
              ((norm_sq_sub_one_mul_mem_polyDeg q.2).1.contDiffAt.of_le (by simp))] }
    have hinj : Function.Injective T := fun q₁ q₂ hT ↦ by
      rw [← sub_eq_zero] at hT ⊢; rw [← map_sub] at hT; set q := q₁ - q₂
      have hu_cd := (norm_sq_sub_one_mul_mem_polyDeg q.2).1
      have hsol : IsBallDirichletSolution (fun _ ↦ 0) (mulQ q.1) :=
        (isBallDirichletSolution_def _ _).mpr ⟨hu_cd.continuous.continuousOn,
          hu_cd.contDiffOn.of_le (by simp), fun x _ ↦ congrFun (congrArg Subtype.val hT) x,
          fun y hy ↦ by simp [mulQ, mem_sphere_zero_iff_norm.mp hy]⟩
      have hball := eqOn_ballPoissonIntegral_of_isBallDirichletSolution (by omega) hsol
      have hq_ev : q.1 =ᶠ[𝓝 (0 : Euc N)] 0 :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦ by
          have h0 : mulQ q.1 z = 0 := by rw [hball hz, TauCeti.ballPoissonIntegral_def]; simp
          have hnz : ‖z‖ ^ 2 - 1 ≠ 0 := by
            have hz1 := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
          exact (mul_eq_zero.mp h0).resolve_left hnz
      exact Subtype.ext <| eq_zero_of_mem_polyDeg_of_multiDeriv_zero q.2 fun γ _ ↦ by
        rw [multiDeriv_def, (hq_ev.iteratedFDeriv ℝ (multiOrder γ)).eq_of_nhds]; simp
    obtain ⟨q, hq⟩ :=
      LinearMap.surjective_of_injective hinj ⟨fun x ↦ Δ p x, laplacian_mem_polyDeg hp⟩
    refine ⟨p - mulQ q.1, (polyDegSubmodule N (d + 2)).sub_mem hp
      (norm_sq_sub_one_mul_mem_polyDeg q.2), fun x ↦ ?_,
      fun y hy ↦ by simp [mulQ, mem_sphere_zero_iff_norm.mp hy]⟩
    rw [laplacian_sub_smooth (hp.1.contDiffAt.of_le (by simp))
      (norm_sq_sub_one_mul_mem_polyDeg q.2).1]
    have hTx := congrFun (congrArg Subtype.val hq) x
    change Δ (mulQ q.1) x = Δ p x at hTx; linarith

/-- Every shifted multi-index monomial $y \mapsto (y - x_0)^\gamma$ on the unit sphere ($N \ge 2$)
extends to a smooth harmonic polynomial $h$ on $\mathbb{R}^N$ whose partial derivatives of order
strictly greater than $|\gamma|$ vanish identically. -/
theorem exists_harmonic_poly_eq_multiMonomial_on_sphere (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) (γ : Fin N → ℕ) :
    ∃ h : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) h ∧ (∀ x, Δ h x = 0) ∧
        (∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, h y = multiMonomial (y - x₀) γ) ∧
        (∀ β : Fin N → ℕ, multiOrder γ < multiOrder β → ∀ x, multiDeriv β h x = 0) := by
  obtain ⟨h, hh_mem, hh_lap, hh_sph⟩ := exists_harmonic_poly_eq_on_sphere hN (multiOrder γ)
    (shifted_multiMonomial_mem_polyDeg x₀ γ)
  exact ⟨h, hh_mem.1, hh_lap, hh_sph, fun β hβ x ↦
    congrFun (multiDeriv_eq_zero_of_mem_polyDeg hh_mem hβ) x⟩

/-- Derivatives of order $|\beta| > |\gamma|$ of the unit-ball Poisson integral of the shifted
monomial $y \mapsto (y - x_0)^\gamma$ vanish identically on `Metric.ball 0 1`. -/
theorem multiDeriv_ballPoissonIntegral_multiMonomial_eq_zero (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {γ β : Fin N → ℕ} (hγβ : multiOrder γ < multiOrder β)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    multiDeriv β (TauCeti.ballPoissonIntegral
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        multiMonomial ((y : EuclideanSpace ℝ (Fin N)) - x₀) γ)) x = 0 := by
  obtain ⟨h, hh_cd, hh_lap, hh_sph, hh_zero⟩ :=
    exists_harmonic_poly_eq_multiMonomial_on_sphere hN x₀ γ
  have hsol := (isBallDirichletSolution_def (fun y ↦ multiMonomial (y - x₀) γ) h).mpr
    ⟨hh_cd.continuous.continuousOn, hh_cd.contDiffOn.of_le (by simp), fun z _ ↦ hh_lap z, hh_sph⟩
  have heq := eqOn_ballPoissonIntegral_of_isBallDirichletSolution (by omega) hsol
  have hev := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦ (heq hz).symm
  rw [multiDeriv_def, (hev.iteratedFDeriv ℝ (multiOrder β)).eq_of_nhds, ← multiDeriv_def,
    hh_zero β hγβ x]

/-! ### Boundary-Distance Derivative Growth Estimate -/

private theorem abs_multiMonomial_le_norm_pow (z : Euc N) (γ : Fin N → ℕ) :
    |multiMonomial z γ| ≤ ‖z‖ ^ multiOrder γ := by
  rw [multiMonomial_def, Finset.abs_prod, multiOrder_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_pow (z i) (γ i) ▸
    pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs (z i) ▸ PiLp.norm_apply_le z i) (γ i)

private theorem intervalIntegral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m : ℝ) + 1)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let F : ℝ → ℝ := fun t ↦ -((1 - t) ^ (m + 1)) / ((m : ℝ) + 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ m) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id t).const_sub (1 : ℝ)).pow (m + 1)).neg.div_const ((m : ℝ) + 1)
    change HasDerivAt F _ t at hd
    exact hd.congr_deriv (by
      have : (m : ℝ) + 1 ≠ 0 := hm_pos.ne'
      simp only [id_eq, Nat.add_sub_cancel]; push_cast; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 1)]
  simp [F, div_eq_mul_inv]

private theorem supNormOn_multiDerivWithin_le_ckHolderNorm {k : ℕ} {α : ℝ} {φ : Euc N → ℝ}
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k) :
    supNormOn (Metric.closedBall 0 1) (multiDerivWithin γ φ (Metric.closedBall 0 1)) ≤
      ckHolderNorm 1 k α φ := by
  rw [ckHolderNorm_def]
  have h1 := Finset.single_le_sum
    (f := fun δ ↦ supNormOn (Metric.closedBall 0 1) (multiDerivWithin δ φ (Metric.closedBall 0 1)))
    (fun _ _ ↦ supNormOn_nonneg _ _) (mem_multiIndicesLe.mpr hγ)
  have h2 : 0 ≤ if 0 < α then ∑ δ ∈ multiIndicesEq N k,
      holderSeminormOn α (Metric.closedBall 0 1) (multiDerivWithin δ φ (Metric.closedBall 0 1))
      else 0 := by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ holderSeminormOn_nonneg _ _ _
    · exact le_rfl
  linarith

private theorem abs_sub_multiDerivWithin_le_ckHolderNorm (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    {φ : Euc N → ℝ} (hφ : MemCkHolderClosedBall 1 k α φ) {γ : Fin N → ℕ}
    (hγ : γ ∈ multiIndicesEq N k) {z x₀ : Euc N} (hz : z ∈ Metric.closedBall 0 1)
    (hx₀ : x₀ ∈ Metric.closedBall 0 1) :
    |multiDerivWithin γ φ (Metric.closedBall 0 1) z -
        multiDerivWithin γ φ (Metric.closedBall 0 1) x₀| ≤
      2 * ckHolderNorm 1 k α φ * ‖z - x₀‖ ^ α := by
  set S := Metric.closedBall (0 : Euc N) 1
  obtain ⟨_, _, hφ_cd, hφ_hold⟩ := (memCkHolderClosedBall_def 1 k α φ).mp hφ
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
      (continuousOn_multiDerivWithin γ (mem_multiIndicesEq.mp hγ).le zero_lt_one hφ_cd)
    have hsup := supNormOn_multiDerivWithin_le_ckHolderNorm (k := k) (α := 0) (φ := φ)
      (mem_multiIndicesEq.mp hγ).le
    rw [Real.rpow_zero, mul_one]
    linarith [abs_sub (multiDerivWithin γ φ S z) (multiDerivWithin γ φ S x₀),
      abs_le_supNormOn hbdd hz, abs_le_supNormOn hbdd hx₀]
  · have h1 := abs_sub_le_holderSeminormOn (α := ⟨α, hα_pos.le⟩) hα_pos (hφ_hold hα_pos γ hγ) hz hx₀
    change |multiDerivWithin γ φ S z - multiDerivWithin γ φ S x₀| ≤
      holderSeminormOn α S (multiDerivWithin γ φ S) * dist z x₀ ^ α at h1
    rw [dist_eq_norm] at h1
    have hsemi : holderSeminormOn α S (multiDerivWithin γ φ S) ≤ ckHolderNorm 1 k α φ := by
      rw [ckHolderNorm_def]; simp only [hα_pos, ↓reduceIte]
      have hs := Finset.single_le_sum (f := fun δ ↦ holderSeminormOn α S (multiDerivWithin δ φ S))
        (fun _ _ ↦ holderSeminormOn_nonneg _ _ _) hγ
      linarith [Finset.sum_nonneg (s := multiIndicesLe N k) fun δ _ ↦
        supNormOn_nonneg S (multiDerivWithin δ φ S)]
    have hsemi2 : holderSeminormOn α S (multiDerivWithin γ φ S) ≤ 2 * ckHolderNorm 1 k α φ := by
      linarith [ckHolderNorm_nonneg 1 k α φ]
    exact h1.trans (mul_le_mul_of_nonneg_right hsemi2 (Real.rpow_nonneg (norm_nonneg _) α))

private theorem taylor_remainder_closedBall_le (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) {φ : Euc N → ℝ}
    (hφ : MemCkHolderClosedBall 1 k α φ) {x₀ y : Euc N} (hx₀ : x₀ ∈ Metric.closedBall 0 1)
    (hy : y ∈ Metric.closedBall 0 1) :
    |φ y - ∑ γ ∈ multiIndicesLe N k,
        (multiDerivWithin γ φ (Metric.closedBall 0 1) x₀ / (multiFactorial γ : ℝ)) *
          multiMonomial (y - x₀) γ| ≤
      (2 * ((k : ℝ) + 1) * ((multiIndicesEq N k).card + 1 : ℝ)) *
        ckHolderNorm 1 k α φ * ‖y - x₀‖ ^ ((k : ℝ) + α) := by
  set S := Metric.closedBall (0 : Euc N) 1
  rcases k with _ | m
  · simp only [multiIndicesLe_zero, Finset.sum_singleton, multiDerivWithin_zero,
      multiFactorial_zero, Nat.cast_one, div_one, multiMonomial_zero_index, mul_one,
      Nat.cast_zero, zero_add, multiIndicesEq_zero, Finset.card_singleton]
    have h0 := abs_sub_multiDerivWithin_le_ckHolderNorm 0 hα0 hφ (γ := 0) (by simp) hy hx₀
    simp only [multiDerivWithin_zero] at h0
    linarith [mul_nonneg (ckHolderNorm_nonneg 1 0 α φ) (Real.rpow_nonneg (norm_nonneg (y - x₀)) α)]
  · have hφ_cd := ((memCkHolderClosedBall_def 1 (m + 1) α φ).mp hφ).2.2.1
    have htay := taylor_integral_closedBall m zero_lt_one hφ_cd hx₀ hy
    have hsplit_P : (∑ γ ∈ multiIndicesLe N (m + 1),
        (multiDerivWithin γ φ S x₀ / (multiFactorial γ : ℝ)) * multiMonomial (y - x₀) γ) =
        (∑ γ ∈ multiIndicesLe N m,
          (multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)) * multiDerivWithin γ φ S x₀) +
        ∑ γ ∈ multiIndicesEq N (m + 1),
          (multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)) * multiDerivWithin γ φ S x₀ := by
      rw [multiIndicesLe_succ, Finset.sum_union (disjoint_multiIndicesLe_multiIndicesEq N m)]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrem_eq : φ y - (∑ γ ∈ multiIndicesLe N (m + 1),
        (multiDerivWithin γ φ S x₀ / (multiFactorial γ : ℝ)) * multiMonomial (y - x₀) γ) =
        (m + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (m + 1),
          (multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ m *
            (multiDerivWithin γ φ S (x₀ + t • (y - x₀)) - multiDerivWithin γ φ S x₀) := by
      have hconst_term : (∑ γ ∈ multiIndicesEq N (m + 1),
          (multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)) * multiDerivWithin γ φ S x₀) =
          (m + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (m + 1),
            (multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)) *
              ∫ t in (0 : ℝ)..1, (1 - t) ^ m * multiDerivWithin γ φ S x₀ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub_pow]
        have : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [htay, hsplit_P, add_sub_add_left_eq_sub, hconst_term, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun γ hγ ↦ ?_; rw [← mul_sub]; congr 1
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) ^ m * multiDerivWithin γ φ S (x₀ + t • (y - x₀))) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
        exact ((continuous_const.sub continuous_id).pow m).continuousOn.mul
          ((continuousOn_multiDerivWithin γ (mem_multiIndicesEq.mp hγ).le zero_lt_one hφ_cd).comp
            (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
            fun t ht ↦ (convex_closedBall 0 1).add_smul_sub_mem hx₀ hy ht)
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) ^ m * multiDerivWithin γ φ S x₀) volume 0 1 :=
        (((continuous_const.sub continuous_id).pow m).mul continuous_const).intervalIntegrable 0 1
      change (∫ t in (0 : ℝ)..1, (1 - t) ^ m * multiDerivWithin γ φ S (x₀ + t • (y - x₀))) -
        ∫ t in (0 : ℝ)..1, (1 - t) ^ m * multiDerivWithin γ φ S x₀ = _
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun t _ ↦ (mul_sub _ _ _).symm
    rw [hrem_eq, abs_mul, abs_of_pos (show (0 : ℝ) < m + 1 by positivity)]
    have hpow_add : (‖y - x₀‖ : ℝ) ^ (m + 1) * ‖y - x₀‖ ^ α =
        ‖y - x₀‖ ^ (((m + 1 : ℕ) : ℝ) + α) := by
      rcases eq_or_lt_of_le (norm_nonneg (y - x₀)) with h0 | hpos
      · rw [← h0, zero_pow (Nat.succ_ne_zero m), zero_mul,
          Real.zero_rpow (show (((m + 1 : ℕ) : ℝ) + α) ≠ 0 by positivity)]
      · rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    set B_rem : ℝ := 2 * ckHolderNorm 1 (m + 1) α φ * ‖y - x₀‖ ^ (((m + 1 : ℕ) : ℝ) + α)
    have hsum : |∑ γ ∈ multiIndicesEq N (m + 1),
          (multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ m *
            (multiDerivWithin γ φ S (x₀ + t • (y - x₀)) - multiDerivWithin γ φ S x₀)| ≤
        (multiIndicesEq N (m + 1)).card * B_rem := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (multiIndicesEq N (m + 1)) _ B_rem
        fun γ hγ ↦ by
          have hmon : |multiMonomial (y - x₀) γ / (multiFactorial γ : ℝ)| ≤ ‖y - x₀‖ ^ (m + 1) := by
            simp only [abs_div, Nat.abs_cast]
            exact (div_le_self (abs_nonneg _) (by exact_mod_cast multiFactorial_pos γ)).trans
              (mem_multiIndicesEq.mp hγ ▸ abs_multiMonomial_le_norm_pow (y - x₀) γ)
          have hint : |∫ t in (0 : ℝ)..1, (1 - t) ^ m *
              (multiDerivWithin γ φ S (x₀ + t • (y - x₀)) - multiDerivWithin γ φ S x₀)| ≤
              2 * ckHolderNorm 1 (m + 1) α φ * ‖y - x₀‖ ^ α := by
            rw [← Real.norm_eq_abs]
            refine (intervalIntegral.norm_integral_le_of_norm_le_const
              (C := 2 * ckHolderNorm 1 (m + 1) α φ * ‖y - x₀‖ ^ α) fun t ht ↦ ?_).trans_eq
              (by norm_num)
            rw [Set.uIoc_of_le zero_le_one] at ht
            have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
            have hp1 : |(1 - t) ^ m| ≤ 1 := by
              rw [abs_of_nonneg (pow_nonneg (by linarith [ht_cc.2]) m)]
              exact pow_le_one₀ (by linarith [ht_cc.2]) (by linarith [ht_cc.1])
            have hdist : ‖(x₀ + t • (y - x₀)) - x₀‖ ≤ ‖y - x₀‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_cc.1]
              exact (mul_le_mul_of_nonneg_right ht_cc.2 (norm_nonneg _)).trans_eq (one_mul _)
            have hp2 := (abs_sub_multiDerivWithin_le_ckHolderNorm (m + 1) hα0 hφ hγ
              ((convex_closedBall 0 1).add_smul_sub_mem hx₀ hy ht_cc) hx₀).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα0)
                (mul_nonneg zero_le_two (ckHolderNorm_nonneg _ _ _ _)))
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul hp1 hp2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact (mul_le_mul hmon hint (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans_eq
            (by dsimp only [B_rem]; rw [← hpow_add]; ring)
    refine (mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ m + 1 by positivity)).trans ?_
    have hnn := mul_nonneg (ckHolderNorm_nonneg 1 (m + 1) α φ)
      (Real.rpow_nonneg (norm_nonneg (y - x₀)) ((m : ℝ) + 1 + α))
    dsimp only [B_rem]; push_cast; nlinarith [hnn]

private theorem rpow_le_rpow_of_neg {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p < 0) :
    b ^ p ≤ a ^ p := by
  rw [← neg_neg p, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha (-p)) (Real.rpow_le_rpow ha.le hab (by linarith))

private theorem continuous_multiDeriv_ballPoissonKernel_sphere (β : Fin N → ℕ) {x : Euc N}
    (hx : x ∈ Metric.ball 0 1) :
    Continuous fun y : Metric.sphere (0 : Euc N) 1 ↦
      multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x := by
  let evalTuple := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiOrder β) ↦ Euc N) ℝ
    (multiIndexTuple β)
  exact (evalTuple.continuous.comp ((continuousOn_iteratedFDeriv_ballPoissonKernel_left
    (multiOrder β)).comp_continuous (continuous_id.prodMk continuous_const)
    fun y ↦ ⟨mem_univ y, hx⟩)).congr fun _ ↦ (multiDeriv_def _ _ _).symm

/-- Boundary-distance derivative growth estimate for solutions of the unit-ball Laplace–Dirichlet
problem: for $N \ge 2$, $k \in \mathbb{N}$, $\alpha \in [0, 1)$, and $|\beta| > k + \alpha$, there
exists $C > 0$ depending only on $N$, $\beta$, $k$, and $\alpha$ such that
$|D^\beta w(x)| \le C |\varphi|_{k+\alpha,\overline{B}} (1 - \|x\|^2)^{-|\beta|+k+\alpha}$ for all
$x \in B$. -/
theorem exists_multiDeriv_ballDirichlet_le (hN : 2 ≤ N) (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (β : Fin N → ℕ) (hβ : (k : ℝ) + α < (multiOrder β : ℝ)) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      MemCkHolderClosedBall 1 k α φ → IsBallDirichletSolution φ w →
        ∀ x ∈ Metric.ball 0 1,
          |multiDeriv β w x| ≤
            C * ckHolderNorm 1 k α φ * (1 - ‖x‖ ^ 2) ^ (-(multiOrder β : ℝ) + (k : ℝ) + α) := by
  set κ : ℝ := (k : ℝ) + α; have hκ0 : 0 ≤ κ := by positivity
  set s : ℝ := -(multiOrder β : ℝ) + (k : ℝ) + α
  have hs_neg : s < 0 := by dsimp only [s]; linarith
  obtain ⟨CP, hCP_pos, hCP_ball, hCP_zero⟩ :=
    exists_integral_abs_multiDeriv_ballPoissonKernel_le hN β hκ0 hβ
  set Kt : ℝ := 2 * ((k : ℝ) + 1) * ((multiIndicesEq N k).card + 1 : ℝ)
  set C : ℝ := Kt * CP * (2 : ℝ) ^ (-s)
  refine ⟨C, by positivity, fun {φ w} hφ hw x hx ↦ ?_⟩
  obtain ⟨x₀, hx₀_sph, hint_P⟩ : ∃ x₀ ∈ Metric.sphere (0 : Euc N) 1,
      ∫ y : Metric.sphere (0 : Euc N) 1,
        |multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| *
          ‖(y : Euc N) - x₀‖ ^ κ ∂volume.toSphere ≤ CP * (1 - ‖x‖) ^ s := by
    by_cases hx0 : x = 0
    · subst hx0
      have he : eLast (show 1 ≤ N by omega) ∈ Metric.sphere (0 : Euc N) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_eLast]
      exact ⟨eLast (by omega), he, by simpa using hCP_zero (eLast (by omega)) he⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨‖x‖⁻¹ • x, ?_, (show -(multiOrder β : ℝ) + κ = s by dsimp only [κ, s]; ring) ▸
        hCP_ball x hx hx0⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
        inv_mul_cancel₀ hnx.ne']
  let S := Metric.closedBall (0 : Euc N) 1
  let P : Euc N → ℝ := fun y ↦ ∑ γ ∈ multiIndicesLe N k,
    (multiDerivWithin γ φ S x₀ / (multiFactorial γ : ℝ)) * multiMonomial (y - x₀) γ
  have hP_mem : P ∈ polyDegSubmodule N k := by
    rw [show P = ∑ γ ∈ multiIndicesLe N k,
        (multiDerivWithin γ φ S x₀ / (multiFactorial γ : ℝ)) • fun y ↦ multiMonomial (y - x₀) γ from
      funext fun y ↦ by simp [P] ]
    exact (polyDegSubmodule N k).sum_mem fun γ hγ ↦ (polyDegSubmodule N k).smul_mem _
      (polyDegSubmodule_mono (mem_multiIndicesLe.mp hγ) (shifted_multiMonomial_mem_polyDeg x₀ γ))
  obtain ⟨H, hH_mem, hH_lap, hH_sph⟩ := exists_harmonic_poly_eq_on_sphere hN k hP_mem
  have hH_md : multiDeriv β H x = 0 := congrFun (multiDeriv_eq_zero_of_mem_polyDeg hH_mem
    (by exact_mod_cast (show (k : ℝ) < (multiOrder β : ℝ) by linarith))) x
  have hw_cd_ball := contDiffOn_ball_of_isBallDirichletSolution (by omega) hw
  have hsol_sub : IsBallDirichletSolution (φ - P) (w - H) := by
    rw [isBallDirichletSolution_def] at hw ⊢
    refine ⟨hw.1.sub hH_mem.1.continuous.continuousOn,
      hw.2.1.sub (hH_mem.1.contDiffOn.of_le (by simp)), fun z hz ↦ ?_,
      fun y hy ↦ by simp [hw.2.2.2 y hy, hH_sph y hy]⟩
    rw [laplacian_sub_smooth (hw.2.1.contDiffAt (isOpen_ball.mem_nhds hz)) hH_mem.1,
      hw.2.2.1 z hz, hH_lap z, sub_zero]
  have hmd_eq : multiDeriv β w x = multiDeriv β (w - H) x := by
    rw [multiDeriv_sub_smooth β ((hw_cd_ball.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))
      hH_mem.1, hH_md, sub_zero]
  rw [hmd_eq, multiDeriv_of_isBallDirichletSolution (by omega) β hsol_sub hx]
  set M : ℝ := Kt * ckHolderNorm 1 k α φ
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (ckHolderNorm_nonneg 1 k α φ)
  have hpt : ∀ y : Metric.sphere (0 : Euc N) 1,
      ‖multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x * ((φ - P) y)‖ ≤
        M * (|multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| *
          ‖(y : Euc N) - x₀‖ ^ κ) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (taylor_remainder_closedBall_le k hα0 hφ
      (sphere_subset_closedBall hx₀_sph) (sphere_subset_closedBall y.2))
      (abs_nonneg _)).trans_eq (by dsimp only [M, Kt]; ring)
  have hcont_maj : Continuous fun y : Metric.sphere (0 : Euc N) 1 ↦
      M * (|multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| * ‖(y : Euc N) - x₀‖ ^ κ) :=
    continuous_const.mul ((continuous_multiDeriv_ballPoissonKernel_sphere β hx).abs.mul
      (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr hκ0))
  have hint_le : |∫ y : Metric.sphere (0 : Euc N) 1,
      multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x * ((φ - P) y) ∂volume.toSphere| ≤
        M * (CP * (1 - ‖x‖) ^ s) := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le
      (hcont_maj.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hpt)).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint_P hM_nn)
  have hrpow_conv : (1 - ‖x‖) ^ s ≤ (2 : ℝ) ^ (-s) * (1 - ‖x‖ ^ 2) ^ s := by
    have hx1 := mem_ball_zero_iff.mp hx; have hnx0 := norm_nonneg x
    refine (rpow_le_rpow_of_neg (by nlinarith) (show (1 - ‖x‖ ^ 2) / 2 ≤ 1 - ‖x‖ by nlinarith)
      hs_neg).trans_eq ?_
    rw [Real.div_rpow (by nlinarith) zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, mul_comm]
  exact (hint_le.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrpow_conv hCP_pos.le) hM_nn)).trans_eq (by dsimp only [C, M]; ring)

/-! ### Closed-Ball $C^{k+\alpha}(\overline{B})$ Regularity and A Priori Bounds -/

private theorem abs_sub_and_abs_le_of_fderiv_growth {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : 0 ≤ M) {g : Euc N → ℝ} (hg : ContDiffOn ℝ 1 g (Metric.ball 0 1))
    (hgrad : ∀ z ∈ Metric.ball 0 1, ‖fderiv ℝ g z‖ ≤ M * (1 - ‖z‖) ^ (α - 1)) :
    (∀ x ∈ Metric.ball 0 1, |g x| ≤ |g 0| + M / α) ∧
      (∀ x ∈ Metric.ball 0 1, ∀ y ∈ Metric.ball 0 1,
        |g x - g y| ≤ (2 / α + 2) * M * dist x y ^ α) := by
  have hrad : ∀ x ∈ Metric.ball (0 : Euc N) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      |g x - g (r • x)| ≤ (M / α) * (1 - r) ^ α := fun x hx r hr ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp only [smul_zero, sub_self, abs_zero]
      exact mul_nonneg (div_nonneg hM hα0.le) (Real.rpow_nonneg (sub_nonneg.mpr hr.2) α)
    · by_cases hr1 : r = 1
      · subst hr1; simp [Real.zero_rpow hα0.ne']
      · have hnx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
        let f : ℝ → ℝ := fun t ↦ g (t • x) - g (r • x)
        let f' : ℝ → ℝ := fun t ↦ fderiv ℝ g (t • x) x
        let B : ℝ → ℝ := fun t ↦ (M / α) * ((1 - r * ‖x‖) ^ α - (1 - t * ‖x‖) ^ α)
        let B' : ℝ → ℝ := fun t ↦ M * (1 - t * ‖x‖) ^ (α - 1) * ‖x‖
        have hseg_lt : ∀ t ∈ Set.Icc r 1, t * ‖x‖ < 1 := fun t ht ↦
          (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hnx_lt
        have hseg_ball : ∀ t ∈ Set.Icc r 1, t • x ∈ Metric.ball (0 : Euc N) 1 := fun t ht ↦ by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr.1.trans ht.1)]
          exact hseg_lt t ht
        have hf_der : ∀ t ∈ Set.Icc r 1, HasDerivAt f (f' t) t := fun t ht ↦
          (((hg.contDiffAt (isOpen_ball.mem_nhds (hseg_ball t ht))).differentiableAt
            one_ne_zero).hasFDerivAt.comp_hasDerivAt t
            (by simpa using (hasDerivAt_id t).smul_const x)).sub_const (g (r • x))
        have hB_der : ∀ t ∈ Set.Icc r 1, HasDerivAt B (B' t) t := fun t ht ↦ by
          have hpos : 0 < 1 - t * ‖x‖ := sub_pos.mpr (hseg_lt t ht)
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖x‖) (-‖x‖) t := by
            simpa using ((hasDerivAt_id t).mul_const ‖x‖).const_sub (1 : ℝ)
          exact (((HasDerivAt.rpow_const (p := α) h1 (Or.inl hpos.ne')).const_sub
            ((1 - r * ‖x‖) ^ α)).const_mul (M / α)).congr_deriv
            (by dsimp only [B']; have : α ≠ 0 := hα0.ne'; field_simp)
        have hbd : ∀ t ∈ Set.Ico r 1, ‖f' t‖ ≤ B' t := fun t ht ↦
          ((fderiv ℝ g (t • x)).le_opNorm x).trans <|
            (mul_le_mul_of_nonneg_right (hgrad (t • x) (hseg_ball t ⟨ht.1, ht.2.le⟩))
              (norm_nonneg x)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (hr.1.trans ht.1)])
        have hmvt := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
          (fun t ht ↦ (hf_der t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hf_der t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [f, B])
          (fun t ht ↦ (hB_der t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hB_der t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hbd ⟨hr.2, le_rfl⟩
        dsimp only [f, B] at hmvt; rw [Real.norm_eq_abs, one_smul, one_mul] at hmvt
        have hconc : (1 - r * ‖x‖) ^ α - (1 - ‖x‖) ^ α ≤ (1 - r) ^ α := by
          have hsubadd := Real.rpow_add_le_add_rpow (show 0 ≤ 1 - ‖x‖ by linarith)
            (mul_nonneg (sub_nonneg.mpr hr.2) (norm_nonneg x)) hα0.le hα1.le
          have hle1 := Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hr.2) (norm_nonneg x))
            (mul_le_of_le_one_right (sub_nonneg.mpr hr.2) hnx_lt.le) hα0.le
          rw [show 1 - r * ‖x‖ = (1 - ‖x‖) + (1 - r) * ‖x‖ by ring]; linarith
        exact hmvt.trans (mul_le_mul_of_nonneg_left hconc (div_nonneg hM hα0.le))
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h0 := hrad x hx 0 ⟨le_rfl, zero_le_one⟩
    simp only [zero_smul, sub_zero, Real.one_rpow, mul_one] at h0
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
  · by_cases hxy : x = y
    · subst hxy; simp [Real.zero_rpow hα0.ne']
    · set d := dist x y with hd_def; have hd_pos : 0 < d := dist_pos.mpr hxy
      have hd_lt2 : d < 2 := by
        rw [hd_def, dist_eq_norm]
        have hx1 := mem_ball_zero_iff.mp hx; have hy1 := mem_ball_zero_iff.mp hy
        exact (norm_sub_le x y).trans_lt (by linarith)
      set r : ℝ := 1 - d / 2
      have hr_pos : 0 < r := by dsimp only [r]; linarith
      have hr_lt1 : r < 1 := by dsimp only [r]; linarith
      have h1r_le : (1 - r) ^ α ≤ d ^ α :=
        Real.rpow_le_rpow (by linarith) (by dsimp only [r]; linarith) hα0.le
      have hx_rad := (hrad x hx r ⟨hr_pos.le, hr_lt1.le⟩).trans
        (mul_le_mul_of_nonneg_left h1r_le (div_nonneg hM hα0.le))
      have hy_rad := (hrad y hy r ⟨hr_pos.le, hr_lt1.le⟩).trans
        (mul_le_mul_of_nonneg_left h1r_le (div_nonneg hM hα0.le))
      have hr_mem : ∀ z ∈ Metric.ball (0 : Euc N) 1, r • z ∈ Metric.closedBall (0 : Euc N) r :=
        fun z hz ↦ by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact mul_le_of_le_one_right hr_pos.le (mem_ball_zero_iff.mp hz).le
      have hseg : |g (r • x) - g (r • y)| ≤ 2 * M * d ^ α := by
        have hsub_b : Metric.closedBall (0 : Euc N) r ⊆ Metric.ball (0 : Euc N) 1 :=
          closedBall_subset_ball hr_lt1
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (s := Metric.closedBall (0 : Euc N) r)
          (fun z hz ↦ (hg.contDiffAt (isOpen_ball.mem_nhds (hsub_b hz))).differentiableAt
            one_ne_zero) (C := M * (d / 2) ^ (α - 1))
          (fun z hz ↦ (hgrad z (hsub_b hz)).trans <| mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_neg (by positivity)
              (by have := mem_closedBall_zero_iff.mp hz; dsimp only [r] at this; linarith)
              (by linarith)) hM)
          (convex_closedBall 0 r) (hr_mem y hy) (hr_mem x hx)
        rw [Real.norm_eq_abs, ← smul_sub, norm_smul, Real.norm_of_nonneg hr_pos.le,
          ← dist_eq_norm, ← hd_def] at hmvt
        have hpow_eq : (d / 2) ^ (α - 1) * (2 * (d / 2)) = 2 * (d / 2) ^ α := by
          rw [show 2 * (d / 2) = 2 * (d / 2) ^ (1 : ℝ) by rw [Real.rpow_one],
            mul_left_comm, ← Real.rpow_add (show 0 < d / 2 by positivity), sub_add_cancel]
        exact (hmvt.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))).trans
          ((by linear_combination M * hpow_eq :
              M * (d / 2) ^ (α - 1) * (2 * (d / 2)) = 2 * M * (d / 2) ^ α).le.trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) hα0.le) (by positivity)))
      have htri : |g x - g y| ≤
          |g x - g (r • x)| + |g (r • x) - g (r • y)| + |g y - g (r • y)| := by
        rw [show g x - g y =
          (g x - g (r • x)) + (g (r • x) - g (r • y)) + -(g y - g (r • y)) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
      exact (htri.trans (add_le_add (add_le_add hx_rad hseg) hy_rad)).trans_eq (by ring)

private theorem contDiffOn_ball_multiDeriv (γ : Fin N → ℕ) {u : Euc N → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiDeriv γ u) (Metric.ball 0 1) := fun x hx ↦ by
  have hiter : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (multiOrder γ) u) x :=
    (hu.contDiffAt (isOpen_ball.mem_nhds hx)).iteratedFDeriv_right (by simp)
  exact (((ContinuousMultilinearMap.apply ℝ _ ℝ
    (multiIndexTuple γ)).contDiff.contDiffAt.comp x hiter).contDiffWithinAt).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun z _ ↦ multiDeriv_def γ u z) (multiDeriv_def γ u x)

private theorem exists_abs_multiDeriv_zero_ballDirichlet_le (hN : 2 ≤ N) (k : ℕ) (α : ℝ)
    (γ : Fin N → ℕ) :
    ∃ C > 0, ∀ {φ w : Euc N → ℝ}, MemCkHolderClosedBall 1 k α φ → IsBallDirichletSolution φ w →
      |multiDeriv γ w 0| ≤ C * ckHolderNorm 1 k α φ := by
  obtain ⟨CK, hCK_pos, hCK⟩ := exists_abs_multiDeriv_ballPoissonKernel_le hN γ
  set C : ℝ := CK * volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc N) 1)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc N) 1)) :=
      measureReal_nonneg
    positivity
  refine ⟨C, hC_pos, fun {φ w} hφ hw ↦ ?_⟩
  rw [multiDeriv_of_isBallDirichletSolution (by omega) γ hw (mem_ball_self zero_lt_one)]
  have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
    ((memCkHolderClosedBall_def 1 k α φ).mp hφ).2.2.1.continuousOn
  have hsup : supNormOn (Metric.closedBall (0 : Euc N) 1) φ ≤ ckHolderNorm 1 k α φ := by
    have h0 := supNormOn_multiDerivWithin_le_ckHolderNorm (k := k) (α := α) (φ := φ) (γ := 0)
      (by rw [multiOrder_zero]; exact Nat.zero_le k)
    rwa [funext (multiDerivWithin_zero φ _)] at h0
  have hpt : ∀ y : Metric.sphere (0 : Euc N) 1,
      ‖multiDeriv γ (fun z ↦ TauCeti.ballPoissonKernel N z y) 0 * φ y‖ ≤
        CK * ckHolderNorm 1 k α φ := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hk0 := hCK 0 (mem_ball_self zero_lt_one) y y.2
    rw [zero_sub, norm_neg, norm_eq_of_mem_sphere y, one_pow, div_one] at hk0
    exact mul_le_mul hk0 ((abs_le_supNormOn hbdd (sphere_subset_closedBall y.2)).trans hsup)
      (abs_nonneg _) hCK_pos.le
  have hint := norm_integral_le_of_norm_le (g := fun _ : Metric.sphere (0 : Euc N) 1 ↦
      CK * ckHolderNorm 1 k α φ)
    (continuous_const.integrable_of_hasCompactSupport (μ := volume.toSphere) (.of_compactSpace _))
    (ae_of_all _ hpt)
  rw [Real.norm_eq_abs, integral_const, smul_eq_mul] at hint
  exact hint.trans (by dsimp only [C]; nlinarith [ckHolderNorm_nonneg 1 k α φ])

private theorem ball_bound_of_coord_growth (hN : 2 ≤ N) (k : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (γ : Fin N → ℕ)
    (hi_ex : ∀ i : Fin N, ∃ C > 0, ∀ {φ w : Euc N → ℝ}, MemCkHolderClosedBall 1 k α φ →
      IsBallDirichletSolution φ w → ∀ z ∈ Metric.ball 0 1,
        |multiDeriv (γ + Pi.single i 1) w z| ≤ C * ckHolderNorm 1 k α φ * (1 - ‖z‖) ^ (α - 1)) :
    ∃ B > 0, ∀ {φ w : Euc N → ℝ}, MemCkHolderClosedBall 1 k α φ → IsBallDirichletSolution φ w →
      (∀ x ∈ Metric.ball 0 1, |multiDeriv γ w x| ≤ B * ckHolderNorm 1 k α φ) ∧
        (∀ x ∈ Metric.ball 0 1, ∀ y ∈ Metric.ball 0 1,
          |multiDeriv γ w x - multiDeriv γ w y| ≤ B * ckHolderNorm 1 k α φ * dist x y ^ α) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_abs_multiDeriv_zero_ballDirichlet_le hN k α γ
  set M_tot : ℝ := ∑ i : Fin N, (hi_ex i).choose
  have hM_nn : 0 ≤ M_tot := Finset.sum_nonneg fun i _ ↦ (hi_ex i).choose_spec.1.le
  set B : ℝ := C0 + M_tot / α + (2 / α + 2) * M_tot
  have hB1 : C0 + M_tot / α ≤ B := by
    have : 0 ≤ (2 / α + 2) * M_tot := by positivity
    dsimp only [B]; linarith
  have hB2 : (2 / α + 2) * M_tot ≤ B := by
    have : 0 ≤ M_tot / α := by positivity
    dsimp only [B]; linarith
  refine ⟨B, by positivity, fun {φ w} hφ hw ↦ ?_⟩
  have hw_sm := contDiffOn_ball_of_isBallDirichletSolution (by omega) hw
  have hgrad : ∀ z ∈ Metric.ball 0 1, ‖fderiv ℝ (multiDeriv γ w) z‖ ≤
      (M_tot * ckHolderNorm 1 k α φ) * (1 - ‖z‖) ^ (α - 1) := fun z hz ↦ by
    have hstep : ∀ i : Fin N, |fderiv ℝ (multiDeriv γ w) z (EuclideanSpace.single i 1)| ≤
        (hi_ex i).choose * ckHolderNorm 1 k α φ * (1 - ‖z‖) ^ (α - 1) := fun i ↦ by
      rw [← multiDeriv_add_single γ i
        ((hw_sm.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))]
      exact (hi_ex i).choose_spec.2 hφ hw z hz
    exact (norm_clm_le_sum_abs_single _).trans ((Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq
      (by dsimp only [M_tot]; rw [Finset.sum_mul, Finset.sum_mul]))
  obtain ⟨habs, hsub⟩ := abs_sub_and_abs_le_of_fderiv_growth hα0 hα1
    (mul_nonneg hM_nn (ckHolderNorm_nonneg 1 k α φ))
    ((contDiffOn_ball_multiDeriv γ hw_sm).of_le (by simp)) hgrad
  refine ⟨fun x hx ↦ ((habs x hx).trans (add_le_add (hC0 hφ hw) le_rfl)).trans ?_,
    fun x hx y hy ↦ (hsub x hx y hy).trans ?_⟩
  · rw [show C0 * ckHolderNorm 1 k α φ + (M_tot * ckHolderNorm 1 k α φ) / α =
      (C0 + M_tot / α) * ckHolderNorm 1 k α φ by ring]
    exact mul_le_mul_of_nonneg_right hB1 (ckHolderNorm_nonneg 1 k α φ)
  · rw [show (2 / α + 2) * (M_tot * ckHolderNorm 1 k α φ) * dist x y ^ α =
      ((2 / α + 2) * M_tot) * ckHolderNorm 1 k α φ * dist x y ^ α by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB2 (ckHolderNorm_nonneg 1 k α φ))
      (Real.rpow_nonneg dist_nonneg α)

private theorem exists_ball_bound_single_multiDeriv (hN : 2 ≤ N) (k : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ r ≤ k, ∀ (γ : Fin N → ℕ), multiOrder γ = k - r → ∃ B > 0, ∀ {φ w : Euc N → ℝ},
      MemCkHolderClosedBall 1 k α φ → IsBallDirichletSolution φ w →
        (∀ x ∈ Metric.ball 0 1, |multiDeriv γ w x| ≤ B * ckHolderNorm 1 k α φ) ∧
          (∀ x ∈ Metric.ball 0 1, ∀ y ∈ Metric.ball 0 1,
            |multiDeriv γ w x - multiDeriv γ w y| ≤ B * ckHolderNorm 1 k α φ * dist x y ^ α)
  | 0, _, γ, hγ => by
    rw [Nat.sub_zero] at hγ; refine ball_bound_of_coord_growth hN k hα0 hα1 γ fun i ↦ ?_
    have hord : multiOrder (γ + Pi.single i 1) = k + 1 := by
      rw [multiOrder_add, hγ, multiOrder_single]
    obtain ⟨C, hC_pos, hC⟩ := exists_multiDeriv_ballDirichlet_le hN k hα0.le (γ + Pi.single i 1)
      (by rw [hord]; push_cast; linarith)
    refine ⟨C, hC_pos, fun {φ w} hφ hw z hz ↦ ?_⟩
    have hb := hC hφ hw z hz
    rw [show -(multiOrder (γ + Pi.single i 1) : ℝ) + (k : ℝ) + α = α - 1 by
      rw [hord]; push_cast; ring] at hb
    exact hb.trans <| mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_neg (sub_pos.mpr (mem_ball_zero_iff.mp hz))
        (by have hz1 := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) (by linarith))
      (mul_nonneg hC_pos.le (ckHolderNorm_nonneg 1 k α φ))
  | r + 1, hr, γ, hγ => by
    refine ball_bound_of_coord_growth hN k hα0 hα1 γ fun i ↦ ?_
    obtain ⟨B_i, hBi_pos, hBi⟩ := exists_ball_bound_single_multiDeriv hN k hα0 hα1 r (by omega)
      (γ + Pi.single i 1) (by rw [multiOrder_add, hγ, multiOrder_single]; omega)
    refine ⟨B_i, hBi_pos, fun {φ w} hφ hw z hz ↦ ?_⟩
    have h1_rpow : 1 ≤ (1 - ‖z‖) ^ (α - 1) := by
      simpa using rpow_le_rpow_of_neg (sub_pos.mpr (mem_ball_zero_iff.mp hz))
        (sub_le_self 1 (norm_nonneg z)) (by linarith)
    exact ((hBi hφ hw).1 z hz).trans <| (mul_one _).symm.le.trans <|
      mul_le_mul_of_nonneg_left h1_rpow (mul_nonneg hBi_pos.le (ckHolderNorm_nonneg 1 k α φ))

private theorem multiIndexReconstruct_eq_sum {m : ℕ} (c : (Fin N → ℕ) → ℝ) :
    multiIndexReconstruct (m := m) c =
      ∑ f : Fin m → Fin N, c (coordHist f) •
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (1 : ℝ)).compContinuousLinearMap
          (fun r ↦ PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (f r)) := by
  ext v; simp [multiIndexReconstruct_apply, sum_apply, smul_apply, mul_comm]

/-- Closed-ball $C^{k+\alpha}(\overline{B})$ regularity and a priori norm estimate for the unit-ball
Laplace–Dirichlet problem: for $N \ge 2$, $k \in \mathbb{N}$, and $\alpha \in (0, 1)$, there exists
$C > 0$ depending only on $N$, $k$, and $\alpha$ such that whenever
$\varphi \in C^{k+\alpha}(\overline{B})$ and $w$ solves `IsBallDirichletSolution φ w`, we have
$w \in C^{k+\alpha}(\overline{B})$ and
$|w|_{k+\alpha,\overline{B}} \le C |\varphi|_{k+\alpha,\overline{B}}$. -/
theorem exists_ckHolderNorm_ballDirichlet_le (hN : 2 ≤ N) (k : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      MemCkHolderClosedBall 1 k α φ → IsBallDirichletSolution φ w →
        MemCkHolderClosedBall 1 k α w ∧
          ckHolderNorm 1 k α w ≤ C * ckHolderNorm 1 k α φ := by
  have hγ_ex := fun (γ : Fin N → ℕ) (hγ : multiOrder γ ≤ k) ↦
    exists_ball_bound_single_multiDeriv hN k hα0 hα1 (k - multiOrder γ) (Nat.sub_le k _) γ
      (by omega)
  let Bγ : (Fin N → ℕ) → ℝ := fun γ ↦ if h : multiOrder γ ≤ k then (hγ_ex γ h).choose else 1
  have hBγ_pos : ∀ γ, 0 < Bγ γ := fun γ ↦ by
    dsimp only [Bγ]; split_ifs with h
    · exact (hγ_ex γ h).choose_spec.1
    · exact zero_lt_one
  set B : ℝ := (∑ γ ∈ multiIndicesLe N k, Bγ γ) + 1
  have hB_pos : 0 < B := by
    have := Finset.sum_nonneg (s := multiIndicesLe N k) fun γ _ ↦ (hBγ_pos γ).le; positivity
  set C : ℝ := ((multiIndicesLe N k).card + (multiIndicesEq N k).card + 1 : ℝ) * B
  refine ⟨C, by positivity, fun {φ w} hφ hw ↦ ?_⟩
  have hbd_all : ∀ γ ∈ multiIndicesLe N k,
      (∀ x ∈ Metric.ball 0 1, |multiDeriv γ w x| ≤ B * ckHolderNorm 1 k α φ) ∧
        (∀ x ∈ Metric.ball 0 1, ∀ y ∈ Metric.ball 0 1,
          |multiDeriv γ w x - multiDeriv γ w y| ≤ B * ckHolderNorm 1 k α φ * dist x y ^ α) :=
    fun γ hγ ↦ by
      have hle := mem_multiIndicesLe.mp hγ
      obtain ⟨h1, h2⟩ := (hγ_ex γ hle).choose_spec.2 hφ hw
      have hBγ_le : (hγ_ex γ hle).choose ≤ B := by
        have hs := Finset.single_le_sum (fun δ _ ↦ (hBγ_pos δ).le) hγ
        have h_eq : Bγ γ = (hγ_ex γ hle).choose := by simp [Bγ, hle]
        dsimp only [B]; linarith
      exact ⟨fun x hx ↦ (h1 x hx).trans
          (mul_le_mul_of_nonneg_right hBγ_le (ckHolderNorm_nonneg 1 k α φ)),
        fun x hx y hy ↦ (h2 x hx y hy).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBγ_le (ckHolderNorm_nonneg 1 k α φ))
          (Real.rpow_nonneg dist_nonneg α))⟩
  set K_val : ℝ := B * ckHolderNorm 1 k α φ
  have hK_nn : 0 ≤ K_val := mul_nonneg hB_pos.le (ckHolderNorm_nonneg 1 k α φ)
  have hExt := fun γ (hγ : γ ∈ multiIndicesLe N k) ↦
    holderOnWith_closedBallExt_of_ball (α := ⟨α, hα0.le⟩) hα0
      (holderOnWith_of_forall_abs_sub_le (α := ⟨α, hα0.le⟩) hK_nn (hbd_all γ hγ).2)
  have hw_sm := contDiffOn_ball_of_isBallDirichletSolution (by omega) hw
  let J : Euc N → FormalMultilinearSeries ℝ (Euc N) ℝ := fun x m ↦
    multiIndexReconstruct (m := m) (fun γ ↦ closedBallExt (multiDeriv γ w) x)
  have hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (Metric.closedBall 0 1) := fun m hm ↦ by
    rw [funext fun x ↦ multiIndexReconstruct_eq_sum _]
    exact continuousOn_finsetSum Finset.univ fun f _ ↦
      (hExt (coordHist f) (mem_multiIndicesLe.mpr ((multiOrder_coordHist f).le.trans hm))).1.smul
        continuousOn_const
  have hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m w) (Metric.ball 0 1) :=
    fun m _ x hx ↦ by
      rw [iteratedFDeriv_eq_multiIndexReconstruct
        ((hw_sm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))]
      ext v; simp only [J, multiIndexReconstruct_apply]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [closedBallExt_of_mem_ball _ hx]
  have hw_cd_cl : ContDiffOn ℝ k w (Metric.closedBall 0 1) :=
    (hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn zero_lt_one (hw_sm.of_le (by simp))
      ((isBallDirichletSolution_def φ w).mp hw).1 hJ_c hJ_eq).contDiffOn
  let S := Metric.closedBall (0 : Euc N) 1
  have heq_ext : ∀ γ ∈ multiIndicesLe N k,
      Set.EqOn (closedBallExt (multiDeriv γ w)) (multiDerivWithin γ w S) S := fun γ hγ ↦
    eqOn_closedBallExt_of_continuousOn
      (continuousOn_multiDerivWithin γ (mem_multiIndicesLe.mp hγ) zero_lt_one hw_cd_cl)
      fun x hx ↦ multiDerivWithin_closedBall_eq_multiDeriv γ w hx
  have hHold_cl : ∀ γ ∈ multiIndicesLe N k,
      HolderOnWith K_val.toNNReal ⟨α, hα0.le⟩ (multiDerivWithin γ w S) S :=
    fun γ hγ x hx y hy ↦ by
      rw [← heq_ext γ hγ hx, ← heq_ext γ hγ hy]; exact (hExt γ hγ).2.1 x hx y hy
  refine ⟨(memCkHolderClosedBall_def 1 k α w).mpr ⟨hα0.le, hα1, hw_cd_cl, fun _ γ hγ ↦
      ⟨K_val.toNNReal, hHold_cl γ (mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp hγ).le)⟩⟩, ?_⟩
  rw [ckHolderNorm_def]; simp only [hα0, ↓reduceIte]
  have h1 : (∑ γ ∈ multiIndicesLe N k, supNormOn S (multiDerivWithin γ w S)) ≤
      (multiIndicesLe N k).card * K_val := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (multiIndicesLe N k) _ K_val fun γ hγ ↦ by
      rw [supNormOn_def, Set.image_congr (fun x hx ↦ congrArg abs ((heq_ext γ hγ hx).symm)),
        ← supNormOn_def, (hExt γ hγ).2.2.1]
      exact supNormOn_le_of_forall hK_nn (hbd_all γ hγ).1
  have h2 : (∑ γ ∈ multiIndicesEq N k, holderSeminormOn α S (multiDerivWithin γ w S)) ≤
      (multiIndicesEq N k).card * K_val := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (multiIndicesEq N k)
      (fun γ ↦ holderSeminormOn α S (multiDerivWithin γ w S)) K_val fun γ hγ ↦
      (holderSeminormOn_le_of_holderOnWith (α := ⟨α, hα0.le⟩)
        (hHold_cl γ (mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp hγ).le))).trans_eq
        (Real.coe_toNNReal K_val hK_nn)
  exact (add_le_add h1 h2).trans (by dsimp only [C, K_val]; nlinarith [ckHolderNorm_nonneg 1 k α φ])

/-- First-order $C^{1+\alpha}(\overline{B})$ regularity and a priori norm estimate for the
unit-ball Laplace–Dirichlet problem ($\alpha \in (0, 1)$, $N \ge 2$). -/
theorem exists_ckHolderNorm_one_ballDirichlet_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        MemCkHolderClosedBall 1 1 α w ∧
          ckHolderNorm 1 1 α w ≤ C * ckHolderNorm 1 1 α φ :=
  exists_ckHolderNorm_ballDirichlet_le hN 1 hα0 hα1

end Papers.arxiv_2212_00413
