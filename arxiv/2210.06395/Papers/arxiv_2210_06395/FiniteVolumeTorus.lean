/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_06395.DiracSpectralActions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Finite-Volume Torus Theory and Massive High-Temperature Asymptotics for `arXiv:2210.06395`

Section 5 (`\label{fvte}`, L696–740) of Ciolli and Fidaleo (*"Spectral actions for $q$-particles
and their asymptotics"*, `arXiv:2210.06395`):

* Periodic momentum eigenvalues and self-adjoint, nonnegative compact-resolvent Hamiltonians on
  $L^2([0, L]^d) \cong L^2(\mathbb{T}^d)$ via `UnitAddTorus.mFourierBasis`.
* Proof of `IsExpTraceClass` and reduction of `spectralAction` for `fNumber` to lattice sums.
* `IsLittleORapidDecay` ($F = o(\beta^\infty)$) and Proposition `\ref{mssv}` (massive torus
  $o(\beta^\infty)$ asymptotic via Schwartz-space Poisson summation).
  (See `FiniteVolumeMassless.lean` for `\eqref{asdt000}` and Proposition `\ref{lere}`.)
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Module Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LinearPMap NNReal
open scoped RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2210_06395

/-! ### 1. Torus Hilbert Space, Hamiltonians, and Spectral Action Series -/

section TorusHamiltonians

/-- The Hilbert space $L^2(\mathbb{T}^d)$ equipped with the normalized product Haar measure from
`AddCircle.haarAddCircle`. -/
abbrev TorusL2 (d : ℕ) : Type :=
  Lp ℂ 2 (MeasureTheory.Measure.pi
    (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)))

/-- Massless periodic momentum eigenvalue `ε_0(k) = c (h / L) ‖k‖` on `[0, L]^d` (L712–718). -/
def torusMasslessEigenvalue (h c L : ℝ) {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  c * (h / L) * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖

theorem torusMasslessEigenvalue_def (h c L : ℝ) {d : ℕ} (k : Fin d → ℤ) :
    torusMasslessEigenvalue h c L k =
      c * (h / L) * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ := (rfl)

/-- Non-relativistic massive periodic momentum eigenvalue `ε_m(k) = (h / L)^2 ‖k‖^2 / (2m)` on
`[0, L]^d` (L712–718). -/
def torusMassiveEigenvalue (h m L : ℝ) {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  (h / L) ^ 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 / (2 * m)

theorem torusMassiveEigenvalue_def (h m L : ℝ) {d : ℕ} (k : Fin d → ℤ) :
    torusMassiveEigenvalue h m L k =
      (h / L) ^ 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 / (2 * m) := (rfl)

/-- Massless periodic Hamiltonian on `L^2(\mathbb{T}^d)` in the multivariate Fourier basis. -/
def torusMasslessHamiltonian (d : ℕ) (h c L : ℝ) : TorusL2 d →ₗ.[ℂ] TorusL2 d :=
  diagUnboundedOp (UnitAddTorus.mFourierBasis (d := Fin d)) (torusMasslessEigenvalue h c L)

theorem torusMasslessHamiltonian_def (d : ℕ) (h c L : ℝ) :
    torusMasslessHamiltonian d h c L =
      diagUnboundedOp (UnitAddTorus.mFourierBasis (d := Fin d))
        (torusMasslessEigenvalue h c L) := (rfl)

/-- Non-relativistic massive periodic Hamiltonian on `L^2(\mathbb{T}^d)` in the multivariate
Fourier basis. -/
def torusMassiveHamiltonian (d : ℕ) (h m L : ℝ) : TorusL2 d →ₗ.[ℂ] TorusL2 d :=
  diagUnboundedOp (UnitAddTorus.mFourierBasis (d := Fin d)) (torusMassiveEigenvalue h m L)

theorem torusMassiveHamiltonian_def (d : ℕ) (h m L : ℝ) :
    torusMassiveHamiltonian d h m L =
      diagUnboundedOp (UnitAddTorus.mFourierBasis (d := Fin d))
        (torusMassiveEigenvalue h m L) := (rfl)

theorem nontrivial_torusL2 (d : ℕ) : Nontrivial (TorusL2 d) :=
  ⟨⟨UnitAddTorus.mFourierBasis (d := Fin d) 0, 0,
    (UnitAddTorus.mFourierBasis (d := Fin d)).orthonormal.ne_zero 0⟩⟩

theorem isSelfAdjoint_torusMasslessHamiltonian (d : ℕ) (h c L : ℝ) :
    IsSelfAdjoint (torusMasslessHamiltonian d h c L) := by
  rw [torusMasslessHamiltonian_def]
  exact isSelfAdjoint_diagUnboundedOp _ _

theorem isSelfAdjoint_torusMassiveHamiltonian (d : ℕ) (h m L : ℝ) :
    IsSelfAdjoint (torusMassiveHamiltonian d h m L) := by
  rw [torusMassiveHamiltonian_def]
  exact isSelfAdjoint_diagUnboundedOp _ _

theorem torusMasslessEigenvalue_nonneg {h c L : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hL : 0 ≤ L)
    {d : ℕ} (k : Fin d → ℤ) : 0 ≤ torusMasslessEigenvalue h c L k := by
  rw [torusMasslessEigenvalue_def]
  exact mul_nonneg (mul_nonneg hc (div_nonneg hh hL)) (norm_nonneg _)

theorem torusMassiveEigenvalue_nonneg {h m L : ℝ} (hm : 0 ≤ m) {d : ℕ} (k : Fin d → ℤ) :
    0 ≤ torusMassiveEigenvalue h m L k := by
  rw [torusMassiveEigenvalue_def]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg zero_le_two hm)

theorem isNonnegative_torusMasslessHamiltonian (d : ℕ) {h c L : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    (torusMasslessHamiltonian d h c L).IsNonnegative := by
  rw [torusMasslessHamiltonian_def]
  exact isNonnegative_diagUnboundedOp _ fun k ↦ torusMasslessEigenvalue_nonneg hh hc hL k

theorem isNonnegative_torusMassiveHamiltonian (d : ℕ) {h m L : ℝ} (hm : 0 ≤ m) :
    (torusMassiveHamiltonian d h m L).IsNonnegative := by
  rw [torusMassiveHamiltonian_def]
  exact isNonnegative_diagUnboundedOp _ fun k ↦ torusMassiveEigenvalue_nonneg hm k

private lemma coord_le_norm_int {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |(k i : ℝ)| ≤ ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
  have hsq : |(k i : ℝ)| ^ 2 ≤ ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma sum_abs_le_mul_norm_int {d : ℕ} (k : Fin d → ℤ) :
    (∑ i : Fin d, |(k i : ℝ)|) ≤ (d : ℝ) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
  calc
    (∑ i : Fin d, |(k i : ℝ)|) ≤
        ∑ _i : Fin d, ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ :=
      Finset.sum_le_sum fun i _ ↦ coord_le_norm_int k i
    _ = (d : ℝ) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]

private lemma finite_norm_int_le (d : ℕ) (R : ℝ) :
    {k : Fin d → ℤ | ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ≤ R}.Finite := by
  refine (Set.Finite.pi' fun (_ : Fin d) ↦
    Set.finite_Icc (-⌈max R 0⌉) ⌈max R 0⌉).subset ?_
  intro k hk i
  have hi : |(k i : ℝ)| ≤ max R 0 := (coord_le_norm_int k i).trans (hk.trans (le_max_left R 0))
  have hceil : (max R 0 : ℝ) ≤ (⌈max R 0⌉ : ℤ) := Int.le_ceil _
  have habs : |(k i : ℝ)| ≤ (⌈max R 0⌉ : ℝ) := hi.trans hceil
  have hmem := abs_le.mp habs
  exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩

theorem hasCompactResolvent_torusMasslessHamiltonian (d : ℕ) {h c L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) :
    (torusMasslessHamiltonian d h c L).HasCompactResolvent := by
  rw [torusMasslessHamiltonian_def]
  refine hasCompactResolvent_diagUnboundedOp _ ?_
  rw [Filter.tendsto_atTop]
  intro C
  rw [Filter.eventually_cofinite]
  set α : ℝ := c * (h / L)
  have hα : 0 < α := mul_pos hc (div_pos hh hL)
  refine (finite_norm_int_le d (C / α)).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk ⊢
  rw [torusMasslessEigenvalue_def,
    abs_of_nonneg (mul_nonneg hα.le (norm_nonneg _))] at hk
  exact ((lt_div_iff₀' hα).mpr hk).le

theorem hasCompactResolvent_torusMassiveHamiltonian (d : ℕ) {h m L : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    (torusMassiveHamiltonian d h m L).HasCompactResolvent := by
  rw [torusMassiveHamiltonian_def]
  refine hasCompactResolvent_diagUnboundedOp _ ?_
  rw [Filter.tendsto_atTop]
  intro C
  rw [Filter.eventually_cofinite]
  set α : ℝ := (h / L) ^ 2 / (2 * m)
  have hα : 0 < α := div_pos (pow_pos (div_pos hh hL) 2) (mul_pos zero_lt_two hm)
  refine (finite_norm_int_le d (Real.sqrt (max (C / α) 0))).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk ⊢
  rw [abs_of_nonneg (torusMassiveEigenvalue_nonneg hm.le k), torusMassiveEigenvalue_def,
    show (h / L) ^ 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 / (2 * m) =
      α * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 by simp [α]; ring] at hk
  have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 < C / α :=
    (lt_div_iff₀' hα).mpr hk
  have hsq' : ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 < max (C / α) 0 :=
    hsq.trans_le (le_max_left _ _)
  calc
    ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖
        = Real.sqrt (‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (max (C / α) 0) := Real.sqrt_le_sqrt hsq'.le

private lemma summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ ↦ Real.exp (-a * |(k : ℝ)|) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-a * (n : ℝ)) := by
    have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-a)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-a)]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n ↦ ?_, hnat.congr fun n ↦ ?_⟩
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_pi_prod_of_nonneg {f : ℤ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∀ d : ℕ, Summable fun k : Fin d → ℤ ↦ ∏ i : Fin d, f (k i) := by
  intro d
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ (ℤ × (Fin d → ℤ)) :=
      { toFun := fun k ↦ (k 0, fun j ↦ k j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [← e.symm.summable_iff]
    have hprod_eq : (fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), f (e.symm p i)) =
        fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ j : Fin d, f (p.2 j) := by
      ext ⟨x₀, xs⟩
      dsimp only [e]
      rw [Fin.prod_univ_succ]
      simp
    change Summable fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), f (e.symm p i)
    rw [hprod_eq]
    refine summable_of_sum_le (fun _ ↦ mul_nonneg (hf0 _) (Finset.prod_nonneg fun _ _ ↦ hf0 _))
      (c := (∑' x : ℤ, f x) * (∑' xs : Fin d → ℤ, ∏ j : Fin d, f (xs j))) fun s ↦ ?_
    classical
    let s₁ : Finset ℤ := s.image Prod.fst
    let s₂ : Finset (Fin d → ℤ) := s.image Prod.snd
    have hs : s ⊆ s₁ ×ˢ s₂ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      ∑ p ∈ s, f p.1 * ∏ j : Fin d, f (p.2 j)
          ≤ ∑ p ∈ s₁ ×ˢ s₂, f p.1 * ∏ j : Fin d, f (p.2 j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦
              mul_nonneg (hf0 _) (Finset.prod_nonneg fun _ _ ↦ hf0 _)
      _ = (∑ x ∈ s₁, f x) * (∑ xs ∈ s₂, ∏ j : Fin d, f (xs j)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only
            exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑' x : ℤ, f x) * (∑' xs : Fin d → ℤ, ∏ j : Fin d, f (xs j)) :=
            mul_le_mul (hf.sum_le_tsum s₁ fun _ _ ↦ hf0 _)
              (ih.sum_le_tsum s₂ fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
              (tsum_nonneg hf0)

private lemma summable_exp_neg_mul_norm_int (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : Fin d → ℤ ↦
      Real.exp (-a * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖) := by
  have hcomp := summable_pi_prod_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (summable_exp_neg_mul_abs_int (div_pos ha (by positivity : (0 : ℝ) < (d : ℝ) + 1))) d
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hcomp
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le : (∑ i : Fin d, |(k i : ℝ)|) ≤
      ((d : ℝ) + 1) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
    refine (sum_abs_le_mul_norm_int k).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hrew : (∑ i : Fin d, -(a / ((d : ℝ) + 1)) * |(k i : ℝ)|) =
      -(a / ((d : ℝ) + 1)) * ∑ i : Fin d, |(k i : ℝ)| := by
    rw [← Finset.mul_sum]
  rw [hrew, neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    a * ∑ i : Fin d, |(k i : ℝ)|
        ≤ a * (((d : ℝ) + 1) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖) :=
          mul_le_mul_of_nonneg_left hsum_le ha.le
    _ = a * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ * ((d : ℝ) + 1) := by ring

private lemma summable_exp_neg_mul_norm_sq_int (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : Fin d → ℤ ↦
      Real.exp (-a * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_exp_neg_mul_norm_int d ha).mul_left (Real.exp a))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ≤
      ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ - 1 / 2)]
  nlinarith

theorem isExpTraceClass_torusMasslessHamiltonian (d : ℕ) {h c L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) :
    IsExpTraceClass (torusMasslessHamiltonian d h c L)
      (isSelfAdjoint_torusMasslessHamiltonian d h c L) := by
  rw [isExpTraceClass_def]
  intro β hβ
  rw [isExpTraceClassAt_def]
  have hs : Summable fun k : Fin d → ℤ ↦
      ‖(Real.exp (-β * torusMasslessEigenvalue h c L k) : ℂ)‖ := by
    refine (summable_exp_neg_mul_norm_int d (mul_pos hβ (mul_pos hc (div_pos hh hL)))).congr
      fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, torusMasslessEigenvalue_def]
    congr 1; ring
  refine isTraceClass_of_hilbertBasis_diagonal (UnitAddTorus.mFourierBasis (d := Fin d)) hs
    fun k ↦ ?_
  exact expNegOp_eigenbasis _ _ (isNonnegative_torusMasslessHamiltonian d hh.le hc.le hL.le)
    (UnitAddTorus.mFourierBasis (d := Fin d)) (fun j ↦ by
      rw [torusMasslessHamiltonian_def]
      exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩) hβ.le k

theorem isExpTraceClass_torusMassiveHamiltonian (d : ℕ) {h m L : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    IsExpTraceClass (torusMassiveHamiltonian d h m L)
      (isSelfAdjoint_torusMassiveHamiltonian d h m L) := by
  rw [isExpTraceClass_def]
  intro β hβ
  rw [isExpTraceClassAt_def]
  have hs : Summable fun k : Fin d → ℤ ↦
      ‖(Real.exp (-β * torusMassiveEigenvalue h m L k) : ℂ)‖ := by
    refine (summable_exp_neg_mul_norm_sq_int d
      (mul_pos hβ (div_pos (sq_pos_of_pos (div_pos hh hL)) (by positivity : 0 < 2 * m)))).congr
      fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, torusMassiveEigenvalue_def]
    congr 1; ring
  refine isTraceClass_of_hilbertBasis_diagonal (UnitAddTorus.mFourierBasis (d := Fin d)) hs
    fun k ↦ ?_
  exact expNegOp_eigenbasis _ _ (isNonnegative_torusMassiveHamiltonian d hm.le)
    (UnitAddTorus.mFourierBasis (d := Fin d)) (fun j ↦ by
      rw [torusMassiveHamiltonian_def]
      exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩) hβ.le k

theorem minEigenvalue_torusMasslessHamiltonian (d : ℕ) {h c L : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) :
    let _ := nontrivial_torusL2 d
    minEigenvalue (torusMasslessHamiltonian d h c L)
      (isSelfAdjoint_torusMasslessHamiltonian d h c L)
      (hasCompactResolvent_torusMasslessHamiltonian d hh hc hL)
      (isNonnegative_torusMasslessHamiltonian d hh.le hc.le hL.le) = 0 := by
  let _ := nontrivial_torusL2 d
  refine le_antisymm ?_ (minEigenvalue_nonneg _ _ _)
  have hle := minEigenvalue_le_of_hilbertBasis
    (isSelfAdjoint_torusMasslessHamiltonian d h c L)
    (hasCompactResolvent_torusMasslessHamiltonian d hh hc hL)
    (isNonnegative_torusMasslessHamiltonian d hh.le hc.le hL.le)
    (UnitAddTorus.mFourierBasis (d := Fin d)) (fun j ↦ by
      rw [torusMasslessHamiltonian_def]
      exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩) 0
  have h0 : torusMasslessEigenvalue h c L (0 : Fin d → ℤ) = 0 := by
    have hz : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext; simp
    rw [torusMasslessEigenvalue_def, hz, norm_zero, mul_zero]
  exact hle.trans_eq h0

theorem minEigenvalue_torusMassiveHamiltonian (d : ℕ) {h m L : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    let _ := nontrivial_torusL2 d
    minEigenvalue (torusMassiveHamiltonian d h m L)
      (isSelfAdjoint_torusMassiveHamiltonian d h m L)
      (hasCompactResolvent_torusMassiveHamiltonian d hh hm hL)
      (isNonnegative_torusMassiveHamiltonian d hm.le) = 0 := by
  let _ := nontrivial_torusL2 d
  refine le_antisymm ?_ (minEigenvalue_nonneg _ _ _)
  have hle := minEigenvalue_le_of_hilbertBasis
    (isSelfAdjoint_torusMassiveHamiltonian d h m L)
    (hasCompactResolvent_torusMassiveHamiltonian d hh hm hL)
    (isNonnegative_torusMassiveHamiltonian d hm.le)
    (UnitAddTorus.mFourierBasis (d := Fin d)) (fun j ↦ by
      rw [torusMassiveHamiltonian_def]
      exact ⟨diagUnboundedOp_basis_mem_domain _ _ j, diagUnboundedOp_apply_basis _ _ j⟩) 0
  have h0 : torusMassiveEigenvalue h m L (0 : Fin d → ℤ) = 0 := by
    have hz : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext; simp
    rw [torusMassiveEigenvalue_def, hz, norm_zero]
    ring
  exact hle.trans_eq h0

/-- Torus particle-number spectral action `S_Number(β)` for massless particles in dimension `d`
(Section 5, L746–754). -/
def torusMasslessNumber (d : ℕ) (h c L q β z : ℝ) : ℝ :=
  h * ∑' k : Fin d → ℤ, planckDist q β z (torusMasslessEigenvalue h c L k)

theorem torusMasslessNumber_def (d : ℕ) (h c L q β z : ℝ) :
    torusMasslessNumber d h c L q β z =
      h * ∑' k : Fin d → ℤ, planckDist q β z (torusMasslessEigenvalue h c L k) := (rfl)

/-- Torus particle-number spectral action `S_Number(β)` for non-relativistic massive particles in
dimension `d` (Section 5, L727–734). -/
def torusMassiveNumber (d : ℕ) (h m L q β z : ℝ) : ℝ :=
  h * ∑' k : Fin d → ℤ, planckDist q β z (torusMassiveEigenvalue h m L k)

theorem torusMassiveNumber_def (d : ℕ) (h m L q β z : ℝ) :
    torusMassiveNumber d h m L q β z =
      h * ∑' k : Fin d → ℤ, planckDist q β z (torusMassiveEigenvalue h m L k) := (rfl)

private lemma planckDist_le_exp_bound_zero {q β z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β 0 z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ 0, planckDist q β z ε ≤ C * Real.exp (-β * ε) := by
  rcases le_or_gt q 0 with hq | hq
  · exact ⟨z, hz.pos.le, fun _ _ ↦ planckDist_le_boltzmann hz.pos hq⟩
  · have hden : 0 < 1 - z * q * Real.exp (-β * 0) := hz.one_sub_mul_exp_pos hβ le_rfl
    exact ⟨z / (1 - z * q * Real.exp (-β * 0)), div_nonneg hz.pos.le hden.le,
      fun ε hε ↦ planckDist_le_const_mul_boltzmann hz hq hβ hε⟩

theorem summable_planckDist_torusMassless (d : ℕ) {h c L q β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    Summable fun k : Fin d → ℤ ↦ planckDist q β z (torusMasslessEigenvalue h c L k) := by
  obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero hβ.le hz
  have hs := summable_exp_neg_mul_norm_int d (mul_pos hβ (mul_pos hc (div_pos hh hL)))
  refine Summable.of_nonneg_of_le
    (fun k ↦ (planckDist_pos hz hβ.le (torusMasslessEigenvalue_nonneg hh.le hc.le hL.le k)).le)
    (fun k ↦ ?_) (hs.mul_left C)
  have hle := hC _ (torusMasslessEigenvalue_nonneg hh.le hc.le hL.le k)
  refine hle.trans_eq ?_
  rw [torusMasslessEigenvalue_def]
  congr 2; ring

theorem summable_planckDist_torusMassive (d : ℕ) {h m L q β z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    Summable fun k : Fin d → ℤ ↦ planckDist q β z (torusMassiveEigenvalue h m L k) := by
  obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero hβ.le hz
  have hs := summable_exp_neg_mul_norm_sq_int d
    (mul_pos hβ (div_pos (sq_pos_of_pos (div_pos hh hL)) (by positivity : 0 < 2 * m)))
  refine Summable.of_nonneg_of_le
    (fun k ↦ (planckDist_pos hz hβ.le (torusMassiveEigenvalue_nonneg hm.le k)).le)
    (fun k ↦ ?_) (hs.mul_left C)
  have hle := hC (torusMassiveEigenvalue h m L k) (torusMassiveEigenvalue_nonneg hm.le k)
  refine hle.trans_eq ?_
  rw [torusMassiveEigenvalue_def]
  congr 2; ring

private lemma spectralAction_diag_eq_tsum {κ ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M)
    (hs : Summable fun k : κ ↦ |φ (lam k)|) :
    spectralAction (diagUnboundedOp b lam) (isSelfAdjoint_diagUnboundedOp b lam)
      φ hφ_meas 0 hφ_bdd = ∑' k : κ, φ (lam k) := by
  rw [spectralAction_def, spectralActionOp_def]
  have heig : ∀ k : κ,
      realBorelOp (diagUnboundedOp b lam) (isSelfAdjoint_diagUnboundedOp b lam)
        ((Set.Ici 0).indicator φ) (hφ_meas.indicator measurableSet_Ici)
        (bounded_indicator_Ici_of_ge φ 0 hφ_bdd) (b k) = (φ (lam k) : ℂ) • b k := fun k ↦ by
    rw [realBorelOp_eigenbasis (diagUnboundedOp b lam) (isSelfAdjoint_diagUnboundedOp b lam) b
      (fun j ↦ ⟨diagUnboundedOp_basis_mem_domain b lam j, diagUnboundedOp_apply_basis b lam j⟩)
      ((Set.Ici 0).indicator φ) (hφ_meas.indicator measurableSet_Ici)
      (bounded_indicator_Ici_of_ge φ 0 hφ_bdd) k,
      Set.indicator_of_mem (hlam k)]
  have htr := operatorTrace_of_hilbertBasis_diagonal b
    (c := fun k : κ ↦ (φ (lam k) : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs) heig
  rw [htr, ← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma spectralAction_congr_op {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {H₁ H₂ : ℋ →ₗ.[ℂ] ℋ} (heq : H₁ = H₂) (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |φ t| ≤ M) :
    spectralAction H₁ hH₁ φ hφ_meas 0 hφ_bdd = spectralAction H₂ hH₂ φ hφ_meas 0 hφ_bdd := by
  subst heq; rfl

private lemma spectralAction_fNumber_at_zero {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ]
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hcH : H.HasCompactResolvent) (hnn : H.IsNonnegative)
    (hexp : IsExpTraceClass H hH) (h q β z : ℝ) (hβ : 0 < β)
    (hmin : minEigenvalue H hH hcH hnn = 0) (hz : IsAdmissibleActivity q β 0 z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp H hH (fNumber h q β z) hf_meas 0 hf_bdd) := by
  have hz' : IsAdmissibleActivity q β (minEigenvalue H hH hcH hnn) z := by rwa [hmin]
  obtain ⟨hf_meas, hf_bdd, htc⟩ := isTraceClass_fNumber H hH hcH hnn hexp h q β z hβ hz'
  have hcast : ∀ (E₀ : ℝ) (_ : E₀ = 0)
      (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp H hH (fNumber h q β z) hf_meas E₀ hb) →
      ∃ (hf_bdd0 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
        IsTraceClass (spectralActionOp H hH (fNumber h q β z) hf_meas 0 hf_bdd0) := by
    rintro _ rfl hb h; exact ⟨hb, h⟩
  obtain ⟨hf_bdd0, htc0⟩ := hcast _ hmin hf_bdd htc
  exact ⟨hf_meas, hf_bdd0, htc0⟩

theorem spectralAction_torusMasslessHamiltonian (d : ℕ) {h c L q β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp (torusMasslessHamiltonian d h c L)
        (isSelfAdjoint_torusMasslessHamiltonian d h c L) (fNumber h q β z) hf_meas 0 hf_bdd) ∧
      spectralAction (torusMasslessHamiltonian d h c L)
        (isSelfAdjoint_torusMasslessHamiltonian d h c L) (fNumber h q β z) hf_meas 0 hf_bdd =
        torusMasslessNumber d h c L q β z := by
  let _ := nontrivial_torusL2 d
  have hsa := isSelfAdjoint_torusMasslessHamiltonian d h c L
  have hcr := hasCompactResolvent_torusMasslessHamiltonian d hh hc hL
  have hnn := isNonnegative_torusMasslessHamiltonian d hh.le hc.le hL.le
  have hexp := isExpTraceClass_torusMasslessHamiltonian d hh hc hL
  have hmin := minEigenvalue_torusMasslessHamiltonian d hh hc hL
  obtain ⟨hf_meas, hf_bdd, htc⟩ :=
    spectralAction_fNumber_at_zero _ hsa hcr hnn hexp h q β z hβ hmin hz
  refine ⟨hf_meas, hf_bdd, htc, ?_⟩
  have hs_abs : Summable fun k : Fin d → ℤ ↦
      |fNumber h q β z (torusMasslessEigenvalue h c L k)| := by
    have hs := summable_planckDist_torusMassless d hh hc hL hβ hz
    refine (hs.mul_left |h|).congr fun k ↦ ?_
    rw [fNumber_def, abs_mul, abs_of_pos (planckDist_pos hz hβ.le
      (torusMasslessEigenvalue_nonneg hh.le hc.le hL.le k))]
  rw [spectralAction_congr_op (torusMasslessHamiltonian_def d h c L) _
      (isSelfAdjoint_diagUnboundedOp _ _) _ hf_meas hf_bdd,
    spectralAction_diag_eq_tsum (UnitAddTorus.mFourierBasis (d := Fin d)) _
      (torusMasslessEigenvalue_nonneg hh.le hc.le hL.le) _ hf_meas hf_bdd hs_abs,
    torusMasslessNumber_def]
  simp_rw [fNumber_def, tsum_mul_left]

theorem spectralAction_torusMassiveHamiltonian (d : ℕ) {h m L q β z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp (torusMassiveHamiltonian d h m L)
        (isSelfAdjoint_torusMassiveHamiltonian d h m L) (fNumber h q β z) hf_meas 0 hf_bdd) ∧
      spectralAction (torusMassiveHamiltonian d h m L)
        (isSelfAdjoint_torusMassiveHamiltonian d h m L) (fNumber h q β z) hf_meas 0 hf_bdd =
        torusMassiveNumber d h m L q β z := by
  let _ := nontrivial_torusL2 d
  have hsa := isSelfAdjoint_torusMassiveHamiltonian d h m L
  have hcr := hasCompactResolvent_torusMassiveHamiltonian d hh hm hL
  have hnn := isNonnegative_torusMassiveHamiltonian (h := h) (L := L) d hm.le
  have hexp := isExpTraceClass_torusMassiveHamiltonian d hh hm hL
  have hmin := minEigenvalue_torusMassiveHamiltonian d hh hm hL
  obtain ⟨hf_meas, hf_bdd, htc⟩ :=
    spectralAction_fNumber_at_zero _ hsa hcr hnn hexp h q β z hβ hmin hz
  refine ⟨hf_meas, hf_bdd, htc, ?_⟩
  have hs_abs : Summable fun k : Fin d → ℤ ↦
      |fNumber h q β z (torusMassiveEigenvalue h m L k)| := by
    have hs := summable_planckDist_torusMassive d hh hm hL hβ hz
    refine (hs.mul_left |h|).congr fun k ↦ ?_
    rw [fNumber_def, abs_mul, abs_of_pos (planckDist_pos hz hβ.le
      (torusMassiveEigenvalue_nonneg hm.le k))]
  rw [spectralAction_congr_op (torusMassiveHamiltonian_def d h m L) _
      (isSelfAdjoint_diagUnboundedOp _ _) _ hf_meas hf_bdd,
    spectralAction_diag_eq_tsum (UnitAddTorus.mFourierBasis (d := Fin d)) _
      (torusMassiveEigenvalue_nonneg hm.le) _ hf_meas hf_bdd hs_abs,
    torusMassiveNumber_def]
  simp_rw [fNumber_def, tsum_mul_left]

end TorusHamiltonians

/-! ### 2. Rapid Decay and Proposition `\ref{mssv}` (Massive Torus Asymptotics) -/

section MassiveAsymptotics

/-- Super-polynomial decay $F = o(\beta^\infty)$ as $\beta \downarrow 0$ (`asyquJTPArev.tex`,
L699–702): $\lim_{\beta \downarrow 0} F(\beta)/\beta^n = 0$ for every $n \in \mathbb{N}$. -/
def IsLittleORapidDecay (F : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, F =o[𝓝[>] 0] fun β : ℝ ↦ β ^ n

theorem isLittleORapidDecay_def (F : ℝ → ℝ) :
    IsLittleORapidDecay F ↔ ∀ n : ℕ, F =o[𝓝[>] 0] fun β : ℝ ↦ β ^ n := Iff.rfl

private def scaleCLE (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ε : ℝ) (hε : ε ≠ 0) :
    V ≃L[ℝ] V where
  toFun x := ε • x
  invFun x := ε⁻¹ • x
  left_inv x := by simp [smul_smul, hε]
  right_inv x := by simp [smul_smul, hε]
  map_add' x y := smul_add ε x y
  map_smul' r x := smul_comm ε r x
  continuous_toFun := continuous_const_smul ε
  continuous_invFun := continuous_const_smul ε⁻¹

private lemma inv_sub_mul_exp_schwartz (d : ℕ) {a q z : ℝ} (ha : 0 < a) (_hq_le : q ≤ 1)
    (hz : IsAdmissibleActivity q 1 0 z) :
    ∃ G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ∀ x : EuclideanSpace ℝ (Fin d),
        G x = (((z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ : ℝ) : ℂ) := by
  have hexp0 : (0 : ℝ) < 1 - z * q := by
    have h1 := hz.one_sub_mul_exp_pos zero_le_one (le_refl (0 : ℝ))
    rwa [mul_zero, Real.exp_zero, mul_one] at h1
  obtain ⟨δ, hδ0, c₀, hc₀, hc_le⟩ :
      ∃ δ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (-δ) (1 + δ), c₀ ≤ 1 - z * q * t := by
    rcases le_or_gt q 0 with hq | hq
    · have hznq : 0 ≤ z * (-q) := mul_nonneg hz.pos.le (neg_nonneg.mpr hq)
      refine ⟨1 / (2 * (z * (-q) + 1)), div_pos one_pos (mul_pos two_pos (by linarith)),
        1 / 2, by norm_num, fun t ht ↦ ?_⟩
      have h1 : z * (-q) * (-t) ≤ z * (-q) * (1 / (2 * (z * (-q) + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) hznq
      have h2 : z * (-q) * (1 / (2 * (z * (-q) + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    · have hzq : 0 < z * q := mul_pos hz.pos hq
      refine ⟨(1 - z * q) / (2 * (z * q)), div_pos hexp0 (mul_pos two_pos hzq),
        (1 - z * q) / 2, half_pos hexp0, fun t ht ↦ ?_⟩
      have h1 : z * q * t ≤ z * q * (1 + (1 - z * q) / (2 * (z * q))) :=
        mul_le_mul_of_nonneg_left ht.2.le hzq.le
      have h2 : z * q * (1 + (1 - z * q) / (2 * (z * q))) = z * q + (1 - z * q) / 2 := by
        have hz_ne : z ≠ 0 := hz.pos.ne'
        have hq_ne : q ≠ 0 := hq.ne'
        field_simp
      linarith
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  let φ : ℝ → ℂ := fun t ↦ ((z / (1 - z * q * t) : ℝ) : ℂ)
  have hden_ne : ∀ t ∈ U, 1 - z * q * t ≠ 0 := fun t ht ↦ (hc₀.trans_le (hc_le t ht)).ne'
  have hφ_smoothU : ContDiffOn ℝ ∞ φ U := by
    have hreal : ContDiffOn ℝ ∞ (fun t : ℝ ↦ z / (1 - z * q * t)) U :=
      contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)) hden_ne
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφ_smooth : ContDiffOn ℝ ∞ φ (Set.Icc (0 : ℝ) 1) := hφ_smoothU.mono hIcc_sub
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-a * ‖x‖ ^ 2)
  have hu_range : Set.range u ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) (sq_nonneg _))⟩
  have ha_re : (0 : ℂ).re < (a : ℂ).re := by simp [ha]
  let gau : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.gaussian ha_re
  have hu_temp : Function.HasTemperateGrowth u := by
    have hu_eq : u = fun x ↦ Complex.reCLM (gau x) := by
      ext x
      simp only [u, gau, SchwartzMap.gaussian_apply, Complex.reCLM_apply, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hu_eq]
    exact Complex.reCLM.hasTemperateGrowth.comp gau.hasTemperateGrowth
  have hφ_bd : ∀ N : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ (_ : 0 ≤ C), ∀ n ≤ N, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ n φ (Set.Icc (0 : ℝ) 1) x‖ ≤ C * (1 + ‖x‖) ^ k := by
    intro N
    have hbd_each : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDerivWithin ℝ n φ (Set.Icc (0 : ℝ) 1) x‖ ≤ C := fun n ↦ by
      have hcont : ContinuousOn (iteratedFDerivWithin ℝ n φ (Set.Icc (0 : ℝ) 1))
          (Set.Icc (0 : ℝ) 1) :=
        hφ_smooth.continuousOn_iteratedFDerivWithin (mod_cast le_top)
          (uniqueDiffOn_Icc zero_lt_one)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
    choose Cn hCn0 hCn using hbd_each
    refine ⟨0, ∑ n ∈ Finset.range (N + 1), Cn n,
      Finset.sum_nonneg fun n _ ↦ hCn0 n, fun n hn x hx ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (hCn n x hx).trans (Finset.single_le_sum (fun m _ ↦ hCn0 m)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hcomp_temp : Function.HasTemperateGrowth (φ ∘ u) :=
    hu_temp.comp' hu_range (uniqueDiffOn_Icc zero_lt_one) hφ_smooth hφ_bd
  refine ⟨SchwartzMap.smulLeftCLM ℂ (φ ∘ u) gau, fun x ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hcomp_temp]
  simp only [Function.comp_def, smul_eq_mul, φ, u, gau, SchwartzMap.gaussian_apply,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul]
  congr 1
  have hexp : Real.exp (a * ‖x‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hu_mem : u x ∈ U := hIcc_sub (hu_range ⟨x, rfl⟩)
  have hden1 : 1 - z * q * Real.exp (-a * ‖x‖ ^ 2) ≠ 0 := hden_ne (u x) hu_mem
  have hden2 : z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q ≠ 0 := by
    have hp := hz.inv_mul_exp_sub_pos zero_le_one (mul_nonneg ha.le (sq_nonneg ‖x‖))
    rw [one_mul] at hp
    exact hp.ne'
  rw [neg_mul, Real.exp_neg]
  field_simp [hz.pos.ne', hexp, hden1, hden2]

private lemma fourier_comp_smul_schwartz {d : ℕ} (G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {ε : ℝ} (hε : 0 < ε) (m : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ G (ε • x)) m =
      (((ε ^ d)⁻¹ : ℝ) : ℂ) * 𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) (ε⁻¹ • m) := by
  simp_rw [Real.fourier_eq]
  have hlin : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.fourierChar (-⟪x, m⟫) • G (ε • x) =
        Real.fourierChar (-⟪ε • x, ε⁻¹ • m⟫) • G (ε • x) := fun x ↦ by
    congr 2
    rw [inner_smul_left, inner_smul_right]
    simp [hε.ne']
  simp_rw [hlin]
  have hs := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.fourierChar (-⟪y, ε⁻¹ • m⟫) • G y) ε (hR := hε.le)
  rw [finrank_euclideanSpace_fin] at hs
  simpa only [Complex.real_smul] using hs

private lemma exists_int_lattice_equiv (d : ℕ) :
    ∃ latEquiv : (Fin d → ℤ) ≃ₗ[ℤ]
        Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)),
      ∀ k : Fin d → ℤ,
        (latEquiv k : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)) := by
  let o : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hrange_eq : Set.range (o.toBasis : Fin d → EuclideanSpace ℝ (Fin d)) = Set.range o := by
    simp
  let e : (Fin d → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o) :=
    ((o.toBasis.restrictScalars ℤ).equivFun.symm).trans
      (LinearEquiv.ofEq _ _ (by rw [hrange_eq]))
  refine ⟨e, fun k ↦ ?_⟩
  have hcoe_eq :
      ((e k : Submodule.span ℤ (Set.range o)) : EuclideanSpace ℝ (Fin d)) =
        (((o.toBasis.restrictScalars ℤ).equivFun.symm k :
          Submodule.span ℤ (Set.range (o.toBasis : Fin d → EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d)) := rfl
  rw [hcoe_eq, Basis.equivFun_symm_apply]
  have hsum_val :
      ((∑ i : Fin d, k i • (o.toBasis.restrictScalars ℤ) i :
        Submodule.span ℤ (Set.range (o.toBasis : Fin d → EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d)) =
        ∑ i : Fin d, (k i : ℝ) • o i := by
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, Basis.restrictScalars_apply,
      OrthonormalBasis.coe_toBasis]
  rw [hsum_val]
  symm
  refine (o.sum_repr' (WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)))).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [o]
  rw [EuclideanSpace.basisFun_inner]

private lemma poisson_gaussian_identity {d : ℕ} {a q z : ℝ}
    (G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hG : ∀ x : EuclideanSpace ℝ (Fin d),
      G x = (((z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ : ℝ) : ℂ))
    (latEquiv : (Fin d → ℤ) ≃ₗ[ℤ]
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)))
    (hlat_coe : ∀ k : Fin d → ℤ,
      (latEquiv k : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)))
    {β : ℝ} (hβ : 0 < β) :
    ((∑' k : Fin d → ℤ,
        planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt β ^ d)⁻¹ : ℝ) •
        ((𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) 0) +
          ∑' m : {m : Fin d → ℤ // m ≠ 0},
            𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              ((Real.sqrt β)⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))) := by
  let o : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  set ε : ℝ := Real.sqrt β
  have hε : 0 < ε := Real.sqrt_pos.mpr hβ
  let Gε : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (scaleCLE (EuclideanSpace ℝ (Fin d)) ε hε.ne') G
  have hGε_coe : (Gε : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ G (ε • x) := rfl
  have hps := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis Gε o 0
  simp only [zero_add, inner_zero_left] at hps
  have hps' : (∑' ℓ : Submodule.span ℤ (Set.range o), Gε ℓ) =
      ∑' m : Submodule.span ℤ (Set.range o), 𝓕 (Gε : EuclideanSpace ℝ (Fin d) → ℂ) m := by
    simpa using hps
  have hlhs :
      (∑' ℓ : Submodule.span ℤ (Set.range o), Gε ℓ) =
        ((∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2) : ℝ) :
          ℂ) := by
    rw [← latEquiv.toEquiv.tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    change G (ε • (latEquiv k : EuclideanSpace ℝ (Fin d))) = _
    rw [hG, hlat_coe, norm_smul, Real.norm_of_nonneg hε.le, mul_pow,
      Real.sq_sqrt hβ.le, planckDist_def, one_mul, mul_assoc]
  have hrhs_scale :
      (∑' m : Submodule.span ℤ (Set.range o), 𝓕 (Gε : EuclideanSpace ℝ (Fin d) → ℂ) m) =
        (((ε ^ d)⁻¹ : ℝ) : ℂ) •
          ∑' m : Fin d → ℤ,
            𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))) := by
    rw [← latEquiv.toEquiv.tsum_eq]
    have hterm : ∀ m : Fin d → ℤ,
        𝓕 (Gε : EuclideanSpace ℝ (Fin d) → ℂ) (latEquiv m) =
          (((ε ^ d)⁻¹ : ℝ) : ℂ) *
            𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))) := fun m ↦ by
      rw [hGε_coe]
      exact fourier_comp_smul_schwartz G hε (latEquiv m)
    calc
      ∑' m : Fin d → ℤ, 𝓕 (Gε : EuclideanSpace ℝ (Fin d) → ℂ) (latEquiv.toEquiv m)
          = ∑' m : Fin d → ℤ,
              (((ε ^ d)⁻¹ : ℝ) : ℂ) *
                𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))) :=
            tsum_congr hterm
      _ = (((ε ^ d)⁻¹ : ℝ) : ℂ) •
            ∑' m : Fin d → ℤ,
              𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
                (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))) := by
            rw [tsum_mul_left, smul_eq_mul]
  have hs_fourier : Summable fun m : Fin d → ℤ ↦
      𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
        (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))) := by
    have hGε_sum :
        Summable fun m : Submodule.span ℤ (Set.range o) ↦
          𝓕 (Gε : EuclideanSpace ℝ (Fin d) → ℂ) m := by
      simpa only [SchwartzMap.fourier_coe, zero_add] using
        ZLattice.summable_poisson_left (Submodule.span ℤ (Set.range o)) (𝓕 Gε) 0
    rw [← latEquiv.toEquiv.summable_iff] at hGε_sum
    have hterm : ∀ m : Fin d → ℤ,
        (((ε ^ d) : ℝ) : ℂ) * 𝓕 (Gε : EuclideanSpace ℝ (Fin d) → ℂ) (latEquiv m) =
          𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
            (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))) := fun m ↦ by
      rw [hGε_coe, fourier_comp_smul_schwartz G hε, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_pos hε d).ne', Complex.ofReal_one, one_mul]
    exact (hGε_sum.mul_left (((ε ^ d) : ℝ) : ℂ)).congr hterm
  let S0 : Set (Fin d → ℤ) := {0}
  let φF : (Fin d → ℤ) → ℂ := fun m ↦
    𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d)))
  have hφ0 : φF 0 = 𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) 0 := by
    simp only [φF, map_zero, ZeroMemClass.coe_zero, smul_zero]
  have hs1 : HasSum (S0.indicator φF) (𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) 0) := by
    have heq : S0.indicator φF = fun m ↦ if m = 0 then φF 0 else 0 := by
      ext m
      by_cases hm : m = 0 <;> simp [S0, hm]
    rw [heq, ← hφ0]
    exact hasSum_ite_eq 0 (φF 0)
  have hs2 : HasSum (S0ᶜ.indicator φF) (∑' m : {m : Fin d → ℤ // m ≠ 0}, φF m.1) := by
    have hS0c : S0ᶜ = {m : Fin d → ℤ | m ≠ 0} := by ext m; simp [S0]
    rw [hS0c]
    exact (hasSum_subtype_iff_indicator (f := φF) (s := {m : Fin d → ℤ | m ≠ 0})).mp
      (hs_fourier.subtype (fun m : Fin d → ℤ ↦ m ≠ 0)).hasSum
  have hsplit : (∑' m : Fin d → ℤ, φF m) =
      𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) 0 +
        ∑' m : {m : Fin d → ℤ // m ≠ 0}, φF m.1 :=
    ((hs1.add hs2).congr_fun fun m ↦
      (congrFun (Set.indicator_self_add_compl S0 φF) m).symm).tsum_eq
  have hrhs_φ :
      (∑' m : Fin d → ℤ,
        𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
          (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d)))) =
        ∑' m : Fin d → ℤ, φF m := rfl
  rw [← hlhs, hps', hrhs_scale, hrhs_φ, hsplit]
  simp only [smul_eq_mul, Complex.real_smul]
  dsimp only [φF, ε]

private lemma fourier_nonzero_lattice_norm_le {d : ℕ} (n : ℕ)
    (G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (latEquiv : (Fin d → ℤ) ≃ₗ[ℤ]
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)))
    (hlat_coe : ∀ k : Fin d → ℤ,
      (latEquiv k : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)))
    {ε : ℝ} (hε : 0 < ε) (m : Fin d → ℤ) (hm : m ≠ 0) :
    ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
        (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d)))‖ ≤
      SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
        ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ := by
  let K : ℕ := 2 * n + 2 * d
  have hm_ge1 : (1 : ℝ) ≤ ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
    have h1 : (1 : ℝ) ≤ |(m i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (hlat_coe m ▸ coord_le_norm_int m i₀)
  have hm_pos : 0 < ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ := zero_lt_one.trans_le hm_ge1
  have hsch : ‖ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ K *
      ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
        (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d)))‖ ≤
      SchwartzMap.seminorm ℂ K 0 (𝓕 G) := by
    simpa only [SchwartzMap.fourier_coe] using
      SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 G) K _
  have hinv : ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
      (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d)))‖ ≤
      SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K *
        ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (-((K : ℕ) : ℤ)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow] at hsch
    have h1 : ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
        (ε⁻¹ • (latEquiv m : EuclideanSpace ℝ (Fin d)))‖ ≤
        SchwartzMap.seminorm ℂ K 0 (𝓕 G) /
          ((ε ^ K)⁻¹ * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ K) :=
      (le_div_iff₀' (by positivity)).mpr hsch
    refine h1.trans_eq ?_
    rw [zpow_neg, zpow_natCast]
    field_simp [(pow_pos hε K).ne', (pow_pos hm_pos K).ne']
  have hprod_le : ∏ i : Fin d, (1 + (m i : ℝ) ^ 2) ≤
      (2 : ℝ) ^ d * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d) := by
    have hfactor : ∀ i : Fin d,
        1 + (m i : ℝ) ^ 2 ≤ 2 * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2 := fun i ↦ by
      have hci : (m i : ℝ) ^ 2 ≤ ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        rw [hlat_coe, EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (m j : ℝ)) (Finset.mem_univ i)
      have h1 : (1 : ℝ) ≤ ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2 := one_le_pow₀ hm_ge1
      have h2 : 1 + (m i : ℝ) ^ 2 ≤
          ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
            ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
        add_le_add h1 hci
      exact h2.trans_eq (two_mul (‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2)).symm
    have hs : ∀ s : Finset (Fin d),
        ∏ i ∈ s, (1 + (m i : ℝ) ^ 2) ≤
          ∏ _i ∈ s, (2 * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    calc
      ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)
          ≤ ∏ _i : Fin d, (2 * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2) := hs Finset.univ
      _ = (2 * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ d := by
            simp [Finset.prod_const]
      _ = (2 : ℝ) ^ d * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d) := by
            rw [mul_pow, ← pow_mul]
  have hnorm_ge : (2 : ℝ) ^ (-((d : ℤ))) * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2) ≤
      ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ K := by
    have h2n : (1 : ℝ) ≤ ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * n) :=
      one_le_pow₀ hm_ge1
    have h2d : (2 : ℝ) ^ (-((d : ℤ))) * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2) ≤
        ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d) := by
      rw [zpow_neg, zpow_natCast]
      calc
        ((2 : ℝ) ^ d)⁻¹ * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)
            ≤ ((2 : ℝ) ^ d)⁻¹ *
                ((2 : ℝ) ^ d * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d) := by
              field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) d).ne']
    calc
      (2 : ℝ) ^ (-((d : ℤ))) * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)
          = 1 * ((2 : ℝ) ^ (-((d : ℤ))) * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)) := (one_mul _).symm
      _ ≤ 1 * ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d) :=
          mul_le_mul_of_nonneg_left h2d zero_le_one
      _ ≤ ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * n) *
            ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (2 * d) :=
          mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ K := by simp only [K, pow_add]
  have hinv_le : ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (-((K : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ d * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_natCast, Finset.prod_inv_distrib]
    have hpos_p : 0 < (2 : ℝ) ^ (-((d : ℤ))) * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2) :=
      mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity)
    refine (inv_anti₀ hpos_p hnorm_ge).trans_eq ?_
    rw [mul_inv, zpow_neg, zpow_natCast, inv_inv]
  refine hinv.trans ?_
  calc
    SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K *
        ‖(latEquiv m : EuclideanSpace ℝ (Fin d))‖ ^ (-((K : ℕ) : ℤ))
        ≤ SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K *
            ((2 : ℝ) ^ d * ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (apply_nonneg _ _) (by positivity))
    _ = SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
          ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ := by
        dsimp only [K]; ring

private lemma summable_inv_one_add_sq_int :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹ := by
  have hnat : Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    rw [one_div]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩

private lemma poisson_gaussian_re_tail_le {d : ℕ} (n : ℕ)
    (G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (latEquiv : (Fin d → ℤ) ≃ₗ[ℤ]
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)))
    (hlat_coe : ∀ k : Fin d → ℤ,
      (latEquiv k : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)))
    (hprod_sum : Summable fun m : Fin d → ℤ ↦ ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    |(∑' m : {m : Fin d → ℤ // m ≠ 0},
        𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
          (ε⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))).re| ≤
      SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d *
        (∑' m : Fin d → ℤ, ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹) * ε ^ (2 * n + 2 * d) := by
  have hCK0 : 0 ≤ SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) := apply_nonneg _ _
  have hterm_bd : ∀ m : {m : Fin d → ℤ // m ≠ 0},
      ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
          (ε⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))‖ ≤
        SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
          ∏ i : Fin d, (1 + (m.1 i : ℝ) ^ 2)⁻¹ :=
    fun m ↦ fourier_nonzero_lattice_norm_le n G latEquiv hlat_coe hε m.1 m.2
  have hs_sub : Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦
      SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
        ∏ i : Fin d, (1 + (m.1 i : ℝ) ^ 2)⁻¹ :=
    (hprod_sum.subtype _).mul_left _
  have hs_fsub : Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦
      ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
          (ε⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hs_sub
  calc
    |(∑' m : {m : Fin d → ℤ // m ≠ 0},
          𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
            (ε⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))).re|
        ≤ ‖∑' m : {m : Fin d → ℤ // m ≠ 0},
            𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              (ε⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))‖ :=
          Complex.abs_re_le_norm _
    _ ≤ ∑' m : {m : Fin d → ℤ // m ≠ 0},
          ‖𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              (ε⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))‖ :=
          norm_tsum_le_tsum_norm hs_fsub
    _ ≤ ∑' m : {m : Fin d → ℤ // m ≠ 0},
          SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
            ∏ i : Fin d, (1 + (m.1 i : ℝ) ^ 2)⁻¹ :=
          hs_fsub.tsum_le_tsum hterm_bd hs_sub
    _ = SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
          ∑' m : {m : Fin d → ℤ // m ≠ 0}, ∏ i : Fin d, (1 + (m.1 i : ℝ) ^ 2)⁻¹ :=
          tsum_mul_left
    _ ≤ SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d * ε ^ (2 * n + 2 * d) *
          ∑' m : Fin d → ℤ, ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ := by
          have hsub_le :
              (∑' m : {m : Fin d → ℤ // m ≠ 0}, ∏ i : Fin d, (1 + (m.1 i : ℝ) ^ 2)⁻¹) ≤
                ∑' m : Fin d → ℤ, ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ := by
            have hs_mem : ∀ m : Fin d → ℤ,
                ({m : Fin d → ℤ | m ≠ 0}.indicator
                  (fun k ↦ ∏ i : Fin d, (1 + (k i : ℝ) ^ 2)⁻¹)) m ≤
                  ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ := fun m ↦ by
              by_cases hm : m ∈ {k : Fin d → ℤ | k ≠ 0}
              · rw [Set.indicator_of_mem hm]
              · rw [Set.indicator_of_notMem hm]
                exact Finset.prod_nonneg fun _ _ ↦ by positivity
            change (∑' m : ↥{k : Fin d → ℤ | k ≠ 0},
              ∏ i : Fin d, (1 + (m.1 i : ℝ) ^ 2)⁻¹) ≤ _
            rw [tsum_subtype {k : Fin d → ℤ | k ≠ 0}
              (fun k ↦ ∏ i : Fin d, (1 + (k i : ℝ) ^ 2)⁻¹)]
            exact (hprod_sum.indicator _).tsum_le_tsum hs_mem hprod_sum
          exact mul_le_mul_of_nonneg_left hsub_le
            (mul_nonneg (mul_nonneg hCK0 (by positivity)) (by positivity))
    _ = SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d *
          (∑' m : Fin d → ℤ, ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹) * ε ^ (2 * n + 2 * d) := by
          ring

private lemma poisson_gaussian_zero_fourier_re {d : ℕ} {a q z : ℝ}
    (G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hG : ∀ x : EuclideanSpace ℝ (Fin d),
      G x = (((z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ : ℝ) : ℂ)) :
    (𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) 0).re =
      ∫ x : EuclideanSpace ℝ (Fin d), planckDist q 1 z (a * ‖x‖ ^ 2) := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero]
  have h0 : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.fourierChar (0 : ℝ) • G x) = G := by
    ext x; simp
  rw [h0]
  have hre : (∫ x : EuclideanSpace ℝ (Fin d), G x).re =
      ∫ x : EuclideanSpace ℝ (Fin d), (G x).re :=
    (Complex.reCLM.integral_comp_comm (G.integrable (μ := volume))).symm
  change (∫ x : EuclideanSpace ℝ (Fin d), G x).re = _
  rw [hre]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [hG x, Complex.ofReal_re, planckDist_def, one_mul])

private lemma exists_poisson_gaussian_rapid_decay {d : ℕ} (hd : 1 ≤ d) {a q z : ℝ} (ha : 0 < a)
    (hq_le : q ≤ 1) (hz : IsAdmissibleActivity q 1 0 z) :
    IsLittleORapidDecay fun β : ℝ ↦
      (∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2)) -
        (β ^ ((d : ℝ) / 2))⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin d), planckDist q 1 z (a * ‖x‖ ^ 2) := by
  obtain ⟨G, hG⟩ := inv_sub_mul_exp_schwartz d ha hq_le hz
  obtain ⟨latEquiv, hlat_coe⟩ := exists_int_lattice_equiv d
  have hFG_int := poisson_gaussian_zero_fourier_re G hG
  have hprod_sum : Summable fun m : Fin d → ℤ ↦ ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹ :=
    summable_pi_prod_of_nonneg (fun _ ↦ by positivity) summable_inv_one_add_sq_int d
  rw [isLittleORapidDecay_def]
  intro n
  let C_tot : ℝ := SchwartzMap.seminorm ℂ (2 * n + 2 * d) 0 (𝓕 G) * (2 : ℝ) ^ d *
    ∑' m : Fin d → ℤ, ∏ i : Fin d, (1 + (m i : ℝ) ^ 2)⁻¹
  have hO : (fun β : ℝ ↦
      (∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2)) -
        (β ^ ((d : ℝ) / 2))⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin d), planckDist q 1 z (a * ‖x‖ ^ 2)) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ ((n : ℝ) + (d : ℝ) / 2) := by
    refine IsBigO.of_bound C_tot ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hβ.1.le _)]
    have hpow_eq : (Real.sqrt β ^ d)⁻¹ = (β ^ ((d : ℝ) / 2))⁻¹ := by
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.1.le]
      congr 1; ring
    have hre_eq := congrArg Complex.re (poisson_gaussian_identity G hG latEquiv hlat_coe hβ.1)
    rw [Complex.ofReal_re, Complex.smul_re, smul_eq_mul, Complex.add_re, hFG_int,
      mul_add, hpow_eq] at hre_eq
    have hdiff_eq :
        (∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2)) -
        (β ^ ((d : ℝ) / 2))⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin d), planckDist q 1 z (a * ‖x‖ ^ 2) =
        (β ^ ((d : ℝ) / 2))⁻¹ *
          (∑' m : {m : Fin d → ℤ // m ≠ 0},
            𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              ((Real.sqrt β)⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))).re := by
      rw [hre_eq, add_sub_cancel_left]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hβ.1.le _))]
    have hre_abs :
        |(∑' m : {m : Fin d → ℤ // m ≠ 0},
            𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ)
              ((Real.sqrt β)⁻¹ • (latEquiv m.1 : EuclideanSpace ℝ (Fin d)))).re| ≤
          C_tot * Real.sqrt β ^ (2 * n + 2 * d) :=
      poisson_gaussian_re_tail_le n G latEquiv hlat_coe hprod_sum (Real.sqrt_pos.mpr hβ.1)
    have hpow_combine :
        (β ^ ((d : ℝ) / 2))⁻¹ * (C_tot * Real.sqrt β ^ (2 * n + 2 * d)) =
          C_tot * β ^ ((n : ℝ) + (d : ℝ) / 2) := by
      have hε_pow : Real.sqrt β ^ (2 * n + 2 * d) = β ^ ((n : ℝ) + (d : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.1.le]
        congr 1; push_cast; ring
      rw [hε_pow, mul_left_comm, ← Real.rpow_neg hβ.1.le, ← Real.rpow_add hβ.1]
      congr 2; ring
    exact (mul_le_mul_of_nonneg_left hre_abs
      (inv_nonneg.mpr (Real.rpow_nonneg hβ.1.le _))).trans_eq hpow_combine
  have ho : (fun β : ℝ ↦ β ^ ((n : ℝ) + (d : ℝ) / 2)) =o[𝓝[>] 0] fun β : ℝ ↦ β ^ n := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) hp
      exact False.elim ((pow_pos hβ n).ne' hp)
    · have h0 : Tendsto (fun β : ℝ ↦ β ^ ((d : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
        have hpos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
        simpa [Real.zero_rpow hpos.ne'] using
          tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_id.rpow_const fun _ ↦ Or.inr hpos.le).tendsto 0)
      refine h0.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [← Real.rpow_natCast β n, ← Real.rpow_sub hβ]
      congr 1; ring
  exact hO.trans_isLittleO ho

private lemma integral_radial_solidAngle {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ g ‖p‖)) :
    ∫ p : EuclideanSpace ℝ (Fin d), g ‖p‖ =
      solidAngle d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
      simp at h0⟩⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hsph :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ = solidAngle d := by
    rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, hfin,
      ← solidAngle_eq_two_mul_pi_rpow_div_Gamma hd, ENNReal.toReal_ofReal (solidAngle_pos hd).le]
  have hconst : ∀ r : ℝ,
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin d))‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere = solidAngle d * g |r| := fun r ↦ by
    have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = |r| := fun u ↦ by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, hsph]
  have hcongr :
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin d))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ∫ r in Ioi (0 : ℝ), solidAngle d * (r ^ (d - 1) * g r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hfin, hconst r, abs_of_pos hr, smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul]

private lemma integrable_planckDist_radial {d : ℕ} {a q z : ℝ} (ha : 0 < a)
    (hz : IsAdmissibleActivity q 1 0 z) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ planckDist q 1 z (a * ‖p‖ ^ 2)) := by
  obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero zero_le_one hz
  have hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖p‖ ^ 2)) := by
    have h1 := TauCeti.integrable_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) volume ha
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖p‖ ^ 2)) volume :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
    refine (h1.const_mul (Real.exp a)).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖p‖ - 1)])
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ↦ planckDist q 1 z (a * ‖p‖ ^ 2)) := by
    simp_rw [planckDist_def, one_mul]
    refine Continuous.inv₀ ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).sub continuous_const) fun p ↦ ?_
    have hp := hz.inv_mul_exp_sub_pos zero_le_one (mul_nonneg ha.le (sq_nonneg ‖p‖))
    rw [one_mul] at hp
    exact hp.ne'
  refine (hint0.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg
    (planckDist_pos hz zero_le_one (mul_nonneg ha.le (sq_nonneg _))).le]
  exact (hC _ (mul_nonneg ha.le (sq_nonneg _))).trans_eq (by congr 2; ring)

/-- Section 5, Proposition `\ref{mssv}` (L723–739): high-temperature $o(\beta^\infty)$ asymptotic
for the massive finite-volume torus spectral action $S_{\mathrm{Number}}(\beta)$. -/
theorem torusMassiveNumber_asymptotic {d : ℕ} (hd : 1 ≤ d) {h m L q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    (_hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hz : IsAdmissibleActivity q 1 0 z) :
    IsLittleORapidDecay fun β : ℝ ↦
      torusMassiveNumber d h m L q β z -
        (L ^ d * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / h ^ (d - 1) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - q)) /
          β ^ ((d : ℝ) / 2) := by
  set a : ℝ := h ^ 2 / (2 * m * L ^ 2)
  have ha : 0 < a := by positivity
  have hpois := exists_poisson_gaussian_rapid_decay hd ha hq1 hz
  have hint := integrable_planckDist_radial (d := d) ha hz
  have hrad := integral_radial_solidAngle hd (g := fun r : ℝ ↦ planckDist q 1 z (a * r ^ 2)) hint
  let s : ℝ := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hs_eq : s = h / (Real.sqrt (2 * m) * L) := by
    rw [show s = Real.sqrt a from rfl, show a = (h / (Real.sqrt (2 * m) * L)) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)],
      Real.sqrt_sq (by positivity)]
  have hchange :
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * planckDist q 1 z (a * r ^ 2)) =
        s ^ (-(d : ℤ)) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - q) := by
    have hcongr :
        (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * planckDist q 1 z (a * r ^ 2)) =
          s ^ (-(d - 1 : ℕ) : ℤ) *
            ∫ r in Ioi (0 : ℝ), (s * r) ^ (d - 1) / (z⁻¹ * Real.exp ((s * r) ^ 2) - q) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [planckDist_def, one_mul, mul_pow, mul_pow, show s ^ 2 = a from Real.sq_sqrt ha.le,
        zpow_neg, zpow_natCast, ← div_eq_mul_inv]
      field_simp [hs.ne']
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - q)) 0 hs
    simp only [mul_zero, smul_eq_mul] at hsub
    rw [hcongr, hsub, ← mul_assoc]
    congr 1
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv_rev, mul_comm s,
      ← pow_succ, Nat.sub_add_cancel hd]
  have hsd : s ^ (-(d : ℤ)) = (2 * m) ^ ((d : ℝ) / 2) * L ^ d / h ^ d := by
    rw [zpow_neg, zpow_natCast, hs_eq, div_pow, inv_div, mul_pow,
      show Real.sqrt (2 * m) ^ d = (2 * m) ^ ((d : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring]
  have hcoef :
      h * ∫ x : EuclideanSpace ℝ (Fin d), planckDist q 1 z (a * ‖x‖ ^ 2) =
        L ^ d * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / h ^ (d - 1) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - q) := by
    rw [hrad, hchange, hsd]
    have hhd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hhd]
    field_simp [hh.ne']
  rw [isLittleORapidDecay_def] at hpois ⊢
  intro n
  have heq : (fun β : ℝ ↦
      torusMassiveNumber d h m L q β z -
        (L ^ d * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / h ^ (d - 1) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp (y ^ 2) - q)) /
          β ^ ((d : ℝ) / 2)) =
      fun β : ℝ ↦ h * ((∑' k : Fin d → ℤ,
        planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2)) -
        (β ^ ((d : ℝ) / 2))⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin d), planckDist q 1 z (a * ‖x‖ ^ 2)) := by
    ext β
    have hsum_eq :
        torusMassiveNumber d h m L q β z = h * ∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2) := by
      rw [torusMassiveNumber_def]
      congr 1
      refine tsum_congr fun k ↦ ?_
      rw [torusMassiveEigenvalue_def, planckDist_def, planckDist_def, one_mul,
        show β * ((h / L) ^ 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 / (2 * m)) =
          a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ ^ 2 by simp only [a]; ring]
    rw [hsum_eq, mul_sub]
    congr 1
    rw [mul_left_comm, hcoef, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hpois n).const_mul_left h

end MassiveAsymptotics

end Papers.arxiv_2210_06395
