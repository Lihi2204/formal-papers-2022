module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2204_13947.Defs
public import Papers.arxiv_2204_13947.FreeLaplacianIDS
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Differentiable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Integrated Density of States Universality (Theorem 1)

This module proves Theorem 1 of Kawaai, Maruyama, and Nakano (`arXiv:2204.13947`, Section 2):
for any `d ≥ 1`, decay exponent `α > 0`, and i.i.d. real-valued random variables
`{X_n}_{n ∈ ℤ^d}` with arbitrary single-site distribution (requiring no moment assumptions), the
empirical spectral measure `μ_L^ω` of the finite-box random Schrödinger operator `H_L` converges
weakly almost surely to the limiting integrated density of states `μ^0` of the free discrete
Laplacian.

## Main declarations

* Free IDS absolute continuity:
  `absolutelyContinuous_freeLaplacianIDS`.
* Hermitian rank inequality:
  `card_eigenvalues₀_le_le_add_rank`,
  `abs_card_eigenvalues₀_le_sub_le_rank`,
  `abs_cdf_spectralMeasure_sub_le_rank_div_card`.
* Potential truncation and rank bound:
  `truncatedPotential`, `truncatedPotential_def`,
  `truncatedPotential_apply`,
  `rank_hamiltonianMatrix_sub_truncated_le`,
  `abs_cdf_empiricalSpectralMeasure_sub_truncated_le`.
* Deterministic convergence of truncated empirical spectral measures:
  `tendsto_freeEmpiricalSpectralMeasure`,
  `tendsto_empiricalSpectralMeasure_truncated`.
* Box strong law of large numbers and Theorem 1:
  `ae_tendsto_box_avg_indicator_gt`,
  `theorem1_ids_ae_tendsto`.

## Source correspondence

* Section 1 (`main.tex` lines 296–305, 324–341) and Section 2 (`main.tex` lines 913–1092): absolute
  continuity of `μ^0`, Theorem 1, potential cutoff `ω̃_n = ω_n 1(|ω_n| ≤ K)`, Bai's Hermitian rank
  inequality `d_{KS}(μ_L, μ̃_L) ≤ |Λ_L|⁻¹ rank(H_L - H̃_L)`, box strong law of large numbers, and
  almost-sure weak convergence `μ_L^ω →^w μ^0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Hermitian rank inequality for empirical spectral distributions -/

section RankInequality

private lemma rank_sub_comm {κ : Type*} [Fintype κ] (A B : Matrix κ κ ℝ) :
    (B - A).rank = (A - B).rank := by
  let negEquiv : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun v ↦ -v
      invFun := fun v ↦ -v
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun r v ↦ by simp }
  have hcomp : (B - A).mulVecLin = negEquiv.toLinearMap.comp (A - B).mulVecLin := by
    ext v i
    simp [negEquiv]
  have hrange : LinearMap.range (B - A).mulVecLin =
      Submodule.map negEquiv.toLinearMap (LinearMap.range (A - B).mulVecLin) := by
    rw [hcomp, LinearMap.range_comp]
  rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq, Matrix.rank]

private lemma finrank_ker_toEuclideanLin_add_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin M)) + M.rank = Fintype.card κ := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have hrk : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) = M.rank := by
    let e := WithLp.linearEquiv 2 ℝ (κ → ℝ)
    have hcomp : Matrix.toEuclideanLin M =
        e.symm.toLinearMap.comp (M.mulVecLin.comp e.toLinearMap) := by
      ext x i
      rfl
    have hrange : LinearMap.range (Matrix.toEuclideanLin M) =
        Submodule.map e.symm.toLinearMap (LinearMap.range M.mulVecLin) := by
      rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [hrange, LinearEquiv.finrank_map_eq, Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin M)
  omega

private lemma inner_toEuclideanLin_le_of_mem_span_eigenvalues_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (t : ℝ)
    {x : EuclideanSpace ℝ κ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun p :
        {i : κ // hA.eigenvalues i ≤ t} ↦ hA.eigenvectorBasis p.1)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ t * ‖x‖ ^ 2 := by
  classical
  let b := hA.eigenvectorBasis
  have horth : ∀ i : κ, ¬(hA.eigenvalues i ≤ t) → ⟪b i, x⟫_ℝ = 0 := by
    intro i hi
    refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hx
    obtain ⟨p, rfl⟩ := hy
    have hip : i ≠ p.1 := fun h ↦ hi (h ▸ p.2)
    exact b.orthonormal.2 hip
  let c : κ → ℝ := fun i ↦ if hA.eigenvalues i ≤ t then ⟪b i, x⟫_ℝ else 0
  have hx_eq : ∑ i : κ, c i • b i = x := by
    calc
      ∑ i : κ, c i • b i = ∑ i : κ, ⟪b i, x⟫_ℝ • b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : hA.eigenvalues i ≤ t
        · simp [c, hi]
        · simp [c, hi, horth i hi]
      _ = x := b.sum_repr' x
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : κ, ‖c i‖ ^ 2 := by
    rw [← hx_eq, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum c c Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  conv_lhs => rw [← hx_eq, hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c]
  rw [hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues i ≤ t
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp [c, hi]

private lemma lt_inner_toEuclideanLin_of_mem_span_lt_eigenvalues {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsHermitian) (t : ℝ)
    {x : EuclideanSpace ℝ κ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun p :
        {i : κ // t < hB.eigenvalues i} ↦ hB.eigenvectorBasis p.1)) (hx0 : x ≠ 0) :
    t * ‖x‖ ^ 2 < ⟪x, B.toEuclideanLin x⟫_ℝ := by
  classical
  let b := hB.eigenvectorBasis
  have horth : ∀ i : κ, ¬(t < hB.eigenvalues i) → ⟪b i, x⟫_ℝ = 0 := by
    intro i hi
    refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hx
    obtain ⟨p, rfl⟩ := hy
    have hip : i ≠ p.1 := fun h ↦ hi (h ▸ p.2)
    exact b.orthonormal.2 hip
  let c : κ → ℝ := fun i ↦ if t < hB.eigenvalues i then ⟪b i, x⟫_ℝ else 0
  have hx_eq : ∑ i : κ, c i • b i = x := by
    calc
      ∑ i : κ, c i • b i = ∑ i : κ, ⟪b i, x⟫_ℝ • b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : t < hB.eigenvalues i
        · simp [c, hi]
        · simp [c, hi, horth i hi]
      _ = x := b.sum_repr' x
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : κ, ‖c i‖ ^ 2 := by
    rw [← hx_eq, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum c c Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hpos_sum : 0 < ∑ i : κ, ‖c i‖ ^ 2 := by
    rw [← hnorm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
  obtain ⟨i₀, -, hi₀_pos⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ ↦ sq_nonneg (‖c i‖)).mp hpos_sum
  have hi₀_lt : t < hB.eigenvalues i₀ := by
    by_contra hnot
    simp [c, hnot] at hi₀_pos
  conv_rhs => rw [← hx_eq, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis c]
  rw [hnorm_sq, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : t < hB.eigenvalues i
    · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
    · simp [c, hi]
  · exact mul_lt_mul_of_pos_right hi₀_lt hi₀_pos

private lemma card_eigenvalues_le_le_add_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    #{i : κ | hA.eigenvalues i ≤ t} ≤ #{i : κ | hB.eigenvalues i ≤ t} + (A - B).rank := by
  let V₁ : Submodule ℝ (EuclideanSpace ℝ κ) :=
    Submodule.span ℝ (Set.range fun p : {i : κ // hA.eigenvalues i ≤ t} ↦ hA.eigenvectorBasis p.1)
  let V₂ : Submodule ℝ (EuclideanSpace ℝ κ) :=
    Submodule.span ℝ (Set.range fun p : {i : κ // t < hB.eigenvalues i} ↦ hB.eigenvectorBasis p.1)
  let K : Submodule ℝ (EuclideanSpace ℝ κ) := LinearMap.ker (Matrix.toEuclideanLin (A - B))
  have hli₁ : LinearIndependent ℝ (fun p : {i : κ // hA.eigenvalues i ≤ t} ↦
      hA.eigenvectorBasis p.1) :=
    hA.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hli₂ : LinearIndependent ℝ (fun p : {i : κ // t < hB.eigenvalues i} ↦
      hB.eigenvectorBasis p.1) :=
    hB.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hfin₁ : Module.finrank ℝ V₁ = #{i : κ | hA.eigenvalues i ≤ t} := by
    rw [finrank_span_eq_card hli₁, Fintype.card_subtype]
  have hfin₂ : Module.finrank ℝ V₂ = #{i : κ | t < hB.eigenvalues i} := by
    rw [finrank_span_eq_card hli₂, Fintype.card_subtype]
  have hdisj : (V₁ ⊓ V₂) ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    rcases hx with ⟨⟨hx₁, hx₂⟩, hxK⟩
    change x ∈ LinearMap.ker (Matrix.toEuclideanLin (A - B)) at hxK
    rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero] at hxK
    have h1 := inner_toEuclideanLin_le_of_mem_span_eigenvalues_le hA t hx₁
    have h2 := lt_inner_toEuclideanLin_of_mem_span_lt_eigenvalues hB t hx₂ hx0
    rw [hxK] at h1
    linarith
  have hdim_tot : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have h12 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have h12_le : Module.finrank ℝ ↥(V₁ ⊔ V₂) ≤ Fintype.card κ :=
    (Submodule.finrank_le (V₁ ⊔ V₂)).trans_eq hdim_tot
  have h12K := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊓ V₂) K
  have h12K_le : Module.finrank ℝ ↥((V₁ ⊓ V₂) ⊔ K) ≤ Fintype.card κ :=
    (Submodule.finrank_le ((V₁ ⊓ V₂) ⊔ K)).trans_eq hdim_tot
  rw [hdisj, finrank_bot, add_zero] at h12K
  have hker := finrank_ker_toEuclideanLin_add_rank (A - B)
  have hK_ker : Module.finrank ℝ ↥K =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (A - B))) := rfl
  have hV₁_eq : Module.finrank ℝ ↥V₁ = Module.finrank ℝ V₁ := rfl
  have hV₂_eq : Module.finrank ℝ ↥V₂ = Module.finrank ℝ V₂ := rfl
  rw [hV₁_eq, hV₂_eq, hfin₁, hfin₂] at h12
  rw [hK_ker] at h12K
  have hpart : #{i : κ | hB.eigenvalues i ≤ t} + #{i : κ | t < hB.eigenvalues i} =
      Fintype.card κ := by
    have hcomp : (Finset.univ.filter fun i : κ ↦ t < hB.eigenvalues i) =
        (Finset.univ.filter fun i : κ ↦ hB.eigenvalues i ≤ t)ᶜ := by
      ext i
      simp [not_le]
    rw [hcomp, Finset.card_add_card_compl]
  omega

private lemma card_eigenvalues₀_le_eq_card_eigenvalues_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (t : ℝ) :
    #{j : Fin (Fintype.card κ) | hA.eigenvalues₀ j ≤ t} = #{i : κ | hA.eigenvalues i ≤ t} := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change hA.eigenvalues₀ (e.symm (e j)) ≤ t
    rw [e.symm_apply_apply]
    exact hj.2
  · rw [Finset.mem_filter] at hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hi.2⟩

/-- One-sided Hermitian rank inequality: the number of eigenvalues of `A` at most `t` exceeds the
number of eigenvalues of `B` at most `t` by at most `rank (A - B)`. -/
theorem card_eigenvalues₀_le_le_add_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    #{j : Fin (Fintype.card κ) | hA.eigenvalues₀ j ≤ t} ≤
      #{j : Fin (Fintype.card κ) | hB.eigenvalues₀ j ≤ t} + (A - B).rank := by
  rw [card_eigenvalues₀_le_eq_card_eigenvalues_le hA t,
    card_eigenvalues₀_le_eq_card_eigenvalues_le hB t]
  exact card_eigenvalues_le_le_add_rank hA hB t

/-- **Hermitian rank inequality** (Bai's rank inequality on eigenvalue counts): for real Hermitian
matrices `A, B` and `t : ℝ`, the difference in eigenvalue counts below `t` is bounded in absolute
value by `rank (A - B)`. -/
theorem abs_card_eigenvalues₀_le_sub_le_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    |(#{j : Fin (Fintype.card κ) | hA.eigenvalues₀ j ≤ t} : ℝ) -
        (#{j : Fin (Fintype.card κ) | hB.eigenvalues₀ j ≤ t} : ℝ)| ≤ ((A - B).rank : ℝ) := by
  have h1 : (#{j : Fin (Fintype.card κ) | hA.eigenvalues₀ j ≤ t} : ℝ) ≤
      (#{j : Fin (Fintype.card κ) | hB.eigenvalues₀ j ≤ t} : ℝ) + ((A - B).rank : ℝ) := by
    exact_mod_cast card_eigenvalues₀_le_le_add_rank hA hB t
  have h2 : (#{j : Fin (Fintype.card κ) | hB.eigenvalues₀ j ≤ t} : ℝ) ≤
      (#{j : Fin (Fintype.card κ) | hA.eigenvalues₀ j ≤ t} : ℝ) + ((A - B).rank : ℝ) := by
    have h2' := card_eigenvalues₀_le_le_add_rank hB hA t
    rw [rank_sub_comm A B] at h2'
    exact_mod_cast h2'
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Hermitian rank inequality** for empirical spectral CDFs: for real Hermitian matrices `A, B`
of positive size `N = Fintype.card κ`, `|F_A(t) - F_B(t)| ≤ rank (A - B) / N`. -/
theorem abs_cdf_spectralMeasure_sub_le_rank_div_card {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {A B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    |cdf (A.spectralMeasure hA : Measure ℝ) t - cdf (B.spectralMeasure hB : Measure ℝ) t| ≤
      ((A - B).rank : ℝ) / Fintype.card κ := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [cdf_eq_real, cdf_eq_real, hA.spectralMeasure_real_Iic t, hB.spectralMeasure_real_Iic t,
    ← sub_div, abs_div, abs_of_pos hcard_pos]
  exact div_le_div_of_nonneg_right (abs_card_eigenvalues₀_le_sub_le_rank hA hB t) hcard_pos.le

end RankInequality

/-! ### 2. Potential cutoff and finite-rank perturbation bound -/

section Truncation

/-- Truncated random field `ω̃_n = ω_n 1(|ω_n| ≤ K)`. -/
def truncatedPotential {d : ℕ} (ω : (Fin d → ℤ) → ℝ) (K : ℝ) (n : Fin d → ℤ) : ℝ :=
  if |ω n| ≤ K then ω n else 0

/-- Definitional expansion of `Papers.«arxiv-2204.13947».truncatedPotential`. -/
theorem truncatedPotential_def {d : ℕ} (ω : (Fin d → ℤ) → ℝ) (K : ℝ) (n : Fin d → ℤ) :
    truncatedPotential ω K n = if |ω n| ≤ K then ω n else 0 :=
  rfl

/-- Pointwise evaluation of `truncatedPotential`. -/
@[simp]
theorem truncatedPotential_apply {d : ℕ} (ω : (Fin d → ℤ) → ℝ) (K : ℝ) (n : Fin d → ℤ) :
    truncatedPotential ω K n = if |ω n| ≤ K then ω n else 0 :=
  rfl

/-- The difference between the finite-box Hamiltonian `H_L(ω)` and its `K`-truncated counterpart
`H_L(ω̃)` has rank at most the number of sites in `Λ_L` where `|ω_n| > K`. -/
theorem rank_hamiltonianMatrix_sub_truncated_le (d L : ℕ) (α : ℝ) (ω : (Fin d → ℤ) → ℝ)
    (K : ℝ) :
    (hamiltonianMatrix d L α ω - hamiltonianMatrix d L α (truncatedPotential ω K)).rank ≤
      #{n ∈ box d L | K < |ω n|} := by
  classical
  let v : ↥(box d L) → ℝ := fun n ↦
    potentialVal α ω n.1 - potentialVal α (truncatedPotential ω K) n.1
  have hdiff : hamiltonianMatrix d L α ω - hamiltonianMatrix d L α (truncatedPotential ω K) =
      Matrix.diagonal v := by
    ext m n
    by_cases hmn : m = n
    · subst hmn
      simp [hamiltonianMatrix_def, potentialMatrix_def, v]
    · simp [hamiltonianMatrix_def, potentialMatrix_def, hmn]
  rw [hdiff, Matrix.rank_diagonal, Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun n : ↥(box d L) ↦ v n ≠ 0) ⊆
      Finset.univ.filter fun n : ↥(box d L) ↦ K < |ω n.1| := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨Finset.mem_univ n, ?_⟩
    by_contra hle
    push Not at hle
    apply hn.2
    simp [v, potentialVal_def, truncatedPotential_apply, hle]
  calc
    (Finset.univ.filter fun n : ↥(box d L) ↦ v n ≠ 0).card
      ≤ (Finset.univ.filter fun n : ↥(box d L) ↦ K < |ω n.1|).card := Finset.card_le_card hsub
    _ = #{n ∈ box d L | K < |ω n|} := by
        refine Finset.card_bij (fun n _ ↦ n.1) (fun n hn ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun n hn ↦ ?_)
        · rw [Finset.mem_filter] at hn ⊢
          exact ⟨n.2, hn.2⟩
        · rw [Finset.mem_filter] at hn
          exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩

/-- Kolmogorov–Smirnov (pointwise CDF) bound between the empirical spectral measures of `H_L(ω)`
and `H_L(ω̃)`. -/
theorem abs_cdf_empiricalSpectralMeasure_sub_truncated_le (d L : ℕ) (α : ℝ)
    (ω : (Fin d → ℤ) → ℝ) (K t : ℝ) :
    |cdf (empiricalSpectralMeasure d L α ω : Measure ℝ) t -
        cdf (empiricalSpectralMeasure d L α (truncatedPotential ω K) : Measure ℝ) t| ≤
      ((box d L).card : ℝ)⁻¹ * ∑ n ∈ box d L, if K < |ω n| then (1 : ℝ) else 0 := by
  classical
  rw [empiricalSpectralMeasure_def, empiricalSpectralMeasure_def]
  have hbound := abs_cdf_spectralMeasure_sub_le_rank_div_card
    (isHermitian_hamiltonianMatrix d L α ω)
    (isHermitian_hamiltonianMatrix d L α (truncatedPotential ω K)) t
  have hrk : ((hamiltonianMatrix d L α ω -
      hamiltonianMatrix d L α (truncatedPotential ω K)).rank : ℝ) ≤
      (#{n ∈ box d L | K < |ω n|} : ℝ) := by
    exact_mod_cast rank_hamiltonianMatrix_sub_truncated_le d L α ω K
  have hcard : (Fintype.card ↥(box d L) : ℝ) = ((box d L).card : ℝ) := by
    rw [Fintype.card_coe]
  have hsum : ((#{n ∈ box d L | K < |ω n|} : ℕ) : ℝ) =
      ∑ n ∈ box d L, if K < |ω n| then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  calc
    |cdf ((hamiltonianMatrix d L α ω).spectralMeasure
          (isHermitian_hamiltonianMatrix d L α ω) : Measure ℝ) t -
        cdf ((hamiltonianMatrix d L α (truncatedPotential ω K)).spectralMeasure
          (isHermitian_hamiltonianMatrix d L α (truncatedPotential ω K)) : Measure ℝ) t|
      ≤ ((hamiltonianMatrix d L α ω -
            hamiltonianMatrix d L α (truncatedPotential ω K)).rank : ℝ) /
          Fintype.card ↥(box d L) := hbound
    _ ≤ (#{n ∈ box d L | K < |ω n|} : ℝ) / ((box d L).card : ℝ) := by
        rw [hcard]
        exact div_le_div_of_nonneg_right hrk (Nat.cast_nonneg _)
    _ = ((box d L).card : ℝ)⁻¹ * ∑ n ∈ box d L, if K < |ω n| then (1 : ℝ) else 0 := by
        rw [div_eq_inv_mul, hsum]

end Truncation

/-! ### 3. Deterministic weak convergence of truncated empirical spectral measures -/

section DeterministicLimit

private def boxGridEquiv (d L : ℕ) : ↥(box d L) ≃ (Fin d → Fin (2 * L + 1)) where
  toFun n i := ⟨(n.1 i + (L : ℤ)).toNat, by
    have hi := mem_box_iff.mp n.2 i
    rw [abs_le] at hi
    omega⟩
  invFun x := ⟨fun i ↦ ((x i).1 : ℤ) - (L : ℤ), by
    rw [mem_box_iff]
    intro i
    have hx := (x i).2
    rw [abs_le]
    omega⟩
  left_inv n := by
    ext i
    have hi := mem_box_iff.mp n.2 i
    rw [abs_le] at hi
    simp only
    omega
  right_inv x := by
    ext i
    simp only
    omega

private lemma spectralMeasure_diagonal_eq_empiricalMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (v : κ → ℝ) :
    (Matrix.diagonal v).spectralMeasure (Matrix.isHermitian_diagonal v) =
      TauCeti.Probability.empiricalMeasureOfFintype v := by
  rw [Matrix.spectralMeasure_def]
  apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  have hroots := (Matrix.isHermitian_diagonal v).roots_charpoly_eq_eigenvalues
  rw [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
  rw [← hroots, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Polynomial.X_sub_C_ne_zero (v i)

private lemma freeEmpiricalSpectralMeasure_eq_gridAdj (d L : ℕ) :
    freeEmpiricalSpectralMeasure d L =
      (gridAdj d (2 * L + 1)).spectralMeasure (isHermitian_gridAdj d (2 * L + 1)) := by
  let e := boxGridEquiv d L
  let D := Matrix.diagonal (gridEigenvalue d (2 * L + 1) ∘ e)
  have hchar : (freeLaplacianMatrix d L).charpoly = D.charpoly := by
    have hmat : Matrix.reindex e e (freeLaplacianMatrix d L) = gridAdj d (2 * L + 1) := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, freeLaplacianMatrix_apply,
        gridAdj_apply, l1Dist_def]
      have hsum : (∑ i : Fin d, Int.natAbs ((e.symm x).1 i - (e.symm y).1 i)) =
          ∑ i : Fin d, Int.natAbs ((x i : ℤ) - (y i : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiff : ((e.symm x).1 i - (e.symm y).1 i) = (x i : ℤ) - (y i : ℤ) := by
          simp [e, boxGridEquiv]
        rw [hdiff]
      simp only [hsum]
    have hdiag_reindex : Matrix.reindex e e D = Matrix.diagonal (gridEigenvalue d (2 * L + 1)) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp [D]
      · have hexy : e.symm x ≠ e.symm y := fun h ↦ hxy (e.symm.injective h)
        simp [D, hxy, hexy]
    rw [← Matrix.charpoly_reindex e (freeLaplacianMatrix d L), hmat, charpoly_gridAdj,
      ← hdiag_reindex, Matrix.charpoly_reindex]
  rw [freeEmpiricalSpectralMeasure_def,
    Matrix.spectralMeasure_eq_of_charpoly_eq (isHermitian_freeLaplacianMatrix d L)
      (Matrix.isHermitian_diagonal _) hchar,
    spectralMeasure_diagonal_eq_empiricalMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv, spectralMeasure_gridAdj]
  rfl

/-- Weak convergence of the finite-box free discrete Laplacian empirical spectral measures `μ_L^0`
to the limiting integrated density of states `freeLaplacianIDS d`. -/
theorem tendsto_freeEmpiricalSpectralMeasure (d : ℕ) :
    Tendsto (freeEmpiricalSpectralMeasure d) atTop (𝓝 (freeLaplacianIDS d)) := by
  have hsub : Tendsto (fun L : ℕ ↦ 2 * L) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hlim := (tendsto_spectralMeasure_gridAdj d).comp hsub
  refine hlim.congr fun L ↦ ?_
  exact (freeEmpiricalSpectralMeasure_eq_gridAdj d L).symm

/-- Deterministic weak convergence of the `K`-truncated empirical spectral measure
`empiricalSpectralMeasure d L α (truncatedPotential ω K)` to `freeLaplacianIDS d` for any `d ≥ 1`,
`α > 0`, `K ≥ 0`, and realization `ω`. -/
theorem tendsto_empiricalSpectralMeasure_truncated {d : ℕ} (hd : 1 ≤ d) {α K : ℝ} (hα : 0 < α)
    (hK : 0 ≤ K) (ω : (Fin d → ℤ) → ℝ) :
    Tendsto (fun L ↦ empiricalSpectralMeasure d L α (truncatedPotential ω K))
      atTop (𝓝 (freeLaplacianIDS d)) := by
  simp_rw [empiricalSpectralMeasure_def]
  rw [tendsto_spectralMeasure_iff_of_frobenius_div_card_tendsto_zero
    (fun L ↦ isHermitian_hamiltonianMatrix d L α (truncatedPotential ω K))
    (fun L ↦ isHermitian_freeLaplacianMatrix d L)]
  · simpa only [← freeEmpiricalSpectralMeasure_def] using tendsto_freeEmpiricalSpectralMeasure d
  · have hbound (L : ℕ) :
        (∑ m : ↥(box d L), ∑ n : ↥(box d L),
            (hamiltonianMatrix d L α (truncatedPotential ω K) m n -
              freeLaplacianMatrix d L m n) ^ 2) / Fintype.card ↥(box d L) ≤
          ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
            ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)),
              (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 := by
      have hdiag_sum :
          (∑ m : ↥(box d L), ∑ n : ↥(box d L),
              (hamiltonianMatrix d L α (truncatedPotential ω K) m n -
                freeLaplacianMatrix d L m n) ^ 2) =
            ∑ n ∈ box d L, (potentialVal α (truncatedPotential ω K) n) ^ 2 := by
        have hinner (m : ↥(box d L)) :
            (∑ n : ↥(box d L),
                (hamiltonianMatrix d L α (truncatedPotential ω K) m n -
                  freeLaplacianMatrix d L m n) ^ 2) =
              (potentialVal α (truncatedPotential ω K) m.1) ^ 2 := by
          rw [Finset.sum_eq_single m]
          · simp [hamiltonianMatrix_def, potentialMatrix_def]
          · intro n _ hnm
            simp [hamiltonianMatrix_def, potentialMatrix_def, Ne.symm hnm]
          · intro hm
            exact False.elim (hm (Finset.mem_univ m))
        simp_rw [hinner]
        refine Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ m.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun n hn ↦ ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hdiag_sum, card_coe_box, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, div_eq_inv_mul, ← box_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
      rw [potentialVal_def, bracket_def, euclidNorm_def]
      have habs : |truncatedPotential ω K n| ≤ K := by
        rw [truncatedPotential_apply]
        split_ifs with hle
        · exact hle
        · rwa [abs_zero]
      have hden_pos : 0 < (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α :=
        Real.rpow_pos_of_pos (by linarith [Real.sqrt_nonneg (∑ i : Fin d, ((n i : ℝ) ^ 2))]) α
      have hdiv : |truncatedPotential ω K n| / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α ≤
          K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α :=
        div_le_div_of_nonneg_right habs hden_pos.le
      calc
        (truncatedPotential ω K n / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2
          = (|truncatedPotential ω K n| / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 := by
              rw [div_pow, div_pow, sq_abs]
        _ ≤ (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiv 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_avg_sq_decaying_potential hd hα hK) (fun L ↦ ?_) hbound
    exact div_nonneg
      (Finset.sum_nonneg fun (_ : ↥(box d L)) _ ↦
        Finset.sum_nonneg fun (_ : ↥(box d L)) _ ↦ sq_nonneg _)
      (Nat.cast_nonneg _)

end DeterministicLimit

/-! ### 4. Box strong law of large numbers for tail exceedance indicators -/

section BoxSLLN

private lemma integral_sq_box_avg_centered_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) (K : ℝ) (L : ℕ) :
    ∫ ω, (((box d L).card : ℝ)⁻¹ *
        ∑ n ∈ box d L, ((if K < |X n ω| then (1 : ℝ) else 0) - P.real {ω' | K < |X 0 ω'|})) ^ 2 ∂P ≤
      ((box d L).card : ℝ)⁻¹ := by
  let p : ℝ := P.real {ω' | K < |X 0 ω'|}
  let φ : ℝ → ℝ := fun x ↦ (if K < |x| then (1 : ℝ) else 0) - p
  let Z : (Fin d → ℤ) → Ω → ℝ := fun n ω ↦ φ (X n ω)
  have hmeas_Ioi : MeasurableSet {x : ℝ | K < |x|} :=
    measurableSet_Ioi.preimage continuous_abs.measurable
  have hφ_meas : Measurable φ :=
    (Measurable.ite hmeas_Ioi measurable_const measurable_const).sub measurable_const
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 :=
    ⟨measureReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)⟩
  have hZ_bound (n : Fin d → ℤ) (ω : Ω) : |Z n ω| ≤ 1 := by
    simp only [Z, φ]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp_bounds.1, hp_bounds.2]
  have hZ_meas (n : Fin d → ℤ) : Measurable (Z n) := hφ_meas.comp (hX_meas n)
  have hZ_int (n : Fin d → ℤ) : Integrable (Z n) P :=
    Integrable.of_bound (hZ_meas n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hZ_bound n ω)
  have hZ_mean (n : Fin d → ℤ) : ∫ ω, Z n ω ∂P = 0 := by
    have hprob_eq : P.real {ω | K < |X n ω|} = p := by
      have hid := (hX_ident n).measure_mem_eq hmeas_Ioi
      simpa [p, Measure.real] using congrArg ENNReal.toReal hid
    have hmeas_n : MeasurableSet {ω | K < |X n ω|} := (hX_meas n) hmeas_Ioi
    have hind_int : ∫ ω, (if K < |X n ω| then (1 : ℝ) else 0) ∂P = P.real {ω | K < |X n ω|} := by
      have heq : (fun ω ↦ if K < |X n ω| then (1 : ℝ) else 0) =
          {ω | K < |X n ω|}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp [Set.indicator_apply]
      rw [heq, integral_indicator hmeas_n, setIntegral_const, smul_eq_mul, mul_one]
    have hif_int : Integrable (fun ω ↦ if K < |X n ω| then (1 : ℝ) else 0) P :=
      ((hZ_int n).add (integrable_const p)).congr (Eventually.of_forall fun ω ↦ by simp [Z, φ])
    simp only [Z, φ]
    rw [integral_sub hif_int (integrable_const p), hind_int, hprob_eq, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    hX_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hprod_int (m n : Fin d → ℤ) : Integrable (fun ω ↦ Z m ω * Z n ω) P :=
    Integrable.of_bound ((hZ_meas m).mul (hZ_meas n)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hZ_bound m ω, hZ_bound n ω, abs_nonneg (Z m ω), abs_nonneg (Z n ω)])
  have horth (m n : Fin d → ℤ) (hmn : m ≠ n) : ∫ ω, Z m ω * Z n ω ∂P = 0 := by
    rw [(hZ_indep.indepFun hmn).integral_fun_mul_eq_mul_integral
      (hZ_meas m).aestronglyMeasurable (hZ_meas n).aestronglyMeasurable]
    change (∫ ω, Z m ω ∂P) * (∫ ω, Z n ω ∂P) = 0
    rw [hZ_mean m, zero_mul]
  have hdiag_le (n : Fin d → ℤ) : ∫ ω, Z n ω * Z n ω ∂P ≤ 1 := by
    calc
      ∫ ω, Z n ω * Z n ω ∂P ≤ ∫ _ω : Ω, (1 : ℝ) ∂P := by
        refine integral_mono (hprod_int n n) (integrable_const 1) fun ω ↦ ?_
        rw [← sq, ← sq_abs]
        nlinarith [hZ_bound n ω, abs_nonneg (Z n ω)]
      _ = 1 := by simp
  have hexpand (ω : Ω) :
      (((box d L).card : ℝ)⁻¹ * ∑ n ∈ box d L, Z n ω) ^ 2 =
        (((box d L).card : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ box d L, ∑ n ∈ box d L, Z m ω * Z n ω := by
    rw [mul_pow, inv_pow, sq (∑ n ∈ box d L, Z n ω), Finset.sum_mul_sum]
  have hsum_int : ∫ ω, (∑ m ∈ box d L, ∑ n ∈ box d L, Z m ω * Z n ω) ∂P =
      ∑ n ∈ box d L, ∫ ω, Z n ω * Z n ω ∂P := by
    rw [integral_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦ hprod_int m n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ hprod_int m n, Finset.sum_eq_single m]
    · intro n _ hnm
      exact horth m n (Ne.symm hnm)
    · intro hnot
      exact False.elim (hnot hm)
  have hcard_pos : (0 : ℝ) < (box d L).card := by
    rw [card_box]
    positivity
  calc
    ∫ ω, (((box d L).card : ℝ)⁻¹ * ∑ n ∈ box d L, Z n ω) ^ 2 ∂P
      = (((box d L).card : ℝ) ^ 2)⁻¹ *
          ∫ ω, (∑ m ∈ box d L, ∑ n ∈ box d L, Z m ω * Z n ω) ∂P := by
        simp_rw [hexpand, integral_const_mul]
    _ = (((box d L).card : ℝ) ^ 2)⁻¹ * ∑ n ∈ box d L, ∫ ω, Z n ω * Z n ω ∂P := by
        rw [hsum_int]
    _ ≤ (((box d L).card : ℝ) ^ 2)⁻¹ * ∑ _n ∈ box d L, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hdiag_le n) (by positivity)
    _ = ((box d L).card : ℝ)⁻¹ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sq]
        field_simp [hcard_pos.ne']

private lemma ae_tendsto_box_avg_sq_subseq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) (K : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
        ((box d (k ^ 2)).card : ℝ)⁻¹ * ∑ n ∈ box d (k ^ 2), if K < |X n ω| then (1 : ℝ) else 0)
      atTop (𝓝 (P.real {ω' | K < |X 0 ω'|})) := by
  let p : ℝ := P.real {ω' | K < |X 0 ω'|}
  let g : ℕ → Ω → ℝ := fun k ω ↦
    (((box d (k ^ 2)).card : ℝ)⁻¹ *
      ∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)) ^ 2
  have hmeas_Ioi : MeasurableSet {x : ℝ | K < |x|} :=
    measurableSet_Ioi.preimage continuous_abs.measurable
  have hg_meas (k : ℕ) : Measurable (g k) := by
    have hterm (n : Fin d → ℤ) : Measurable fun ω ↦
        (if K < |X n ω| then (1 : ℝ) else 0) - p :=
      (Measurable.ite (hmeas_Ioi.preimage (hX_meas n)) measurable_const
        measurable_const).sub measurable_const
    exact ((Finset.measurable_sum _ fun n _ ↦ hterm n).const_mul _).pow_const 2
  have hg_nonneg (k : ℕ) (ω : Ω) : 0 ≤ g k ω := sq_nonneg _
  have hsum_inv_succ : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective (add_left_injective 1)
  have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, g k ω ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hg_nonneg k)) (fun k ↦ ?_)
      (Summable.mul_left 2 hsum_inv_succ)
    refine (integral_sq_box_avg_centered_le hX_meas hX_indep hX_ident K (k ^ 2)).trans ?_
    have hge : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * ((box d (k ^ 2)).card : ℝ) := by
      rw [card_box]
      push_cast
      have hbase : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (k : ℝ)]
      have hpow : (2 * (k : ℝ) ^ 2 + 1) ^ 1 ≤ (2 * (k : ℝ) ^ 2 + 1) ^ d :=
        pow_le_pow_right₀ hbase hd
      rw [pow_one] at hpow
      have hk_le : ((k : ℝ) + 1) ^ 2 ≤ 2 * (2 * (k : ℝ) ^ 2 + 1) := by
        nlinarith [sq_nonneg ((k : ℝ) - 1), sq_nonneg (k : ℝ)]
      linarith
    have hcard_pos : (0 : ℝ) < (box d (k ^ 2)).card := by rw [card_box]; positivity
    have hk1_pos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hcard_pos hk1_pos]
    simpa [one_mul] using hge
  have hlint_lt : (∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (g k ω) ∂P) < ⊤ := by
    rw [lintegral_tsum (fun k ↦ (hg_meas k).ennreal_ofReal.aemeasurable)]
    have heq (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (g k ω) ∂P = ENNReal.ofReal (∫ ω, g k ω ∂P) := by
      refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall (hg_nonneg k))).symm
      refine Integrable.of_bound (hg_meas k).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg k ω)]
      have hcard_pos : (0 : ℝ) < (box d (k ^ 2)).card := by rw [card_box]; positivity
      have hp_bounds : 0 ≤ p ∧ p ≤ 1 :=
        ⟨measureReal_nonneg,
          ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)⟩
      have hsum_abs : |∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)| ≤
          ((box d (k ^ 2)).card : ℝ) := by
        calc
          |∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)|
            ≤ ∑ n ∈ box d (k ^ 2), |(if K < |X n ω| then (1 : ℝ) else 0) - p| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ box d (k ^ 2), (1 : ℝ) := by
                refine Finset.sum_le_sum fun n _ ↦ ?_
                split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp_bounds.1, hp_bounds.2]
          _ = ((box d (k ^ 2)).card : ℝ) := by simp
      have h1 : |((box d (k ^ 2)).card : ℝ)⁻¹ *
          ∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc
          ((box d (k ^ 2)).card : ℝ)⁻¹ *
              |∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)|
            ≤ ((box d (k ^ 2)).card : ℝ)⁻¹ * ((box d (k ^ 2)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_abs (by positivity)
          _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
      dsimp only [g]
      rw [← sq_abs]
      nlinarith [abs_nonneg (((box d (k ^ 2)).card : ℝ)⁻¹ *
        ∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p))]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hg_nonneg k)) hsum_int]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (Measurable.tsum fun k ↦ (hg_meas k).ennreal_ofReal).aemeasurable
    hlint_lt.ne] with ω hω
  have hsumm : Summable (fun k : ℕ ↦ g k ω) := by
    have hnn : Summable (fun k : ℕ ↦ Real.toNNReal (g k ω)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne
    simpa only [Real.coe_toNNReal _ (hg_nonneg _ ω)] using NNReal.summable_coe.mpr hnn
  have hg_zero : Tendsto (fun k : ℕ ↦ g k ω) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  have hsub_zero : Tendsto (fun k : ℕ ↦ ((box d (k ^ 2)).card : ℝ)⁻¹ *
      ∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hg_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hg_zero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg k ω)] at hk'
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hk' hε.le)
  have hrewr (k : ℕ) :
      ((box d (k ^ 2)).card : ℝ)⁻¹ * ∑ n ∈ box d (k ^ 2), (if K < |X n ω| then (1 : ℝ) else 0) =
        (((box d (k ^ 2)).card : ℝ)⁻¹ *
          ∑ n ∈ box d (k ^ 2), ((if K < |X n ω| then (1 : ℝ) else 0) - p)) + p := by
    have hcard_pos : (0 : ℝ) < (box d (k ^ 2)).card := by rw [card_box]; positivity
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hcard_pos.ne', sub_add_cancel]
  simpa only [hrewr, zero_add] using hsub_zero.add_const p

private lemma tendsto_card_box_succ_sq_div_sq (d : ℕ) :
    Tendsto (fun k : ℕ ↦ ((box d ((k + 1) ^ 2)).card : ℝ) / ((box d (k ^ 2)).card : ℝ))
      atTop (𝓝 1) := by
  have hratio : Tendsto (fun k : ℕ ↦ (2 * (((k + 1) ^ 2 : ℕ) : ℝ) + 1) /
      (2 * ((k ^ 2 : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    refine ⟨max N 1, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := le_of_max_le_left hk
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < 2 * ((k ^ 2 : ℕ) : ℝ) + 1 := by positivity
    have hdiff : (2 * (((k + 1) ^ 2 : ℕ) : ℝ) + 1) / (2 * ((k ^ 2 : ℕ) : ℝ) + 1) - 1 =
        (4 * (k : ℝ) + 2) / (2 * (k : ℝ) ^ 2 + 1) := by
      push_cast
      field_simp [hden_pos.ne']
      ring
    rw [Real.dist_eq, hdiff, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have hk_gt : 6 / ε < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hkN)
    have h6 : 6 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hpow := hratio.pow d
  rw [one_pow] at hpow
  refine hpow.congr fun k ↦ ?_
  simp only [card_box, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    div_pow]

/-- **Box strong law of large numbers** for tail exceedance indicators: for `d ≥ 1` and i.i.d.
measurable `{X_n}_{n ∈ ℤ^d}`, the box averages `|Λ_L|⁻¹ ∑_{n ∈ Λ_L} 1(|X_n| > K)` converge almost
surely as `L → ∞` to `P(|X_0| > K)`. -/
theorem ae_tendsto_box_avg_indicator_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) (K : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℕ ↦
        ((box d L).card : ℝ)⁻¹ * ∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0)
      atTop (𝓝 (P.real {ω' | K < |X 0 ω'|})) := by
  filter_upwards [ae_tendsto_box_avg_sq_subseq hd hX_meas hX_indep hX_ident K] with ω hsub
  let p : ℝ := P.real {ω' | K < |X 0 ω'|}
  let A : ℕ → ℝ := fun L ↦
    ((box d L).card : ℝ)⁻¹ * ∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0
  let R : ℕ → ℝ := fun k ↦ ((box d ((k + 1) ^ 2)).card : ℝ) / ((box d (k ^ 2)).card : ℝ)
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun L hL ↦ Nat.le_sqrt.mpr ?_⟩
    simpa only [sq] using hL
  have hR_lim : Tendsto R atTop (𝓝 1) := tendsto_card_box_succ_sq_div_sq d
  have hsub_shift : Tendsto (fun k : ℕ ↦ A ((k + 1) ^ 2)) atTop (𝓝 p) :=
    hsub.comp (tendsto_add_atTop_nat 1)
  have hlo_lim : Tendsto (fun L : ℕ ↦ (R (Nat.sqrt L))⁻¹ * A ((Nat.sqrt L) ^ 2)) atTop (𝓝 p) := by
    have h1 := ((hR_lim.inv₀ one_ne_zero).mul hsub).comp hsqrt_top
    rw [inv_one, one_mul] at h1
    exact h1
  have hhi_lim : Tendsto (fun L : ℕ ↦ R (Nat.sqrt L) * A ((Nat.sqrt L + 1) ^ 2)) atTop (𝓝 p) := by
    have h1 := (hR_lim.mul hsub_shift).comp hsqrt_top
    rw [one_mul] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim (fun L ↦ ?_) (fun L ↦ ?_)
  · let k := Nat.sqrt L
    have hk_le : k ^ 2 ≤ L := by simpa only [sq] using Nat.sqrt_le L
    have hL_le : L ≤ (k + 1) ^ 2 := by
      simpa only [sq, Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt L).le
    have hcard_k_pos : (0 : ℝ) < (box d (k ^ 2)).card := by rw [card_box]; positivity
    have hcard_L_pos : (0 : ℝ) < (box d L).card := by rw [card_box]; positivity
    have hcard_k1_pos : (0 : ℝ) < (box d ((k + 1) ^ 2)).card := by rw [card_box]; positivity
    have hcard_L_le : ((box d L).card : ℝ) ≤ ((box d ((k + 1) ^ 2)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (box_mono hL_le)
    have hsum_le : (∑ n ∈ box d (k ^ 2), if K < |X n ω| then (1 : ℝ) else 0) ≤
        ∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (box_mono hk_le) fun _ _ _ ↦ by split_ifs <;> norm_num
    have hsum_nonneg : 0 ≤ ∑ n ∈ box d (k ^ 2), if K < |X n ω| then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hR_inv : (R k)⁻¹ = ((box d (k ^ 2)).card : ℝ) / ((box d ((k + 1) ^ 2)).card : ℝ) :=
      inv_div _ _
    change (R k)⁻¹ * A (k ^ 2) ≤ A L
    rw [hR_inv]
    dsimp only [A]
    calc
      (((box d (k ^ 2)).card : ℝ) / ((box d ((k + 1) ^ 2)).card : ℝ)) *
          (((box d (k ^ 2)).card : ℝ)⁻¹ *
            ∑ n ∈ box d (k ^ 2), if K < |X n ω| then (1 : ℝ) else 0)
        = ((box d ((k + 1) ^ 2)).card : ℝ)⁻¹ *
            ∑ n ∈ box d (k ^ 2), if K < |X n ω| then (1 : ℝ) else 0 := by
            field_simp [hcard_k_pos.ne', hcard_k1_pos.ne']
      _ ≤ ((box d L).card : ℝ)⁻¹ *
            ∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0 :=
            mul_le_mul (inv_anti₀ hcard_L_pos hcard_L_le) hsum_le hsum_nonneg (by positivity)
  · let k := Nat.sqrt L
    have hk_le : k ^ 2 ≤ L := by simpa only [sq] using Nat.sqrt_le L
    have hL_le : L ≤ (k + 1) ^ 2 := by
      simpa only [sq, Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt L).le
    have hcard_k_pos : (0 : ℝ) < (box d (k ^ 2)).card := by rw [card_box]; positivity
    have hcard_k1_pos : (0 : ℝ) < (box d ((k + 1) ^ 2)).card := by rw [card_box]; positivity
    have hcard_k_le : ((box d (k ^ 2)).card : ℝ) ≤ ((box d L).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (box_mono hk_le)
    have hsum_le : (∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0) ≤
        ∑ n ∈ box d ((k + 1) ^ 2), if K < |X n ω| then (1 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (box_mono hL_le) fun _ _ _ ↦ by split_ifs <;> norm_num
    have hsum_nonneg : 0 ≤ ∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    change A L ≤ R k * A ((k + 1) ^ 2)
    dsimp only [A, R]
    have hstep1 : ((box d L).card : ℝ)⁻¹ *
          (∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0) ≤
        ((box d (k ^ 2)).card : ℝ)⁻¹ *
          (∑ n ∈ box d ((k + 1) ^ 2), if K < |X n ω| then (1 : ℝ) else 0) :=
      mul_le_mul (inv_anti₀ hcard_k_pos hcard_k_le) hsum_le hsum_nonneg (by positivity)
    refine hstep1.trans_eq ?_
    field_simp [hcard_k_pos.ne', hcard_k1_pos.ne']

end BoxSLLN

/-! ### 5. Theorem 1: Almost-sure weak convergence of the empirical spectral measure -/

section Theorem1

private lemma tendsto_probReal_gt_nat_add_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y) :
    Tendsto (fun k : ℕ ↦ P.real {ω | (k : ℝ) + 1 < |Y ω|}) atTop (𝓝 0) := by
  let S : ℕ → Set Ω := fun k ↦ {ω | (k : ℝ) + 1 < |Y ω|}
  have hS_meas (k : ℕ) : MeasurableSet (S k) :=
    (measurableSet_Ioi.preimage continuous_abs.measurable).preimage hY
  have hS_anti : Antitone S := by
    intro a b hab ω hω
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    simp only [S, Set.mem_ofPred_eq] at hω ⊢
    linarith
  have hS_inter : (⋂ k : ℕ, S k) = ∅ := by
    ext ω
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨k, hk⟩ := exists_nat_gt |Y ω|
    exact ⟨k, by linarith⟩
  have hlim := tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
    ⟨0, measure_ne_top P _⟩
  rw [hS_inter, measure_empty] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- **Theorem 1** of Kawaai, Maruyama, and Nakano (`arXiv:2204.13947`): for `d ≥ 1`, `α > 0`, and
any i.i.d. real-valued random field `{X_n}_{n ∈ ℤ^d}` (with no moment conditions), the empirical
spectral measure `μ_L^ω` of the finite-box Schrödinger operator `H_L` converges weakly almost surely
to the limiting integrated density of states `freeLaplacianIDS d` of the free discrete Laplacian. -/
theorem theorem1_ids_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun L ↦ empiricalSpectralMeasure d L α (fun m ↦ X m ω))
        atTop (𝓝 (freeLaplacianIDS d)) := by
  have hall_k : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun L ↦ ((box d L).card : ℝ)⁻¹ *
          ∑ n ∈ box d L, if (k : ℝ) + 1 < |X n ω| then (1 : ℝ) else 0)
        atTop (𝓝 (P.real {ω' | (k : ℝ) + 1 < |X 0 ω'|})) :=
    ae_all_iff.mpr fun k ↦
      ae_tendsto_box_avg_indicator_gt hd hX_meas hX_indep hX_ident ((k : ℝ) + 1)
  filter_upwards [hall_k] with ω hω
  rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  intro t ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk_prob⟩ := Metric.tendsto_atTop.mp
    (tendsto_probReal_gt_nat_add_one (P := P) (X 0) (hX_meas 0)) (ε / 3) (by positivity)
  have hp_lt : P.real {ω' | (k : ℝ) + 1 < |X 0 ω'|} < ε / 3 := by
    have hk' := hk_prob k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk'
  let K : ℝ := (k : ℝ) + 1
  have hK_nonneg : 0 ≤ K := by positivity
  have htrunc_lim : Tendsto
      (fun L ↦ cdf (empiricalSpectralMeasure d L α
        (truncatedPotential (fun m ↦ X m ω) K) : Measure ℝ) t)
      atTop (𝓝 (cdf (freeLaplacianIDS d : Measure ℝ) t)) :=
    ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
      (tendsto_empiricalSpectralMeasure_truncated hd hα hK_nonneg (fun m ↦ X m ω)) ht
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp htrunc_lim (ε / 3) (by positivity)
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp (hω k) (ε / 3) (by positivity)
  refine ⟨max L₁ L₂, fun L hL ↦ ?_⟩
  have h1 : |cdf (empiricalSpectralMeasure d L α
        (truncatedPotential (fun m ↦ X m ω) K) : Measure ℝ) t -
      cdf (freeLaplacianIDS d : Measure ℝ) t| < ε / 3 :=
    hL₁ L (le_of_max_le_left hL)
  have h2 : |((box d L).card : ℝ)⁻¹ *
        (∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0) -
      P.real {ω' | K < |X 0 ω'|}| < ε / 3 :=
    hL₂ L (le_of_max_le_right hL)
  have havg_nonneg : 0 ≤ ((box d L).card : ℝ)⁻¹ *
      ∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have havg_lt : ((box d L).card : ℝ)⁻¹ *
      (∑ n ∈ box d L, if K < |X n ω| then (1 : ℝ) else 0) < 2 * ε / 3 := by
    have habs := (abs_lt.mp h2).2
    linarith
  have hrank_bound := abs_cdf_empiricalSpectralMeasure_sub_truncated_le d L α
    (fun m ↦ X m ω) K t
  rw [Real.dist_eq]
  have htri : |cdf (empiricalSpectralMeasure d L α (fun m ↦ X m ω) : Measure ℝ) t -
        cdf (freeLaplacianIDS d : Measure ℝ) t| ≤
      |cdf (empiricalSpectralMeasure d L α (fun m ↦ X m ω) : Measure ℝ) t -
        cdf (empiricalSpectralMeasure d L α
          (truncatedPotential (fun m ↦ X m ω) K) : Measure ℝ) t| +
      |cdf (empiricalSpectralMeasure d L α
          (truncatedPotential (fun m ↦ X m ω) K) : Measure ℝ) t -
        cdf (freeLaplacianIDS d : Measure ℝ) t| :=
    abs_sub_le _ _ _
  linarith

private lemma restrict_Icc_preimage_two_mul_cos_add_null (c : ℝ) {N : Set ℝ}
    (hN0 : volume N = 0) :
    (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | 2 * Real.cos (Real.pi * t) + c ∈ N} = 0 := by
  let S : Set ℝ := (· + c) ⁻¹' N
  have hS0 : volume S = 0 := by
    dsimp only [S]
    rwa [measure_preimage_add_right]
  let h : ℝ → ℝ := fun y ↦ Real.pi⁻¹ * Real.arccos (y / 2)
  have hh_diff : DifferentiableOn ℝ h (S ∩ Ioo (-2) 2) := by
    intro y hy
    have hy1 : y / 2 ≠ -1 := by linarith [hy.2.1]
    have hy2 : y / 2 ≠ 1 := by linarith [hy.2.2]
    have hd_div : DifferentiableAt ℝ (fun z : ℝ ↦ z / 2) y :=
      differentiableAt_id.div_const (2 : ℝ)
    have hd_arc : DifferentiableAt ℝ Real.arccos (y / 2) :=
      Real.differentiableAt_arccos.mpr ⟨hy1, hy2⟩
    exact ((DifferentiableAt.comp y hd_arc hd_div).const_mul Real.pi⁻¹).differentiableWithinAt
  have himg0 : volume (h '' (S ∩ Ioo (-2) 2)) = 0 :=
    DifferentiableOn.addHaar_image_eq_zero volume volume le_rfl hh_diff
      (measure_mono_null inter_subset_left hS0)
  rw [Measure.restrict_apply' measurableSet_Icc]
  have hsub : {t : ℝ | 2 * Real.cos (Real.pi * t) + c ∈ N} ∩ Icc 0 1 ⊆
      (h '' (S ∩ Ioo (-2) 2)) ∪ ({0} ∪ {1}) := by
    rintro t ⟨htN, ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · exact Or.inr (Or.inr rfl)
      · left
        have hpt0 : 0 < Real.pi * t := mul_pos Real.pi_pos ht0_lt
        have hpt_pi : Real.pi * t < Real.pi := mul_lt_of_lt_one_right Real.pi_pos ht1_lt
        have hcos_gt : -1 < Real.cos (Real.pi * t) := by
          rw [← Real.cos_pi]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi hpt0.le le_rfl hpt_pi
        have hcos_lt : Real.cos (Real.pi * t) < 1 := by
          rw [← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpt_pi.le hpt0
        refine ⟨2 * Real.cos (Real.pi * t), ⟨htN, by linarith, by linarith⟩, ?_⟩
        dsimp only [h]
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.arccos_cos hpt0.le hpt_pi.le,
          inv_mul_cancel_left₀ Real.pi_ne_zero]
  refine measure_mono_null hsub (measure_union_null himg0 ?_)
  exact measure_union_null (by simp) (by simp)

/-- For `d ≥ 1`, the limiting integrated density of states `freeLaplacianIDS d` of the free
discrete Laplacian is absolutely continuous with respect to Lebesgue measure on `ℝ`
(`main.tex` line 297). -/
theorem absolutelyContinuous_freeLaplacianIDS {d : ℕ} (hd : 1 ≤ d) :
    (freeLaplacianIDS d : Measure ℝ) ≪ volume := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN0 ↦ ?_
  rw [freeLaplacianIDS_toMeasure, Measure.map_apply (measurable_freeDispersion (m + 1)) hN_meas]
  let μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm (μ₁.prod (unitCubeMeasure m)) (unitCubeMeasure (m + 1)) := by
    rw [unitCubeMeasure_def, unitCubeMeasure_def]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0).symm e
  have hmeas_E : MeasurableSet (freeDispersion (m + 1) ⁻¹' N) :=
    hN_meas.preimage (measurable_freeDispersion (m + 1))
  rw [← hmp.measure_preimage hmeas_E.nullMeasurableSet,
    Measure.prod_apply_symm (hmeas_E.preimage e.symm.measurable)]
  have hslice (θ' : Fin m → ℝ) :
      μ₁ ((Prod.mk · θ') ⁻¹' (e.symm ⁻¹' (freeDispersion (m + 1) ⁻¹' N))) = 0 := by
    have hpre : (Prod.mk · θ') ⁻¹' (e.symm ⁻¹' (freeDispersion (m + 1) ⁻¹' N)) =
        {t : ℝ | 2 * Real.cos (Real.pi * t) + freeDispersion m θ' ∈ N} := by
      ext t
      dsimp only [e]
      simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        freeDispersion_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Set.mem_ofPred_eq]
    rw [hpre]
    exact restrict_Icc_preimage_two_mul_cos_add_null (freeDispersion m θ') hN0
  simp_rw [hslice]
  simp

end Theorem1

end Papers.arxiv_2204_13947
