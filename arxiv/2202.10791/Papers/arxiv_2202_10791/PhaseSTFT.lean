module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.PhaseModes

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Phase-Space Shifts and STFT on $\mathbb{Z}^n \times \mathbb{T}^n$

This module defines continuous time-frequency shift operators $T_{(m_0, w_0)}$ and
$M_{(\xi, l)}$ on $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$, pointwise conjugation, and
the phase-space short-time Fourier transform $V_G \varsigma$ on
$\mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$, together with its mode series expansion, exact
evaluation for `stdPhaseWindow`, and continuity.

## Main declarations

* `Papers.arxiv_2202_10791.SchwartzPhase.transCLM`,
  `Papers.arxiv_2202_10791.SchwartzPhase.modCLM`,
  `Papers.arxiv_2202_10791.SchwartzPhase.conjCLM`: continuous time-frequency shifts and
  conjugation on $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$.
* `Papers.arxiv_2202_10791.stftPhaseDual`,
  `Papers.arxiv_2202_10791.stftPhaseDual_eq_tsum`,
  `Papers.arxiv_2202_10791.stftPhaseDual_stdPhaseWindow`,
  `Papers.arxiv_2202_10791.stftPhaseDual_continuous`: the phase-space STFT $V_G \varsigma$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 4 (`main.tex:316-397, 418-592`): phase-space STFT and modulation spaces
    $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ for symbols $\varsigma$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

private lemma one_add_l1NormReal_pos {n : ℕ} (k : Lat n) : 0 < 1 + l1NormReal k := by
  linarith [l1NormReal_nonneg k]

/-! ### 1. Phase-Space Shifts and Conjugation on $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ -/

private lemma trans_phase_decay {n : ℕ} (m₀ : Lat n) (w₀ : Torus n) (F : SchwartzPhase n)
    (j k : ℕ) :
    ∃ C : ℝ, ∀ (m : Lat n) (x : Fin n → ℝ),
      (1 + l1NormReal m) ^ j *
        ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦
          F (m - m₀) ((fun i ↦ (y i : UnitAddCircle)) - w₀)) x‖ ≤ C := by
  obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe w₀
  obtain ⟨C, hC⟩ := F.decay j k
  refine ⟨(1 + l1NormReal m₀) ^ j * C, fun m x ↦ ?_⟩
  have heq : (fun y : Fin n → ℝ ↦ F (m - m₀) ((fun i ↦ (y i : UnitAddCircle)) - w₀)) =
      fun y : Fin n → ℝ ↦ F (m - m₀) fun i ↦ ((y - y₀) i : UnitAddCircle) := by
    funext y
    exact congrArg (F (m - m₀)) (funext fun i ↦ by simp [← hy₀])
  rw [heq, iteratedFDeriv_comp_sub (f := fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦
      (z i : UnitAddCircle)) k y₀ x]
  have htri : 1 + l1NormReal m ≤ (1 + l1NormReal m₀) * (1 + l1NormReal (m - m₀)) := by
    have hm : m = m₀ + (m - m₀) := by abel
    have hadd : l1NormReal m ≤ l1NormReal m₀ + l1NormReal (m - m₀) := by
      conv_lhs => rw [hm]
      exact l1NormReal_add_le m₀ (m - m₀)
    have hm0 := l1NormReal_nonneg m₀
    have hmk := l1NormReal_nonneg (m - m₀)
    nlinarith
  have hpow : (1 + l1NormReal m) ^ j ≤ (1 + l1NormReal m₀) ^ j * (1 + l1NormReal (m - m₀)) ^ j :=
    by rw [← mul_pow]; exact pow_le_pow_left₀ (one_add_l1NormReal_pos m).le htri j
  calc (1 + l1NormReal m) ^ j *
        ‖iteratedFDeriv ℝ k (fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦ (z i : UnitAddCircle))
          (x - y₀)‖
      ≤ ((1 + l1NormReal m₀) ^ j * (1 + l1NormReal (m - m₀)) ^ j) *
          ‖iteratedFDeriv ℝ k (fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦ (z i : UnitAddCircle))
            (x - y₀)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (1 + l1NormReal m₀) ^ j * ((1 + l1NormReal (m - m₀)) ^ j *
          ‖iteratedFDeriv ℝ k (fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦ (z i : UnitAddCircle))
            (x - y₀)‖) := by ring
    _ ≤ (1 + l1NormReal m₀) ^ j * C :=
        mul_le_mul_of_nonneg_left (hC (m - m₀) (x - y₀))
          (pow_nonneg (one_add_l1NormReal_pos m₀).le j)

/-- Phase-space translation $T_{(m_0, w_0)}$ on $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def SchwartzPhase.transCLM {n : ℕ} (m₀ : Lat n) (w₀ : Torus n) :
    SchwartzPhase n →L[ℂ] SchwartzPhase n where
  toFun F :=
    { toFun := fun m w ↦ F (m - m₀) (w - w₀)
      contDiff' := fun m ↦ by
        obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe w₀
        have heq : (fun y : Fin n → ℝ ↦ F (m - m₀) ((fun i ↦ (y i : UnitAddCircle)) - w₀)) =
            fun y : Fin n → ℝ ↦ F (m - m₀) fun i ↦ ((y - y₀) i : UnitAddCircle) := by
          funext y
          exact congrArg (F (m - m₀)) (funext fun i ↦ by simp [← hy₀])
        rw [heq]
        exact (F.contDiff (m - m₀)).comp (contDiff_id.sub contDiff_const)
      decay' := fun j k ↦ trans_phase_decay m₀ w₀ F j k }
  map_add' F₁ F₂ := by ext m w; rfl
  map_smul' c F := by ext m w; rfl
  cont := by
    let L : SchwartzPhase n →ₗ[ℂ] SchwartzPhase n :=
      { toFun := fun F ↦
          { toFun := fun m w ↦ F (m - m₀) (w - w₀)
            contDiff' := fun m ↦ by
              obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe w₀
              have heq : (fun y : Fin n → ℝ ↦
                    F (m - m₀) ((fun i ↦ (y i : UnitAddCircle)) - w₀)) =
                  fun y : Fin n → ℝ ↦ F (m - m₀) fun i ↦ ((y - y₀) i : UnitAddCircle) := by
                funext y
                exact congrArg (F (m - m₀)) (funext fun i ↦ by simp [← hy₀])
              rw [heq]
              exact (F.contDiff (m - m₀)).comp (contDiff_id.sub contDiff_const)
            decay' := fun j k ↦ trans_phase_decay m₀ w₀ F j k }
        map_add' := fun F₁ F₂ ↦ by ext m w; rfl
        map_smul' := fun c F ↦ by ext m w; rfl }
    change Continuous L
    refine (withSeminorms_schwartzPhase n).continuous_of_isBounded (withSeminorms_schwartzPhase n) L
      (Seminorm.IsBounded.of_real fun jk ↦ ⟨{jk}, (1 + l1NormReal m₀) ^ jk.1, fun F ↦ ?_⟩)
    obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe w₀
    simp only [schwartzPhaseSeminormFamily_apply, Finset.sup_singleton]
    rw [schwartzPhaseSeminorm_apply]
    refine ciSup_le fun ⟨m, x⟩ ↦ ?_
    have heq : (fun y : Fin n → ℝ ↦ (L F) m fun i ↦ (y i : UnitAddCircle)) =
        fun y : Fin n → ℝ ↦ F (m - m₀) fun i ↦ ((y - y₀) i : UnitAddCircle) := by
      funext y
      change F (m - m₀) ((fun i ↦ (y i : UnitAddCircle)) - w₀) = _
      exact congrArg (F (m - m₀)) (funext fun i ↦ by simp [← hy₀])
    rw [heq, iteratedFDeriv_comp_sub (f := fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦
        (z i : UnitAddCircle)) jk.2 y₀ x]
    have htri : 1 + l1NormReal m ≤ (1 + l1NormReal m₀) * (1 + l1NormReal (m - m₀)) := by
      have hm : m = m₀ + (m - m₀) := by abel
      have hadd : l1NormReal m ≤ l1NormReal m₀ + l1NormReal (m - m₀) := by
        conv_lhs => rw [hm]
        exact l1NormReal_add_le m₀ (m - m₀)
      have hm0 := l1NormReal_nonneg m₀
      have hmk := l1NormReal_nonneg (m - m₀)
      nlinarith
    have hpow : (1 + l1NormReal m) ^ jk.1 ≤
        (1 + l1NormReal m₀) ^ jk.1 * (1 + l1NormReal (m - m₀)) ^ jk.1 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (one_add_l1NormReal_pos m).le htri jk.1
    have hle : (1 + l1NormReal (m - m₀)) ^ jk.1 *
          ‖iteratedFDeriv ℝ jk.2 (fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦ (z i : UnitAddCircle))
            (x - y₀)‖ ≤ schwartzPhaseSeminorm n jk F := by
      rw [schwartzPhaseSeminorm_apply]
      exact le_ciSup (schwartzPhase_bddAbove F jk.1 jk.2) (m - m₀, x - y₀)
    calc (1 + l1NormReal m) ^ jk.1 *
          ‖iteratedFDeriv ℝ jk.2 (fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦ (z i : UnitAddCircle))
            (x - y₀)‖
        ≤ (1 + l1NormReal m₀) ^ jk.1 * ((1 + l1NormReal (m - m₀)) ^ jk.1 *
            ‖iteratedFDeriv ℝ jk.2 (fun z : Fin n → ℝ ↦ F (m - m₀) fun i ↦ (z i : UnitAddCircle))
              (x - y₀)‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ (1 + l1NormReal m₀) ^ jk.1 * schwartzPhaseSeminorm n jk F :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (one_add_l1NormReal_pos m₀).le jk.1)

@[simp]
theorem SchwartzPhase.transCLM_apply {n : ℕ} (m₀ : Lat n) (w₀ : Torus n) (F : SchwartzPhase n)
    (m : Lat n) (w : Torus n) :
    SchwartzPhase.transCLM m₀ w₀ F m w = F (m - m₀) (w - w₀) := by
  change (SchwartzPhase.transCLM m₀ w₀ F).toFun m w = _
  rw [SchwartzPhase.transCLM]
  rfl

private lemma mod_phase_decay {n : ℕ} (ξ : Torus n) (l : Lat n) (F : SchwartzPhase n) (j k : ℕ) :
    ∃ C : ℝ, ∀ (m : Lat n) (x : Fin n → ℝ),
      (1 + l1NormReal m) ^ j *
        ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦
          UnitAddTorus.mFourier m ξ *
            UnitAddTorus.mFourier l (fun i ↦ (y i : UnitAddCircle)) *
            F m fun i ↦ (y i : UnitAddCircle)) x‖ ≤ C := by
  let a : ℝ := 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)|
  have ha0 : 0 ≤ a := by positivity
  choose Cs hCs using fun i : ℕ ↦ F.decay j (k - i)
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a ^ i * Cs i, fun m x ↦ ?_⟩
  have heq : (fun y : Fin n → ℝ ↦
        UnitAddTorus.mFourier m ξ *
          UnitAddTorus.mFourier l (fun i ↦ (y i : UnitAddCircle)) *
          F m fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ UnitAddTorus.mFourier m ξ •
        ((UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) *
          (F m fun i ↦ (y i : UnitAddCircle))) := by
    funext y; simp [smul_eq_mul, mul_assoc]
  rw [heq, iteratedFDeriv_const_smul_apply'
    (((TauCeti.UnitAddTorus.contDiff_mFourier_coe l).mul (F.contDiff m)).contDiffAt.of_le
      (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))),
    norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
  have hmul := norm_iteratedFDeriv_mul_le (TauCeti.UnitAddTorus.contDiff_mFourier_coe l)
    (F.contDiff m) x (n := k) (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hm0 : 0 ≤ (1 + l1NormReal m) ^ j := pow_nonneg (one_add_l1NormReal_pos m).le j
  calc (1 + l1NormReal m) ^ j *
        ‖iteratedFDeriv ℝ k (fun y ↦ (UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) *
          (F m fun i ↦ (y i : UnitAddCircle))) x‖
      ≤ (1 + l1NormReal m) ^ j * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y ↦ UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ :=
        mul_le_mul_of_nonneg_left hmul hm0
    _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y ↦ UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) x‖ *
          ((1 + l1NormReal m) ^ j *
            ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a ^ i * Cs i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmf := TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le l i x
        have hF := hCs i m x
        calc (k.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i
                  (fun y ↦ UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) x‖ *
                ((1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖)
            ≤ (k.choose i : ℝ) * a ^ i *
                ((1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmf (Nat.cast_nonneg _)) (by positivity)
          _ ≤ (k.choose i : ℝ) * a ^ i * Cs i :=
              mul_le_mul_of_nonneg_left hF (by positivity)

/-- Phase-space modulation $M_{(\xi, l)}$ on $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def SchwartzPhase.modCLM {n : ℕ} (ξ : Torus n) (l : Lat n) :
    SchwartzPhase n →L[ℂ] SchwartzPhase n where
  toFun F :=
    { toFun := fun m w ↦ UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier l w * F m w
      contDiff' := fun m ↦
        ((contDiff_const (c := UnitAddTorus.mFourier m ξ)).mul
          (TauCeti.UnitAddTorus.contDiff_mFourier_coe l)).mul (F.contDiff m)
      decay' := fun j k ↦ mod_phase_decay ξ l F j k }
  map_add' F₁ F₂ := by
    ext m w
    change _ * (F₁ m w + F₂ m w) = _ * F₁ m w + _ * F₂ m w
    exact mul_add _ _ _
  map_smul' c F := by
    ext m w
    change _ * (c * F m w) = c * (_ * F m w)
    ring
  cont := by
    let L : SchwartzPhase n →ₗ[ℂ] SchwartzPhase n :=
      { toFun := fun F ↦
          { toFun := fun m w ↦ UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier l w * F m w
            contDiff' := fun m ↦
              ((contDiff_const (c := UnitAddTorus.mFourier m ξ)).mul
                (TauCeti.UnitAddTorus.contDiff_mFourier_coe l)).mul (F.contDiff m)
            decay' := fun j k ↦ mod_phase_decay ξ l F j k }
        map_add' := fun F₁ F₂ ↦ by
          ext m w
          change _ * (F₁ m w + F₂ m w) = _ * F₁ m w + _ * F₂ m w
          exact mul_add _ _ _
        map_smul' := fun c F ↦ by
          ext m w
          change _ * (c * F m w) = c * (_ * F m w)
          ring }
    change Continuous L
    refine (withSeminorms_schwartzPhase n).continuous_of_isBounded (withSeminorms_schwartzPhase n) L
      (Seminorm.IsBounded.of_real fun ⟨j, k⟩ ↦ ?_)
    let a : ℝ := 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)|
    have ha0 : 0 ≤ a := by positivity
    let S : Finset (ℕ × ℕ) := (Finset.range (k + 1)).image fun i ↦ (j, k - i)
    let C : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a ^ i
    refine ⟨S, C, fun F ↦ ?_⟩
    rw [schwartzPhaseSeminormFamily_apply, schwartzPhaseSeminorm_apply]
    refine ciSup_le fun ⟨m, x⟩ ↦ ?_
    have heq : (fun y : Fin n → ℝ ↦ (L F) m fun i ↦ (y i : UnitAddCircle)) =
        fun y ↦ UnitAddTorus.mFourier m ξ •
          ((UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) *
            (F m fun i ↦ (y i : UnitAddCircle))) := by
      funext y
      change UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier l _ * F m _ = _
      simp [smul_eq_mul, mul_assoc]
    rw [heq, iteratedFDeriv_const_smul_apply'
      (((TauCeti.UnitAddTorus.contDiff_mFourier_coe l).mul (F.contDiff m)).contDiffAt.of_le
        (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))),
      norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
    have hmul := norm_iteratedFDeriv_mul_le (TauCeti.UnitAddTorus.contDiff_mFourier_coe l)
      (F.contDiff m) x (n := k) (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hm0 : 0 ≤ (1 + l1NormReal m) ^ j := pow_nonneg (one_add_l1NormReal_pos m).le j
    calc (1 + l1NormReal m) ^ j *
          ‖iteratedFDeriv ℝ k (fun y ↦ (UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) *
            (F m fun i ↦ (y i : UnitAddCircle))) x‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) x‖ *
            ((1 + l1NormReal m) ^ j *
              ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖) := by
          refine (mul_le_mul_of_nonneg_left hmul hm0).trans_eq ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a ^ i *
            (S.sup (schwartzPhaseSeminormFamily n)) F := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmf := TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le l i x
          have hmem : (j, k - i) ∈ S := Finset.mem_image_of_mem _ hi
          have hsup : (1 + l1NormReal m) ^ j *
                ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
              (S.sup (schwartzPhaseSeminormFamily n)) F := by
            have h1 : (1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
                schwartzPhaseSeminormFamily n (j, k - i) F := by
              rw [schwartzPhaseSeminormFamily_apply, schwartzPhaseSeminorm_apply]
              exact le_ciSup (schwartzPhase_bddAbove F j (k - i)) (m, x)
            exact h1.trans
              (Seminorm.le_def.mp (Finset.le_sup (f := schwartzPhaseSeminormFamily n) hmem) F)
          calc (k.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i
                    (fun y ↦ UnitAddTorus.mFourier l fun i ↦ (y i : UnitAddCircle)) x‖ *
                  ((1 + l1NormReal m) ^ j *
                    ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖)
              ≤ (k.choose i : ℝ) * a ^ i *
                  ((1 + l1NormReal m) ^ j *
                    ‖iteratedFDeriv ℝ (k - i) (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmf (Nat.cast_nonneg _)) (by positivity)
            _ ≤ (k.choose i : ℝ) * a ^ i * (S.sup (schwartzPhaseSeminormFamily n)) F :=
                mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = C * (S.sup (schwartzPhaseSeminormFamily n)) F := (Finset.sum_mul _ _ _).symm

@[simp]
theorem SchwartzPhase.modCLM_apply {n : ℕ} (ξ : Torus n) (l : Lat n) (F : SchwartzPhase n)
    (m : Lat n) (w : Torus n) :
    SchwartzPhase.modCLM ξ l F m w =
      UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier l w * F m w := by
  change (SchwartzPhase.modCLM ξ l F).toFun m w = _
  rw [SchwartzPhase.modCLM]
  rfl

private lemma conj_phase_decay {n : ℕ} (F : SchwartzPhase n) (j k : ℕ) :
    ∃ C : ℝ, ∀ (m : Lat n) (x : Fin n → ℝ),
      (1 + l1NormReal m) ^ j *
        ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦
          conj (F m fun i ↦ (y i : UnitAddCircle))) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := F.decay j k
  refine ⟨C, fun m x ↦ ?_⟩
  have heq : (fun y : Fin n → ℝ ↦ conj (F m fun i ↦ (y i : UnitAddCircle))) =
      Complex.conjLIE ∘ (fun y : Fin n → ℝ ↦ F m fun i ↦ (y i : UnitAddCircle)) := rfl
  rw [heq, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  exact hC m x

/-- Pointwise conjugation as a continuous conjugate-linear map on
$\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def SchwartzPhase.conjCLM (n : ℕ) : SchwartzPhase n →L⋆[ℂ] SchwartzPhase n where
  toFun F :=
    { toFun := fun m w ↦ conj (F m w)
      contDiff' := fun m ↦ Complex.conjCLE.contDiff.comp (F.contDiff m)
      decay' := fun j k ↦ conj_phase_decay F j k }
  map_add' F₁ F₂ := by
    ext m w
    change conj (F₁ m w + F₂ m w) = conj (F₁ m w) + conj (F₂ m w)
    exact map_add _ _ _
  map_smul' c F := by
    ext m w
    change conj (c * F m w) = conj c * conj (F m w)
    exact map_mul _ _ _
  cont := by
    let L : SchwartzPhase n →ₗ⋆[ℂ] SchwartzPhase n :=
      { toFun := fun F ↦
          { toFun := fun m w ↦ conj (F m w)
            contDiff' := fun m ↦ Complex.conjCLE.contDiff.comp (F.contDiff m)
            decay' := fun j k ↦ conj_phase_decay F j k }
        map_add' := fun F₁ F₂ ↦ by
          ext m w
          change conj (F₁ m w + F₂ m w) = conj (F₁ m w) + conj (F₂ m w)
          exact map_add _ _ _
        map_smul' := fun c F ↦ by
          ext m w
          change conj (c * F m w) = conj c * conj (F m w)
          exact map_mul _ _ _ }
    change Continuous L
    refine (withSeminorms_schwartzPhase n).continuous_of_isBounded (withSeminorms_schwartzPhase n) L
      (Seminorm.IsBounded.of_real fun jk ↦ ⟨{jk}, 1, fun F ↦ ?_⟩)
    simp only [schwartzPhaseSeminormFamily_apply, Finset.sup_singleton, one_mul]
    rw [schwartzPhaseSeminorm_apply]
    refine ciSup_le fun ⟨m, x⟩ ↦ ?_
    have heq : (fun y : Fin n → ℝ ↦ (L F) m fun i ↦ (y i : UnitAddCircle)) =
        Complex.conjLIE ∘ (fun y : Fin n → ℝ ↦ F m fun i ↦ (y i : UnitAddCircle)) := rfl
    rw [heq, Complex.conjLIE.norm_iteratedFDeriv_comp_left, schwartzPhaseSeminorm_apply]
    exact le_ciSup (schwartzPhase_bddAbove F jk.1 jk.2) (m, x)

@[simp]
theorem SchwartzPhase.conjCLM_apply {n : ℕ} (F : SchwartzPhase n) (m : Lat n) (w : Torus n) :
    SchwartzPhase.conjCLM n F m w = conj (F m w) := by
  change (SchwartzPhase.conjCLM n F).toFun m w = _
  rw [SchwartzPhase.conjCLM]
  rfl

/-! ### 2. Phase-Space STFT $V_G \varsigma$ on $\mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$ -/

/-- The phase-space short-time Fourier transform
$V_G \varsigma ((m_0, w_0), (\xi, l)) = \langle \varsigma, M_{(\xi, l)} T_{(m_0, w_0)} G \rangle$
of $\varsigma \in \mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$ with window
$G \in \mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def stftPhaseDual {n : ℕ} (G : SchwartzPhase n) (ς : SchwartzPhaseDual n)
    (Z : PhasePhase n) : ℂ :=
  ς (SchwartzPhase.conjCLM n
    (SchwartzPhase.modCLM Z.2.1 Z.2.2 (SchwartzPhase.transCLM Z.1.1 Z.1.2 G)))

theorem stftPhaseDual_def {n : ℕ} (G : SchwartzPhase n) (ς : SchwartzPhaseDual n)
    (Z : PhasePhase n) :
    stftPhaseDual G ς Z = ς (SchwartzPhase.conjCLM n
      (SchwartzPhase.modCLM Z.2.1 Z.2.2 (SchwartzPhase.transCLM Z.1.1 Z.1.2 G))) := by
  rw [stftPhaseDual]

private lemma shift_conj_phaseSingle {n : ℕ} (m₀ : Lat n) (w₀ ξ : Torus n) (l m r : Lat n) :
    SchwartzPhase.conjCLM n (SchwartzPhase.modCLM ξ l (SchwartzPhase.transCLM m₀ w₀
      (SchwartzPhase.single m r))) =
      (UnitAddTorus.mFourier (-(m + m₀)) ξ * UnitAddTorus.mFourier r w₀) •
        SchwartzPhase.single (m + m₀) (-(r + l)) := by
  ext k w
  simp only [SchwartzPhase.conjCLM_apply, SchwartzPhase.modCLM_apply,
    SchwartzPhase.transCLM_apply, SchwartzPhase.single_apply, SchwartzPhase.smul_apply]
  by_cases hk : k = m + m₀
  · subst hk
    simp only [sub_eq_add_neg, add_neg_cancel_right, ↓reduceIte, UnitAddTorus.mFourier_apply_add,
      mFourier_neg_torus, map_mul, conj_mFourier]
    have hw : UnitAddTorus.mFourier (-l) w * UnitAddTorus.mFourier (-r) w =
        UnitAddTorus.mFourier (-(r + l)) w := by
      rw [show -(r + l) = -l + -r from by abel, UnitAddTorus.mFourier_add]
    rw [neg_neg, ← hw]
    ring
  · have hsub : k - m₀ ≠ m := fun h ↦ hk (by rw [← h]; abel)
    simp [hk, hsub]

theorem stftPhaseDual_summable_terms {n : ℕ} (G : SchwartzPhase n) (ς : SchwartzPhaseDual n)
    (m₀ l : Lat n) :
    Summable fun p : Lat n × Lat n ↦
      ‖UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2‖ *
        ‖ς (SchwartzPhase.single p.1 (-(p.2 + l)))‖ := by
  obtain ⟨J, K, C, hC0, hC⟩ := ς.poly_bound
  have hdom : Summable fun p : Lat n × Lat n ↦
      ‖UnitAddTorus.mFourierCoeff (G p.1) p.2‖ *
        ((1 + l1NormReal p.1) ^ J *
          (1 + 2 * Real.pi * ∑ i : Fin n, |(p.2 i : ℝ)|) ^ K) := by
    have hbin : ∀ r : Lat n,
        (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K =
          ∑ k ∈ Finset.range (K + 1), (K.choose k : ℝ) *
            (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k := fun r ↦ by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [one_pow, mul_comm]
    have hsum_range : Summable fun p : Lat n × Lat n ↦
        ∑ k ∈ Finset.range (K + 1), (K.choose k : ℝ) *
          (‖UnitAddTorus.mFourierCoeff (G p.1) p.2‖ *
            ((1 + l1NormReal p.1) ^ J *
              (2 * Real.pi * ∑ i : Fin n, |(p.2 i : ℝ)|) ^ k)) := by
      refine summable_sum fun k _ ↦ (G.summable_mFourierCoeff_weighted J k).mul_left _
    refine hsum_range.congr fun ⟨m, r⟩ ↦ ?_
    rw [hbin r, Finset.mul_sum (s := Finset.range (K + 1))]
    conv_rhs => rw [Finset.mul_sum (s := Finset.range (K + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let e : Lat n × Lat n ≃ Lat n × Lat n :=
    { toFun := fun p ↦ (p.1 - m₀, p.2)
      invFun := fun q ↦ (q.1 + m₀, q.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by ext i <;> simp
      right_inv := fun ⟨q₁, q₂⟩ ↦ by ext i <;> simp }
  have hdom_shift := (e.summable_iff (f := fun p : Lat n × Lat n ↦
      ‖UnitAddTorus.mFourierCoeff (G p.1) p.2‖ *
        ((1 + l1NormReal p.1) ^ J *
          (1 + 2 * Real.pi * ∑ i : Fin n, |(p.2 i : ℝ)|) ^ K))).mpr hdom
  let hscale : ℝ :=
    C * (1 + l1NormReal m₀) ^ J * (1 + 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)|) ^ K
  refine (hdom_shift.mul_left hscale).of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨m, r⟩ ↦ ?_
  have h1 : (1 + l1NormReal m) ^ J ≤ (1 + l1NormReal m₀) ^ J * (1 + l1NormReal (m - m₀)) ^ J := by
    have hm : m = m₀ + (m - m₀) := by abel
    have hadd : l1NormReal m ≤ l1NormReal m₀ + l1NormReal (m - m₀) := by
      conv_lhs => rw [hm]
      exact l1NormReal_add_le m₀ (m - m₀)
    have hm0 := l1NormReal_nonneg m₀
    have hmk := l1NormReal_nonneg (m - m₀)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (one_add_l1NormReal_pos m).le (by nlinarith) J
  have h2 : (1 + 2 * Real.pi * ∑ i : Fin n, |((-(r + l) i : ℤ) : ℝ)|) ^ K ≤
      (1 + 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)|) ^ K *
        (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K := by
    have hsum_le : ∑ i : Fin n, |((-(r + l) i : ℤ) : ℝ)| ≤
        ∑ i : Fin n, |(r i : ℝ)| + ∑ i : Fin n, |(l i : ℝ)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Pi.add_apply, Int.cast_neg, abs_neg, Int.cast_add]
      exact abs_add_le _ _
    have hpi1 : 1 + 2 * Real.pi * ∑ i : Fin n, |((-(r + l) i : ℤ) : ℝ)| ≤
        (1 + 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)|) *
          (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) := by
      have ha1 : 0 ≤ 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)| := by positivity
      have ha2 : 0 ≤ 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)| := by positivity
      nlinarith [Real.pi_pos]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hpi1 K
  have hς := hC m (-(r + l))
  have hnonneg : 0 ≤ C * ((1 + l1NormReal m₀) ^ J * (1 + l1NormReal (m - m₀)) ^ J) :=
    mul_nonneg hC0 (mul_nonneg (pow_nonneg (one_add_l1NormReal_pos m₀).le J)
      (pow_nonneg (one_add_l1NormReal_pos (m - m₀)).le J))
  have he1 : (e (m, r)).1 = m - m₀ := rfl
  have he2 : (e (m, r)).2 = r := rfl
  calc ‖UnitAddTorus.mFourierCoeff (G (m - m₀)) r‖ * ‖ς (SchwartzPhase.single m (-(r + l)))‖
      ≤ ‖UnitAddTorus.mFourierCoeff (G (m - m₀)) r‖ *
          (C * (1 + l1NormReal m) ^ J *
            (1 + 2 * Real.pi * ∑ i : Fin n, |((-(r + l) i : ℤ) : ℝ)|) ^ K) :=
        mul_le_mul_of_nonneg_left hς (norm_nonneg _)
    _ ≤ ‖UnitAddTorus.mFourierCoeff (G (m - m₀)) r‖ *
          (C * ((1 + l1NormReal m₀) ^ J * (1 + l1NormReal (m - m₀)) ^ J) *
            ((1 + 2 * Real.pi * ∑ i : Fin n, |(l i : ℝ)|) ^ K *
              (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0) h2 (by positivity) hnonneg
    _ = hscale * (‖UnitAddTorus.mFourierCoeff (G (e (m, r)).1) (e (m, r)).2‖ *
          ((1 + l1NormReal (e (m, r)).1) ^ J *
            (1 + 2 * Real.pi * ∑ i : Fin n, |((e (m, r)).2 i : ℝ)|) ^ K)) := by
        rw [he1, he2]; dsimp only [hscale]; ring

theorem stftPhaseDual_eq_tsum {n : ℕ} (G : SchwartzPhase n) (ς : SchwartzPhaseDual n)
    (m₀ : Lat n) (w₀ ξ : Torus n) (l : Lat n) :
    stftPhaseDual G ς ((m₀, w₀), (ξ, l)) =
      ∑' p : Lat n × Lat n,
        UnitAddTorus.mFourier (-p.1) ξ * UnitAddTorus.mFourier p.2 w₀ *
          conj (UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2) *
            ς (SchwartzPhase.single p.1 (-(p.2 + l))) := by
  rw [stftPhaseDual_def]
  have h1 := ((SchwartzPhase.transCLM m₀ w₀).continuous.continuousAt.tendsto).comp G.hasSum_single
  have h2 := ((SchwartzPhase.modCLM ξ l).continuous.continuousAt.tendsto).comp h1
  have h3 := ((SchwartzPhase.conjCLM n).continuous.continuousAt.tendsto).comp h2
  have h4 := (ς.continuous.continuousAt.tendsto).comp h3
  have hhas : HasSum (fun q : Lat n × Lat n ↦
      conj (UnitAddTorus.mFourierCoeff (G q.1) q.2) *
        (UnitAddTorus.mFourier (-(q.1 + m₀)) ξ * UnitAddTorus.mFourier q.2 w₀) *
          ς (SchwartzPhase.single (q.1 + m₀) (-(q.2 + l))))
      (ς (SchwartzPhase.conjCLM n
        (SchwartzPhase.modCLM ξ l (SchwartzPhase.transCLM m₀ w₀ G)))) := by
    rw [HasSum]
    refine h4.congr fun s ↦ ?_
    simp only [Function.comp_apply, map_sum, ContinuousLinearMap.map_smulₛₗ, smul_eq_mul,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [shift_conj_phaseSingle, map_smul, smul_eq_mul, starRingEnd_apply, Complex.star_def]
    ring
  let e : Lat n × Lat n ≃ Lat n × Lat n :=
    { toFun := fun p ↦ (p.1 - m₀, p.2)
      invFun := fun q ↦ (q.1 + m₀, q.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by ext i <;> simp
      right_inv := fun ⟨q₁, q₂⟩ ↦ by ext i <;> simp }
  rw [← hhas.tsum_eq, ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have he1 : (e p).1 = p.1 - m₀ := rfl
  have he2 : (e p).2 = p.2 := rfl
  rw [he1, he2, sub_add_cancel]
  ring

@[simp]
theorem stftPhaseDual_stdPhaseWindow {n : ℕ} (ς : SchwartzPhaseDual n)
    (m₀ : Lat n) (w₀ ξ : Torus n) (l : Lat n) :
    stftPhaseDual (stdPhaseWindow n) ς ((m₀, w₀), (ξ, l)) =
      UnitAddTorus.mFourier (-m₀) ξ * ς (SchwartzPhase.single m₀ (-l)) := by
  rw [stftPhaseDual_eq_tsum]
  rw [tsum_eq_single (m₀, 0)]
  · have hcoe : UnitAddTorus.mFourierCoeff (stdPhaseWindow n 0) 0 = 1 := by
      have heq : stdPhaseWindow n 0 = UnitAddTorus.mFourier (0 : Lat n) := by
        ext w; simp [UnitAddTorus.mFourier]
      rw [heq, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      simp
    have hw0 : UnitAddTorus.mFourier (0 : Lat n) w₀ = 1 := by simp [UnitAddTorus.mFourier]
    simp only [sub_self, hcoe, map_one, mul_one, hw0, zero_add]
  · intro ⟨k, r⟩ hkr
    by_cases hkm : k = m₀
    · subst hkm
      have hr0 : r ≠ 0 := fun h ↦ hkr (by rw [h])
      have heq : stdPhaseWindow n (k - k) = UnitAddTorus.mFourier (0 : Lat n) := by
        rw [sub_self]; ext w; simp [UnitAddTorus.mFourier]
      rw [heq, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
        Pi.single_eq_of_ne hr0, map_zero, mul_zero, zero_mul]
    · have h0 : stdPhaseWindow n (k - m₀) = 0 := by
        ext w; simp [stdPhaseWindow_apply, sub_ne_zero.mpr hkm]
      rw [h0, show (0 : Torus n → ℂ) = (0 : ℂ) • (0 : Torus n → ℂ) from by simp,
        UnitAddTorus.mFourierCoeff_smul]
      simp

theorem stftPhaseDual_continuous {n : ℕ} (G : SchwartzPhase n) (ς : SchwartzPhaseDual n) :
    Continuous (stftPhaseDual G ς) := by
  rw [continuous_iff_continuousAt]
  intro ⟨⟨m₀, w₀⟩, ⟨ξ₀, l₀⟩⟩
  have hm : {m₀} ∈ 𝓝 m₀ := (isOpen_discrete {m₀}).mem_nhds rfl
  have hl : {l₀} ∈ 𝓝 l₀ := (isOpen_discrete {l₀}).mem_nhds rfl
  have hslice : Continuous fun q : Torus n × Torus n ↦
      stftPhaseDual G ς ((m₀, q.1), (q.2, l₀)) := by
    have heq : (fun q : Torus n × Torus n ↦ stftPhaseDual G ς ((m₀, q.1), (q.2, l₀))) =
        fun q ↦ ∑' p : Lat n × Lat n,
          UnitAddTorus.mFourier (-p.1) q.2 * UnitAddTorus.mFourier p.2 q.1 *
            conj (UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2) *
              ς (SchwartzPhase.single p.1 (-(p.2 + l₀))) := by
      funext q; exact stftPhaseDual_eq_tsum G ς m₀ q.1 q.2 l₀
    rw [heq]
    refine continuous_tsum (fun p ↦ by fun_prop) (stftPhaseDual_summable_terms G ς m₀ l₀)
      fun p ⟨w, ξ⟩ ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply,
      UnitAddTorus.norm_mFourier_apply, one_mul, one_mul, Complex.norm_conj]
  have hcont : ContinuousAt
      (fun Z : PhasePhase n ↦ stftPhaseDual G ς ((m₀, Z.1.2), (Z.2.1, l₀)))
      ((m₀, w₀), (ξ₀, l₀)) :=
    (hslice.comp (continuous_fst.snd.prodMk continuous_snd.fst)).continuousAt
  refine hcont.congr ?_
  filter_upwards [(continuousAt_fst.fst.preimage_mem_nhds hm),
    (continuousAt_snd.snd.preimage_mem_nhds hl)] with Z hz1 hz2
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz1 hz2
  rcases Z with ⟨⟨z11, z12⟩, ⟨z21, z22⟩⟩
  dsimp only at hz1 hz2 ⊢
  rw [hz1, hz2]

theorem stftPhaseDual_aestronglyMeasurable {n : ℕ} (G : SchwartzPhase n)
    (ς : SchwartzPhaseDual n) :
    AEStronglyMeasurable (stftPhaseDual G ς) (phasePhaseMeas n) := by
  refine Measurable.aestronglyMeasurable ?_
  have hslice : ∀ (m₀ l₀ : Lat n), Measurable fun q : Torus n × Torus n ↦
      stftPhaseDual G ς ((m₀, q.1), (q.2, l₀)) := fun m₀ l₀ ↦ by
    have heq : (fun q : Torus n × Torus n ↦ stftPhaseDual G ς ((m₀, q.1), (q.2, l₀))) =
        fun q ↦ ∑' p : Lat n × Lat n,
          UnitAddTorus.mFourier (-p.1) q.2 * UnitAddTorus.mFourier p.2 q.1 *
            conj (UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2) *
              ς (SchwartzPhase.single p.1 (-(p.2 + l₀))) := by
      funext q; exact stftPhaseDual_eq_tsum G ς m₀ q.1 q.2 l₀
    rw [heq]
    exact Continuous.measurable <| continuous_tsum (fun p ↦ by fun_prop)
      (stftPhaseDual_summable_terms G ς m₀ l₀) fun p ⟨w, ξ⟩ ↦ by
        rw [norm_mul, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply,
          UnitAddTorus.norm_mFourier_apply, one_mul, one_mul, Complex.norm_conj]
  intro s hs
  have hpre : stftPhaseDual G ς ⁻¹' s =
      ⋃ p : Lat n × Lat n,
        (((fun Z : PhasePhase n ↦ Z.1.1) ⁻¹' {p.1}) ∩
          ((fun Z : PhasePhase n ↦ Z.2.2) ⁻¹' {p.2})) ∩
          ((fun Z : PhasePhase n ↦ (Z.1.2, Z.2.1)) ⁻¹'
            ((fun q : Torus n × Torus n ↦ stftPhaseDual G ς ((p.1, q.1), (q.2, p.2))) ⁻¹' s)) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hZ
      refine ⟨(Z.1.1, Z.2.2), ⟨rfl, rfl⟩, ?_⟩
      simpa using hZ
    · rintro ⟨p, ⟨h1, h2⟩, hZ⟩
      have hZeq : ((p.1, Z.1.2), (Z.2.1, p.2)) = Z := by
        rcases Z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp only at h1 h2
        rw [h1, h2]
      rwa [hZeq] at hZ
  rw [hpre]
  refine MeasurableSet.iUnion fun p ↦ MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.inter ?_ ?_
    · exact (measurable_fst.fst) (measurableSet_singleton p.1)
    · exact (measurable_snd.snd) (measurableSet_singleton p.2)
  · exact ((hslice p.1 p.2) hs).preimage (measurable_fst.snd.prodMk measurable_snd.fst)

end Papers.arxiv_2202_10791

end
