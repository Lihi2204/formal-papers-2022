module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.DenseEmbedding
public import Papers.arxiv_2212_02260.Defs
public import Papers.arxiv_2212_02260.ZerosAndSturm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Complementary Romanovski–Routh Polynomials: Density of Zeros

This module establishes the real-line density of the zeros of the complementary Romanovski–Routh
(CRR) polynomials $\mathcal{P}_n(b; x)$ and their $k$-th associated counterparts
$\mathcal{P}_n^{(k)}(b; x)$ for $b = \lambda + i\eta$ ($\lambda \ge 1$, $\eta \in \mathbb{R}$):

1. **Zero sets and Sturm–Picone multi-zero density**: definitions `crrZeroSet` and
   `assocCrrZeroSet` together with `exists_many_zeros_crrPoly_in_Ioo` and
   `dense_crrZeroSet` via Sturm–Picone comparison of `crrSturmSol` against shifted sine
   oscillators on $(\arctan a, \arctan b) \subseteq (-\pi/2, \pi/2)$.
2. **Shift Wronskian identity and interlacing**: polynomial and pointwise determinant identity
   `assocCrrPoly_wronskian` relating $\mathcal{P}_n^{(k+1)}$ and $\mathcal{P}_{n+1}^{(k)}$, strict
   positivity `assocCrrPoly_wronskian_pos` for $\lambda > 0$, and strict zero interlacing
   `assocCrrZero_shift_interlace`.
3. **Associated CRR zero density**: induction on $k$ via `exists_many_zeros_assocCrrPoly_in_Ioo`
   yielding `dense_assocCrrZeroSet`.

## Main declarations

* `crrZeroSet`, `crrZeroSet_def`, `mem_crrZeroSet_iff`, `assocCrrZeroSet`,
  `assocCrrZeroSet_def`, `mem_assocCrrZeroSet_iff`, `assocCrrZeroSet_zero`.
* `exists_many_zeros_crrPoly_in_Ioo`, `dense_crrZeroSet`.
* `assocCrrPoly_wronskian_poly`, `assocCrrPoly_wronskian`,
  `assocCrrPoly_wronskian_eq_prod_Ico_one`, `assocCrrPoly_wronskian_rhs_pos`,
  `assocCrrPoly_wronskian_pos`, `assocCrrZero_shift_interlace`.
* `exists_many_zeros_assocCrrPoly_in_Ioo`, `dense_assocCrrZeroSet`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v1`):
  - Section 3, Theorem 3.3: `crrZeroSet`,
    `exists_many_zeros_crrPoly_in_Ioo`, `dense_crrZeroSet`.
  - Section 3, Corollary 3.3.1: `assocCrrZeroSet`,
    `assocCrrPoly_wronskian`, `assocCrrZero_shift_interlace`,
    `exists_many_zeros_assocCrrPoly_in_Ioo`, `dense_assocCrrZeroSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Finset Polynomial
open scoped Nat Topology

/-! ### 1. Zero Sets and Density of CRR Zeros for `λ ≥ 1` -/

section CRRZeroDensity

/-- Set $\mathcal{X}^{(b)}$ of all real zeros of $\mathcal{P}_n(b; x)$ over all $n \ge 1$. -/
def crrZeroSet (lam eta : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (crrPoly lam eta n).eval x = 0}

/-- Definitional unfolding of `crrZeroSet`. -/
theorem crrZeroSet_def (lam eta : ℝ) :
    crrZeroSet lam eta = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (crrPoly lam eta n).eval x = 0} := rfl

/-- Membership characterization for `crrZeroSet`. -/
@[simp, grind =]
theorem mem_crrZeroSet_iff {lam eta x : ℝ} :
    x ∈ crrZeroSet lam eta ↔ ∃ n : ℕ, 1 ≤ n ∧ (crrPoly lam eta n).eval x = 0 := Iff.rfl

/-- Set $\mathcal{X}_k^{(b)}$ of all real zeros of the $k$-th associated CRR polynomials
$\mathcal{P}_n^{(k)}(b; x)$ over all $n \ge 1$. -/
def assocCrrZeroSet (k : ℕ) (lam eta : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (assocCrrPoly k lam eta n).eval x = 0}

/-- Definitional unfolding of `assocCrrZeroSet`. -/
theorem assocCrrZeroSet_def (k : ℕ) (lam eta : ℝ) :
    assocCrrZeroSet k lam eta =
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (assocCrrPoly k lam eta n).eval x = 0} := rfl

/-- Membership characterization for `assocCrrZeroSet`. -/
@[simp, grind =]
theorem mem_assocCrrZeroSet_iff {k : ℕ} {lam eta x : ℝ} :
    x ∈ assocCrrZeroSet k lam eta ↔
      ∃ n : ℕ, 1 ≤ n ∧ (assocCrrPoly k lam eta n).eval x = 0 := Iff.rfl

/-- At $k = 0$, `assocCrrZeroSet 0 lam eta` coincides with `crrZeroSet lam eta`. -/
@[simp]
theorem assocCrrZeroSet_zero (lam eta : ℝ) :
    assocCrrZeroSet 0 lam eta = crrZeroSet lam eta := rfl

private lemma isSturmLiouvilleSolOn_sin_sub (ω α : ℝ) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ ω ^ 2)
      (fun t ↦ Real.sin (ω * (t - α))) (fun t ↦ ω * Real.cos (ω * (t - α))) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s - α)) ω t := by
    simpa only [sub_zero, mul_one] using ((hasDerivAt_id' t).sub_const α).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * (s - α)))
      (ω * Real.cos (ω * (t - α)) / 1) t := by
    refine ((Real.hasDerivAt_sin (ω * (t - α))).scomp t hlin).congr_deriv ?_
    ring
  have hcos : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * (s - α)))
      (-(ω ^ 2 * Real.sin (ω * (t - α)))) t := by
    refine (((Real.hasDerivAt_cos (ω * (t - α))).scomp t hlin).const_mul ω).congr_deriv ?_
    ring
  exact ⟨zero_lt_one, hsin.hasDerivWithinAt, hcos.hasDerivWithinAt⟩

private lemma crrSturmPotential_gt_of_mem_Icc {lam : ℝ} (hlam : 1 ≤ lam) (eta : ℝ)
    {θ₁ θ₂ : ℝ} (hθ₁ : -(Real.pi / 2) < θ₁) (hθ₂ : θ₂ < Real.pi / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ θ ∈ Set.Icc θ₁ θ₂,
      (n : ℝ) < crrSturmPotential lam eta n θ := by
  set T : ℝ := max |Real.tan θ₁| |Real.tan θ₂|
  set A : ℝ := 2 * |eta| * T + 1
  set B : ℝ := -(lam * (1 - lam) * T ^ 2) + 2 * |eta| * lam * T + eta ^ 2
  have hT_nonneg : 0 ≤ T := le_max_of_le_left (abs_nonneg _)
  have hA_nonneg : 0 ≤ A := by positivity
  have hlam_nonpos : lam * (1 - lam) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 ≤ -(lam * (1 - lam) * T ^ 2) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hlam_nonpos (sq_nonneg T))
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (A + B + 1)
  have hN_pos : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero] at hN
    linarith
  refine ⟨N, hN_pos, fun n hn θ hθ ↦ ?_⟩
  have hθ_ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le hθ₁ hθ.1, lt_of_le_of_lt hθ.2 hθ₂⟩
  have hθ₁_ioo : θ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hθ₁, lt_of_le_of_lt (hθ.1.trans hθ.2) hθ₂⟩
  have hθ₂_ioo : θ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le hθ₁ (hθ.1.trans hθ.2), hθ₂⟩
  have htan_low : Real.tan θ₁ ≤ Real.tan θ :=
    Real.strictMonoOn_tan.monotoneOn hθ₁_ioo hθ_ioo hθ.1
  have htan_high : Real.tan θ ≤ Real.tan θ₂ :=
    Real.strictMonoOn_tan.monotoneOn hθ_ioo hθ₂_ioo hθ.2
  have htan_abs : |Real.tan θ| ≤ T := abs_le.mpr
    ⟨by linarith [neg_abs_le (Real.tan θ₁), le_max_left |Real.tan θ₁| |Real.tan θ₂|],
     by linarith [le_abs_self (Real.tan θ₂), le_max_right |Real.tan θ₁| |Real.tan θ₂|]⟩
  have htan_sq : Real.tan θ ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs (Real.tan θ)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.tan θ)]) htan_abs
  have hterm1 : lam * (1 - lam) * T ^ 2 ≤ lam * (1 - lam) * Real.tan θ ^ 2 :=
    mul_le_mul_of_nonpos_left htan_sq hlam_nonpos
  have hterm2 : -(2 * |eta| * T * (n : ℝ)) ≤ 2 * eta * (n : ℝ) * Real.tan θ := by
    have habs : |2 * eta * (n : ℝ) * Real.tan θ| ≤ 2 * |eta| * T * (n : ℝ) := by
      calc |2 * eta * (n : ℝ) * Real.tan θ|
          = 2 * |eta| * (n : ℝ) * |Real.tan θ| := by
              simp only [abs_mul, abs_two, Nat.abs_cast]
        _ ≤ 2 * |eta| * (n : ℝ) * T :=
              mul_le_mul_of_nonneg_left htan_abs (by positivity)
        _ = 2 * |eta| * T * (n : ℝ) := by ring
    linarith [(abs_le.mp habs).1]
  have hterm3 : -(2 * |eta| * lam * T) ≤ 2 * eta * lam * Real.tan θ := by
    have habs : |2 * eta * lam * Real.tan θ| ≤ 2 * |eta| * lam * T := by
      calc |2 * eta * lam * Real.tan θ|
          = 2 * |eta| * lam * |Real.tan θ| := by
              simp only [abs_mul, abs_two, abs_of_nonneg (by linarith : 0 ≤ lam)]
        _ ≤ 2 * |eta| * lam * T :=
              mul_le_mul_of_nonneg_left htan_abs (by positivity)
    linarith [(abs_le.mp habs).1]
  have hlam_terms : 0 ≤ 2 * (n : ℝ) * lam + lam := by positivity
  have hn_ge : A + B + 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hn_one : 1 ≤ (n : ℝ) := by linarith
  have hquad : A * (n : ℝ) + B < (n : ℝ) ^ 2 := by nlinarith
  rw [crrSturmPotential_def]
  have hexpand :
      lam * (1 - lam) * Real.tan θ ^ 2 + 2 * eta * ((n : ℝ) + lam) * Real.tan θ +
          (n : ℝ) ^ 2 + 2 * (n : ℝ) * lam + lam - eta ^ 2 - (n : ℝ) =
        lam * (1 - lam) * Real.tan θ ^ 2 + 2 * eta * (n : ℝ) * Real.tan θ +
          2 * eta * lam * Real.tan θ + (n : ℝ) ^ 2 - (n : ℝ) - eta ^ 2 +
          (2 * (n : ℝ) * lam + lam) := by ring
  linarith

/-- For $\lambda \ge 1$, every nonempty open interval $(a, b) \subseteq \mathbb{R}$ contains at
least $M$ distinct zeros of $\mathcal{P}_n(\lambda + i\eta; x)$ for a suitably large $n \ge 1$. -/
theorem exists_many_zeros_crrPoly_in_Ioo {lam : ℝ} (hlam : 1 ≤ lam) (eta : ℝ)
    {a b : ℝ} (hab : a < b) (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ z : Fin M → ℝ, StrictMono z ∧
      ∀ j : Fin M, z j ∈ Set.Ioo a b ∧ (crrPoly lam eta n).eval (z j) = 0 := by
  by_cases hM : M = 0
  · subst hM
    exact ⟨1, le_rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  set θ₁ : ℝ := Real.arctan a
  set θ₂ : ℝ := Real.arctan b
  have hθ_lt : θ₁ < θ₂ := Real.arctan_strictMono hab
  have hθ₁_gt : -(Real.pi / 2) < θ₁ := Real.neg_pi_div_two_lt_arctan a
  have hθ₂_lt : θ₂ < Real.pi / 2 := Real.arctan_lt_pi_div_two b
  obtain ⟨N, hN_pos, hpot_gt⟩ := crrSturmPotential_gt_of_mem_Icc hlam eta hθ₁_gt hθ₂_lt
  set L : ℝ := ((M : ℝ) + 1) * Real.pi / (θ₂ - θ₁)
  have hL_pos : 0 < L := div_pos (mul_pos (by positivity) Real.pi_pos) (sub_pos.mpr hθ_lt)
  obtain ⟨K, hK⟩ := exists_nat_ge (L ^ 2 + 1)
  set n : ℕ := max N K
  have hn_pos : 1 ≤ n := hN_pos.trans (le_max_left N K)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hL_sq_lt : L ^ 2 < (n : ℝ) := by
    have hK_le : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N K)
    linarith
  set ω : ℝ := Real.sqrt (n : ℝ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hn_real_pos
  have hω_sq : ω ^ 2 = (n : ℝ) := Real.sq_sqrt hn_real_pos.le
  have hL_lt_ω : L < ω := Real.lt_sqrt_of_sq_lt hL_sq_lt
  have hstep_lt : ((M : ℝ) + 1) * Real.pi / ω < θ₂ - θ₁ :=
    (div_lt_comm₀ hω_pos (sub_pos.mpr hθ_lt)).mpr hL_lt_ω
  have hlam_pos : 0 < lam := by linarith
  have hsub_zero : ∀ j : Fin M,
      ∃ t ∈ Set.Ioo (θ₁ + (j : ℝ) * Real.pi / ω) (θ₁ + ((j : ℝ) + 1) * Real.pi / ω),
        crrSturmSol lam eta n t = 0 := by
    intro j
    set α : ℝ := θ₁ + (j : ℝ) * Real.pi / ω
    set β : ℝ := θ₁ + ((j : ℝ) + 1) * Real.pi / ω
    have hα_lt_β : α < β := by
      have hdiff : β - α = Real.pi / ω := by ring
      linarith [div_pos Real.pi_pos hω_pos]
    have hθ₁_le_α : θ₁ ≤ α := by
      have hnn : 0 ≤ (j : ℝ) * Real.pi / ω := by positivity
      linarith
    have hβ_lt_θ₂ : β < θ₂ := by
      have hj_lt : ((j : ℝ) + 1) ≤ (M : ℝ) + 1 := by
        exact_mod_cast (by omega : (j : ℕ) + 1 ≤ M + 1)
      have hmul : ((j : ℝ) + 1) * Real.pi / ω ≤ ((M : ℝ) + 1) * Real.pi / ω :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj_lt Real.pi_pos.le) hω_pos.le
      linarith
    have hIcc_sub : Set.Icc α β ⊆ Set.Icc θ₁ θ₂ :=
      Set.Icc_subset_Icc hθ₁_le_α hβ_lt_θ₂.le
    have hIcc_ioo : Set.Icc α β ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      hIcc_sub.trans (Set.Icc_subset_Ioo hθ₁_gt hθ₂_lt)
    have hq_cont : ContinuousOn (crrSturmPotential lam eta n) (Set.Icc α β) :=
      (continuousOn_crrSturmPotential lam eta n).mono hIcc_ioo
    have hq_le : ∀ θ ∈ Set.Icc α β, (n : ℝ) ≤ crrSturmPotential lam eta n θ :=
      fun θ hθ ↦ (hpot_gt n (le_max_left N K) θ (hIcc_sub hθ)).le
    have hu_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (n : ℝ))
        (fun θ ↦ Real.sin (ω * (θ - α))) (fun θ ↦ ω * Real.cos (ω * (θ - α)))
        (Set.Icc α β) := by
      simpa only [hω_sq] using isSturmLiouvilleSolOn_sin_sub ω α (Set.Icc α β)
    have hv_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (crrSturmPotential lam eta n)
        (crrSturmSol lam eta n) (deriv (crrSturmSol lam eta n)) (Set.Icc α β) :=
      isSturmLiouvilleSolOn_crrSturmSol hlam_pos eta n hIcc_ioo
    have hua : Real.sin (ω * (α - α)) = 0 := by simp
    have hub : Real.sin (ω * (β - α)) = 0 := by
      have harg : ω * (β - α) = Real.pi := by
        have hdiff : β - α = Real.pi / ω := by ring
        rw [hdiff, mul_div_cancel₀ _ hω_pos.ne']
      rw [harg, Real.sin_pi]
    set mid : ℝ := (α + β) / 2
    have hmid_def : mid = (α + β) / 2 := rfl
    have hmid_mem : mid ∈ Set.Icc α β :=
      ⟨by linarith [hα_lt_β, hmid_def], by linarith [hα_lt_β, hmid_def]⟩
    have hmid_pot : (n : ℝ) < crrSturmPotential lam eta n mid :=
      hpot_gt n (le_max_left N K) mid (hIcc_sub hmid_mem)
    have hmid_ne : Real.sin (ω * (mid - α)) ≠ 0 := by
      have harg : ω * (mid - α) = Real.pi / 2 := by
        have hdiff : mid - α = Real.pi / (2 * ω) := by
          dsimp only [mid, α, β]
          ring
        rw [hdiff]
        field_simp [hω_pos.ne']
      rw [harg, Real.sin_pi_div_two]
      exact one_ne_zero
    exact ODE.exists_mem_Ioo_eq_zero_of_lt_q hα_lt_β continuousOn_const continuousOn_const
      continuousOn_const hq_cont (fun _ _ ↦ le_rfl) hq_le hu_sl hv_sl hua hub
      ⟨mid, hmid_mem, hmid_pot, hmid_ne⟩
  choose t ht_mem ht_zero using hsub_zero
  have ht_ioo : ∀ j : Fin M, t j ∈ Set.Ioo θ₁ θ₂ := by
    intro j
    have hnn : 0 ≤ (j : ℝ) * Real.pi / ω := by positivity
    have hj_lt : ((j : ℝ) + 1) ≤ (M : ℝ) + 1 := by
      exact_mod_cast (by omega : (j : ℕ) + 1 ≤ M + 1)
    have hmul : ((j : ℝ) + 1) * Real.pi / ω ≤ ((M : ℝ) + 1) * Real.pi / ω :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj_lt Real.pi_pos.le) hω_pos.le
    exact ⟨by linarith [(ht_mem j).1], by linarith [(ht_mem j).2]⟩
  have ht_mono : StrictMono t := by
    intro i j hij
    have hij_le : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hij
    have hdiv : ((i : ℝ) + 1) * Real.pi / ω ≤ (j : ℝ) * Real.pi / ω :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij_le Real.pi_pos.le) hω_pos.le
    linarith [(ht_mem i).2, (ht_mem j).1]
  refine ⟨n, hn_pos, fun j ↦ Real.tan (t j), ?_, fun j ↦ ?_⟩
  · intro i j hij
    exact Real.strictMonoOn_tan
      (Set.Ioo_subset_Ioo hθ₁_gt.le hθ₂_lt.le (ht_ioo i))
      (Set.Ioo_subset_Ioo hθ₁_gt.le hθ₂_lt.le (ht_ioo j))
      (ht_mono hij)
  · have hθ₁_ioo : θ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨hθ₁_gt, hθ_lt.trans hθ₂_lt⟩
    have hθ₂_ioo : θ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨hθ₁_gt.trans hθ_lt, hθ₂_lt⟩
    have htj_ioo : t j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      Set.Ioo_subset_Ioo hθ₁_gt.le hθ₂_lt.le (ht_ioo j)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [θ₁, Real.tan_arctan] using
        Real.strictMonoOn_tan hθ₁_ioo htj_ioo (ht_ioo j).1
    · simpa only [θ₂, Real.tan_arctan] using
        Real.strictMonoOn_tan htj_ioo hθ₂_ioo (ht_ioo j).2
    · have hsol := ht_zero j
      rw [crrSturmSol_def, mul_eq_zero] at hsol
      have hpref_ne : Real.exp (eta * t j) * Real.cos (t j) ^ ((n : ℝ) + lam) ≠ 0 :=
        mul_ne_zero (Real.exp_pos _).ne'
          (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo htj_ioo) _).ne'
      exact hsol.resolve_left hpref_ne

/-- **Density of CRR zeros for $\lambda \ge 1$**: for all $\lambda \ge 1$ and
$\eta \in \mathbb{R}$, the zero set `crrZeroSet lam eta` is dense in $\mathbb{R}$. -/
theorem dense_crrZeroSet {lam : ℝ} (hlam : 1 ≤ lam) (eta : ℝ) :
    Dense (crrZeroSet lam eta) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨n, hn, z, _, hz⟩ :=
    exists_many_zeros_crrPoly_in_Ioo hlam eta (by linarith : x - ε < x + ε) 1
  refine ⟨z 0, ?_, ⟨n, hn, (hz 0).2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hz 0).1.1], by linarith [(hz 0).1.2]⟩

end CRRZeroDensity

/-! ### 2. Wronskian Identity and Interlacing Between `k` and `k + 1` -/

section WronskianAndShiftInterlacing

private lemma assocCrrPoly_wronskian_aux (lam eta : ℝ) (k m : ℕ) :
    assocCrrPoly (k + 1) lam eta (m + 1) * assocCrrPoly k lam eta (m + 1) -
      assocCrrPoly (k + 1) lam eta m * assocCrrPoly k lam eta (m + 2) =
    (X ^ 2 + 1) ^ (m + 1) *
      C (∏ j ∈ Finset.Ico 1 (m + 2), crrCoeffD lam (k + j)) := by
  induction m with
  | zero =>
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.prod_singleton, pow_one]
    simp only [Nat.zero_add, assocCrrPoly_succ_succ, assocCrrPoly_zero, assocCrrPoly_one]
    ring
  | succ p ih =>
    have hQ : assocCrrPoly (k + 1) lam eta (p + 2) =
        (X - C (crrCoeffC lam eta (k + p + 3))) * assocCrrPoly (k + 1) lam eta (p + 1) -
          C (crrCoeffD lam (k + p + 2)) * (X ^ 2 + 1) * assocCrrPoly (k + 1) lam eta p := by
      simpa only [show k + 1 + p + 2 = k + p + 3 by omega,
        show k + 1 + p + 1 = k + p + 2 by omega] using
        assocCrrPoly_succ_succ (k + 1) lam eta p
    have hP : assocCrrPoly k lam eta (p + 3) =
        (X - C (crrCoeffC lam eta (k + p + 3))) * assocCrrPoly k lam eta (p + 2) -
          C (crrCoeffD lam (k + p + 2)) * (X ^ 2 + 1) * assocCrrPoly k lam eta (p + 1) := by
      simpa only [show k + (p + 1) + 2 = k + p + 3 by omega,
        show k + (p + 1) + 1 = k + p + 2 by omega] using
        assocCrrPoly_succ_succ k lam eta (p + 1)
    have hstep :
        assocCrrPoly (k + 1) lam eta (p + 2) * assocCrrPoly k lam eta (p + 2) -
          assocCrrPoly (k + 1) lam eta (p + 1) * assocCrrPoly k lam eta (p + 3) =
        C (crrCoeffD lam (k + p + 2)) * (X ^ 2 + 1) *
          (assocCrrPoly (k + 1) lam eta (p + 1) * assocCrrPoly k lam eta (p + 1) -
            assocCrrPoly (k + 1) lam eta p * assocCrrPoly k lam eta (p + 2)) := by
      rw [hQ, hP]
      ring
    rw [hstep, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ p + 2), C_mul, pow_succ]
    simp only [show k + (p + 2) = k + p + 2 by omega]
    ring

private lemma prod_Ico_two_eq_prod_Ico_one (lam : ℝ) (k n : ℕ) :
    (∏ j ∈ Finset.Ico 2 (n + 2), crrCoeffD lam (k + j - 1)) =
      ∏ j ∈ Finset.Ico 1 (n + 1), crrCoeffD lam (k + j) := by
  rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
    show n + 2 - 2 = n by omega, show n + 1 - 1 = n by omega]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  omega

/-- Polynomial Wronskian identity between `assocCrrPoly (k + 1) lam eta n` and
`assocCrrPoly k lam eta (n + 1)` for `n ≥ 1`. -/
theorem assocCrrPoly_wronskian_poly (lam eta : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    assocCrrPoly (k + 1) lam eta n * assocCrrPoly k lam eta n -
      assocCrrPoly (k + 1) lam eta (n - 1) * assocCrrPoly k lam eta (n + 1) =
    (X ^ 2 + 1) ^ n *
      C (∏ j ∈ Finset.Ico 2 (n + 2), crrCoeffD lam (k + j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one, prod_Ico_two_eq_prod_Ico_one]
  exact assocCrrPoly_wronskian_aux lam eta k m

/-- Pointwise Wronskian identity between `assocCrrPoly (k + 1) lam eta n` and
`assocCrrPoly k lam eta (n + 1)` for `n ≥ 1` (noting `crrCoeffD lam (m - 1)` encodes
$d_m^{(\lambda)}$ in `Defs`). -/
theorem assocCrrPoly_wronskian (lam eta : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (assocCrrPoly (k + 1) lam eta n).eval x * (assocCrrPoly k lam eta n).eval x -
      (assocCrrPoly (k + 1) lam eta (n - 1)).eval x *
        (assocCrrPoly k lam eta (n + 1)).eval x =
      (1 + x ^ 2) ^ n * ∏ j ∈ Finset.Ico 2 (n + 2), crrCoeffD lam (k + j - 1) := by
  have h := congrArg (Polynomial.eval x) (assocCrrPoly_wronskian_poly lam eta k hn)
  simpa only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C,
    add_comm (x ^ 2) 1] using h

/-- Shifted-index form of `assocCrrPoly_wronskian` over `Finset.Ico 1 (n + 1)`. -/
theorem assocCrrPoly_wronskian_eq_prod_Ico_one (lam eta : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    (assocCrrPoly (k + 1) lam eta n).eval x * (assocCrrPoly k lam eta n).eval x -
      (assocCrrPoly (k + 1) lam eta (n - 1)).eval x *
        (assocCrrPoly k lam eta (n + 1)).eval x =
      (1 + x ^ 2) ^ n * ∏ j ∈ Finset.Ico 1 (n + 1), crrCoeffD lam (k + j) := by
  rw [assocCrrPoly_wronskian lam eta k hn x, prod_Ico_two_eq_prod_Ico_one]

/-- Strict positivity of the right-hand side product in `assocCrrPoly_wronskian` for `0 < lam`. -/
theorem assocCrrPoly_wronskian_rhs_pos {lam : ℝ} (hlam : 0 < lam) (k n : ℕ) (x : ℝ) :
    0 < (1 + x ^ 2) ^ n * ∏ j ∈ Finset.Ico 2 (n + 2), crrCoeffD lam (k + j - 1) := by
  refine mul_pos (pow_pos (by positivity) n) (Finset.prod_pos fun j hj ↦ ?_)
  rw [Finset.mem_Ico] at hj
  exact crrCoeffD_pos hlam (by omega)

/-- Strict positivity of the Wronskian between `assocCrrPoly (k + 1) lam eta n` and
`assocCrrPoly k lam eta (n + 1)` for `0 < lam` and `n ≥ 1`. -/
theorem assocCrrPoly_wronskian_pos {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (k : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < (assocCrrPoly (k + 1) lam eta n).eval x * (assocCrrPoly k lam eta n).eval x -
      (assocCrrPoly (k + 1) lam eta (n - 1)).eval x *
        (assocCrrPoly k lam eta (n + 1)).eval x := by
  rw [assocCrrPoly_wronskian lam eta k hn x]
  exact assocCrrPoly_wronskian_rhs_pos hlam k n x

private lemma sign_assocCrrPoly_at_succ_zero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    (n : ℕ) (t : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - t.val) *
      (assocCrrPoly k lam eta n).eval (assocCrrZero k lam eta (n + 1) t) := by
  let P : ℝ[X] := assocCrrPoly k lam eta n
  let q : Fin n → ℝ := assocCrrZero k lam eta n
  let r : Fin (n + 1) → ℝ := assocCrrZero k lam eta (n + 1)
  have hP_splits : P.Splits := splits_assocCrrPoly k hlam eta n
  have hP_nodup : P.roots.Nodup := nodup_roots_assocCrrPoly k hlam eta n
  have hP_lead : 0 < P.leadingCoeff := leadingCoeff_assocCrrPoly_pos k hlam eta n
  have hP_card : P.roots.toFinset.card = n := card_roots_toFinset_assocCrrPoly k hlam eta n
  have hq_mono : StrictMono q := strictMono_assocCrrZero k hlam eta n
  have hr_mono : StrictMono r := strictMono_assocCrrZero k hlam eta (n + 1)
  have hq_mem : ∀ i : Fin n, q i ∈ P.roots := fun i ↦
    (mem_roots (assocCrrPoly_ne_zero k hlam eta n)).mpr (eval_assocCrrZero k hlam eta n i)
  have hinter : ∀ i : Fin n, r i.castSucc < q i ∧ q i < r i.succ := fun i ↦
    assocCrrZero_interlace k hlam eta n i
  have hroots_eq : P.roots.toFinset = Finset.univ.image q := by
    symm
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ ↦ Multiset.mem_toFinset.mpr (hq_mem i)) ?_
    rw [Finset.card_image_of_injective _ hq_mono.injective, Finset.card_fin, hP_card]
  have hprod_eq : (P.roots.map (fun a ↦ X - C a)).prod = ∏ i : Fin n, (X - C (q i)) := by
    have hval : P.roots = P.roots.toFinset.val :=
      ((Multiset.toFinset_val P.roots).trans hP_nodup.dedup).symm
    rw [hval, hroots_eq, ← Finset.prod_eq_multiset_prod,
      Finset.prod_image (fun a _ b _ hab ↦ hq_mono.injective hab)]
  have heval : P.eval (r t) = P.leadingCoeff * ∏ i : Fin n, (r t - q i) := by
    conv_lhs => rw [hP_splits.eq_prod_roots, hprod_eq]
    rw [eval_mul, eval_C, eval_prod]
    simp
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t.val ≤ i.val)
  have hs_card : s.card = n - t.val := by
    have hbij : s = (Finset.Ico t.val n).attach.image
        (fun u ↦ (⟨u.1, (Finset.mem_Ico.mp u.2).2⟩ : Fin n)) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Finset.mem_Ico, Subtype.exists]
      exact ⟨fun hit ↦ ⟨i.val, ⟨hit, i.isLt⟩, Fin.ext rfl⟩,
        fun ⟨_, ⟨htu, _⟩, hEq⟩ ↦ hEq ▸ htu⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)),
      Finset.card_attach, Nat.card_Ico]
  have hterm : ∀ i : Fin n, r t - q i = (if i ∈ s then (-1 : ℝ) else 1) * |r t - q i| := by
    intro i
    by_cases hi : i ∈ s
    · have hit : t.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have hlt : r t < q i :=
        lt_of_le_of_lt (hr_mono.monotone (Fin.le_def.mpr hit)) (hinter i).1
      rw [ite_eq_left hi, abs_of_neg (sub_neg.mpr hlt)]
      ring
    · have hit : i.val < t.val :=
        Nat.lt_of_not_ge (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have hlt : q i < r t :=
        lt_of_lt_of_le (hinter i).2 (hr_mono.monotone (Fin.le_def.mpr hit))
      rw [ite_eq_right hi, abs_of_pos (sub_pos.mpr hlt), one_mul]
  have hprod_sign :
      ∏ i : Fin n, (r t - q i) = (-1 : ℝ) ^ (n - t.val) * ∏ i : Fin n, |r t - q i| := by
    calc
      ∏ i : Fin n, (r t - q i)
        = ∏ i : Fin n, ((if i ∈ s then (-1 : ℝ) else 1) * |r t - q i|) :=
            Finset.prod_congr rfl fun i _ ↦ hterm i
      _ = (∏ i : Fin n, if i ∈ s then (-1 : ℝ) else 1) * (∏ i : Fin n, |r t - q i|) :=
            Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ (n - t.val) * ∏ i : Fin n, |r t - q i| := by simp [hs_card]
  have habs_pos : 0 < ∏ i : Fin n, |r t - q i| := by
    refine Finset.prod_pos fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
    rcases lt_or_ge i.val t.val with hit | hit
    · exact (lt_of_lt_of_le (hinter i).2 (hr_mono.monotone (Fin.le_def.mpr hit))).ne'
    · exact (lt_of_le_of_lt (hr_mono.monotone (Fin.le_def.mpr hit)) (hinter i).1).ne
  rw [heval, hprod_sign]
  have hsq : (-1 : ℝ) ^ (n - t.val) * (-1 : ℝ) ^ (n - t.val) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpos := mul_pos hP_lead habs_pos
  calc
    (-1 : ℝ) ^ (n - t.val) * (P.leadingCoeff * ((-1 : ℝ) ^ (n - t.val) * ∏ i : Fin n, |r t - q i|))
      = ((-1 : ℝ) ^ (n - t.val) * (-1 : ℝ) ^ (n - t.val)) *
          (P.leadingCoeff * ∏ i : Fin n, |r t - q i|) := by ring
    _ = P.leadingCoeff * ∏ i : Fin n, |r t - q i| := by rw [hsq, one_mul]
    _ > 0 := hpos

/-- Strict interlacing of zeros between `assocCrrPoly (k + 1) lam eta n` and
`assocCrrPoly k lam eta (n + 1)` for `0 < lam`. -/
theorem assocCrrZero_shift_interlace (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (j : Fin n) :
    assocCrrZero k lam eta (n + 1) j.castSucc < assocCrrZero (k + 1) lam eta n j ∧
      assocCrrZero (k + 1) lam eta n j < assocCrrZero k lam eta (n + 1) j.succ := by
  have hn : 1 ≤ n := j.pos
  let Q : ℝ[X] := assocCrrPoly (k + 1) lam eta n
  let r : Fin (n + 1) → ℝ := assocCrrZero k lam eta (n + 1)
  have hr_mono : StrictMono r := strictMono_assocCrrZero k hlam eta (n + 1)
  have hsignQ : ∀ t : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - t.val) * Q.eval (r t) := by
    intro t
    have hP_sign := sign_assocCrrPoly_at_succ_zero k hlam eta n t
    have hw_pos := assocCrrPoly_wronskian_pos hlam eta k hn (r t)
    have hroot : (assocCrrPoly k lam eta (n + 1)).eval (r t) = 0 :=
      eval_assocCrrZero k hlam eta (n + 1) t
    rw [hroot, mul_zero, sub_zero] at hw_pos
    have hprod :
        0 < ((-1 : ℝ) ^ (n - t.val) * Q.eval (r t)) *
          ((assocCrrPoly k lam eta n).eval (r t)) ^ 2 := by
      calc
        ((-1 : ℝ) ^ (n - t.val) * Q.eval (r t)) *
            ((assocCrrPoly k lam eta n).eval (r t)) ^ 2
          = ((-1 : ℝ) ^ (n - t.val) * (assocCrrPoly k lam eta n).eval (r t)) *
              (Q.eval (r t) * (assocCrrPoly k lam eta n).eval (r t)) := by ring
        _ > 0 := mul_pos hP_sign hw_pos
    exact pos_of_mul_pos_left hprod (sq_nonneg _)
  have hmid : ∀ i : Fin n, ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ), Q.eval c = 0 := by
    intro i
    have hi_lt : r i.castSucc < r i.succ := hr_mono i.castSucc_lt_succ
    have hi_isLt : i.val < n := i.isLt
    set m : ℕ := n - 1 - i.val
    have ha_sign : 0 < (-1 : ℝ) ^ (m + 1) * Q.eval (r i.castSucc) := by
      have hidx : m + 1 = n - (i.castSucc : ℕ) := by dsimp [m]; omega
      rw [hidx]
      exact hsignQ i.castSucc
    have hb_sign : 0 < (-1 : ℝ) ^ m * Q.eval (r i.succ) := by
      have hidx : m = n - (i.succ : ℕ) := by dsimp [m]; omega
      rw [hidx]
      exact hsignQ i.succ
    rcases neg_one_pow_eq_or ℝ m with hm | hm
    · have ha_neg : Q.eval (r i.castSucc) < 0 := by
        rw [pow_succ, hm, one_mul, neg_one_mul, neg_pos] at ha_sign
        exact ha_sign
      have hb_pos : 0 < Q.eval (r i.succ) := by rwa [hm, one_mul] at hb_sign
      exact intermediate_value_Ioo hi_lt.le Q.continuous.continuousOn ⟨ha_neg, hb_pos⟩
    · have ha_pos : 0 < Q.eval (r i.castSucc) := by
        rw [pow_succ, hm, neg_one_mul, neg_neg, one_mul] at ha_sign
        exact ha_sign
      have hb_neg : Q.eval (r i.succ) < 0 := by
        rw [hm, neg_one_mul, neg_pos] at hb_sign
        exact hb_sign
      exact intermediate_value_Ioo' hi_lt.le Q.continuous.continuousOn ⟨hb_neg, ha_pos⟩
  choose c hc_Ioo hc_root using hmid
  have hc_mono : StrictMono c := by
    intro a b hab
    have hle : a.succ ≤ b.castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact hab)
    exact ((hc_Ioo a).2.trans_le (hr_mono.monotone hle)).trans (hc_Ioo b).1
  have hcardQ : Q.roots.toFinset.card = n :=
    card_roots_toFinset_assocCrrPoly (k + 1) hlam eta n
  have hc_mem : ∀ i : Fin n, c i ∈ Q.roots.toFinset := fun i ↦
    Multiset.mem_toFinset.mpr
      ((mem_roots (assocCrrPoly_ne_zero (k + 1) hlam eta n)).mpr (hc_root i))
  have huniq : c = Q.roots.toFinset.orderEmbOfFin hcardQ :=
    Finset.orderEmbOfFin_unique hcardQ hc_mem hc_mono
  have hcj : c j = assocCrrZero (k + 1) lam eta n j := by
    rw [assocCrrZero_def, dite_eq_left hcardQ]
    exact congrFun huniq j
  rw [← hcj]
  exact hc_Ioo j

end WronskianAndShiftInterlacing

/-! ### 3. Density of $k$-th Associated CRR Zeros for `λ ≥ 1` -/

section AssociatedCRRZeroDensity

private lemma nat_le_of_strictMono_fin {n m : ℕ} (f : Fin n → Fin m) (hf : StrictMono f)
    (i : Fin n) : i.val ≤ (f i).val := by
  rcases i with ⟨v, hv⟩
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hv' : v < n := Nat.lt_of_succ_lt hv
    have hlt : f ⟨v, hv'⟩ < f ⟨v + 1, hv⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self v))
    have hle : v ≤ (f ⟨v, hv'⟩).val := ih hv'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

/-- For every $k \in \mathbb{N}$ and $\lambda \ge 1$, every nonempty open interval
$(a, b) \subseteq \mathbb{R}$ contains at least $M$ distinct zeros of
$\mathcal{P}_n^{(k)}(\lambda + i\eta; x)$ for a suitably large $n \ge 1$. -/
theorem exists_many_zeros_assocCrrPoly_in_Ioo (k : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (eta : ℝ)
    {a b : ℝ} (hab : a < b) (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ z : Fin M → ℝ, StrictMono z ∧
      ∀ m : Fin M, z m ∈ Set.Ioo a b ∧ (assocCrrPoly k lam eta n).eval (z m) = 0 := by
  induction k generalizing M with
  | zero =>
    exact exists_many_zeros_crrPoly_in_Ioo hlam eta hab M
  | succ k ih =>
    rcases M with _ | M₀
    · exact ⟨1, le_rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun m ↦ Fin.elim0 m⟩
    obtain ⟨n₀, _, z, hz_mono, hz_prop⟩ := ih (M₀ + 2)
    have hlam_pos : 0 < lam := by linarith
    have hex_idx : ∀ m : Fin (M₀ + 2),
        ∃ i : Fin n₀, assocCrrZero k lam eta n₀ i = z m := by
      intro m
      rw [← mem_roots_assocCrrPoly_iff_exists_assocCrrZero k hlam_pos eta,
        mem_roots (assocCrrPoly_ne_zero k hlam_pos eta n₀)]
      exact (hz_prop m).2
    choose idx hidx using hex_idx
    have hidx_mono : StrictMono idx := by
      intro m₁ m₂ hm
      have hlt : assocCrrZero k lam eta n₀ (idx m₁) < assocCrrZero k lam eta n₀ (idx m₂) := by
        rw [hidx m₁, hidx m₂]
        exact hz_mono hm
      exact (strictMono_assocCrrZero k hlam_pos eta n₀).lt_iff_lt.mp hlt
    have hn₀_ge : M₀ + 2 ≤ n₀ := by
      let lastM : Fin (M₀ + 2) := ⟨M₀ + 1, Nat.lt_succ_self (M₀ + 1)⟩
      have hle : M₀ + 1 ≤ (idx lastM).val := nat_le_of_strictMono_fin idx hidx_mono lastM
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hle (idx lastM).isLt)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₀ ≠ 0)
    have hn_pos : 1 ≤ n := by omega
    have hj_lt : ∀ m : Fin (M₀ + 1), (idx m.castSucc).val < n := by
      intro m
      have hlt : (idx m.castSucc).val < (idx m.succ).val :=
        hidx_mono m.castSucc_lt_succ
      have hisLt : (idx m.succ).val < n + 1 := (idx m.succ).isLt
      omega
    let j : Fin (M₀ + 1) → Fin n := fun m ↦ ⟨(idx m.castSucc).val, hj_lt m⟩
    let w : Fin (M₀ + 1) → ℝ := fun m ↦ assocCrrZero (k + 1) lam eta n (j m)
    have hw_between : ∀ m : Fin (M₀ + 1), z m.castSucc < w m ∧ w m < z m.succ := by
      intro m
      have hinter := assocCrrZero_shift_interlace k hlam_pos eta n (j m)
      have hcast_eq : (j m).castSucc = idx m.castSucc := Fin.ext rfl
      have hsucc_le : (j m).succ ≤ idx m.succ :=
        Fin.le_def.mpr (hidx_mono m.castSucc_lt_succ)
      refine ⟨?_, ?_⟩
      · rw [← hidx m.castSucc, ← hcast_eq]
        exact hinter.1
      · have hle_z : assocCrrZero k lam eta (n + 1) (j m).succ ≤ z m.succ := by
          rw [← hidx m.succ]
          exact (strictMono_assocCrrZero k hlam_pos eta (n + 1)).monotone hsucc_le
        exact lt_of_lt_of_le hinter.2 hle_z
    refine ⟨n, hn_pos, w, ?_, fun m ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro m₁ m₂ hm
      have hle : m₁.succ ≤ m₂.castSucc :=
        Fin.le_def.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact hm)
      exact ((hw_between m₁).2.trans_le (hz_mono.monotone hle)).trans (hw_between m₂).1
    · exact (hz_prop m.castSucc).1.1.trans (hw_between m).1
    · exact (hw_between m).2.trans (hz_prop m.succ).1.2
    · exact eval_assocCrrZero (k + 1) hlam_pos eta n (j m)

/-- **Density of $k$-th associated CRR zeros for $\lambda \ge 1$**: for all $k \in \mathbb{N}$,
$\lambda \ge 1$, and $\eta \in \mathbb{R}$, the zero set `assocCrrZeroSet k lam eta` is dense in
$\mathbb{R}$. -/
theorem dense_assocCrrZeroSet (k : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (eta : ℝ) :
    Dense (assocCrrZeroSet k lam eta) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨n, hn, z, _, hz⟩ :=
    exists_many_zeros_assocCrrPoly_in_Ioo k hlam eta (by linarith : x - ε < x + ε) 1
  refine ⟨z 0, ?_, ⟨n, hn, (hz 0).2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hz 0).1.1], by linarith [(hz 0).1.2]⟩

end AssociatedCRRZeroDensity

end Papers.arxiv_2212_02260

end
