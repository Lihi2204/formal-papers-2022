module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.DiscDerivBounds
import Papers.arxiv_2208_06934.SchwarzianIntegrability

/-!
# Section 2 Schwarzian Component Vanishing and Bounds (Lemmas 2.4–2.5)

This module formalizes the component vanishing and pointwise norm bounds on the unit polydisk
from Section 2 of Martin Chuaqui and Rodrigo Hernández, *Families of Homomorphic Mappings in the
Polydisk* (`arXiv:2208.06934`), proved in Lean under standard Lean axioms.

## Main declarations

* `pde_P_eq_zero_of_ne`, `one_sub_norm_sq_mul_norm_pde_P_le`, `schwarzianCoeff_eq_zero_of_ne`,
  `one_sub_norm_sq_mul_norm_schwarzianCoeff_le`: direct proof of `[CH1]` component vanishing
  `P^k_{ij} = 0` (`k ≠ i, j`) and weighted bound `(1 - ‖z i‖^2) ‖P^k_{ik}(z)‖ ≤ √2 α` for all
  dimensions `n : ℕ`.
* `norm_pdeQuad_apply_le`, `norm_pdeQuad_le`, `euclidNorm_pdeQuad_le`,
  `norm_schwarzianQuad_apply_le`, `norm_schwarzianQuad_le`, `euclidNorm_schwarzianQuad_le`:
  Lemma 2.4 bound `‖S^k_f(z)(v)‖ ≤ 3 n α / (1 - ‖z‖^2)` for all `n : ℕ`.
* `norm_pde_P0_diag_le`, `norm_pde_P0_offDiag_le`, `norm_pdeZeroQuad_le`,
  `norm_schwarzianZeroCoeff_diag_le`, `norm_schwarzianZeroCoeff_offDiag_le`,
  `norm_schwarzianZeroQuad_le`: equations `(2.9)`–`(2.10)` and Lemma 2.4
  for `2 ≤ n`.
* `pdeSliceMat`, `pdeSliceVec`, `c1Const`, `c2Const`, `euclidNorm_pdeSliceMat_mulVec_le`,
  `euclidNorm_pdeSliceMat_transpose_mulVec_le`, `euclidNorm_pdeSliceVec_le`,
  `euclidNorm_pdeSliceVec_le_of_small`, `c1Const_mul_add_c2Const_mul_sq_le`: Lemma 2.5 and
  comparison `(2.15)`.

## Source correspondence

* Section 2 (lines 285–443): Lemma 2.4 (`(2.7)`–`(2.10)`), Lemma 2.5 (`(2.11)`–`(2.14)`), and
  comparison `(2.15)`, together with the direct polydisk proof of the `[CH1]` component vanishing
  and bound cited in Lemma 2.4.

## Formalization Notes

* In Lemmas 2.4 and 2.5, the zero-th order coefficient bounds (`S^0_{ii}`, `S^0`, `B`, `c_1`,
  `c_2`, and `(2.15)`) require `2 ≤ n`, as `c_1(n)` and `c_2(n)` divide by `n - 1` and the
  `S^0` bound fails in dimension `n = 1`. Here `2 ≤ n` is stated explicitly on all zero-th order
  diagonal, quadratic, and `B` estimates, while `(2.7)` and `|A|` hold for all `n : ℕ`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2208_06934

/-! ### Private Polydisk and Bergman-Metric Helpers -/

private lemma one_sub_norm_sq_pos_of_mem_polydisk {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ polydisk n) (i : Fin n) : 0 < 1 - ‖z i‖ ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_polydisk_iff.mp hz i) two_ne_zero)

private lemma one_sub_pi_norm_sq_pos {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero)

private lemma one_sub_pi_norm_sq_le_coord {n : ℕ} {z : Fin n → ℂ} (i : Fin n) :
    1 - ‖z‖ ^ 2 ≤ 1 - ‖z i‖ ^ 2 := by
  have hle : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  nlinarith [norm_nonneg (z i)]

private lemma update_mem_polydisk {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k : Fin n)
    {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) : Function.update z k s ∈ polydisk n := by
  rw [mem_polydisk_iff]
  intro i
  by_cases hik : i = k
  · subst hik; simpa [Function.update_self, mem_ball_zero_iff] using hs
  · simpa [Function.update_of_ne hik] using mem_polydisk_iff.mp hz i

private lemma differentiable_update {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun s : ℂ ↦ Function.update z k s) := fun s ↦
  (hasFDerivAt_update z (i := k) s).differentiableAt

private lemma norm_apply_le_bergmanNorm_mul {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    (u : Fin n → ℂ) (k : Fin n) :
    Real.sqrt 2 * ‖u k‖ ≤ (1 - ‖z k‖ ^ 2) * bergmanNorm z u := by
  have hk_pos : 0 < 1 - ‖z k‖ ^ 2 := one_sub_norm_sq_pos_of_mem_polydisk hz k
  have hsingle : ‖u k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2 ≤
      ∑ i : Fin n, ‖u i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin n ↦ ‖u i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2)
      (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)
  have hterm : (2 * ‖u k‖ ^ 2) / (1 - ‖z k‖ ^ 2) ^ 2 ≤ bergmanNormSq z u := by
    rw [bergmanNormSq_def, ← mul_div_assoc']
    exact mul_le_mul_of_nonneg_left hsingle zero_le_two
  have hsq : (Real.sqrt 2 * ‖u k‖) ^ 2 ≤ ((1 - ‖z k‖ ^ 2) * bergmanNorm z u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, mul_pow, bergmanNorm_sq, mul_comm ((1 - ‖z k‖ ^ 2) ^ 2)]
    exact (div_le_iff₀ (sq_pos_of_pos hk_pos)).mp hterm
  have hnonneg : 0 ≤ (1 - ‖z k‖ ^ 2) * bergmanNorm z u :=
    mul_nonneg hk_pos.le (bergmanNorm_nonneg z u)
  exact (sq_le_sq₀ (by positivity) hnonneg).mp hsq

private lemma pde_P_diag_eq_zero_of_ne {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hhol : S.HolomorphicOn (polydisk n))
    (hbdd : BddAbove {pdeOpNormAt S z | z ∈ polydisk n}) (hle : pdeOpNorm S ≤ α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {k i : Fin n} (hki : k ≠ i) :
    S.P k i i z = 0 := by
  obtain ⟨_, hbound⟩ := (hasPDEBound_iff S α).mp ⟨hbdd, hle⟩
  let g : ℂ → ℂ := fun s ↦ S.P k i i (Function.update z k s)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (hhol.1 k i i).comp (differentiable_update z k).differentiableOn
      fun _ hs ↦ update_mem_polydisk hz k hs
  have hzi_pos : 0 < 1 - ‖z i‖ ^ 2 := one_sub_norm_sq_pos_of_mem_polydisk hz i
  let M : ℝ := Real.sqrt 2 * α / (1 - ‖z i‖ ^ 2) ^ 2
  have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ M * (1 - ‖s‖ ^ 2) := by
    intro s hs
    have hs_pos : 0 < 1 - ‖s‖ ^ 2 :=
      sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs) two_ne_zero)
    let w : Fin n → ℂ := Function.update z k s
    have hw : w ∈ polydisk n := update_mem_polydisk hz k hs
    let v : Fin n → ℂ := Pi.single i (1 : ℂ)
    have hq_k : pdeQuad S w v k = S.P k i i w := by
      rw [pdeQuad_apply_eq_sum]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [v, ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [v, hb])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [v]
    have hv_sq : bergmanNorm w v ^ 2 = 2 / (1 - ‖z i‖ ^ 2) ^ 2 := by
      rw [bergmanNorm_sq, bergmanNormSq_def]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [v, ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [v, w, Function.update_of_ne hki.symm, div_eq_mul_inv]
    have hstep := norm_apply_le_bergmanNorm_mul hw (pdeQuad S w v) k
    rw [hq_k, show w k = s by simp [w]] at hstep
    have hberg := hstep.trans (mul_le_mul_of_nonneg_left (hbound w hw v) hs_pos.le)
    rw [hv_sq] at hberg
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hdiv : ‖g s‖ ≤ ((1 - ‖s‖ ^ 2) * (α * (2 / (1 - ‖z i‖ ^ 2) ^ 2))) / Real.sqrt 2 := by
      rw [le_div_iff₀ hsqrt2]
      simpa [g, w, mul_comm] using hberg
    refine hdiv.trans_eq ?_
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    dsimp only [M]
    calc (1 - ‖s‖ ^ 2) * (α * (2 / (1 - ‖z i‖ ^ 2) ^ 2)) / Real.sqrt 2
        = (1 - ‖s‖ ^ 2) * (α * ((Real.sqrt 2 * Real.sqrt 2) / (1 - ‖z i‖ ^ 2) ^ 2)) /
            Real.sqrt 2 := by rw [← h2]
      _ = Real.sqrt 2 * α / (1 - ‖z i‖ ^ 2) ^ 2 * (1 - ‖s‖ ^ 2) := by
          field_simp [hsqrt2.ne', hzi_pos.ne']
  have hzk : z k ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz k
  have hzero := eq_zero_of_norm_le_mul_one_sub_norm_sq hg_diff hg_bd (z k) hzk
  simpa [g, Function.update_eq_self] using hzero

/-! ### Direct Proof of Component Vanishing and Bound -/

/-- Component vanishing for canonical holomorphic Schwarzian PDE systems: if `S`
is canonical, holomorphic, and has bounded PDE operator norm `≤ α` on `polydisk n`, then
`S.P k i j z = 0` whenever `k ≠ i` and `k ≠ j` (valid for all `n : ℕ`). -/
theorem pde_P_eq_zero_of_ne {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hcan : S.IsCanonical (polydisk n)) (hhol : S.HolomorphicOn (polydisk n))
    (hbdd : BddAbove {pdeOpNormAt S z | z ∈ polydisk n}) (hle : pdeOpNorm S ≤ α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {k i j : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    S.P k i j z = 0 := by
  by_cases hij : i = j
  · subst hij; exact pde_P_diag_eq_zero_of_ne hhol hbdd hle hz hki
  · obtain ⟨_, hbound⟩ := (hasPDEBound_iff S α).mp ⟨hbdd, hle⟩
    let g : ℂ → ℂ := fun s ↦ S.P k i j (Function.update z k s)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      (hhol.1 k i j).comp (differentiable_update z k).differentiableOn
        fun _ hs ↦ update_mem_polydisk hz k hs
    let v : Fin n → ℂ := Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)
    let M : ℝ := α * bergmanNorm z v ^ 2 / (2 * Real.sqrt 2)
    have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ M * (1 - ‖s‖ ^ 2) := by
      intro s hs
      have hs_pos : 0 < 1 - ‖s‖ ^ 2 :=
        sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs) two_ne_zero)
      let w : Fin n → ℂ := Function.update z k s
      have hw : w ∈ polydisk n := update_mem_polydisk hz k hs
      have hPii : S.P k i i w = 0 := pde_P_diag_eq_zero_of_ne hhol hbdd hle hw hki
      have hPjj : S.P k j j w = 0 := pde_P_diag_eq_zero_of_ne hhol hbdd hle hw hkj
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hq_k : pdeQuad S w v k = 2 * S.P k i j w := by
        rw [pdeQuad_apply_eq_sum]
        have hrow : ∀ a : Fin n, ∑ b : Fin n, v a * v b * S.P k a b w =
            v a * (v i * S.P k a i w + v j * S.P k a j w) := fun a ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have htail_b : ∑ b ∈ Finset.univ.erase i, v a * v b * S.P k a b w =
              v a * v j * S.P k a j w :=
            Finset.sum_eq_single j
              (fun b hb hbj ↦ by simp [v, Finset.ne_of_mem_erase hb, hbj])
              (fun h ↦ absurd hj_er h)
          rw [htail_b]; ring
        simp_rw [hrow]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have htail_a : ∑ a ∈ Finset.univ.erase i,
            v a * (v i * S.P k a i w + v j * S.P k a j w) =
            v j * (v i * S.P k j i w + v j * S.P k j j w) :=
          Finset.sum_eq_single j
            (fun a ha haj ↦ by simp [v, Finset.ne_of_mem_erase ha, haj])
            (fun h ↦ absurd hj_er h)
        rw [htail_a]
        have hvi : v i = 1 := by simp [v, hij]
        have hvj : v j = 1 := by simp [v, Ne.symm hij]
        rw [hvi, hvj, hPii, hPjj, hcan.2.1 w hw k j i]
        ring
      have hv_eq : bergmanNorm w v = bergmanNorm z v := by
        rw [bergmanNorm_def, bergmanNorm_def, bergmanNormSq_def, bergmanNormSq_def]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : m = k
        · subst hm; simp [v, hki, hkj]
        · simp [w, Function.update_of_ne hm]
      have hstep := norm_apply_le_bergmanNorm_mul hw (pdeQuad S w v) k
      rw [hq_k, norm_mul, Complex.norm_ofNat, show w k = s by simp [w]] at hstep
      have hberg := hstep.trans (mul_le_mul_of_nonneg_left (hbound w hw v) hs_pos.le)
      rw [hv_eq] at hberg
      have hden : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
      have hdiv : ‖g s‖ ≤ (1 - ‖s‖ ^ 2) * (α * bergmanNorm z v ^ 2) / (2 * Real.sqrt 2) := by
        rw [le_div_iff₀ hden]
        calc ‖g s‖ * (2 * Real.sqrt 2)
            = Real.sqrt 2 * (2 * ‖S.P k i j w‖) := by dsimp only [g, w]; ring
          _ ≤ (1 - ‖s‖ ^ 2) * (α * bergmanNorm z v ^ 2) := hberg
      exact hdiv.trans_eq (by dsimp only [M]; ring)
    have hzk : z k ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz k
    have hzero := eq_zero_of_norm_le_mul_one_sub_norm_sq hg_diff hg_bd (z k) hzk
    simpa [g, Function.update_eq_self] using hzero

/-- Weighted `S^k_{ik}` bound for canonical Schwarzian PDE systems: if `S` is
canonical and has bounded PDE operator norm `≤ α` on `polydisk n`, then
`(1 - ‖z i‖^2) * ‖S.P k i k z‖ ≤ √2 α` for all `z ∈ polydisk n` and `k, i : Fin n`
(valid for all `n : ℕ`). -/
theorem one_sub_norm_sq_mul_norm_pde_P_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hcan : S.IsCanonical (polydisk n))
    (hbdd : BddAbove {pdeOpNormAt S z | z ∈ polydisk n}) (hle : pdeOpNorm S ≤ α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k i : Fin n) :
    (1 - ‖z i‖ ^ 2) * ‖S.P k i k z‖ ≤ Real.sqrt 2 * α := by
  obtain ⟨_, hbound⟩ := (hasPDEBound_iff S α).mp ⟨hbdd, hle⟩
  have hzk_pos : 0 < 1 - ‖z k‖ ^ 2 := one_sub_norm_sq_pos_of_mem_polydisk hz k
  have hzi_pos : 0 < 1 - ‖z i‖ ^ 2 := one_sub_norm_sq_pos_of_mem_polydisk hz i
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  by_cases hik : i = k
  · subst hik
    let v : Fin n → ℂ := Pi.single i (1 : ℂ)
    have hq : pdeQuad S z v i = S.P i i i z := by
      rw [pdeQuad_apply_eq_sum]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [v, ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [v, hb])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [v]
    have hv_sq : bergmanNorm z v ^ 2 = 2 / (1 - ‖z i‖ ^ 2) ^ 2 := by
      rw [bergmanNorm_sq, bergmanNormSq_def]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [v, ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [v, div_eq_mul_inv]
    have hstep := norm_apply_le_bergmanNorm_mul hz (pdeQuad S z v) i
    rw [hq] at hstep
    have hberg := hstep.trans (mul_le_mul_of_nonneg_left (hbound z hz v) hzi_pos.le)
    rw [hv_sq] at hberg
    have hmul : Real.sqrt 2 * ((1 - ‖z i‖ ^ 2) * ‖S.P i i i z‖) ≤
        Real.sqrt 2 * (Real.sqrt 2 * α) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
      calc Real.sqrt 2 * ((1 - ‖z i‖ ^ 2) * ‖S.P i i i z‖)
          = (1 - ‖z i‖ ^ 2) * (Real.sqrt 2 * ‖S.P i i i z‖) := by ring
        _ ≤ (1 - ‖z i‖ ^ 2) * ((1 - ‖z i‖ ^ 2) * (α * (2 / (1 - ‖z i‖ ^ 2) ^ 2))) :=
            mul_le_mul_of_nonneg_left hberg hzi_pos.le
        _ = 2 * α := by field_simp [hzi_pos.ne']
        _ = Real.sqrt 2 * (Real.sqrt 2 * α) := by rw [← mul_assoc, h2]
    exact (mul_le_mul_iff_right₀ hsqrt2_pos).mp hmul
  · let ci : ℝ := (1 - ‖z i‖ ^ 2) / 2
    let ck : ℝ := (1 - ‖z k‖ ^ 2) / 2
    let vp : Fin n → ℂ := (ci : ℂ) • Pi.single i 1 + (ck : ℂ) • Pi.single k 1
    let vm : Fin n → ℂ := -(ci : ℂ) • Pi.single i 1 + (ck : ℂ) • Pi.single k 1
    have hk_er : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    have hvp_sq : bergmanNorm z vp ^ 2 = 1 := by
      rw [bergmanNorm_sq, bergmanNormSq_def]
      have hsum : ∑ m : Fin n, ‖vp m‖ ^ 2 / (1 - ‖z m‖ ^ 2) ^ 2 =
          ‖vp i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 + ‖vp k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        exact Finset.sum_eq_single k
          (fun m hm hmk ↦ by simp [vp, Finset.ne_of_mem_erase hm, hmk])
          (fun h ↦ absurd hk_er h)
      have hvi : ‖vp i‖ = ci := by
        rw [show vp i = (ci : ℂ) by simp [vp, hik], Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_pos (half_pos hzi_pos)
      have hvk : ‖vp k‖ = ck := by
        rw [show vp k = (ck : ℂ) by simp [vp, Ne.symm hik], Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_pos (half_pos hzk_pos)
      rw [hsum, hvi, hvk]
      dsimp only [ci, ck]
      field_simp [hzi_pos.ne', hzk_pos.ne']
      ring
    have hvm_sq : bergmanNorm z vm ^ 2 = 1 := by
      rw [bergmanNorm_sq, bergmanNormSq_def]
      have hsum : ∑ m : Fin n, ‖vm m‖ ^ 2 / (1 - ‖z m‖ ^ 2) ^ 2 =
          ‖vm i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 + ‖vm k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        exact Finset.sum_eq_single k
          (fun m hm hmk ↦ by simp [vm, Finset.ne_of_mem_erase hm, hmk])
          (fun h ↦ absurd hk_er h)
      have hvi : ‖vm i‖ = ci := by
        rw [show vm i = -(ci : ℂ) by simp [vm, hik], norm_neg, Complex.norm_real,
          Real.norm_eq_abs]
        exact abs_of_pos (half_pos hzi_pos)
      have hvk : ‖vm k‖ = ck := by
        rw [show vm k = (ck : ℂ) by simp [vm, Ne.symm hik], Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_pos (half_pos hzk_pos)
      rw [hsum, hvi, hvk]
      dsimp only [ci, ck]
      field_simp [hzi_pos.ne', hzk_pos.ne']
      ring
    have hexp : ∀ v : Fin n → ℂ, (∀ m, m ≠ i → m ≠ k → v m = 0) →
        pdeQuad S z v k =
          v i ^ 2 * S.P k i i z + 2 * v i * v k * S.P k i k z + v k ^ 2 * S.P k k k z := by
      intro v hv
      rw [pdeQuad_apply_eq_sum]
      have hrow : ∀ a : Fin n, ∑ b : Fin n, v a * v b * S.P k a b z =
          v a * (v i * S.P k a i z + v k * S.P k a k z) := fun a ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have htb : ∑ b ∈ Finset.univ.erase i, v a * v b * S.P k a b z =
            v a * v k * S.P k a k z :=
          Finset.sum_eq_single k
            (fun b hb hbk ↦ by simp [hv b (Finset.ne_of_mem_erase hb) hbk])
            (fun h ↦ absurd hk_er h)
        rw [htb]; ring
      simp_rw [hrow]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have htail : ∑ a ∈ Finset.univ.erase i, v a * (v i * S.P k a i z + v k * S.P k a k z) =
          v k * (v i * S.P k k i z + v k * S.P k k k z) :=
        Finset.sum_eq_single k
          (fun a ha hak ↦ by simp [hv a (Finset.ne_of_mem_erase ha) hak])
          (fun h ↦ absurd hk_er h)
      rw [htail, hcan.2.1 z hz k k i]
      ring
    have hvp_supp : ∀ m, m ≠ i → m ≠ k → vp m = 0 := fun m hmi hmk ↦ by simp [vp, hmi, hmk]
    have hvm_supp : ∀ m, m ≠ i → m ≠ k → vm m = 0 := fun m hmi hmk ↦ by simp [vm, hmi, hmk]
    have hvp_i : vp i = (ci : ℂ) := by simp [vp, hik]
    have hvp_k : vp k = (ck : ℂ) := by simp [vp, Ne.symm hik]
    have hvm_i : vm i = -(ci : ℂ) := by simp [vm, hik]
    have hvm_k : vm k = (ck : ℂ) := by simp [vm, Ne.symm hik]
    have hsub : pdeQuad S z vp k - pdeQuad S z vm k =
        (4 : ℂ) * (ci : ℂ) * (ck : ℂ) * S.P k i k z := by
      rw [hexp vp hvp_supp, hexp vm hvm_supp, hvp_i, hvp_k, hvm_i, hvm_k]
      ring
    have hnp : ‖pdeQuad S z vp k‖ ≤ (1 - ‖z k‖ ^ 2) * α / Real.sqrt 2 := by
      have h1 := (norm_apply_le_bergmanNorm_mul hz (pdeQuad S z vp) k).trans
        (mul_le_mul_of_nonneg_left (hbound z hz vp) hzk_pos.le)
      rw [hvp_sq, mul_one] at h1
      exact (le_div_iff₀ hsqrt2_pos).mpr (by simpa [mul_comm] using h1)
    have hnm : ‖pdeQuad S z vm k‖ ≤ (1 - ‖z k‖ ^ 2) * α / Real.sqrt 2 := by
      have h1 := (norm_apply_le_bergmanNorm_mul hz (pdeQuad S z vm) k).trans
        (mul_le_mul_of_nonneg_left (hbound z hz vm) hzk_pos.le)
      rw [hvm_sq, mul_one] at h1
      exact (le_div_iff₀ hsqrt2_pos).mpr (by simpa [mul_comm] using h1)
    have hdiff_bd : ‖(4 : ℂ) * (ci : ℂ) * (ck : ℂ) * S.P k i k z‖ ≤
        Real.sqrt 2 * (1 - ‖z k‖ ^ 2) * α := by
      have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
      calc ‖(4 : ℂ) * (ci : ℂ) * (ck : ℂ) * S.P k i k z‖
          = ‖pdeQuad S z vp k - pdeQuad S z vm k‖ := by rw [hsub]
        _ ≤ ‖pdeQuad S z vp k‖ + ‖pdeQuad S z vm k‖ := norm_sub_le _ _
        _ ≤ (1 - ‖z k‖ ^ 2) * α / Real.sqrt 2 + (1 - ‖z k‖ ^ 2) * α / Real.sqrt 2 :=
            add_le_add hnp hnm
        _ = Real.sqrt 2 * (1 - ‖z k‖ ^ 2) * α := by
            calc (1 - ‖z k‖ ^ 2) * α / Real.sqrt 2 + (1 - ‖z k‖ ^ 2) * α / Real.sqrt 2
                = (Real.sqrt 2 * Real.sqrt 2) * ((1 - ‖z k‖ ^ 2) * α) / Real.sqrt 2 := by
                  rw [← h2]; ring
              _ = Real.sqrt 2 * (1 - ‖z k‖ ^ 2) * α := by field_simp [hsqrt2_pos.ne']
    have hnorm_lhs : ‖(4 : ℂ) * (ci : ℂ) * (ck : ℂ) * S.P k i k z‖ =
        (1 - ‖z k‖ ^ 2) * ((1 - ‖z i‖ ^ 2) * ‖S.P k i k z‖) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (half_pos hzi_pos),
        abs_of_pos (half_pos hzk_pos)]
      ring
    rw [hnorm_lhs] at hdiff_bd
    exact (mul_le_mul_iff_right₀ hzk_pos).mp (by linarith)

private lemma polydiskPDEBounded_unpack {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) :
    S.IsCompletelyIntegrableCanonical (polydisk n) ∧
      BddAbove {pdeOpNormAt S z | z ∈ polydisk n} ∧ pdeOpNorm S ≤ α := by
  rw [polydiskPDEBounded_def] at hS
  exact hS

/-- Component vanishing `S.P k i j z = 0` (`k ≠ i, j`) for any `polydiskPDEBounded S α` system. -/
lemma polydiskPDEBounded.P_eq_zero_of_ne {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n) {k i j : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) : S.P k i j z = 0 := by
  have h := polydiskPDEBounded_unpack hS
  exact pde_P_eq_zero_of_ne h.1.1 h.1.2.1 h.2.1 h.2.2 hz hki hkj

/-- Weighted component bound `(1 - ‖z i‖^2) * ‖S.P k i k z‖ ≤ √2 α` for any
`polydiskPDEBounded S α` system. -/
lemma polydiskPDEBounded.one_sub_norm_sq_mul_norm_P_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k i : Fin n) :
    (1 - ‖z i‖ ^ 2) * ‖S.P k i k z‖ ≤ Real.sqrt 2 * α := by
  have h := polydiskPDEBounded_unpack hS
  exact one_sub_norm_sq_mul_norm_pde_P_le h.1.1 h.2.1 h.2.2 hz k i

private lemma polydiskPDEBounded.nonneg {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) : 0 ≤ α :=
  (hasPDEBound_iff S α).mp (polydiskPDEBounded_unpack hS).2 |>.1

private lemma polydiskPDEBounded.norm_P_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k i : Fin n) :
    ‖S.P k i k z‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have h1 := hS.one_sub_norm_sq_mul_norm_P_le hz k i
  have h2 : (1 - ‖z‖ ^ 2) * ‖S.P k i k z‖ ≤ (1 - ‖z i‖ ^ 2) * ‖S.P k i k z‖ :=
    mul_le_mul_of_nonneg_right (one_sub_pi_norm_sq_le_coord i) (norm_nonneg _)
  exact (le_div_iff₀ hden_pos).mpr ((h2.trans h1).trans_eq' (mul_comm _ _))

/-- Component vanishing `S^k_{ij} f(z) = 0` (`k ≠ i, j`) for any locally biholomorphic map `f`
with bounded Schwarzian operator norm on `polydisk n` (valid for all `n : ℕ`). -/
theorem schwarzianCoeff_eq_zero_of_ne {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {k i j : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    schwarzianCoeff f k i j z = 0 := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [schwarzianSystem_P] using hS.P_eq_zero_of_ne hz hki hkj

/-- Weighted component bound `(1 - ‖z i‖^2) * ‖S^k_{ik} f(z)‖ ≤ √2 α` for any locally
biholomorphic map `f` with bounded Schwarzian operator norm on `polydisk n` (valid for
all `n : ℕ`). -/
theorem one_sub_norm_sq_mul_norm_schwarzianCoeff_le {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k i : Fin n) :
    (1 - ‖z i‖ ^ 2) * ‖schwarzianCoeff f k i k z‖ ≤ Real.sqrt 2 * α := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [schwarzianSystem_P] using hS.one_sub_norm_sq_mul_norm_P_le hz k i

/-! ### Quadratic and Zeroth-Order Coefficient Bounds -/

private lemma pdeQuad_eq_coord_sum {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    (v : Fin n → ℂ) (k : Fin n) :
    pdeQuad S z v k =
      v k * (2 * ∑ i : Fin n, S.P k i k z * v i - S.P k k k z * v k) := by
  have hcan := (polydiskPDEBounded_unpack hS).1.1
  rw [pdeQuad_apply_eq_sum]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, v i * v j * S.P k i j z =
      if i = k then v k * ∑ j : Fin n, S.P k j k z * v j else v i * v k * S.P k i k z := by
    intro i
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcan.2.1 z hz k k j]; ring
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [hS.P_eq_zero_of_ne hz (Ne.symm hik) (Ne.symm hjk), mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [hik]
  simp_rw [hrow]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have her : ∑ i ∈ Finset.univ.erase k,
      (if i = k then v k * ∑ j : Fin n, S.P k j k z * v j else v i * v k * S.P k i k z) =
      v k * ∑ i ∈ Finset.univ.erase k, S.P k i k z * v i := by
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]; ring
  rw [her]
  have hsplit : ∑ i : Fin n, S.P k i k z * v i =
      S.P k k k z * v k + ∑ i ∈ Finset.univ.erase k, S.P k i k z * v i :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ S.P k i k z * v i) (Finset.mem_univ k)).symm
  rw [hsplit]; ring

/-- Componentwise bound on `pdeQuad S z v k` for `polydiskPDEBounded S α` when `‖v‖ ≤ 1`,
valid for all `n : ℕ`. -/
theorem norm_pdeQuad_apply_le_of_norm_le_one {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ ≤ 1)
    (k : Fin n) :
    ‖pdeQuad S z v k‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
  have hn1 : 1 ≤ n := Fin.pos k
  have hα : 0 ≤ α := hS.nonneg
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have hvk : ‖v k‖ ≤ 1 := (norm_le_pi_norm v k).trans hv
  have hsum : ‖2 * ∑ i : Fin n, S.P k i k z * v i - S.P k k k z * v k‖ ≤
      Real.sqrt 2 * (2 * (n : ℝ) - 1) * α / (1 - ‖z‖ ^ 2) := by
    have hsplit : 2 * ∑ i : Fin n, S.P k i k z * v i - S.P k k k z * v k =
        S.P k k k z * v k + 2 * ∑ i ∈ Finset.univ.erase k, S.P k i k z * v i := by
      have hs := (Finset.add_sum_erase Finset.univ (fun i ↦ S.P k i k z * v i)
        (Finset.mem_univ k)).symm
      rw [hs]; ring
    rw [hsplit]
    have hterm : ∀ i : Fin n, ‖S.P k i k z * v i‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := fun i ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm v i).trans hv)).trans
        (hS.norm_P_le hz k i)
    have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.cast_sub hn1,
        Nat.cast_one]
    have htail_le : ‖2 * ∑ i ∈ Finset.univ.erase k, S.P k i k z * v i‖ ≤
        2 * ∑ i ∈ Finset.univ.erase k, ‖S.P k i k z * v i‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two
    calc ‖S.P k k k z * v k + 2 * ∑ i ∈ Finset.univ.erase k, S.P k i k z * v i‖
        ≤ ‖S.P k k k z * v k‖ + ‖2 * ∑ i ∈ Finset.univ.erase k, S.P k i k z * v i‖ :=
          norm_add_le _ _
      _ ≤ ‖S.P k k k z * v k‖ + 2 * ∑ i ∈ Finset.univ.erase k, ‖S.P k i k z * v i‖ :=
          add_le_add le_rfl htail_le
      _ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) +
            2 * ∑ _i ∈ Finset.univ.erase k, (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) :=
          add_le_add (hterm k) (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le_two)
      _ = Real.sqrt 2 * (2 * (n : ℝ) - 1) * α / (1 - ‖z‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hconst_le : Real.sqrt 2 * (2 * (n : ℝ) - 1) ≤ 3 * (n : ℝ) := by
    calc Real.sqrt 2 * (2 * (n : ℝ) - 1)
        ≤ (3 / 2) * (2 * (n : ℝ) - 1) := mul_le_mul_of_nonneg_right hsqrt2_le (by linarith)
      _ ≤ 3 * (n : ℝ) := by linarith
  calc ‖pdeQuad S z v k‖
      = ‖v k‖ * ‖2 * ∑ i : Fin n, S.P k i k z * v i - S.P k k k z * v k‖ := by
        rw [pdeQuad_eq_coord_sum hS hz v k, norm_mul]
    _ ≤ 1 * (Real.sqrt 2 * (2 * (n : ℝ) - 1) * α / (1 - ‖z‖ ^ 2)) :=
        mul_le_mul hvk hsum (norm_nonneg _) zero_le_one
    _ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
        rw [one_mul]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        exact mul_le_mul_of_nonneg_right hconst_le hα

/-- Componentwise bound on `pdeQuad S z v k` for `polydiskPDEBounded S α` when `‖v‖ = 1`,
valid for all `n : ℕ`. -/
theorem norm_pdeQuad_apply_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1)
    (k : Fin n) :
    ‖pdeQuad S z v k‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) :=
  norm_pdeQuad_apply_le_of_norm_le_one hS hz hv.le k

/-- Sup-norm bound on `pdeQuad S z v` for `polydiskPDEBounded S α` when `‖v‖ ≤ 1`,
valid for all `n : ℕ`. -/
theorem norm_pdeQuad_le_of_norm_le_one {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ ≤ 1) :
    ‖pdeQuad S z v‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
  have hα : 0 ≤ α := hS.nonneg
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  exact norm_pdeQuad_apply_le_of_norm_le_one hS hz hv k

/-- Sup-norm bound on `pdeQuad S z v` for `polydiskPDEBounded S α` when `‖v‖ = 1`,
valid for all `n : ℕ`. -/
theorem norm_pdeQuad_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    ‖pdeQuad S z v‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) :=
  norm_pdeQuad_le_of_norm_le_one hS hz hv.le

/-- Euclidean-norm bound on `pdeQuad S z v` for `polydiskPDEBounded S α` when `‖v‖ ≤ 1`, valid for
all `n : ℕ`. -/
theorem euclidNorm_pdeQuad_le_of_norm_le_one {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ ≤ 1) :
    euclidNorm (pdeQuad S z v) ≤ 3 * (n : ℝ) * Real.sqrt n * α / (1 - ‖z‖ ^ 2) := by
  calc euclidNorm (pdeQuad S z v)
      ≤ Real.sqrt n * ‖pdeQuad S z v‖ := euclidNorm_le_sqrt_mul_norm _
    _ ≤ Real.sqrt n * (3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_pdeQuad_le_of_norm_le_one hS hz hv) (Real.sqrt_nonneg _)
    _ = 3 * (n : ℝ) * Real.sqrt n * α / (1 - ‖z‖ ^ 2) := by ring

/-- Euclidean-norm bound on `pdeQuad S z v` for `polydiskPDEBounded S α` when `‖v‖ = 1`, valid for
all `n : ℕ`. -/
theorem euclidNorm_pdeQuad_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    euclidNorm (pdeQuad S z v) ≤ 3 * (n : ℝ) * Real.sqrt n * α / (1 - ‖z‖ ^ 2) :=
  euclidNorm_pdeQuad_le_of_norm_le_one hS hz hv.le

private lemma polydiskFamily_hasBounded {n : ℕ} {α : ℝ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : f ∈ polydiskFamily n α) :
    IsLocallyBiholomorphicOn f (polydisk n) ∧ HasBoundedSchwarzian f α := by
  rw [mem_polydiskFamily_iff] at hf
  rw [hasBoundedSchwarzian_def]
  exact ⟨hf.1, hf.2.2.2.1, hf.2.2.2.2⟩

/-- Componentwise Schwarzian quadratic bound for locally biholomorphic maps with bounded
Schwarzian operator norm when `‖v‖ = 1` (valid for all `n : ℕ`). -/
theorem norm_schwarzianQuad_apply_le_of_hasBoundedSchwarzian {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) (k : Fin n) :
    ‖schwarzianQuad f z v k‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [pdeQuad_schwarzianSystem] using norm_pdeQuad_apply_le hS hz hv k

/-- Sup-norm Schwarzian quadratic bound for locally biholomorphic maps with bounded Schwarzian
operator norm when `‖v‖ = 1` (valid for all `n : ℕ`). -/
theorem norm_schwarzianQuad_le_of_hasBoundedSchwarzian {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    ‖schwarzianQuad f z v‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [pdeQuad_schwarzianSystem] using norm_pdeQuad_le hS hz hv

/-- Euclidean-norm Schwarzian quadratic bound for locally biholomorphic maps with bounded
Schwarzian operator norm when `‖v‖ = 1` (valid for all `n : ℕ`). -/
theorem euclidNorm_schwarzianQuad_le_of_hasBoundedSchwarzian {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    euclidNorm (schwarzianQuad f z v) ≤ 3 * (n : ℝ) * Real.sqrt n * α / (1 - ‖z‖ ^ 2) := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [pdeQuad_schwarzianSystem] using euclidNorm_pdeQuad_le hS hz hv

/-- Componentwise bound on `schwarzianQuad f z v k` for `f ∈ polydiskFamily n α`, `z ∈ polydisk n`,
and `‖v‖ = 1` (valid for all `n : ℕ`). -/
theorem norm_schwarzianQuad_apply_le {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : f ∈ polydiskFamily n α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1)
    (k : Fin n) :
    ‖schwarzianQuad f z v k‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
  obtain ⟨hbih, hbd⟩ := polydiskFamily_hasBounded hf
  exact norm_schwarzianQuad_apply_le_of_hasBoundedSchwarzian hbih hbd hz hv k

/-- Sup-norm bound on `schwarzianQuad f z v` for `f ∈ polydiskFamily n α`, `z ∈ polydisk n`, and
`‖v‖ = 1` (valid for all `n : ℕ`). -/
theorem norm_schwarzianQuad_le {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : f ∈ polydiskFamily n α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    ‖schwarzianQuad f z v‖ ≤ 3 * (n : ℝ) * α / (1 - ‖z‖ ^ 2) := by
  obtain ⟨hbih, hbd⟩ := polydiskFamily_hasBounded hf
  exact norm_schwarzianQuad_le_of_hasBoundedSchwarzian hbih hbd hz hv

/-- Euclidean-norm bound on `schwarzianQuad f z v` for `f ∈ polydiskFamily n α`, `z ∈ polydisk n`,
and `‖v‖ = 1` (valid for all `n : ℕ`). -/
theorem euclidNorm_schwarzianQuad_le {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : f ∈ polydiskFamily n α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    euclidNorm (schwarzianQuad f z v) ≤ 3 * (n : ℝ) * Real.sqrt n * α / (1 - ‖z‖ ^ 2) := by
  obtain ⟨hbih, hbd⟩ := polydiskFamily_hasBounded hf
  exact euclidNorm_schwarzianQuad_le_of_hasBoundedSchwarzian hbih hbd hz hv

/-- Diagonal zeroth-order bound on `S.P0 i i z` for `polydiskPDEBounded S α` when `2 ≤ n`. -/
theorem norm_pde_P0_diag_le {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n) (i : Fin n) :
    ‖S.P0 i i z‖ ≤
      (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) := by
  have hS' := polydiskPDEBounded_unpack hS
  have hα : 0 ≤ α := hS.nonneg
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical hn (isOpen_polydisk n)
    (convex_polydisk n).isPreconnected hS'.1 hz i i
  have hsum_d : ∑ r : Fin n, cPartial r (S.P r i i) z = cPartial i (S.P i i i) z := by
    refine Finset.sum_eq_single i (fun r _ hri ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hev : S.P r i i =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_polydisk n).mem_nhds hz] with w hw
      exact hS.P_eq_zero_of_ne hw hri hri
    rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply]
  have hsum_q : ∑ r : Fin n, ∑ k : Fin n, S.P k r i z * S.P r i k z =
      ∑ k : Fin n, S.P k i k z * S.P k i k z := by
    have hinner : ∀ r : Fin n, ∑ k : Fin n, S.P k r i z * S.P r i k z =
        S.P r i r z * S.P r i r z := fun r ↦ by
      rw [Finset.sum_eq_single r]
      · rw [hS'.1.1.2.1 z hz r r i]
      · intro k _ hkr
        by_cases hki : k = i
        · have hri : r ≠ i := by rw [← hki]; exact hkr.symm
          rw [hki, hS.P_eq_zero_of_ne hz hri hri, mul_zero]
        · rw [hS.P_eq_zero_of_ne hz hkr hki, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hinner]
  rw [hsum_d, hsum_q] at hP0
  have hd_bd : ‖cPartial i (S.P i i i) z‖ ≤ 4 * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by
    let g : ℂ → ℂ := fun s ↦ S.P i i i (Function.update z i s)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      (hS'.1.2.1.1 i i i).comp (differentiable_update z i).differentiableOn
        fun _ hs ↦ update_mem_polydisk hz i hs
    have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ Real.sqrt 2 * α / (1 - ‖s‖ ^ 2) := by
      intro s hs
      let w : Fin n → ℂ := Function.update z i s
      have hw : w ∈ polydisk n := update_mem_polydisk hz i hs
      have hs_pos : 0 < 1 - ‖s‖ ^ 2 :=
        sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs) two_ne_zero)
      have h1 := hS.one_sub_norm_sq_mul_norm_P_le hw i i
      rw [show w i = s by simp [w]] at h1
      exact (le_div_iff₀ hs_pos).mpr (by simpa [g, w, mul_comm] using h1)
    have hzi_ball : z i ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz i
    have hderiv := disc_deriv_le_of_one_sub_sq_inv hg_diff hg_bd hzi_ball
    have hc_eq : cPartial i (S.P i i i) z = deriv g (z i) :=
      cPartial_eq_deriv_update
        ((hS'.1.2.1.1 i i i).differentiableAt ((isOpen_polydisk n).mem_nhds hz)) i
    rw [← hc_eq] at hderiv
    refine hderiv.trans ?_
    rw [← mul_assoc]
    refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos) ?_
    exact pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord i) 2
  have hq_bd : ‖∑ k : Fin n, S.P k i k z * S.P k i k z‖ ≤
      2 * (n : ℝ) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
    have hterm : ∀ k : Fin n, ‖S.P k i k z * S.P k i k z‖ ≤ 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
      intro k
      rw [norm_mul, ← sq]
      calc ‖S.P k i k z‖ ^ 2
          ≤ (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hS.norm_P_le hz k i) 2
        _ = 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    calc ‖∑ k : Fin n, S.P k i k z * S.P k i k z‖
        ≤ ∑ k : Fin n, ‖S.P k i k z * S.P k i k z‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * (n : ℝ) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hnc_norm : ‖((n : ℂ) - 1)‖ = (n : ℝ) - 1 := by
    have heq : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
  rw [hP0]
  calc ‖-(1 / ((n : ℂ) - 1)) * cPartial i (S.P i i i) z +
          1 / ((n : ℂ) - 1) * ∑ k : Fin n, S.P k i k z * S.P k i k z‖
      ≤ ‖-(1 / ((n : ℂ) - 1)) * cPartial i (S.P i i i) z‖ +
          ‖1 / ((n : ℂ) - 1) * ∑ k : Fin n, S.P k i k z * S.P k i k z‖ := norm_add_le _ _
    _ = ((n : ℝ) - 1)⁻¹ * ‖cPartial i (S.P i i i) z‖ +
          ((n : ℝ) - 1)⁻¹ * ‖∑ k : Fin n, S.P k i k z * S.P k i k z‖ := by
        simp only [one_div, norm_mul, norm_neg, norm_inv, hnc_norm]
    _ ≤ ((n : ℝ) - 1)⁻¹ * (4 * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2) +
          ((n : ℝ) - 1)⁻¹ * (2 * (n : ℝ) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hd_bd (inv_nonneg.mpr hn1_pos.le))
          (mul_le_mul_of_nonneg_left hq_bd (inv_nonneg.mpr hn1_pos.le))
    _ = (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) := by
        field_simp [hn1_pos.ne', hden_pos.ne']

/-- Off-diagonal zeroth-order bound on `S.P0 i j z` (`i ≠ j`) for `polydiskPDEBounded S α`. -/
theorem norm_pde_P0_offDiag_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    {i j : Fin n} (hij : i ≠ j) :
    ‖S.P0 i j z‖ ≤ (2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hS' := polydiskPDEBounded_unpack hS
  have hα : 0 ≤ α := hS.nonneg
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have hzi_pos : 0 < 1 - ‖z i‖ ^ 2 := one_sub_norm_sq_pos_of_mem_polydisk hz i
  have hzj_pos : 0 < 1 - ‖z j‖ ^ 2 := one_sub_norm_sq_pos_of_mem_polydisk hz j
  have hP0 := SchwarzianPDE.P0_eq_of_ne_of_isCompletelyIntegrableCanonical (isOpen_polydisk n)
    (convex_polydisk n).isPreconnected hS'.1 hz hij
  have hsum1 : ∑ k : Fin n, S.P k i i z * S.P i k j z = S.P i i i z * S.P i i j z :=
    Finset.sum_eq_single i (fun k _ hki ↦ by rw [hS.P_eq_zero_of_ne hz hki hki, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsum2 : ∑ k : Fin n, S.P k i j z * S.P i k i z =
      S.P i i j z * S.P i i i z + S.P j i j z * S.P i j i z := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.sum_eq_single j
      (fun k hk hkj ↦ by
        rw [hS.P_eq_zero_of_ne hz (Finset.ne_of_mem_erase hk) hkj, zero_mul])
      (fun h ↦ absurd hj_er h)
  rw [hsum1, hsum2] at hP0
  have hP0' : S.P0 i j z =
      cPartial j (S.P i i i) z - cPartial i (S.P i i j) z - S.P j i j z * S.P i j i z := by
    rw [hP0]; ring
  have hd1_bd : ‖cPartial j (S.P i i i) z‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by
    let g : ℂ → ℂ := fun s ↦ S.P i i i (Function.update z j s)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      (hS'.1.2.1.1 i i i).comp (differentiable_update z j).differentiableOn
        fun _ hs ↦ update_mem_polydisk hz j hs
    let C : ℝ := Real.sqrt 2 * α / (1 - ‖z i‖ ^ 2)
    have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ C := by
      intro s hs
      let w : Fin n → ℂ := Function.update z j s
      have hw : w ∈ polydisk n := update_mem_polydisk hz j hs
      have h1 := hS.one_sub_norm_sq_mul_norm_P_le hw i i
      rw [show w i = z i by simp [w, Function.update_of_ne hij]] at h1
      exact (le_div_iff₀ hzi_pos).mpr (by simpa [g, w, mul_comm] using h1)
    have hzj_ball : z j ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz j
    have hderiv := disc_deriv_le_of_norm_le hg_diff hg_bd hzj_ball
    have hc_eq : cPartial j (S.P i i i) z = deriv g (z j) :=
      cPartial_eq_deriv_update
        ((hS'.1.2.1.1 i i i).differentiableAt ((isOpen_polydisk n).mem_nhds hz)) j
    rw [← hc_eq] at hderiv
    calc ‖cPartial j (S.P i i i) z‖
        ≤ Real.sqrt 2 * α / ((1 - ‖z i‖ ^ 2) * (1 - ‖z j‖ ^ 2)) := by
          simpa [C, div_div] using hderiv
      _ ≤ Real.sqrt 2 * α / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hden_pos hden_pos)
            (mul_le_mul (one_sub_pi_norm_sq_le_coord i) (one_sub_pi_norm_sq_le_coord j)
              hden_pos.le hzi_pos.le)
      _ = Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by ring
  have hd2_bd : ‖cPartial i (S.P i i j) z‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by
    let g : ℂ → ℂ := fun s ↦ S.P i i j (Function.update z i s)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      (hS'.1.2.1.1 i i j).comp (differentiable_update z i).differentiableOn
        fun _ hs ↦ update_mem_polydisk hz i hs
    let C : ℝ := Real.sqrt 2 * α / (1 - ‖z j‖ ^ 2)
    have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ C := by
      intro s hs
      let w : Fin n → ℂ := Function.update z i s
      have hw : w ∈ polydisk n := update_mem_polydisk hz i hs
      have h1 := hS.one_sub_norm_sq_mul_norm_P_le hw i j
      rw [hS'.1.1.2.1 w hw i j i, show w j = z j by simp [w, Function.update_of_ne hij.symm]] at h1
      exact (le_div_iff₀ hzj_pos).mpr (by simpa [g, w, mul_comm] using h1)
    have hzi_ball : z i ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz i
    have hderiv := disc_deriv_le_of_norm_le hg_diff hg_bd hzi_ball
    have hc_eq : cPartial i (S.P i i j) z = deriv g (z i) :=
      cPartial_eq_deriv_update
        ((hS'.1.2.1.1 i i j).differentiableAt ((isOpen_polydisk n).mem_nhds hz)) i
    rw [← hc_eq] at hderiv
    calc ‖cPartial i (S.P i i j) z‖
        ≤ Real.sqrt 2 * α / ((1 - ‖z j‖ ^ 2) * (1 - ‖z i‖ ^ 2)) := by
          simpa [C, div_div] using hderiv
      _ ≤ Real.sqrt 2 * α / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hden_pos hden_pos)
            (mul_le_mul (one_sub_pi_norm_sq_le_coord j) (one_sub_pi_norm_sq_le_coord i)
              hden_pos.le hzj_pos.le)
      _ = Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by ring
  have hprod_bd : ‖S.P j i j z * S.P i j i z‖ ≤ 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
    rw [norm_mul]
    calc ‖S.P j i j z‖ * ‖S.P i j i z‖
        ≤ (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) * (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul (hS.norm_P_le hz j i) (hS.norm_P_le hz i j) (norm_nonneg _) (by positivity)
      _ = 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
          rw [← sq, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  rw [hP0']
  calc ‖cPartial j (S.P i i i) z - cPartial i (S.P i i j) z - S.P j i j z * S.P i j i z‖
      ≤ ‖cPartial j (S.P i i i) z - cPartial i (S.P i i j) z‖ +
          ‖S.P j i j z * S.P i j i z‖ := norm_sub_le _ _
    _ ≤ (‖cPartial j (S.P i i i) z‖ + ‖cPartial i (S.P i i j) z‖) +
          ‖S.P j i j z * S.P i j i z‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 + Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2) +
          2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := add_le_add (add_le_add hd1_bd hd2_bd) hprod_bd
    _ = (2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by ring

private lemma pde_P0_row_sum_le {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z : Fin n → ℂ} (hz : z ∈ polydisk n) (i : Fin n) :
    ∑ j : Fin n, ‖S.P0 i j z‖ ≤
      (2 / ((n : ℝ) - 1)) *
        (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α + ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) /
          (1 - ‖z‖ ^ 2) ^ 2 := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖S.P0 i j z‖) (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖S.P0 i j z‖ ≤
      ((n : ℝ) - 1) * ((2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2) := by
    calc ∑ j ∈ Finset.univ.erase i, ‖S.P0 i j z‖
        ≤ ∑ _j ∈ Finset.univ.erase i, (2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦
            norm_pde_P0_offDiag_le hS hz (Finset.ne_of_mem_erase hj).symm
      _ = ((n : ℝ) - 1) * ((2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  calc ‖S.P0 i i z‖ + ∑ j ∈ Finset.univ.erase i, ‖S.P0 i j z‖
      ≤ (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) +
          ((n : ℝ) - 1) * ((2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2) :=
        add_le_add (norm_pde_P0_diag_le hn hS hz i) hoff
    _ = (2 / ((n : ℝ) - 1)) *
          (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α + ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) /
            (1 - ‖z‖ ^ 2) ^ 2 := by
        field_simp [hn1_pos.ne', hden_pos.ne']
        ring

/-- Bound on the zeroth-order quadratic form for `polydiskPDEBounded S α` when `2 ≤ n` and
`‖v‖ ≤ 1`. -/
theorem norm_pdeZeroQuad_le_of_norm_le_one {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ ≤ 1) :
    ‖v ⬝ᵥ (Matrix.of (fun i j ↦ S.P0 i j z) *ᵥ v)‖ ≤
      (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hα : 0 ≤ α := hS.nonneg
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hexp : v ⬝ᵥ (Matrix.of (fun i j ↦ S.P0 i j z) *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * S.P0 i j z := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.of_apply]; ring
  have hquad_le : ‖v ⬝ᵥ (Matrix.of (fun i j ↦ S.P0 i j z) *ᵥ v)‖ ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖S.P0 i j z‖ := by
    rw [hexp]
    calc ‖∑ i : Fin n, ∑ j : Fin n, v i * v j * S.P0 i j z‖
        ≤ ∑ i : Fin n, ‖∑ j : Fin n, v i * v j * S.P0 i j z‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖v i * v j * S.P0 i j z‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖S.P0 i j z‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul]
          have hvi : ‖v i‖ ≤ 1 := (norm_le_pi_norm v i).trans hv
          have hvj : ‖v j‖ ≤ 1 := (norm_le_pi_norm v j).trans hv
          have hvij : ‖v i‖ * ‖v j‖ ≤ 1 :=
            (mul_le_mul hvi hvj (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          exact mul_le_of_le_one_left (norm_nonneg _) hvij
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, ‖S.P0 i j z‖ ≤
      (2 * (n : ℝ) / ((n : ℝ) - 1)) *
        (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α + ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) /
          (1 - ‖z‖ ^ 2) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, ‖S.P0 i j z‖
        ≤ ∑ _i : Fin n, (2 / ((n : ℝ) - 1)) *
            (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α +
              ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pde_P0_row_sum_le hn hS hz i
      _ = (2 * (n : ℝ) / ((n : ℝ) - 1)) *
            (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α +
              ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1 : 2 * (2 + ((n : ℝ) - 1) ^ 2) ≤ 3 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 : (n : ℝ) + ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) - 1) := by nlinarith
  have hsqrt : 3 * Real.sqrt 2 ≤ 5 := by
    rw [show (3 : ℝ) * Real.sqrt 2 = Real.sqrt (3 ^ 2 * 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hnum : (2 * (n : ℝ) / ((n : ℝ) - 1)) *
      (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α + ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) ≤
      5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2 := by
    have hA : (n : ℝ) * Real.sqrt 2 * (2 * (2 + ((n : ℝ) - 1) ^ 2)) ≤
        5 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      calc (n : ℝ) * Real.sqrt 2 * (2 * (2 + ((n : ℝ) - 1) ^ 2))
          ≤ (n : ℝ) * Real.sqrt 2 * (3 * (n : ℝ) * ((n : ℝ) - 1)) := by gcongr
        _ = (3 * Real.sqrt 2) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by ring
        _ ≤ 5 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by gcongr
    have hB : 2 * (n : ℝ) * ((n : ℝ) + ((n : ℝ) - 1) ^ 2) ≤
        2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - 1) := by
      have : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      calc 2 * (n : ℝ) * ((n : ℝ) + ((n : ℝ) - 1) ^ 2)
          ≤ 2 * (n : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left h2 this
        _ = 2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - 1) := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1_pos]
    calc 2 * (n : ℝ) * (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α +
            ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2)
        = ((n : ℝ) * Real.sqrt 2 * (2 * (2 + ((n : ℝ) - 1) ^ 2))) * α +
            (2 * (n : ℝ) * ((n : ℝ) + ((n : ℝ) - 1) ^ 2)) * α ^ 2 := by ring
      _ ≤ (5 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) * α +
            (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - 1)) * α ^ 2 := by gcongr
      _ = (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2) * ((n : ℝ) - 1) := by ring
  exact (hquad_le.trans hsum_le).trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))

/-- Bound on the zeroth-order quadratic form for `polydiskPDEBounded S α` when `2 ≤ n` and
`‖v‖ = 1`. -/
theorem norm_pdeZeroQuad_le {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    ‖v ⬝ᵥ (Matrix.of (fun i j ↦ S.P0 i j z) *ᵥ v)‖ ≤
      (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
  norm_pdeZeroQuad_le_of_norm_le_one hn hS hz hv.le

/-- Diagonal zeroth-order Schwarzian coefficient bound for locally biholomorphic maps with
bounded Schwarzian operator norm when `2 ≤ n`. -/
theorem norm_schwarzianZeroCoeff_diag_le_of_hasBoundedSchwarzian {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (i : Fin n) :
    ‖schwarzianZeroCoeff f i i z‖ ≤
      (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [schwarzianSystem_P0] using norm_pde_P0_diag_le hn hS hz i

/-- Off-diagonal zeroth-order Schwarzian coefficient bound (`i ≠ j`) for locally biholomorphic
maps with bounded Schwarzian operator norm. -/
theorem norm_schwarzianZeroCoeff_offDiag_le_of_hasBoundedSchwarzian {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {i j : Fin n} (hij : i ≠ j) :
    ‖schwarzianZeroCoeff f i j z‖ ≤ (2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  simpa only [schwarzianSystem_P0] using norm_pde_P0_offDiag_le hS hz hij

/-- Zeroth-order Schwarzian quadratic bound for locally biholomorphic maps with bounded Schwarzian
operator norm when `2 ≤ n` and `‖v‖ = 1`. -/
theorem norm_schwarzianZeroQuad_le_of_hasBoundedSchwarzian {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α)
    {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    ‖schwarzianZeroQuad f z v‖ ≤
      (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf hbd
  rw [schwarzianZeroQuad_def, schwarzianZeroMatrix_def]
  simpa only [schwarzianSystem_P0] using norm_pdeZeroQuad_le hn hS hz hv

/-- Diagonal bound on `schwarzianZeroCoeff f i i z` for `f ∈ polydiskFamily n α` when `2 ≤ n`:
`‖S^0_{ii} f(z)‖ ≤ (4 √2 α + 2 n α^2) / ((n - 1) (1 - ‖z‖^2)^2)`. -/
theorem norm_schwarzianZeroCoeff_diag_le {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ} (hf : f ∈ polydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (i : Fin n) :
    ‖schwarzianZeroCoeff f i i z‖ ≤
      (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) := by
  obtain ⟨hbih, hbd⟩ := polydiskFamily_hasBounded hf
  exact norm_schwarzianZeroCoeff_diag_le_of_hasBoundedSchwarzian hn hbih hbd hz i

/-- Off-diagonal bound on `schwarzianZeroCoeff f i j z` (`i ≠ j`) for `f ∈ polydiskFamily n α`:
`‖S^0_{ij} f(z)‖ ≤ (2 √2 α + 2 α^2) / (1 - ‖z‖^2)^2`. -/
theorem norm_schwarzianZeroCoeff_offDiag_le {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ} (hf : f ∈ polydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {i j : Fin n} (hij : i ≠ j) :
    ‖schwarzianZeroCoeff f i j z‖ ≤ (2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  obtain ⟨hbih, hbd⟩ := polydiskFamily_hasBounded hf
  exact norm_schwarzianZeroCoeff_offDiag_le_of_hasBoundedSchwarzian hbih hbd hz hij

/-- Zeroth-order quadratic bound on `schwarzianZeroQuad f z v` for `2 ≤ n`,
`f ∈ polydiskFamily n α`, `z ∈ polydisk n`, and `‖v‖ = 1`:
`‖schwarzianZeroQuad f z v‖ ≤ (5 n^2 α + 2 n (n + 1) α^2) / (1 - ‖z‖^2)^2`. -/
theorem norm_schwarzianZeroQuad_le {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ} (hf : f ∈ polydiskFamily n α)
    {z v : Fin n → ℂ} (hz : z ∈ polydisk n) (hv : ‖v‖ = 1) :
    ‖schwarzianZeroQuad f z v‖ ≤
      (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  obtain ⟨hbih, hbd⟩ := polydiskFamily_hasBounded hf
  exact norm_schwarzianZeroQuad_le_of_hasBoundedSchwarzian hn hbih hbd hz hv

/-! ### Slice Matrix, Slice Vector, Dimensional Constants, and Comparison Bounds -/

/-- The `n × n` slice matrix `A(ζ, z)` with entries `A_{kj} = ∑ i, ζ_i P^k_{ij}(z)`. -/
@[nolint defsWithUnderscore]
def pdeSliceMat {n : ℕ} (S : SchwarzianPDE n) (ζ z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦ ∑ i, ζ i * S.P k i j z

/-- The slice vector `B(ζ, z)` with entries `B_j = ∑ i, ζ_i P^0_{ij}(z)`. -/
@[nolint defsWithUnderscore]
def pdeSliceVec {n : ℕ} (S : SchwarzianPDE n) (ζ z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ ∑ i, ζ i * S.P0 i j z

/-- Definitional unfolding of `pdeSliceMat`. -/
lemma pdeSliceMat_def {n : ℕ} (S : SchwarzianPDE n) (ζ z : Fin n → ℂ) :
    pdeSliceMat S ζ z = Matrix.of fun k j ↦ ∑ i, ζ i * S.P k i j z := by rfl

/-- Definitional unfolding of `pdeSliceVec`. -/
lemma pdeSliceVec_def {n : ℕ} (S : SchwarzianPDE n) (ζ z : Fin n → ℂ) :
    pdeSliceVec S ζ z = fun j ↦ ∑ i, ζ i * S.P0 i j z := by rfl

/-- Entrywise evaluation of `pdeSliceMat`. -/
@[simp] lemma pdeSliceMat_apply {n : ℕ} (S : SchwarzianPDE n) (ζ z : Fin n → ℂ) (k j : Fin n) :
    pdeSliceMat S ζ z k j = ∑ i, ζ i * S.P k i j z := by rfl

/-- Coordinate evaluation of `pdeSliceVec`. -/
@[simp] lemma pdeSliceVec_apply {n : ℕ} (S : SchwarzianPDE n) (ζ z : Fin n → ℂ) (j : Fin n) :
    pdeSliceVec S ζ z j = ∑ i, ζ i * S.P0 i j z := by rfl

/-- Dimension constant `c_1(n) = 2 √(2n) / (n - 1) * (2 + (n - 1)^2)`. -/
@[nolint defsWithUnderscore]
def c1Const (n : ℕ) : ℝ := 2 * Real.sqrt (2 * n) / ((n : ℝ) - 1) * (2 + ((n : ℝ) - 1) ^ 2)

/-- Dimension constant `c_2(n) = 2 √n / (n - 1) * (n + (n - 1)^2)`. -/
@[nolint defsWithUnderscore]
def c2Const (n : ℕ) : ℝ := 2 * Real.sqrt n / ((n : ℝ) - 1) * (n + ((n : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `c1Const`. -/
lemma c1Const_def (n : ℕ) :
    c1Const n = 2 * Real.sqrt (2 * n) / ((n : ℝ) - 1) * (2 + ((n : ℝ) - 1) ^ 2) := by rfl

/-- Definitional unfolding of `c2Const`. -/
lemma c2Const_def (n : ℕ) :
    c2Const n = 2 * Real.sqrt n / ((n : ℝ) - 1) * (n + ((n : ℝ) - 1) ^ 2) := by rfl

/-- Nonnegativity of `c1Const n` for all `n : ℕ`. -/
@[simp] lemma c1Const_nonneg (n : ℕ) : 0 ≤ c1Const n := by
  rw [c1Const_def]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp
  · simp
  · have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    positivity

/-- Nonnegativity of `c2Const n` for all `n : ℕ`. -/
@[simp] lemma c2Const_nonneg (n : ℕ) : 0 ≤ c2Const n := by
  rw [c2Const_def]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp
  · simp
  · have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    positivity

private lemma frobenius_pdeSliceMat_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z ζ : Fin n → ℂ} (hz : z ∈ polydisk n) (hζ : ‖ζ‖ ≤ 1) :
    (1 - ‖z‖ ^ 2) * Real.sqrt (∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2) ≤
      1.6 * (n : ℝ) * Real.sqrt n * α := by
  have hcan := (polydiskPDEBounded_unpack hS).1.1
  have hα : 0 ≤ α := hS.nonneg
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hdiag : ∀ k : Fin n, ‖pdeSliceMat S ζ z k k‖ ≤
      (n : ℝ) * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := fun k ↦ by
    rw [pdeSliceMat_apply]
    calc ‖∑ i, ζ i * S.P k i k z‖
        ≤ ∑ i, ‖ζ i * S.P k i k z‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            ((norm_le_pi_norm ζ i).trans hζ)).trans (hS.norm_P_le hz k i)
      _ = (n : ℝ) * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hoff : ∀ k j : Fin n, k ≠ j →
      ‖pdeSliceMat S ζ z k j‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := fun k j hkj ↦ by
    rw [pdeSliceMat_apply]
    have hsingle : ∑ i, ζ i * S.P k i j z = ζ k * S.P k k j z :=
      Finset.sum_eq_single k (fun i _ hik ↦ by rw [hS.P_eq_zero_of_ne hz hik.symm hkj, mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)
    rw [hsingle, norm_mul, hcan.2.1 z hz k k j]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_le_pi_norm ζ k).trans hζ)).trans (hS.norm_P_le hz k j)
  have hrow_sq : ∀ k : Fin n, (1 - ‖z‖ ^ 2) ^ 2 * ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2 ≤
      2 * ((n : ℝ) ^ 2 + (n : ℝ) - 1) * α ^ 2 := fun k ↦ by
    have hdiag_sq : (1 - ‖z‖ ^ 2) ^ 2 * ‖pdeSliceMat S ζ z k k‖ ^ 2 ≤
        2 * (n : ℝ) ^ 2 * α ^ 2 := by
      have hm : (1 - ‖z‖ ^ 2) * ‖pdeSliceMat S ζ z k k‖ ≤ (n : ℝ) * Real.sqrt 2 * α :=
        ((le_div_iff₀ hden_pos).mp (hdiag k)).trans_eq' (mul_comm _ _)
      calc (1 - ‖z‖ ^ 2) ^ 2 * ‖pdeSliceMat S ζ z k k‖ ^ 2
          = ((1 - ‖z‖ ^ 2) * ‖pdeSliceMat S ζ z k k‖) ^ 2 := by ring
        _ ≤ ((n : ℝ) * Real.sqrt 2 * α) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
        _ = 2 * (n : ℝ) ^ 2 * α ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    have hoff_sq : ∀ j, k ≠ j →
        (1 - ‖z‖ ^ 2) ^ 2 * ‖pdeSliceMat S ζ z k j‖ ^ 2 ≤ 2 * α ^ 2 := fun j hkj ↦ by
      have hm : (1 - ‖z‖ ^ 2) * ‖pdeSliceMat S ζ z k j‖ ≤ Real.sqrt 2 * α :=
        ((le_div_iff₀ hden_pos).mp (hoff k j hkj)).trans_eq' (mul_comm _ _)
      calc (1 - ‖z‖ ^ 2) ^ 2 * ‖pdeSliceMat S ζ z k j‖ ^ 2
          = ((1 - ‖z‖ ^ 2) * ‖pdeSliceMat S ζ z k j‖) ^ 2 := by ring
        _ ≤ (Real.sqrt 2 * α) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
        _ = 2 * α ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.cast_sub hn1,
        Nat.cast_one]
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    calc (1 - ‖z‖ ^ 2) ^ 2 * ‖pdeSliceMat S ζ z k k‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase k, (1 - ‖z‖ ^ 2) ^ 2 * ‖pdeSliceMat S ζ z k j‖ ^ 2
        ≤ 2 * (n : ℝ) ^ 2 * α ^ 2 + ∑ _j ∈ Finset.univ.erase k, 2 * α ^ 2 :=
          add_le_add hdiag_sq (Finset.sum_le_sum fun j hj ↦
            hoff_sq j (Finset.ne_of_mem_erase hj).symm)
      _ = 2 * ((n : ℝ) ^ 2 + (n : ℝ) - 1) * α ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hpoly : 2 * ((n : ℝ) ^ 2 + (n : ℝ) - 1) ≤ 2.56 * (n : ℝ) ^ 2 := by
    have hsq : (0 : ℝ) ≤ (14 * (n : ℝ) - 25) ^ 2 + 75 := by positivity
    linarith
  have htot_sq : (1 - ‖z‖ ^ 2) ^ 2 * ∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2 ≤
      (1.6 * (n : ℝ) * Real.sqrt n * α) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k : Fin n, (1 - ‖z‖ ^ 2) ^ 2 * ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2
        ≤ ∑ _k : Fin n, 2 * ((n : ℝ) ^ 2 + (n : ℝ) - 1) * α ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hrow_sq k
      _ = (n : ℝ) * (2 * ((n : ℝ) ^ 2 + (n : ℝ) - 1) * α ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2.56 * (n : ℝ) ^ 2 * α ^ 2) := by gcongr
      _ = (1.6 * (n : ℝ) * Real.sqrt n * α) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
  have hsq : ((1 - ‖z‖ ^ 2) * Real.sqrt (∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2)) ^ 2 ≤
      (1.6 * (n : ℝ) * Real.sqrt n * α) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact htot_sq
  exact (sq_le_sq₀ (mul_nonneg hden_pos.le (Real.sqrt_nonneg _)) (by positivity)).mp hsq

/-- Slice-matrix operator bound: for `polydiskPDEBounded S α`, `z ∈ polydisk n`, and `‖ζ‖ ≤ 1`,
`(1 - ‖z‖^2) * euclidNorm (pdeSliceMat S ζ z *ᵥ v) ≤ (1.6 n √n α) * euclidNorm v` (valid for
all `n : ℕ`). -/
theorem euclidNorm_pdeSliceMat_mulVec_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z ζ : Fin n → ℂ} (hz : z ∈ polydisk n) (hζ : ‖ζ‖ ≤ 1)
    (v : Fin n → ℂ) :
    (1 - ‖z‖ ^ 2) * euclidNorm (pdeSliceMat S ζ z *ᵥ v) ≤
      (1.6 * (n : ℝ) * Real.sqrt n * α) * euclidNorm v := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  calc (1 - ‖z‖ ^ 2) * euclidNorm (pdeSliceMat S ζ z *ᵥ v)
      ≤ (1 - ‖z‖ ^ 2) * (Real.sqrt (∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2) * euclidNorm v) :=
        mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le_frobenius _ _) hden_pos.le
    _ = ((1 - ‖z‖ ^ 2) * Real.sqrt (∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2)) * euclidNorm v := by
        ring
    _ ≤ (1.6 * (n : ℝ) * Real.sqrt n * α) * euclidNorm v :=
        mul_le_mul_of_nonneg_right (frobenius_pdeSliceMat_le hS hz hζ) (euclidNorm_nonneg v)

/-- Transpose slice-matrix operator bound:
`(1 - ‖z‖^2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v) ≤ (1.6 n √n α) * euclidNorm v`. -/
theorem euclidNorm_pdeSliceMat_transpose_mulVec_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z ζ : Fin n → ℂ} (hz : z ∈ polydisk n) (hζ : ‖ζ‖ ≤ 1)
    (v : Fin n → ℂ) :
    (1 - ‖z‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v) ≤
      (1.6 * (n : ℝ) * Real.sqrt n * α) * euclidNorm v := by
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have hfrob : ∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2 =
      ∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2 := by
    rw [Finset.sum_comm]; rfl
  calc (1 - ‖z‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v)
      ≤ (1 - ‖z‖ ^ 2) *
          (Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2) * euclidNorm v) :=
        mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le_frobenius _ _) hden_pos.le
    _ = ((1 - ‖z‖ ^ 2) * Real.sqrt (∑ k, ∑ j, ‖pdeSliceMat S ζ z k j‖ ^ 2)) * euclidNorm v := by
        rw [hfrob]; ring
    _ ≤ (1.6 * (n : ℝ) * Real.sqrt n * α) * euclidNorm v :=
        mul_le_mul_of_nonneg_right (frobenius_pdeSliceMat_le hS hz hζ) (euclidNorm_nonneg v)

/-- Slice-vector Euclidean bound: for `2 ≤ n`, `polydiskPDEBounded S α`, `z ∈ polydisk n`, and
`‖ζ‖ ≤ 1`,
`(1 - ‖z‖^2)^2 * euclidNorm (pdeSliceVec S ζ z) ≤ c1Const n * α + c2Const n * α^2`. -/
theorem euclidNorm_pdeSliceVec_le {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z ζ : Fin n → ℂ} (hz : z ∈ polydisk n) (hζ : ‖ζ‖ ≤ 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z) ≤ c1Const n * α + c2Const n * α ^ 2 := by
  have hcan := (polydiskPDEBounded_unpack hS).1.1
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos hz
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcoord : ∀ j : Fin n, ‖pdeSliceVec S ζ z j‖ ≤
      (2 / ((n : ℝ) - 1)) *
        (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α + ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) /
          (1 - ‖z‖ ^ 2) ^ 2 := fun j ↦ by
    rw [pdeSliceVec_apply]
    calc ‖∑ i, ζ i * S.P0 i j z‖
        ≤ ∑ i, ‖ζ i * S.P0 i j z‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖S.P0 j i z‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, hcan.2.2 z hz i j]
          exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ)
      _ ≤ (2 / ((n : ℝ) - 1)) *
            (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α +
              ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
          pde_P0_row_sum_le hn hS hz j
  have hpi : ‖pdeSliceVec S ζ z‖ ≤
      (2 / ((n : ℝ) - 1)) *
        (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α + ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) /
          (1 - ‖z‖ ^ 2) ^ 2 := by
    have hα : 0 ≤ α := hS.nonneg
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord
  have hsqrt_mul : Real.sqrt n * Real.sqrt 2 = Real.sqrt (2 * n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (n : ℝ) 2]
  calc (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z)
      ≤ (1 - ‖z‖ ^ 2) ^ 2 * (Real.sqrt n * ‖pdeSliceVec S ζ z‖) :=
        mul_le_mul_of_nonneg_left (euclidNorm_le_sqrt_mul_norm _) (sq_nonneg _)
    _ ≤ (1 - ‖z‖ ^ 2) ^ 2 * (Real.sqrt n *
          ((2 / ((n : ℝ) - 1)) *
            (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α +
              ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))
          (sq_nonneg _)
    _ = c1Const n * α + c2Const n * α ^ 2 := by
        rw [c1Const_def, c2Const_def]
        have heq : (1 - ‖z‖ ^ 2) ^ 2 * (Real.sqrt n *
            ((2 / ((n : ℝ) - 1)) *
              (Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) * α +
                ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2)) =
            2 * (Real.sqrt n * Real.sqrt 2) / ((n : ℝ) - 1) * (2 + ((n : ℝ) - 1) ^ 2) * α +
              2 * Real.sqrt n / ((n : ℝ) - 1) * ((n : ℝ) + ((n : ℝ) - 1) ^ 2) * α ^ 2 := by
          field_simp [hden_pos.ne', hn1_pos.ne']
        rw [heq, hsqrt_mul]

/-- Algebraic inequality comparing `c1Const n * α + c2Const n * α^2` against `4.5 n √n α` under
the small-norm condition `n √n α ≤ 3 √2 - 4`. -/
lemma c1Const_mul_add_c2Const_mul_sq_le_of_small {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 3 * Real.sqrt 2 - 4) :
    c1Const n * α + c2Const n * α ^ 2 ≤ 4.5 * (n : ℝ) * Real.sqrt n * α := by
  set ε : ℝ := 3 * Real.sqrt 2 - 4
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_mul : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := by
    rw [← Real.sqrt_mul zero_le_two]
  have h2_le_n : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt hn_real
  have hn_m1 : 1 ≤ (n : ℝ) - 1 := by linarith
  have hterm1 : 2 * Real.sqrt 2 / ((n : ℝ) - 1) ≤ 2 * Real.sqrt 2 :=
    div_le_self (by positivity) hn_m1
  have hterm2 : ((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n) ≤
      3 * Real.sqrt 2 / 4 := by
    have hsplit : ((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n) =
        1 / Real.sqrt n + 1 / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hsqrtn_pos.ne']
      ring
    have h1 : 1 / Real.sqrt n ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le hsqrt2_pos h2_le_n
    have h2 : 1 / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n) ≤ 1 / (2 * 1 * Real.sqrt 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (mul_le_mul hn_real hn_m1 zero_le_one hn_pos.le) h2_le_n
        hsqrt2_pos.le (by positivity)
    have hsum : 1 / Real.sqrt 2 + 1 / (2 * 1 * Real.sqrt 2) = 3 * Real.sqrt 2 / 4 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
      field_simp [hsqrt2_pos.ne']
      linarith [hsq2]
    rw [hsplit]
    exact (add_le_add h1 h2).trans_eq hsum
  have hε_pos : 0 < ε := by
    have h16_lt : (4 : ℝ) < 3 * Real.sqrt 2 := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      rw [show (3 : ℝ) * Real.sqrt 2 = Real.sqrt (3 ^ 2 * 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [ε]; linarith
  have hrhs : 4.5 - Real.sqrt 2 ≤ (2.25 - Real.sqrt 2) * (n : ℝ) + Real.sqrt 2 := by
    have hlt : Real.sqrt 2 < 2.25 := by
      rw [show (2.25 : ℝ) = Real.sqrt ((9 / 4 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    nlinarith
  have hat2 : 2 * Real.sqrt 2 + (3 * Real.sqrt 2 / 4) * ε = 4.5 - Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    dsimp only [ε]
    linear_combination (9 / 4 : ℝ) * hsq2
  have hreduced : 2 * Real.sqrt 2 / ((n : ℝ) - 1) +
      (((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n)) * ε ≤
      (2.25 - Real.sqrt 2) * (n : ℝ) + Real.sqrt 2 := by
    calc 2 * Real.sqrt 2 / ((n : ℝ) - 1) +
          (((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n)) * ε
        ≤ 2 * Real.sqrt 2 + (3 * Real.sqrt 2 / 4) * ε :=
          add_le_add hterm1 (mul_le_mul_of_nonneg_right hterm2 hε_pos.le)
      _ = 4.5 - Real.sqrt 2 := hat2
      _ ≤ (2.25 - Real.sqrt 2) * (n : ℝ) + Real.sqrt 2 := hrhs
  have hmain : c1Const n + c2Const n / ((n : ℝ) * Real.sqrt n) * ε ≤
      4.5 * (n : ℝ) * Real.sqrt n := by
    have hstep1 : 2 * Real.sqrt 2 + (((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * Real.sqrt n)) * ε ≤
        2.25 * (n : ℝ) * ((n : ℝ) - 1) - Real.sqrt 2 * ((n : ℝ) - 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hreduced hn1_pos.le
      have hl : (2 * Real.sqrt 2 / ((n : ℝ) - 1) +
            (((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1) * Real.sqrt n)) * ε) *
            ((n : ℝ) - 1) =
          2 * Real.sqrt 2 + (((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * Real.sqrt n)) * ε := by
        field_simp [hn1_pos.ne', hn_pos.ne', hsqrtn_pos.ne']
      have hr : ((2.25 - Real.sqrt 2) * (n : ℝ) + Real.sqrt 2) * ((n : ℝ) - 1) =
          2.25 * (n : ℝ) * ((n : ℝ) - 1) - Real.sqrt 2 * ((n : ℝ) - 1) ^ 2 := by ring
      linarith
    have hstep2 : 2 * Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) +
        2 * ((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * Real.sqrt n) * ε ≤
        4.5 * (n : ℝ) * ((n : ℝ) - 1) := by
      linear_combination 2 * hstep1
    have hmul_sqrt := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hstep2 hn1_pos.le) hsqrtn_pos.le
    rw [c1Const_def, c2Const_def, hsqrt_mul]
    calc 2 * (Real.sqrt 2 * Real.sqrt n) / ((n : ℝ) - 1) * (2 + ((n : ℝ) - 1) ^ 2) +
          2 * Real.sqrt n / ((n : ℝ) - 1) * ((n : ℝ) + ((n : ℝ) - 1) ^ 2) /
            ((n : ℝ) * Real.sqrt n) * ε
        = (2 * Real.sqrt 2 * (2 + ((n : ℝ) - 1) ^ 2) +
            2 * ((n : ℝ) + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * Real.sqrt n) * ε) /
            ((n : ℝ) - 1) * Real.sqrt n := by
          field_simp [hn1_pos.ne', hn_pos.ne', hsqrtn_pos.ne']
      _ ≤ (4.5 * (n : ℝ) * ((n : ℝ) - 1)) / ((n : ℝ) - 1) * Real.sqrt n := hmul_sqrt
      _ = 4.5 * (n : ℝ) * Real.sqrt n := by field_simp [hn1_pos.ne']
  calc c1Const n * α + c2Const n * α ^ 2
      = c1Const n * α +
          (c2Const n / ((n : ℝ) * Real.sqrt n)) * ((n : ℝ) * Real.sqrt n * α) * α := by
        field_simp [hn_pos.ne', hsqrtn_pos.ne']
    _ ≤ c1Const n * α + (c2Const n / ((n : ℝ) * Real.sqrt n)) * ε * α := by
        have hc2_nonneg : 0 ≤ c2Const n := by rw [c2Const_def]; positivity
        have hfac : (c2Const n / ((n : ℝ) * Real.sqrt n)) * ((n : ℝ) * Real.sqrt n * α) * α ≤
            (c2Const n / ((n : ℝ) * Real.sqrt n)) * ε * α := by gcongr
        linarith
    _ = (c1Const n + c2Const n / ((n : ℝ) * Real.sqrt n) * ε) * α := by ring
    _ ≤ (4.5 * (n : ℝ) * Real.sqrt n) * α := mul_le_mul_of_nonneg_right hmain hα
    _ = 4.5 * (n : ℝ) * Real.sqrt n * α := by ring

/-- Small-norm slice-vector Euclidean bound: for `2 ≤ n`, `polydiskPDEBounded S α`,
`z ∈ polydisk n`, `‖ζ‖ ≤ 1`, and `n √n α ≤ 3 √2 - 4`,
`(1 - ‖z‖^2)^2 * euclidNorm (pdeSliceVec S ζ z) ≤ 4.5 n √n α`. -/
theorem euclidNorm_pdeSliceVec_le_of_small {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {z ζ : Fin n → ℂ} (hz : z ∈ polydisk n) (hζ : ‖ζ‖ ≤ 1)
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 3 * Real.sqrt 2 - 4) :
    (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z) ≤ 4.5 * (n : ℝ) * Real.sqrt n * α :=
  (euclidNorm_pdeSliceVec_le hn hS hz hζ).trans
    (c1Const_mul_add_c2Const_mul_sq_le_of_small hn hS.nonneg hsmall)

/-- Upper bound on the dimensional combination `c1Const n * α + c2Const n * α^2` for `2 ≤ n`
and `0 ≤ α`: `c1Const n * α + c2Const n * α^2 ≤ (3 + 2 α) * (1.6 n √n α)`. -/
theorem c1Const_mul_add_c2Const_mul_sq_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    c1Const n * α + c2Const n * α ^ 2 ≤ (3 + 2 * α) * (1.6 * (n : ℝ) * Real.sqrt n * α) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrt_mul : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := by
    rw [← Real.sqrt_mul zero_le_two]
  have h1 : 2 + ((n : ℝ) - 1) ^ 2 ≤ 1.5 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 : (n : ℝ) + ((n : ℝ) - 1) ^ 2 ≤ 1.5 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsqrt2_le : 3 * Real.sqrt 2 ≤ 4.8 := by
    rw [show (3 : ℝ) * Real.sqrt 2 = Real.sqrt (3 ^ 2 * 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc1_le : c1Const n ≤ 3 * (1.6 * (n : ℝ) * Real.sqrt n) := by
    rw [c1Const_def, hsqrt_mul]
    calc 2 * (Real.sqrt 2 * Real.sqrt n) / ((n : ℝ) - 1) * (2 + ((n : ℝ) - 1) ^ 2)
        ≤ 2 * (Real.sqrt 2 * Real.sqrt n) / ((n : ℝ) - 1) * (1.5 * (n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (3 * Real.sqrt 2) * (n : ℝ) * Real.sqrt n := by
          field_simp [hn1_pos.ne']
          ring
      _ ≤ 4.8 * (n : ℝ) * Real.sqrt n := by gcongr
      _ = 3 * (1.6 * (n : ℝ) * Real.sqrt n) := by ring
  have hc2_le : c2Const n ≤ 2 * (1.6 * (n : ℝ) * Real.sqrt n) := by
    rw [c2Const_def]
    calc 2 * Real.sqrt n / ((n : ℝ) - 1) * ((n : ℝ) + ((n : ℝ) - 1) ^ 2)
        ≤ 2 * Real.sqrt n / ((n : ℝ) - 1) * (1.5 * (n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * (n : ℝ) * Real.sqrt n := by
          field_simp [hn1_pos.ne']
          ring
      _ ≤ 3.2 * (n : ℝ) * Real.sqrt n := by nlinarith [Real.sqrt_nonneg n]
      _ = 2 * (1.6 * (n : ℝ) * Real.sqrt n) := by ring
  calc c1Const n * α + c2Const n * α ^ 2
      ≤ (3 * (1.6 * (n : ℝ) * Real.sqrt n)) * α +
          (2 * (1.6 * (n : ℝ) * Real.sqrt n)) * α ^ 2 := by gcongr
    _ = (3 + 2 * α) * (1.6 * (n : ℝ) * Real.sqrt n * α) := by ring

end Papers.arxiv_2208_06934

end
