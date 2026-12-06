module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Aydin and Nazim I. Mahmudov, "The $\mu$-neutral fractional multi-delayed
   differential equations", arXiv:2206.10002v1 (2022-06-20), https://arxiv.org/abs/2206.10002.
   Copyright (c) 2022 Mustafa Aydin and Nazim I. Mahmudov, licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiVolterra
public import Papers.arxiv_2206_10002.KernelMatrix
public import Papers.arxiv_2206_10002.SemilinearWellPosedness
public import Papers.arxiv_2206_10002.SystemDefs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Statement-Discrepancy Counterexamples for `arXiv:2206.10002v1`

Constructs concrete counterexamples verifying all standing assumptions of `arXiv:2206.10002v1`
while refuting the omitted-hypothesis or literal formulations of seven statements in
`main.tex` (Section 2, lines 214–543):

- `Papers.arxiv_2206_10002.paperLiteralCoeff_boundary_contradiction`,
  `Papers.arxiv_2206_10002.delayedMatrixCoeff_boundary_satisfies`: Eq. (7).
- `Papers.arxiv_2206_10002.thm_lemmaessential_counterexample_at_lattice`: Theorem 4.
- `Papers.arxiv_2206_10002.cor1Candidate`, `Papers.arxiv_2206_10002.cor1_counterexample_*`:
  Corollary 5 ($\mu$ affine, $F = 0$, $g = 0$, $\varphi$ constant).
- `Papers.arxiv_2206_10002.thmEssentialCandidate`,
  `Papers.arxiv_2206_10002.thm_essential_counterexample_nonlinear_scale`: Theorem 7.
- `Papers.arxiv_2206_10002.thmEssential2Candidate`, `Papers.arxiv_2206_10002.soncorCandidate`,
  `Papers.arxiv_2206_10002.thm_essential2_counterexample_*`,
  `Papers.arxiv_2206_10002.soncor_counterexample_*`: Theorem 8 & Corollary 9.
- `Papers.arxiv_2206_10002.lemma_eql_counterexample_singular`,
  `Papers.arxiv_2206_10002.lemma_eql_counterexample_negative_A`: Lemma 11.
- `Papers.arxiv_2206_10002.remarkkk_counterexample_strict_ineq`,
  `Papers.arxiv_2206_10002.remarkkk_counterexample_not_contDiff`: Remark 14.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped Topology

/-! ### 0. Shared Matrix, Multi-Index, and Scale Helpers -/

section Helpers
/-- Elementary $2 \times 2$ nilpotent matrix $E_{0, 1}$. -/
@[expose] noncomputable def matE01 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
lemma matE01_def : matE01 = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl
/-- Elementary $2 \times 2$ idempotent matrix $E_{1, 1}$. -/
@[expose] noncomputable def matE11 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
lemma matE11_def : matE11 = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := rfl
/-- First standard basis vector $e_0 \in \mathbb{R}^2$. -/
@[expose] noncomputable def vecE0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
lemma vecE0_def : vecE0 = fun i ↦ if i = 0 then 1 else 0 := rfl
/-- Second standard basis vector $e_1 \in \mathbb{R}^2$. -/
@[expose] noncomputable def vecE1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
lemma vecE1_def : vecE1 = fun i ↦ if i = 1 then 1 else 0 := rfl
private lemma fin1_iota_eq_zero_iff (ι : Fin 1 → ℕ) : ι = 0 ↔ ι 0 = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ funext fun m ↦ by rw [Fin.eq_zero m]; exact h⟩
private lemma fin1_iota_eq_one_iff (ι : Fin 1 → ℕ) : ι = (fun _ ↦ 1) ↔ ι 0 = 1 :=
  ⟨fun h ↦ by simp [h], fun h ↦ funext fun m ↦ by rw [Fin.eq_zero m]; exact h⟩
private lemma fin1_zero_ne_one : (0 : Fin 1 → ℕ) ≠ (fun _ ↦ 1) := fun h ↦ by
  have := congrFun h 0; norm_num at this
private lemma fin1_update_one_zero : Function.update (fun _ : Fin 1 ↦ (1 : ℕ)) 0 0 = 0 := by
  ext m; rw [Fin.eq_zero m]; simp
private lemma delaySum_fin1_const (c : ℝ) (ι : Fin 1 → ℕ) :
    delaySum (fun _ : Fin 1 ↦ c) ι = (ι 0 : ℝ) * c := by rw [delaySum_def, Fin.sum_univ_one]
private lemma delayBox_fin1_const_singleton {c b : ℝ} (hc : 0 < c) (hb0 : 0 ≤ b) (hbc : b < c) :
    delayBox (fun _ : Fin 1 ↦ c) b = {0} := by
  ext ι; rw [mem_delayBox_iff (fun _ ↦ hc), delaySum_fin1_const, Finset.mem_singleton]
  refine ⟨fun hle ↦ (fin1_iota_eq_zero_iff ι).mpr ?_, ?_⟩
  · by_contra hne
    have h1 : (1 : ℝ) ≤ (ι 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    nlinarith
  · rintro rfl; simp [hb0]
private lemma delayBox_fin1_const_pair {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hb2c : b < 2 * c) :
    delayBox (fun _ : Fin 1 ↦ c) b = {0, fun _ ↦ 1} := by
  ext ι; rw [mem_delayBox_iff (fun _ ↦ hc), delaySum_fin1_const]
  constructor
  · intro hle
    have hlt2 : ι 0 < 2 := by
      by_contra hge
      have h2 : (2 : ℝ) ≤ (ι 0 : ℝ) := by exact_mod_cast not_lt.mp hge
      nlinarith
    rcases (by omega : ι 0 = 0 ∨ ι 0 = 1) with h0 | h1
    · simp [(fin1_iota_eq_zero_iff ι).mpr h0]
    · simp [(fin1_iota_eq_one_iff ι).mpr h1]
  · intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · simpa using hc.le.trans hcb
    · rw [Finset.mem_singleton.mp hmem']; simpa using hcb
private lemma quad_scale_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * t + 1) t :=
  ((hasDerivAt_pow 2 t).fun_add (hasDerivAt_id' t)).congr_deriv (by norm_num)
private lemma quad_scale_isFractionalScale : IsFractionalScale (fun t : ℝ ↦ t ^ 2 + t) 0 2 := by
  have hder : deriv (fun t : ℝ ↦ t ^ 2 + t) = fun t ↦ 2 * t + 1 :=
    funext fun t ↦ (quad_scale_hasDerivAt t).deriv
  refine ⟨fun t _ ↦ (quad_scale_hasDerivAt t).differentiableAt, ?_, ?_⟩
  · rw [hder]; fun_prop
  · intro t ht; rw [hder]; linarith [ht.1]

private lemma delayedMittagLeffler_fin2_eval (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (F : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 1 → ℝ)
    (hr : ∀ m, 0 ≤ r m) {μ : ℝ → ℝ} {α β t s : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hμ : MonotoneOn μ (Icc 0 (max t s))) (v : Fin 2 → ℝ) (i : Fin 2) :
    (delayedMittagLeffler (fun m ↦ matrixOp (A m)) (matrixOp B) (fun m ↦ matrixOp (F m))
      r μ α β t s v) i =
      ∑' k : ℕ, ∑ ι ∈ delayBox r (t - s),
        if s + delaySum r ι ≤ t then
          ((μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) /
            Real.Gamma ((k : ℝ) * α + β)) * (((delayedMatrixCoeff A B F (k + 1) ι).mulVec v) i)
        else 0 := by
  let ev : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) v)
  have hsum := summable_delayedMittagLeffler_sum (fun m ↦ matrixOp (A m)) (matrixOp B)
    (fun m ↦ matrixOp (F m)) hr hα ht hs hμ (β := β)
  have hdef : delayedMittagLeffler (fun m ↦ matrixOp (A m)) (matrixOp B)
      (fun m ↦ matrixOp (F m)) r μ α β t s =
      ∑' k : ℕ, ∑ ι ∈ delayBox r (t - s),
        delayedMittagLefflerTerm (fun m ↦ matrixOp (A m)) (matrixOp B)
          (fun m ↦ matrixOp (F m)) r μ α β t s k ι := by
    rw [delayedMittagLeffler_def, ite_eq_left ⟨ht, hs⟩]
  rw [show (delayedMittagLeffler (fun m ↦ matrixOp (A m)) (matrixOp B) (fun m ↦ matrixOp (F m))
      r μ α β t s v) i = ev _ from rfl, hdef, ev.map_tsum hsum]
  congr 1; ext k; rw [map_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [delayedMittagLefflerTerm_def]
  split_ifs with hle
  · simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.proj_apply, smul_apply, Pi.smul_apply, smul_eq_mul,
      ← matrixOp_delayedMatrixCoeff, matrixOp_apply]
  · simp
private lemma pi_proj_psiIntegral {α a x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → (Fin 2 → ℝ)}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x) (i : Fin 2) :
    (psiRiemannLiouvilleIntegral α a ψ f x) i =
      psiRiemannLiouvilleIntegral α a ψ (fun s ↦ f s i) x := by
  let p : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i
  simpa [p, psiRiemannLiouvilleIntegral_def, smul_eq_mul] using
    (p.integral_comp_comm (psiRiemannLiouvilleIntegrable_iff.mp hf)).symm
private lemma pi_proj_setIntegral {s : Set ℝ} {f : ℝ → (Fin 2 → ℝ)}
    (hf : IntegrableOn f s) (i : Fin 2) :
    (∫ x in s, f x) i = ∫ x in s, f x i :=
  ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).integral_comp_comm hf).symm
private lemma linear_volterra_coord0_at {T : ℝ} (hT : 1 ≤ T) {μ : ℝ → ℝ}
    {B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)} {F : Fin 1 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))}
    {φ g w : ℝ → (Fin 2 → ℝ)} (hμ : IsFractionalScale μ 0 T) (hg : ContinuousOn g (Icc 0 T))
    (hsol : IsLinearNeutralSol (1 / 2) T μ (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ matrixOp matE01) B F φ g w)
    (hrhs0 : ∀ s : ℝ, neutralLinearRhs (fun _ : Fin 1 ↦ (1 : ℝ)) B F g w s 0 = 0) :
    w T 0 - w (T - 1) 1 =
      neutralDiff (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ matrixOp matE01) w 0 0 := by
  let r : Fin 1 → ℝ := fun _ ↦ 1
  have hr_nn : ∀ m : Fin 1, 0 ≤ r m := fun _ ↦ zero_le_one
  have hvol := (isLinearNeutralSol_iff_volterra (by norm_num) (by norm_num) hμ hr_nn hg).mp hsol
  have hvolT := congrFun (hvol.2.2 T ⟨by linarith, le_rfl⟩) 0
  have hint_zero : (psiRiemannLiouvilleIntegral (1 / 2) 0 μ
      (neutralLinearRhs r B F g w) T) 0 = 0 := by
    have hrhs_cont : ContinuousOn (neutralLinearRhs r B F g w) (Icc 0 T) :=
      continuousOn_neutralLinearRhs B F hvol.1 hr_nn hg
    rw [pi_proj_psiIntegral
      (psiRiemannLiouvilleIntegrable_of_continuousOn (by norm_num) hμ hrhs_cont) 0]
    exact (psiRiemannLiouvilleIntegral_congr fun s _ ↦ hrhs0 s).trans
      (psiRiemannLiouvilleIntegral_zero _ _ _ _)
  have hndT : neutralDiff r (fun _ ↦ matrixOp matE01) w T 0 = w T 0 - w (T - 1) 1 := by
    simp [neutralDiff_def, matrixOp_apply, Matrix.mulVec, dotProduct, matE01, r]
  rw [hndT, Pi.add_apply, hint_zero, add_zero] at hvolT; exact hvolT
private lemma exp_shift_rl_eval {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Ioo a b, ((Real.exp (b + 1) - Real.exp (s + 1)) ^ ((1 / 2 : ℝ) - 1) /
        Real.Gamma (1 / 2)) * deriv Real.exp (s + 1)) =
      (Real.exp (b + 1) - Real.exp (a + 1)) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
  have hiv : (∫ s in a..b, ((Real.exp (b + 1) - Real.exp (s + 1)) ^ ((1 / 2 : ℝ) - 1) /
        Real.Gamma (1 / 2)) * Real.exp (s + 1)) =
      ∫ u in (a + 1)..(b + 1), ((Real.exp (b + 1) - Real.exp u) ^ ((1 / 2 : ℝ) - 1) /
        Real.Gamma (1 / 2)) * Real.exp u :=
    intervalIntegral.integral_comp_add_right (fun u ↦
      ((Real.exp (b + 1) - Real.exp u) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * Real.exp u) 1
  simp_rw [Real.deriv_exp]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, hiv,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hconst := psiRiemannLiouvilleIntegral_const (E := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : a + 1 ≤ b + 1) (isFractionalScale_exp (a + 1) (b + 1)) (1 : ℝ)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hconst
  simpa [psiRiemannLiouvilleIntegral_def, smul_eq_mul, Real.deriv_exp] using hconst
private lemma scalar_unit_dml_at_zero {μ : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    delayedMittagLeffler (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 1) μ (1 / 2) 1 t 0 =
      1 := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨ht0, le_rfl⟩, sub_zero]
  by_cases hlt1 : t < 1
  · rw [delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one ht0 hlt1]
    simp_rw [Finset.sum_singleton]
    refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left ht0]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [delayedMatrixCoeff_zero_left_succ, zero_mul, zero_add, Fin.sum_univ_one]; simp
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left ht0,
        delayedMatrixCoeff_one_zero]; norm_num
  · have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp hlt1)
    subst ht_eq
    rw [delayBox_fin1_const_pair (c := (1 : ℝ)) zero_lt_one le_rfl (by norm_num)]
    refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
    · rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
        delayedMittagLefflerTerm_def, delaySum_zero, delaySum_fin1_const, Nat.cast_one, one_mul,
        add_zero, zero_add, ite_eq_left zero_le_one, ite_eq_left le_rfl]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hpos : ((j + 1 : ℕ) : ℝ) * (1 / 2) + 1 - 1 ≠ 0 := by
        have hj : (0 : ℝ) < (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      have hk0 : delayedMatrixCoeff (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (fun _ ↦ 1) (j + 2) 0 = 0 := by
        rw [delayedMatrixCoeff_zero_left_succ, zero_mul, zero_add, Fin.sum_univ_one]; simp
      rw [sub_self, Real.zero_rpow hpos, zero_div, zero_smul, add_zero, hk0, smul_zero]
    · rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
        delayedMittagLefflerTerm_def, delaySum_zero, delaySum_fin1_const, Nat.cast_one, one_mul,
        add_zero, zero_add, ite_eq_left zero_le_one, ite_eq_left (by norm_num : (0 : ℝ) + 1 ≤ 1),
        delayedMatrixCoeff_one_zero]
      have h10 : delayedMatrixCoeff (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (fun _ ↦ 1) 1 (fun _ ↦ 1) =
          0 := by
        rw [delayedMatrixCoeff_one_eq_sum, ite_eq_right fin1_zero_ne_one.symm, zero_add,
          Fin.sum_univ_one]; simp
      rw [h10, smul_zero, add_zero]; norm_num
end Helpers
/-! ### 1. Eq. (7) Boundary Discrepancy (`main.tex` lines 214–221) -/
section BoundaryRecurrence
/-- Literal boundary condition `Q₁(ι) = 0` for `ι ≠ 0` (`main.tex` line 220) contradicts
Eq. (7) at `j = 0` whenever `A ≠ 0`. -/
theorem paperLiteralCoeff_boundary_contradiction :
    ∃ (A : Fin 1 → ℝ) (B : ℝ) (F : Fin 1 → ℝ),
      paperLiteralCoeff A B F 1 (fun _ ↦ 1) ≠
        B * paperLiteralCoeff A B F 0 (fun _ ↦ 1) +
          F 0 * paperLiteralCoeff A B F 0 0 + A 0 * paperLiteralCoeff A B F 1 0 ∧
      delayedMatrixCoeff A B F 1 (fun _ ↦ 1) ≠ paperLiteralCoeff A B F 1 (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ 1, 0, fun _ ↦ 0, ?_, ?_⟩
  · rw [paperLiteralCoeff_one, ite_eq_right fin1_zero_ne_one.symm, paperLiteralCoeff_zero,
      paperLiteralCoeff_zero, paperLiteralCoeff_one, ite_eq_left rfl]; norm_num
  · have hdm : delayedMatrixCoeff (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (fun _ ↦ 0) 1 (fun _ ↦ 1) = 1 := by
      rw [delayedMatrixCoeff_one_eq_sum, ite_eq_right fin1_zero_ne_one.symm, Fin.sum_univ_one]
      simp [fin1_update_one_zero, delayedMatrixCoeff_one_zero]
    rw [hdm, paperLiteralCoeff_one, ite_eq_right fin1_zero_ne_one.symm]; norm_num
/-- `delayedMatrixCoeff` resolves the boundary discrepancy and satisfies Eq. (7). -/
theorem delayedMatrixCoeff_boundary_satisfies (A : Fin 1 → ℝ) (B : ℝ) (F : Fin 1 → ℝ) :
    delayedMatrixCoeff A B F 1 (fun _ ↦ 1) =
      B * delayedMatrixCoeff A B F 0 (fun _ ↦ 1) +
        F 0 * delayedMatrixCoeff A B F 0 0 + A 0 * delayedMatrixCoeff A B F 1 0 := by
  simpa [Fin.sum_univ_one, fin1_update_one_zero] using
    delayedMatrixCoeff_succ_eq_recurrence A B F (j := 0) (ι := fun _ ↦ 1)
      (Or.inr fin1_zero_ne_one.symm)

end BoundaryRecurrence

/-! ### 2. Theorem 4 at Delay Lattice Points (`main.tex` lines 262–302) -/

section LemmaEssential

private lemma coeff_unit_delay (k : ℕ) (ι : Fin 1 → ℕ) :
    delayedMatrixCoeff (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1) (k + 1) ι =
      if ι 0 = k then 1 else 0 := by
  induction k generalizing ι with
  | zero =>
    rw [delayedMatrixCoeff_zero_left_one]
    by_cases h : ι 0 = 0
    · rw [ite_eq_left h, ite_eq_left ((fin1_iota_eq_zero_iff ι).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h ((fin1_iota_eq_zero_iff ι).mp heq))]
  | succ k ih =>
    rw [delayedMatrixCoeff_zero_left_succ, zero_mul, zero_add, Fin.sum_univ_one]
    by_cases hm : 0 < ι 0
    · rw [ite_eq_left hm, one_mul, ih, Function.update_self]
      by_cases hk : ι 0 = k + 1 <;> [rw [ite_eq_left (by omega), ite_eq_left hk];
        rw [ite_eq_right (by omega), ite_eq_right hk]]
    · rw [ite_eq_right hm, ite_eq_right (by omega)]

private lemma kernel_unit_delay_eval_zero {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1) (fun _ ↦ 1) id (1 / 2) 1 t 0 =
      1 + (max 0 (t - 1)) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
  have hs_id : MonotoneOn (id : ℝ → ℝ) (Icc 0 (max t 0)) := fun _ _ _ _ h ↦ h
  rw [delayedMittagLeffler_eq_tsum_sum _ _ _ (fun _ ↦ zero_le_one) (by norm_num) ht0 le_rfl hs_id]
  have hterm0 : (∑' k : ℕ, delayedMittagLefflerTerm (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1)
      (fun _ ↦ 1) id (1 / 2) 1 t 0 k 0) = 1 := by
    refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left ht0,
        coeff_unit_delay, smul_eq_mul, Pi.zero_apply, ite_eq_right hk.symm, mul_zero]
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left ht0,
        coeff_unit_delay, smul_eq_mul]; norm_num
  by_cases ht1 : 1 ≤ t
  · rw [sub_zero, delayBox_fin1_const_pair (c := (1 : ℝ)) zero_lt_one ht1 (by linarith)]
    simp_rw [Finset.sum_pair fin1_zero_ne_one]
    have hterm1 : (∑' k : ℕ, delayedMittagLefflerTerm (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1)
        (fun _ ↦ 1) id (1 / 2) 1 t 0 k (fun _ ↦ 1)) =
        (t - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
      refine (tsum_eq_single 1 fun k hk ↦ ?_).trans ?_
      · rw [delayedMittagLefflerTerm_def, delaySum_fin1_const, Nat.cast_one, one_mul, zero_add,
          ite_eq_left ht1, coeff_unit_delay, smul_eq_mul, ite_eq_right hk.symm, mul_zero]
      · rw [delayedMittagLefflerTerm_def, delaySum_fin1_const, Nat.cast_one, one_mul, zero_add,
          ite_eq_left ht1, coeff_unit_delay, smul_eq_mul, ite_eq_left rfl, mul_one]; norm_num
    rw [hterm0, hterm1, max_eq_right (sub_nonneg.mpr ht1)]
  · rw [sub_zero, delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one ht0 (not_le.mp ht1)]
    simp_rw [Finset.sum_singleton]
    rw [hterm0, max_eq_left (sub_nonpos.mpr (not_le.mp ht1).le), Real.zero_rpow (by norm_num),
      zero_div, add_zero]

private lemma kernel_unit_delay_eval_one_one :
    delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1) (fun _ ↦ 1) id (1 / 2) 1 1 1 = 1 := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨zero_le_one, zero_le_one⟩, sub_self, delayBox_zero]
  simp_rw [Finset.sum_singleton]
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
  · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left le_rfl,
      coeff_unit_delay, smul_eq_mul, Pi.zero_apply, ite_eq_right hk.symm, mul_zero]
  · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left le_rfl,
      coeff_unit_delay, smul_eq_mul]; norm_num

/-- Counterexample to Theorem 4 (`main.tex` lines 262–302) at `t = 1`. -/
theorem thm_lemmaessential_counterexample_at_lattice :
    let W : ℝ → ℝ := fun t ↦
      delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1) (fun _ ↦ 1) id (1 / 2) 1 t 0
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale id 0 2 ∧ (1 : ℝ) ∈ Ioo 0 2 ∧
      ¬ DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - 1 / 2) 0 id (fun s ↦ W s - W 0)) 1 ∧
      psiRiemannLiouvilleDeriv (1 / 2) 0 id (fun s ↦ W s - W 0) 1 ≠
        0 * W 1 + 1 * delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1)
          (fun _ ↦ 1) id (1 / 2) 1 1 1 ∧
      psiCaputoDeriv (1 / 2) 0 id W 1 ≠
        0 * W 1 + 1 * delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1)
          (fun _ ↦ 1) id (1 / 2) 1 1 1 := by
  intro W
  have hW0 : W 0 = 1 := by
    dsimp only [W]; rw [kernel_unit_delay_eval_zero le_rfl (by norm_num)]; norm_num
  have hW_sub : ∀ s ∈ Ico (0 : ℝ) 2,
      W s - W 0 = (max 0 (s - 1)) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := fun s hs ↦ by
    rw [hW0]; dsimp only [W]; rw [kernel_unit_delay_eval_zero hs.1 hs.2]; ring
  have hG_le : ∀ x : ℝ, x ≤ 1 →
      psiRiemannLiouvilleIntegral (1 - 1 / 2) 0 id (fun s ↦ W s - W 0) x = 0 := fun x hx ↦ by
    rw [psiRiemannLiouvilleIntegral_congr (g := (0 : ℝ → ℝ)) fun s hs ↦ ?_,
      psiRiemannLiouvilleIntegral_zero]
    rw [hW_sub s ⟨hs.1.le, (hs.2.trans_le hx).trans (by norm_num)⟩,
      max_eq_left (sub_nonpos.mpr (hs.2.le.trans hx)), Real.zero_rpow (by norm_num), zero_div,
      Pi.zero_apply]
  have hG_gt : ∀ x ∈ Ioo (1 : ℝ) 2,
      psiRiemannLiouvilleIntegral (1 - 1 / 2) 0 id (fun s ↦ W s - W 0) x = x - 1 := fun x hx ↦ by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, psiRiemannLiouvilleIntegral_id,
      riemannLiouvilleIntegral_def]
    let g0 : ℝ → ℝ := fun s ↦ ((x - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) •
      ((s - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2))
    have hae : (fun s ↦ ((x - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • (W s - W 0))
        =ᵐ[volume.restrict (Ioo 0 x)] (Ioo 1 x).indicator g0 := by
      have hne1 : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) x), s ≠ 1 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1] with s hs hs1
      rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · rw [indicator_of_notMem (fun h : s ∈ Ioo 1 x ↦ hlt.not_ge h.1.le),
          hW_sub s ⟨hs.1.le, hs.2.trans hx.2⟩, max_eq_left (sub_nonpos.mpr hlt.le),
          Real.zero_rpow (by norm_num), zero_div, smul_zero]
      · rw [indicator_of_mem (⟨hgt, hs.2⟩ : s ∈ Ioo 1 x),
          hW_sub s ⟨hs.1.le, hs.2.trans hx.2⟩, max_eq_right (sub_pos.mpr hgt).le]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left zero_le_one)]
    have hpull : ∫ s in Ioo 1 x, g0 s = (Real.Gamma (3 / 2))⁻¹ *
        riemannLiouvilleIntegral (1 / 2) 1 (fun s ↦ (s - 1) ^ (1 / 2 : ℝ)) x := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [g0]; rw [smul_eq_mul, smul_eq_mul]; ring
    have hG32 : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG2 : Real.Gamma (1 / 2 + 1 / 2 + 1) = 1 := by
      rw [show (1 / 2 + 1 / 2 + 1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]; norm_num
    rw [hpull, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) hx.1, hG2,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one, div_one, inv_mul_cancel_left₀ hG32]
  have hnot_diff : ¬ DifferentiableAt ℝ
      (psiRiemannLiouvilleIntegral (1 - 1 / 2) 0 id (fun s ↦ W s - W 0)) 1 := by
    intro hd
    let G := psiRiemannLiouvilleIntegral (1 - 1 / 2) 0 id (fun s ↦ W s - W 0)
    change DifferentiableAt ℝ G 1 at hd
    have hd0 : deriv G 1 = 0 := tendsto_nhds_unique
      (by simpa [div_eq_inv_mul] using hd.hasDerivAt.tendsto_slope_zero_left)
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ by
        dsimp only [G]
        rw [hG_le (1 + t) (by linarith [mem_Iio.mp ht]), hG_le 1 le_rfl, sub_self, mul_zero]))
    have hd1 : deriv G 1 = 1 := tendsto_nhds_unique
      (by simpa [div_eq_inv_mul] using hd.hasDerivAt.tendsto_slope_zero_right)
      (tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_mem_nhdsWithin,
          (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))]
          with t ht1 ht2
        have hx : 1 + t ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [mem_Ioi.mp ht1], by linarith [ht2.2]⟩
        dsimp only [G]
        rw [hG_gt (1 + t) hx, hG_le 1 le_rfl, add_sub_cancel_left, sub_zero,
          inv_mul_cancel₀ (mem_Ioi.mp ht1).ne'])
    linarith
  have hrl_ne : psiRiemannLiouvilleDeriv (1 / 2) 0 id (fun s ↦ W s - W 0) 1 ≠
      0 * W 1 + 1 * delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1)
        (fun _ ↦ 1) id (1 / 2) 1 1 1 := by
    rw [psiRiemannLiouvilleDeriv_def, deriv_zero_of_not_differentiableAt hnot_diff,
      smul_zero, kernel_unit_delay_eval_one_one]; norm_num
  have hcap : psiCaputoDeriv (1 / 2) 0 id W 1 = 0 := by
    rw [psiCaputoDeriv_def]
    refine (psiRiemannLiouvilleIntegral_congr (g := (0 : ℝ → ℝ)) fun s hs ↦ ?_).trans
      (psiRiemannLiouvilleIntegral_zero _ _ _ _)
    have hev : W =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦ by
        dsimp only [W]
        rw [kernel_unit_delay_eval_zero hu.1.le (hu.2.trans (by norm_num)),
          max_eq_left (sub_nonpos.mpr hu.2.le), Real.zero_rpow (by norm_num), zero_div, add_zero]
    rw [hev.deriv_eq, deriv_const, smul_zero, Pi.zero_apply]
  have hcap_ne : psiCaputoDeriv (1 / 2) 0 id W 1 ≠
      0 * W 1 + 1 * delayedMittagLeffler (0 : Fin 1 → ℝ) 0 (fun _ ↦ 1)
        (fun _ ↦ 1) id (1 / 2) 1 1 1 := by
    rw [hcap, kernel_unit_delay_eval_one_one]; norm_num
  exact ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 2,
    ⟨zero_lt_one, by norm_num⟩, hnot_diff, hrl_ne, hcap_ne⟩
end LemmaEssential
/-! ### 3. Corollary 5 (`main.tex` lines 305–318) -/
section CorollaryOne
/-- Literal solution candidate from Corollary 5 (`main.tex` lines 305–318). -/
@[expose] noncomputable def cor1Candidate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then
    (delayedMittagLeffler A B F r μ α 1 t 0 -
      ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m) (φ 0)
  else φ t
lemma cor1Candidate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (t : ℝ) :
    cor1Candidate A B F r μ α φ t = if 0 ≤ t then
      (delayedMittagLeffler A B F r μ α 1 t 0 -
        ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m) (φ 0) else φ t := rfl
private lemma nilpotent_coeff_zero_and_one (k : ℕ) :
    delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) matE11 0 (k + 1) 0 =
      (if k = 0 then 1 else matE11) ∧
    delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) matE11 0 (k + 1) (fun _ ↦ 1) = matE01 := by
  induction k with
  | zero =>
    refine ⟨delayedMatrixCoeff_one_zero _ _ _, ?_⟩
    rw [delayedMatrixCoeff_one_eq_sum, ite_eq_right fin1_zero_ne_one.symm, zero_add,
      Fin.sum_univ_one, ite_eq_left zero_lt_one, fin1_update_one_zero,
      delayedMatrixCoeff_one_zero, mul_one]
  | succ k ih =>
    have h11 : matE11 * matE11 = matE11 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matE11]
    have h0 : delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) matE11 0 (k + 2) 0 = matE11 := by
      rw [delayedMatrixCoeff_succ_eq_recurrence _ _ _ (Or.inl (Nat.succ_ne_zero k)),
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Pi.zero_apply, add_zero, not_lt_zero, ↓reduceIte, ih.1]
      split_ifs <;> simp [h11]
    refine ⟨h0, ?_⟩
    rw [delayedMatrixCoeff_succ_eq_recurrence _ _ _ (Or.inl (Nat.succ_ne_zero k)),
      Fin.sum_univ_one, Fin.sum_univ_one, ite_eq_left zero_lt_one, ite_eq_left zero_lt_one,
      fin1_update_one_zero, ih.2, h0]
    have h10 : matE11 * matE01 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matE01, matE11]
    have h01 : matE01 * matE11 = matE01 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matE01, matE11]
    simp [h10, h01]

private lemma nilpotent_kernel_at_e0 {μ : ℝ → ℝ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht_lt : t - s < 2) (ht2 : t ≤ 2) (hμ : MonotoneOn μ (Icc 0 2)) :
    delayedMittagLeffler (fun _ : Fin 1 ↦ matrixOp matE01) (matrixOp matE11) 0
      (fun _ ↦ 1) μ (1 / 2) 1 t s vecE0 = vecE0 := by
  let r : Fin 1 → ℝ := fun _ ↦ 1
  have hμ' : MonotoneOn μ (Icc 0 (max t s)) :=
    hμ.mono (Icc_subset_Icc_right (max_le ht2 (hst.trans ht2)))
  ext i
  rw [show (0 : Fin 1 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) =
      fun _ ↦ matrixOp (0 : Matrix (Fin 2) (Fin 2) ℝ) from funext fun _ ↦ by simp,
    delayedMittagLeffler_fin2_eval _ _ _ r (fun _ ↦ zero_le_one) (by norm_num) ht hs hμ' vecE0 i]
  have hbox : ∀ k : ℕ, (∑ ι ∈ delayBox r (t - s), if s + delaySum r ι ≤ t then
        ((μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * (1 / 2) + 1 - 1) /
          Real.Gamma ((k : ℝ) * (1 / 2) + 1)) *
          (((delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) matE11 0 (k + 1) ι).mulVec vecE0) i)
      else 0) = if k = 0 then vecE0 i else 0 := fun k ↦ by
    have h0_mem : (0 : Fin 1 → ℕ) ∈ delayBox r (t - s) :=
      (mem_delayBox_iff (fun _ ↦ zero_lt_one)).mpr (by simpa using sub_nonneg.mpr hst)
    refine (Finset.sum_eq_single 0 (fun ι hι hι0 ↦ ?_)
      (fun hnot ↦ absurd h0_mem hnot)).trans ?_
    · split_ifs with hle
      · have hle2 : (ι 0 : ℝ) < 2 := by
          have := (mem_delayBox_iff (fun _ ↦ zero_lt_one)).mp hι
          rw [delaySum_fin1_const, mul_one] at this; linarith
        have hlt2 : ι 0 < 2 := by exact_mod_cast hle2
        have h1 : ι = (fun _ ↦ 1) := (fin1_iota_eq_one_iff ι).mpr (by
          have hn0 : ι 0 ≠ 0 := fun h ↦ hι0 ((fin1_iota_eq_zero_iff ι).mpr h)
          omega)
        rw [h1, (nilpotent_coeff_zero_and_one k).2]; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, matE01, vecE0]
      · rfl
    · rw [delaySum_zero, add_zero, ite_eq_left hst, (nilpotent_coeff_zero_and_one k).1]
      split_ifs with hk
      · subst hk; norm_num [Matrix.one_mulVec]
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, matE11, vecE0]
  exact (tsum_congr hbox).trans (tsum_ite_eq 0 _)

/-- Counterexample to Corollary 5 (`main.tex` lines 305–318) when $\mu(t) = t^2 + t$ is
nonlinear, even with $F = 0$, $g = 0$, and constant $\varphi$. -/
theorem cor1_counterexample_nonlinear_scale :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let A : Fin 1 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := fun _ ↦ matrixOp matE01
    let B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := matrixOp matE11
    let μ : ℝ → ℝ := fun t ↦ t ^ 2 + t
    let φ : ℝ → (Fin 2 → ℝ) := fun _ ↦ vecE1
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧ IsFractionalScale μ 0 (3 / 2) ∧
      ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) (3 / 2) μ r A B 0 φ 0
        (cor1Candidate A B 0 r μ (1 / 2) φ) := by
  intro r A B μ φ
  let w := cor1Candidate A B 0 r μ (1 / 2) φ
  have hμ32 : IsFractionalScale μ 0 (3 / 2) :=
    quad_scale_isFractionalScale.mono (Icc_subset_Icc_right (by norm_num))
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, hμ32, contDiffOn_const, fun hsol ↦ ?_⟩
  have hvol2 := linear_volterra_coord0_at (by norm_num) hμ32 continuousOn_const hsol fun s ↦ by
    simp [neutralLinearRhs_def, B, matrixOp_apply, Matrix.mulVec, dotProduct, matE11]
  change w (3 / 2) 0 - w (3 / 2 - 1) 1 = neutralDiff r A w 0 0 at hvol2
  have hw_neg : w (-1) = vecE1 := by dsimp only [w, cor1Candidate]; rw [ite_eq_right (by norm_num)]
  have hw0 : w 0 = vecE1 := by
    dsimp only [w, cor1Candidate]
    rw [ite_eq_left le_rfl, Fin.sum_univ_one, sub_apply,
      show (delayedMittagLeffler A B 0 r μ (1 / 2) 1 0 (r 0) * A 0) (φ 0) =
        delayedMittagLeffler A B 0 r μ (1 / 2) 1 0 (r 0) (A 0 (φ 0)) from rfl,
      delayedMittagLeffler_zero_zero _ _ _ _ _ (by norm_num),
      delayedMittagLeffler_zero_pos _ _ _ _ _ _ (by norm_num : (0 : ℝ) < r 0),
      zero_apply, one_apply_eq_self, sub_zero]
  have hnd0 : neutralDiff r A w 0 0 = -1 := by
    simp [neutralDiff_def, hw0, hw_neg, A, matrixOp_apply, Matrix.mulVec, dotProduct, matE01,
      vecE1, r]
  have hμ_mono : MonotoneOn μ (Icc 0 2) := quad_scale_isFractionalScale.strictMonoOn.monotoneOn
  have hAe1 : matE01.mulVec vecE1 = vecE0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, matE01, vecE1, vecE0]
  have hw32_0 : w (3 / 2) 0 =
      (∑' k : ℕ, (7 / 4 : ℝ) ^ ((k : ℝ) * (1 / 2)) / Real.Gamma ((k : ℝ) * (1 / 2) + 1)) - 1 := by
    dsimp only [w, cor1Candidate]
    rw [ite_eq_left (by norm_num), Fin.sum_univ_one, sub_apply,
      show (delayedMittagLeffler A B 0 r μ (1 / 2) 1 (3 / 2) (r 0) * A 0) (φ 0) =
        delayedMittagLeffler A B 0 r μ (1 / 2) 1 (3 / 2) (r 0) (A 0 (φ 0)) from rfl,
      Pi.sub_apply]
    have hX : (delayedMittagLeffler A B 0 r μ (1 / 2) 1 (3 / 2) (r 0)) (A 0 vecE1) = vecE0 := by
      simp only [A, r, matrixOp_apply, hAe1]
      exact nilpotent_kernel_at_e0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hμ_mono
    rw [hX, show vecE0 0 = 1 by simp [vecE0]]
    congr 1
    rw [show (0 : Fin 1 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) =
        fun _ ↦ matrixOp (0 : Matrix (Fin 2) (Fin 2) ℝ) from funext fun _ ↦ by simp,
      delayedMittagLeffler_fin2_eval _ _ _ r (fun _ ↦ zero_le_one) (by norm_num) (by norm_num)
        le_rfl (hμ_mono.mono (Icc_subset_Icc_right (by norm_num))) vecE1 0, sub_zero,
      show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl,
      delayBox_fin1_const_pair (c := (1 : ℝ)) zero_lt_one (by norm_num) (by norm_num)]
    have hsum_k : ∀ k : ℕ, (∑ ι ∈ ({0, fun _ ↦ 1} : Finset (Fin 1 → ℕ)),
        if 0 + delaySum (fun _ : Fin 1 ↦ 1) ι ≤ 3 / 2 then
          ((μ (3 / 2) - μ (0 + delaySum (fun _ : Fin 1 ↦ 1) ι)) ^ ((k : ℝ) * (1 / 2) + 1 - 1) /
            Real.Gamma ((k : ℝ) * (1 / 2) + 1)) *
            (((delayedMatrixCoeff (fun _ ↦ matE01) matE11 0 (k + 1) ι).mulVec vecE1) 0)
        else 0) = (7 / 4 : ℝ) ^ ((k : ℝ) * (1 / 2)) / Real.Gamma ((k : ℝ) * (1 / 2) + 1) :=
      fun k ↦ by
        rw [Finset.sum_pair fin1_zero_ne_one, delaySum_zero, delaySum_fin1_const, Nat.cast_one,
          one_mul, add_zero, zero_add, ite_eq_left (by norm_num),
          ite_eq_left (by norm_num : (1 : ℝ) ≤ 3 / 2), (nilpotent_coeff_zero_and_one k).1,
          (nilpotent_coeff_zero_and_one k).2, hAe1, show vecE0 0 = 1 by simp [vecE0], mul_one]
        have hz : (((if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else matE11)).mulVec vecE1) 0 =
            0 := by split_ifs <;> simp [Matrix.mulVec, dotProduct, matE11, vecE1]
        rw [hz, mul_zero, zero_add]; norm_num [μ]
    exact (tsum_congr hsum_k).trans rfl
  have hw12_1 : w (3 / 2 - 1) 1 =
      ∑' k : ℕ, (3 / 4 : ℝ) ^ ((k : ℝ) * (1 / 2)) / Real.Gamma ((k : ℝ) * (1 / 2) + 1) := by
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    dsimp only [w, cor1Candidate]
    rw [ite_eq_left (by norm_num), Fin.sum_univ_one, sub_apply,
      show (delayedMittagLeffler A B 0 r μ (1 / 2) 1 (1 / 2) (r 0) * A 0) (φ 0) =
        delayedMittagLeffler A B 0 r μ (1 / 2) 1 (1 / 2) (r 0) (A 0 (φ 0)) from rfl,
      Pi.sub_apply,
      delayedMittagLeffler_of_lt _ _ _ _ _ _ _ (by norm_num : (1 / 2 : ℝ) < r 0),
      zero_apply, Pi.zero_apply, sub_zero,
      show (0 : Fin 1 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) =
        fun _ ↦ matrixOp (0 : Matrix (Fin 2) (Fin 2) ℝ) from funext fun _ ↦ by simp,
      delayedMittagLeffler_fin2_eval _ _ _ r (fun _ ↦ zero_le_one) (by norm_num) (by norm_num)
        le_rfl (hμ_mono.mono (Icc_subset_Icc_right (by norm_num))) vecE1 1, sub_zero,
      show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl,
      delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one (by norm_num) (by norm_num)]
    simp_rw [Finset.sum_singleton]
    have hsum_k : ∀ k : ℕ, (if 0 + delaySum (fun _ : Fin 1 ↦ 1) 0 ≤ 1 / 2 then
          ((μ (1 / 2) - μ (0 + delaySum (fun _ : Fin 1 ↦ 1) 0)) ^ ((k : ℝ) * (1 / 2) + 1 - 1) /
            Real.Gamma ((k : ℝ) * (1 / 2) + 1)) *
            (((delayedMatrixCoeff (fun _ ↦ matE01) matE11 0 (k + 1) 0).mulVec vecE1) 1)
        else 0) = (3 / 4 : ℝ) ^ ((k : ℝ) * (1 / 2)) / Real.Gamma ((k : ℝ) * (1 / 2) + 1) :=
      fun k ↦ by
        rw [delaySum_zero, add_zero, ite_eq_left (by norm_num), (nilpotent_coeff_zero_and_one k).1]
        have h1 : (((if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else matE11)).mulVec vecE1) 1 =
            1 := by split_ifs <;> simp [Matrix.mulVec, dotProduct, matE11, vecE1]
        rw [h1, mul_one]; norm_num [μ]
    exact tsum_congr hsum_k
  rw [hnd0, hw32_0, hw12_1] at hvol2
  have hs34 : Summable fun k : ℕ ↦
      (3 / 4 : ℝ) ^ ((k : ℝ) * (1 / 2)) / Real.Gamma ((k : ℝ) * (1 / 2) + 1) :=
    (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1
      ((3 / 4 : ℝ) ^ (1 / 2 : ℝ))).summable.congr fun k ↦ by
      rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
        mul_comm (1 / 2 : ℝ) (k : ℝ)]
  have hs74 : Summable fun k : ℕ ↦
      (7 / 4 : ℝ) ^ ((k : ℝ) * (1 / 2)) / Real.Gamma ((k : ℝ) * (1 / 2) + 1) :=
    (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1
      ((7 / 4 : ℝ) ^ (1 / 2 : ℝ))).summable.congr fun k ↦ by
      rw [← Real.rpow_natCast ((7 / 4 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
        mul_comm (1 / 2 : ℝ) (k : ℝ)]
  have hlt_tsum := hs34.tsum_lt_tsum (i := 1) (fun k ↦
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity))
      (Real.Gamma_pos_of_pos (by positivity)).le)
    (div_lt_div_of_pos_right (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) hs74
  linarith

/-- Counterexample to Corollary 5 when $F \ne 0$. -/
theorem cor1_counterexample_nonzero_F :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let F : Fin 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ 1
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧ IsFractionalScale id 0 2 ∧
      ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 2 id r 0 0 F φ 0 (cor1Candidate 0 0 F r id (1 / 2) φ) := by
  intro r F φ
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 2,
    contDiffOn_const, fun hsol ↦ ?_⟩
  have hvol := (isLinearNeutralSol_iff_volterra (by norm_num) (by norm_num)
    (isFractionalScale_id 0 2) (fun _ ↦ zero_le_one) continuousOn_const).mp hsol
  have hvol_half := hvol.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have hw_half : cor1Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r id (1 / 2) φ (1 / 2) = 1 := by
    rw [cor1Candidate, ite_eq_left (by norm_num), Fin.sum_univ_one]
    simp only [Pi.zero_apply, mul_zero, sub_zero, φ]
    rw [show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl, show F = fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)
      from rfl, scalar_unit_dml_at_zero (t := 1 / 2) (by norm_num) (by norm_num),
      one_apply_eq_self]
  have hw0 : cor1Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r id (1 / 2) φ 0 = 1 := by
    rw [cor1Candidate, ite_eq_left le_rfl, Fin.sum_univ_one]
    simp only [Pi.zero_apply, mul_zero, sub_zero, φ]
    rw [delayedMittagLeffler_zero_zero (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r id
      (by norm_num : (0 : ℝ) < 1 / 2), one_apply_eq_self]
  have hrhs : EqOn (neutralLinearRhs (fun _ : Fin 1 ↦ 1) 0 (fun _ ↦ 1) (0 : ℝ → ℝ)
      (cor1Candidate 0 0 F r id (1 / 2) φ)) (fun _ ↦ (1 : ℝ)) (Ioo 0 (1 / 2)) := fun s hs ↦ by
    have hsm : s - r 0 ∈ Icc (-delayRadius r) 0 :=
      ⟨by linarith [hs.1, le_delayRadius r 0], by simp only [r]; linarith [hs.2]⟩
    have hweq := hvol.2.1 hsm
    dsimp only [r, F, φ] at hweq ⊢
    simp only [neutralLinearRhs_def, zero_apply, zero_add, Fin.sum_univ_one, one_apply_eq_self,
      hweq]; norm_num
  dsimp only [r, F, φ] at hw_half hw0
  rw [neutralDiff_def, neutralDiff_def, hw_half, hw0] at hvol_half
  simp only [Pi.zero_apply, zero_apply, Finset.sum_const_zero, sub_zero] at hvol_half
  change (1 : ℝ) = 1 + psiRiemannLiouvilleIntegral (1 / 2) 0 id (neutralLinearRhs
    (fun _ : Fin 1 ↦ 1) 0 (fun _ ↦ 1) (0 : ℝ → ℝ) (cor1Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0
      (fun _ ↦ 1) (fun _ ↦ 1) id (1 / 2) (fun _ ↦ 1))) (1 / 2) at hvol_half
  have hint_eq : psiRiemannLiouvilleIntegral (1 / 2) 0 id (neutralLinearRhs (fun _ : Fin 1 ↦ 1) 0
      (fun _ ↦ 1) (0 : ℝ → ℝ) (cor1Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (fun _ ↦ 1)
        (fun _ ↦ 1) id (1 / 2) (fun _ ↦ 1))) (1 / 2) =
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
    dsimp only [F, r, φ] at hrhs
    rw [psiRiemannLiouvilleIntegral_congr hrhs, psiRiemannLiouvilleIntegral_const (by norm_num)
      (by norm_num) (isFractionalScale_id 0 (1 / 2))]
    norm_num [smul_eq_mul]
  rw [hint_eq] at hvol_half
  have hpos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  linarith

/-- Counterexample to Corollary 5 when $g \ne 0$. -/
theorem cor1_counterexample_nonzero_g :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale id 0 1 ∧ ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) ∧
      ¬ IsLinearNeutralSol (1 / 2) 1 id (fun _ : Fin 1 ↦ 1) 0 0 0 0 (fun _ ↦ 1)
        (cor1Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id (1 / 2) 0) := by
  let r : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1,
    continuousOn_const, fun hsol ↦ ?_⟩
  have hvol := (isLinearNeutralSol_iff_volterra (by norm_num) (by norm_num)
    (isFractionalScale_id 0 1) (fun _ ↦ zero_le_one) continuousOn_const).mp hsol
  have hvol1 := hvol.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hw_zero : cor1Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 0 r id (1 / 2) 0 = 0 := by
    ext t; rw [cor1Candidate]; split_ifs <;> simp
  have hrhs : neutralLinearRhs r (0 : ℝ →L[ℝ] ℝ) 0 (fun _ ↦ 1) 0 = fun _ ↦ (1 : ℝ) := by
    ext s; simp [neutralLinearRhs_def]
  dsimp only [r] at hw_zero hrhs
  rw [hw_zero, hrhs, neutralDiff_zero, Pi.zero_apply, Pi.zero_apply,
    psiRiemannLiouvilleIntegral_const (by norm_num) zero_le_one (isFractionalScale_id 0 1)] at hvol1
  have hpos : 0 < (1 - 0 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  simp only [id_eq, smul_eq_mul, mul_one] at hvol1; linarith

private lemma caputo_anchor_contradiction (w : ℝ → ℝ)
    (hw_nonneg : ∀ t : ℝ, 0 ≤ t → w t = 0) (hw_neg : ∀ t : ℝ, t < 0 → w t = t)
    (hsol : IsLinearNeutralSol (1 / 2) 1 id (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 id 0 w) : False := by
  let r : Fin 1 → ℝ := fun _ ↦ 1
  have hvol := (isLinearNeutralSol_iff_volterra (by norm_num) (by norm_num)
    (isFractionalScale_id 0 1) (fun _ ↦ zero_le_one) continuousOn_const).mp hsol
  have hvol_half := hvol.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have hrhs0 : neutralLinearRhs r (0 : ℝ →L[ℝ] ℝ) 0 0 w = 0 := by
    ext s; simp [neutralLinearRhs_def]
  dsimp only [r] at hrhs0
  change neutralDiff (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) w (1 / 2) =
    neutralDiff (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) w 0 +
      psiRiemannLiouvilleIntegral (1 / 2) 0 id
        (neutralLinearRhs (fun _ : Fin 1 ↦ 1) 0 0 0 w) (1 / 2) at hvol_half
  rw [hrhs0, psiRiemannLiouvilleIntegral_zero, add_zero, neutralDiff_def, neutralDiff_def,
    Fin.sum_univ_one, Fin.sum_univ_one] at hvol_half
  simp only [one_apply_eq_self, zero_sub] at hvol_half
  rw [hw_nonneg (1 / 2) (by norm_num), hw_nonneg 0 le_rfl,
    hw_neg (1 / 2 - 1) (by norm_num), hw_neg (-1) (by norm_num)] at hvol_half
  norm_num at hvol_half
/-- Counterexample to Corollary 5 when $\varphi$ is non-constant. -/
theorem cor1_counterexample_nonconst_phi :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale id 0 1 ∧ ContDiffOn ℝ 1 id (Icc (-delayRadius (fun _ : Fin 1 ↦ 1)) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 1 id (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 0 0 id 0
        (cor1Candidate (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id (1 / 2) id) :=
  ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1, contDiffOn_id,
    fun hsol ↦ caputo_anchor_contradiction _
      (fun t ht ↦ by simp [cor1Candidate, ht])
      (fun t ht ↦ by simp [cor1Candidate, not_le.mpr ht]) hsol⟩
end CorollaryOne
/-! ### 4. Theorem 7 for Non-Affine $\mu$ (`main.tex` lines 345–401) -/
section TheoremEssential
/-- Literal inhomogeneous candidate from Theorem 7 (`main.tex` line 348). -/
@[expose] noncomputable def thmEssentialCandidate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then
    ∫ s in Ioo 0 t, deriv μ s • delayedMittagLeffler A B F r μ α α t s (g s)
  else 0
lemma thmEssentialCandidate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (g : ℝ → E) (t : ℝ) :
    thmEssentialCandidate A B F r μ α g t = if 0 ≤ t then
      ∫ s in Ioo 0 t, deriv μ s • delayedMittagLeffler A B F r μ α α t s (g s) else 0 := rfl
private lemma nilpotent_pure_coeff_zero_and_one (k : ℕ) :
    delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) 0 0 (k + 1) 0 = (if k = 0 then 1 else 0) ∧
    delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) 0 0 (k + 1) (fun _ ↦ 1) =
      (if k = 0 then matE01 else 0) := by
  cases k with
  | zero =>
    refine ⟨by rw [delayedMatrixCoeff_one_zero, ite_eq_left rfl], ?_⟩
    rw [delayedMatrixCoeff_one_eq_sum, ite_eq_right fin1_zero_ne_one.symm, zero_add,
      Fin.sum_univ_one, ite_eq_left zero_lt_one, fin1_update_one_zero,
      delayedMatrixCoeff_one_zero, mul_one, ite_eq_left rfl]
  | succ j =>
    have hz : ∀ ι', delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) 0 0 (j + 2) ι' = 0 := fun ι' ↦ by
      rw [delayedMatrixCoeff_succ_succ]
      have hfun : (fun ι'' : Fin 1 → ℕ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) *
          delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) 0 0 (j + 1) ι'' +
          ∑ m : Fin 1, if 0 < ι'' m then (0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) m *
            delayedMatrixCoeff (fun _ : Fin 1 ↦ matE01) 0 0 (j + 1)
              (Function.update ι'' m (ι'' m - 1)) else 0) = 0 := by ext ι'' p q; simp
      rw [hfun, neutralResolve_zero_fun]
    exact ⟨by simp [hz 0], by simp [hz (fun _ ↦ 1)]⟩

/-- Counterexample to Theorem 7 (`main.tex` lines 345–401) for $\mu = \exp$. -/
theorem thm_essential_counterexample_nonlinear_scale :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let A : Fin 1 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := fun _ ↦ matrixOp matE01
    let g : ℝ → (Fin 2 → ℝ) := fun _ ↦ vecE1
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧
      IsFractionalScale Real.exp 0 (3 / 2) ∧ ContinuousOn g (Icc 0 (3 / 2)) ∧
      ¬ IsLinearNeutralSol (1 / 2) (3 / 2) Real.exp r A 0 0 0 g
        (thmEssentialCandidate A 0 0 r Real.exp (1 / 2) g) := by
  intro r A g
  let w := thmEssentialCandidate A 0 0 r Real.exp (1 / 2) g
  have hψ32 : IsFractionalScale Real.exp 0 (3 / 2) := isFractionalScale_exp 0 (3 / 2)
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, hψ32, continuousOn_const, fun hsol ↦ ?_⟩
  have hvol2 := linear_volterra_coord0_at (by norm_num) hψ32 continuousOn_const hsol fun s ↦ by
    simp [neutralLinearRhs_def, g, vecE1]
  change w (3 / 2) 0 - w (3 / 2 - 1) 1 = neutralDiff r A w 0 0 at hvol2
  have hw0 : w 0 = 0 := by
    dsimp only [w, thmEssentialCandidate]; rw [ite_eq_left le_rfl, Ioo_self, setIntegral_empty]
  have hw_neg : w (-1) = 0 := by
    dsimp only [w, thmEssentialCandidate]; rw [ite_eq_right (by norm_num)]
  have hnd0 : neutralDiff r A w 0 0 = 0 := by
    simp [neutralDiff_def, hw0, hw_neg, A, matrixOp_apply, matE01, r]
  have hμ_mono : MonotoneOn Real.exp (Icc 0 (3 / 2)) := hψ32.strictMonoOn.monotoneOn
  have hAe1 : matE01.mulVec vecE1 = vecE0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, matE01, vecE1, vecE0]
  have hX_half : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      delayedMittagLeffler A 0 0 r Real.exp (1 / 2) (1 / 2) (1 / 2) s vecE1 =
        ((Real.exp (1 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • vecE1 :=
    fun s hs ↦ by
      ext i
      rw [show (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = matrixOp 0 from by simp,
        show (0 : Fin 1 → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = fun _ ↦ matrixOp 0 from
          funext fun _ ↦ by simp,
        delayedMittagLeffler_fin2_eval _ _ _ r (fun _ ↦ zero_le_one) (by norm_num) (by norm_num)
          hs.1.le (hμ_mono.mono (Icc_subset_Icc_right (max_le (by norm_num) (by linarith [hs.2]))))
          vecE1 i,
        show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl,
        delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one (by linarith [hs.2])
          (by linarith [hs.1])]
      simp_rw [Finset.sum_singleton]
      have hsum_k : ∀ k : ℕ, (if s + delaySum (fun _ : Fin 1 ↦ 1) 0 ≤ 1 / 2 then
            ((Real.exp (1 / 2) - Real.exp (s + delaySum (fun _ : Fin 1 ↦ 1) 0)) ^
              ((k : ℝ) * (1 / 2) + 1 / 2 - 1) / Real.Gamma ((k : ℝ) * (1 / 2) + 1 / 2)) *
              (((delayedMatrixCoeff (fun _ ↦ matE01) 0 0 (k + 1) 0).mulVec vecE1) i) else 0) =
          if k = 0 then ((Real.exp (1 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) /
            Real.Gamma (1 / 2)) * vecE1 i else 0 := fun k ↦ by
        rw [delaySum_zero, add_zero, ite_eq_left hs.2.le, (nilpotent_pure_coeff_zero_and_one k).1]
        cases k with
        | zero => norm_num [Matrix.one_mulVec]
        | succ j =>
          rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (Nat.succ_ne_zero j),
            Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
      exact (tsum_congr hsum_k).trans ((tsum_ite_eq 0 _).trans (by simp [smul_eq_mul]))
  have hw_half_1 : w (3 / 2 - 1) 1 = (Real.exp (1 / 2) - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    dsimp only [w, thmEssentialCandidate]; rw [ite_eq_left (by norm_num)]
    have hcongr : Set.EqOn
        (fun s ↦ deriv Real.exp s •
          delayedMittagLeffler A 0 0 r Real.exp (1 / 2) (1 / 2) (1 / 2) s (g s))
        (fun s ↦ (((Real.exp (1 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
          deriv Real.exp s) • vecE1) (Ioo 0 (1 / 2)) := fun s hs ↦ by
      dsimp only [g]; rw [hX_half s hs, smul_smul, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← psiRiemannLiouvilleIntegral_def]
    have hconst := psiRiemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (isFractionalScale_exp 0 (1 / 2)) vecE1
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hconst
    rw [hconst]; simp [vecE1, Real.exp_zero, smul_eq_mul]
  have hX32_eq : ∀ s ∈ Ioo (0 : ℝ) (3 / 2), s ≠ 1 / 2 →
      delayedMittagLeffler A 0 0 r Real.exp (1 / 2) (1 / 2) (3 / 2) s vecE1 =
        ((Real.exp (3 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • vecE1 +
          ((Ioo 0 (1 / 2)).indicator (fun u ↦
            (Real.exp (3 / 2) - Real.exp (u + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) s) •
            vecE0 := by
    intro s hs hs1; ext i
    rw [show (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = matrixOp 0 from by simp,
      show (0 : Fin 1 → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = fun _ ↦ matrixOp 0 from
        funext fun _ ↦ by simp,
      delayedMittagLeffler_fin2_eval _ _ _ r (fun _ ↦ zero_le_one) (by norm_num) (by norm_num)
        hs.1.le (hμ_mono.mono (Icc_subset_Icc_right (max_le le_rfl hs.2.le))) vecE1 i,
      show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl]
    have hsum_k : ∀ k : ℕ, (∑ ι ∈ delayBox (fun _ : Fin 1 ↦ 1) (3 / 2 - s),
        if s + delaySum (fun _ : Fin 1 ↦ 1) ι ≤ 3 / 2 then
          ((Real.exp (3 / 2) - Real.exp (s + delaySum (fun _ : Fin 1 ↦ 1) ι)) ^
            ((k : ℝ) * (1 / 2) + 1 / 2 - 1) / Real.Gamma ((k : ℝ) * (1 / 2) + 1 / 2)) *
            (((delayedMatrixCoeff (fun _ ↦ matE01) 0 0 (k + 1) ι).mulVec vecE1) i) else 0) =
        if k = 0 then ((Real.exp (3 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) /
            Real.Gamma (1 / 2)) * vecE1 i +
          ((Ioo 0 (1 / 2)).indicator (fun u ↦
            (Real.exp (3 / 2) - Real.exp (u + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) s) *
            vecE0 i else 0 := fun k ↦ by
      rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · rw [delayBox_fin1_const_pair (c := (1 : ℝ)) zero_lt_one (by linarith) (by linarith [hs.1]),
          Finset.sum_pair fin1_zero_ne_one, delaySum_zero, add_zero, delaySum_fin1_const,
          Nat.cast_one, one_mul, ite_eq_left hs.2.le, ite_eq_left (by linarith : s + 1 ≤ 3 / 2),
          (nilpotent_pure_coeff_zero_and_one k).1, (nilpotent_pure_coeff_zero_and_one k).2]
        cases k with
        | zero =>
          rw [ite_eq_left rfl, ite_eq_left rfl, indicator_of_mem (⟨hs.1, hlt⟩ : s ∈ Ioo 0 (1 / 2)),
            Matrix.one_mulVec, hAe1]; norm_num
        | succ j =>
          rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (Nat.succ_ne_zero j),
            ite_eq_right (Nat.succ_ne_zero j), Matrix.zero_mulVec, Pi.zero_apply, mul_zero,
            mul_zero, add_zero]
      · rw [delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one (by linarith [hs.2])
          (by linarith)]
        simp_rw [Finset.sum_singleton]
        rw [delaySum_zero, add_zero, ite_eq_left hs.2.le, (nilpotent_pure_coeff_zero_and_one k).1]
        cases k with
        | zero =>
          rw [ite_eq_left rfl, indicator_of_notMem (fun h : s ∈ Ioo 0 (1 / 2) ↦ hgt.not_gt h.2),
            Matrix.one_mulVec]; norm_num
        | succ j =>
          rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (Nat.succ_ne_zero j),
            Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
    exact (tsum_congr hsum_k).trans ((tsum_ite_eq 0 _).trans (by simp [Pi.add_apply, smul_eq_mul]))
  have hint_shift : IntegrableOn (fun s ↦ (((Real.exp (3 / 2) - Real.exp (s + 1)) ^
      ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * deriv Real.exp (s + 1)) • vecE0)
      (Ioo 0 (1 / 2)) := by
    have h132 := psiRiemannLiouvilleIntegrable_of_continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
      (isFractionalScale_exp 1 (3 / 2))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ vecE0) (Icc 1 (3 / 2)))
    rw [psiRiemannLiouvilleIntegrable_iff] at h132
    have hiv := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      h132).comp_add_right 1
    rw [sub_self, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hiv
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hiv
  have hint_base : IntegrableOn (fun s ↦ (((Real.exp (3 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) /
      Real.Gamma (1 / 2)) * deriv Real.exp s) • vecE1) (Ioo 0 (3 / 2)) :=
    psiRiemannLiouvilleIntegrable_of_continuousOn (by norm_num) hψ32
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ vecE1) (Icc 0 (3 / 2)))
  have hint_part2 : IntegrableOn (fun s ↦ (deriv Real.exp s * (Ioo 0 (1 / 2)).indicator (fun u ↦
      (Real.exp (3 / 2) - Real.exp (u + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) s) • vecE0)
      (Ioo 0 (3 / 2)) := by
    have hIoo_nm : NullMeasurableSet (Ioo (0 : ℝ) (1 / 2)) volume :=
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1 / 2)).nullMeasurableSet
    have hind : IntegrableOn ((Ioo (0 : ℝ) (1 / 2)).indicator (fun s ↦ Real.exp (-1) •
        (((Real.exp (3 / 2) - Real.exp (s + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
          deriv Real.exp (s + 1)) • vecE0)) (Ioo 0 (3 / 2)) := by
      rw [integrableOn_indicator_iff hIoo_nm,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (by norm_num))]
      exact hint_shift.smul (Real.exp (-1))
    refine hind.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    by_cases hs : s ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hs, indicator_of_mem hs, smul_smul, Real.deriv_exp]
      congr 1; rw [← mul_assoc, mul_comm (Real.exp (-1)), mul_assoc, ← Real.exp_add]
      have hs' : -1 + (s + 1) = s := by ring
      rw [hs', mul_comm]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero, zero_smul]
  have hae_w32 : (fun s ↦ deriv Real.exp s •
      delayedMittagLeffler A 0 0 r Real.exp (1 / 2) (1 / 2) (3 / 2) s (g s))
      =ᵐ[volume.restrict (Ioo 0 (3 / 2))]
      fun s ↦ (((Real.exp (3 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
          deriv Real.exp s) • vecE1 +
        (deriv Real.exp s * (Ioo 0 (1 / 2)).indicator (fun u ↦
          (Real.exp (3 / 2) - Real.exp (u + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) s) •
          vecE0 := by
    have hne1 : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (3 / 2)), s ≠ 1 / 2 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1] with s hs hs1
    dsimp only [g]
    rw [hX32_eq s hs hs1, smul_add, smul_smul, smul_smul, mul_comm (deriv Real.exp s)]
  have hw32_0 : w (3 / 2) 0 =
      Real.exp (-1) * ((Real.exp (3 / 2) - Real.exp 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)) := by
    dsimp only [w, thmEssentialCandidate]
    have hint_w32 := (hint_base.add hint_part2).congr hae_w32.symm
    rw [ite_eq_left (by norm_num), pi_proj_setIntegral hint_w32 0,
      integral_congr_ae (hae_w32.mono fun s h ↦ congrFun h 0)]
    have heq0 : (fun s ↦ ((((Real.exp (3 / 2) - Real.exp s) ^ ((1 / 2 : ℝ) - 1) /
          Real.Gamma (1 / 2)) * deriv Real.exp s) • vecE1 +
        (deriv Real.exp s * (Ioo 0 (1 / 2)).indicator (fun u ↦
          (Real.exp (3 / 2) - Real.exp (u + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) s) •
          vecE0) 0) =
        (Ioo 0 (1 / 2)).indicator (fun s ↦ Real.exp (-1) *
          (((Real.exp (3 / 2) - Real.exp (s + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
            deriv Real.exp (s + 1))) := by
      ext s
      have he10 : vecE1 0 = 0 := by simp [vecE1]
      have he00 : vecE0 0 = 1 := by simp [vecE0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he10, he00, mul_zero, mul_one, zero_add]
      by_cases hs : s ∈ Ioo (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem hs, indicator_of_mem hs, Real.deriv_exp, ← mul_assoc,
          mul_comm (Real.exp (-1)), mul_assoc, ← Real.exp_add]
        have hs' : -1 + (s + 1) = s := by ring
        rw [hs', mul_comm]
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
    rw [heq0, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by norm_num)), integral_const_mul]
    congr 1
    have hexp := exp_shift_rl_eval (a := 0) (b := 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, zero_add] at hexp
    exact hexp
  have hfact : Real.exp (3 / 2) - Real.exp 1 = Real.exp 1 * (Real.exp (1 / 2) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; norm_num
  have hrel : Real.exp (-1) * (Real.exp (3 / 2) - Real.exp 1) ^ (1 / 2 : ℝ) =
      Real.exp (-1 / 2) * (Real.exp (1 / 2) - 1) ^ (1 / 2 : ℝ) := by
    rw [hfact, Real.mul_rpow (Real.exp_pos 1).le
      (sub_nonneg.mpr (Real.one_le_exp (by norm_num))), ← Real.exp_mul, one_mul, ← mul_assoc,
      ← Real.exp_add]
    congr 2; norm_num
  have hpos_rhs : 0 < (Real.exp (1 / 2) - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))) _)
      (Real.Gamma_pos_of_pos (by norm_num))
  have hexp_lt : Real.exp (-1 / 2) < 1 := by
    simpa using Real.exp_lt_exp.mpr (by norm_num : (-1 / 2 : ℝ) < 0)
  rw [hnd0, hw32_0, hw_half_1, ← mul_div_assoc, hrel, mul_div_assoc] at hvol2
  have hlt := mul_lt_mul_of_pos_right hexp_lt hpos_rhs
  linarith
end TheoremEssential
/-! ### 5. Theorem 8 & Corollary 9 (`main.tex` lines 410–463) -/
section TheoremEssentialTwoAndSoncor
/-- Literal candidate from Theorem 8 (`main.tex` line 413). -/
@[expose] noncomputable def thmEssential2Candidate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then
    ∑ j : Fin d, ∫ s in Ioo (-r j) 0, deriv μ s •
      delayedMittagLeffler A B F r μ α α t (r j + s)
        (F j (φ s) + A j (psiCaputoDeriv α 0 μ φ s))
  else φ t
lemma thmEssential2Candidate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (t : ℝ) :
    thmEssential2Candidate A B F r μ α φ t = if 0 ≤ t then
      ∑ j : Fin d, ∫ s in Ioo (-r j) 0, deriv μ s •
        delayedMittagLeffler A B F r μ α α t (r j + s)
          (F j (φ s) + A j (psiCaputoDeriv α 0 μ φ s)) else φ t := rfl
/-- Literal candidate from Corollary 9 (`main.tex` lines 458–461). -/
@[expose] noncomputable def soncorCandidate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ g : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then
    (delayedMittagLeffler A B F r μ α 1 t 0 -
      ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m) (φ 0) +
      (∫ s in Ioo 0 t, deriv μ s • delayedMittagLeffler A B F r μ α α t s (g s)) +
      ∑ m : Fin d, ∫ s in Ioo (-r m) 0, deriv μ s •
        delayedMittagLeffler A B F r μ α α t (s + r m)
          (F m (φ s) + A m (psiCaputoDeriv α 0 μ φ s))
  else φ t
lemma soncorCandidate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ g : ℝ → E) (t : ℝ) :
    soncorCandidate A B F r μ α φ g t = if 0 ≤ t then
      (delayedMittagLeffler A B F r μ α 1 t 0 -
        ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m) (φ 0) +
        (∫ s in Ioo 0 t, deriv μ s • delayedMittagLeffler A B F r μ α α t s (g s)) +
        ∑ m : Fin d, ∫ s in Ioo (-r m) 0, deriv μ s •
          delayedMittagLeffler A B F r μ α α t (s + r m)
            (F m (φ s) + A m (psiCaputoDeriv α 0 μ φ s)) else φ t := rfl
/-- Counterexample to Theorem 8 (`main.tex` lines 410–416) for missing
$\varphi(0)$. -/
theorem thm_essential2_counterexample_missing_phi0 :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ 1
    let w := thmEssential2Candidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 0 r id (1 / 2) φ
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧ IsFractionalScale id 0 1 ∧
      ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0) ∧
      ¬ ContinuousOn w (Icc (-delayRadius r) 1) ∧
      ¬ IsLinearNeutralSol (1 / 2) 1 id r 0 0 0 φ 0 w := by
  intro r φ w
  have hw_nonneg : ∀ t : ℝ, 0 ≤ t → w t = 0 := fun t ht ↦ by
    dsimp only [w, thmEssential2Candidate]; rw [ite_eq_left ht]; simp
  have hnot_cont : ¬ ContinuousOn w (Icc (-delayRadius r) 1) := by
    intro hc
    have hdr : delayRadius r = 1 :=
      le_antisymm ((delayRadius_le_iff zero_le_one).mpr fun _ ↦ le_rfl) (le_delayRadius r 0)
    have hca : ContinuousAt w 0 :=
      (hc 0 ⟨by linarith [hdr], zero_le_one⟩).continuousAt
        (Icc_mem_nhds (by linarith [hdr]) zero_lt_one)
    have htend0 : Tendsto w (𝓝[<] 0) (𝓝 0) := by
      simpa [hw_nonneg 0 le_rfl] using hca.tendsto.mono_left nhdsWithin_le_nhds
    have htend1 : Tendsto w (𝓝[<] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ by
        dsimp only [w, thmEssential2Candidate]; rw [ite_eq_right (not_le.mpr (mem_Iio.mp ht))])
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend0 htend1
    norm_num at h01
  exact ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1,
    contDiffOn_const, hnot_cont, fun hsol ↦ hnot_cont (isLinearNeutralSol_iff.mp hsol).1⟩

/-- Counterexample to Theorem 8 (`main.tex` lines 410–416) for the
$0^+$-anchored $\psi$-Caputo history integrand. -/
theorem thm_essential2_counterexample_caputo_anchor :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale id 0 1 ∧ ContDiffOn ℝ 1 id (Icc (-delayRadius (fun _ : Fin 1 ↦ 1)) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 1 id (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 0 0 id 0
        (thmEssential2Candidate (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id (1 / 2)
          id) :=
  ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1, contDiffOn_id,
    fun hsol ↦ caputo_anchor_contradiction _ (fun t ht ↦ by
      rw [thmEssential2Candidate, ite_eq_left ht, Fin.sum_univ_one]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [psiCaputoDeriv_of_le hs.2.le]; simp)
      (fun t ht ↦ by rw [thmEssential2Candidate, ite_eq_right (not_le.mpr ht)]; rfl) hsol⟩
/-- Counterexample to Corollary 9 (`main.tex` lines 456–463) for the
$0^+$-anchored $\psi$-Caputo history integrand. -/
theorem soncor_counterexample_caputo_anchor :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale id 0 1 ∧ ContDiffOn ℝ 1 id (Icc (-delayRadius (fun _ : Fin 1 ↦ 1)) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 1 id (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 0 0 id 0
        (soncorCandidate (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id (1 / 2) id 0) :=
  ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1, contDiffOn_id,
    fun hsol ↦ caputo_anchor_contradiction _ (fun t ht ↦ by
      rw [soncorCandidate, ite_eq_left ht, Fin.sum_univ_one, Fin.sum_univ_one]
      have hzero : ∫ s in Ioo (-1 : ℝ) 0, deriv id s • delayedMittagLeffler
          (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id (1 / 2) (1 / 2) t (s + 1)
          ((0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (id s) +
            (1 : ℝ →L[ℝ] ℝ) (psiCaputoDeriv (1 / 2) 0 id id s)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        rw [psiCaputoDeriv_of_le hs.2.le]; simp
      rw [hzero]; simp)
      (fun t ht ↦ by rw [soncorCandidate, ite_eq_right (not_le.mpr ht)]; rfl) hsol⟩

/-- Counterexample showing Corollary 9 still fails for $\mu = \exp$ even when
$\varphi \equiv 1$ is constant, $A = 0$, $B = 0$, $F = 1$, and $g = 0$. -/
theorem soncor_counterexample_nonlinear_scale_const_phi :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale Real.exp (-1) 1 ∧
      ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-delayRadius (fun _ : Fin 1 ↦ 1)) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 1 Real.exp (fun _ : Fin 1 ↦ 1) 0 0 (fun _ ↦ 1)
        (fun _ ↦ 1) 0 (soncorCandidate 0 0 (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ))
          (fun _ ↦ 1) Real.exp (1 / 2) (fun _ ↦ 1) 0) := by
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let F : Fin 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ 1
  let φ : ℝ → ℝ := fun _ ↦ 1
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_exp (-1) 1,
    contDiffOn_const, fun hsol ↦ ?_⟩
  have hψ01 : IsFractionalScale Real.exp 0 1 := isFractionalScale_exp 0 1
  have hvol := (isLinearNeutralSol_iff_volterra (by norm_num) (by norm_num) hψ01
    (fun _ ↦ zero_le_one) continuousOn_const).mp hsol
  have hvol1 := hvol.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hw0 : soncorCandidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r Real.exp (1 / 2) φ 0 0 = 1 := by
    rw [soncorCandidate, ite_eq_left le_rfl, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Pi.zero_apply, mul_zero, sub_zero, Ioo_self, setIntegral_empty, add_zero, φ]
    rw [delayedMittagLeffler_zero_zero (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r Real.exp
      (by norm_num : (0 : ℝ) < 1 / 2)]
    have hzero : ∫ s in Ioo (-1 : ℝ) 0, deriv Real.exp s •
        delayedMittagLeffler (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r Real.exp (1 / 2) (1 / 2) 0 (s + 1)
          (F 0 1 + (0 : ℝ →L[ℝ] ℝ) (psiCaputoDeriv (1 / 2) 0 Real.exp φ s)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [delayedMittagLeffler_of_lt _ _ _ _ _ _ _ (by linarith [hs.1])]; simp
    rw [hzero, add_zero, one_apply_eq_self]
  have hX10 : delayedMittagLeffler (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r Real.exp (1 / 2) 1 1 0 = 1 :=
    scalar_unit_dml_at_zero zero_le_one le_rfl
  have hX1s : ∀ s ∈ Ioo (-1 : ℝ) 0,
      delayedMittagLeffler (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r Real.exp (1 / 2) (1 / 2) 1 (s + 1) =
        ((Real.exp 1 - Real.exp (s + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • 1 := by
    intro s hs
    rw [delayedMittagLeffler_def, ite_eq_left ⟨zero_le_one, by linarith [hs.1]⟩,
      show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl,
      delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one (by linarith [hs.2])
        (by linarith [hs.1])]
    simp_rw [Finset.sum_singleton]
    refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left (by linarith [hs.2])]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hk0 : delayedMatrixCoeff (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F (j + 2) 0 = 0 := by
        rw [delayedMatrixCoeff_zero_left_succ, zero_mul, zero_add, Fin.sum_univ_one]; simp
      rw [hk0, smul_zero]
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left (by linarith [hs.2]),
        delayedMatrixCoeff_one_zero]; norm_num
  have hw1 : soncorCandidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 F r Real.exp (1 / 2) φ 0 1 =
      1 + Real.exp (-1) * ((Real.exp 1 - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)) := by
    rw [soncorCandidate, ite_eq_left zero_le_one, Fin.sum_univ_one, Fin.sum_univ_one, hX10]
    simp only [Pi.zero_apply, mul_zero, sub_zero, one_apply_eq_self, smul_zero, add_zero, φ,
      psiCaputoDeriv_const, map_zero, F, r]
    rw [setIntegral_const, smul_zero, add_zero]
    have hcongr : Set.EqOn
        (fun s ↦ deriv Real.exp s •
          delayedMittagLeffler (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 1) Real.exp
            (1 / 2) (1 / 2) 1 (s + 1) 1)
        (fun s ↦ Real.exp (-1) *
          (((Real.exp 1 - Real.exp (s + 1)) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
            deriv Real.exp (s + 1))) (Ioo (-1) 0) := fun s hs ↦ by
      dsimp only [F, r] at hX1s; dsimp only
      have hexp_s : Real.exp s = Real.exp (-1) * Real.exp (s + 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hX1s s hs, smul_apply, one_apply_eq_self, smul_eq_mul, smul_eq_mul, Real.deriv_exp,
        mul_one, hexp_s]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    have hexp := exp_shift_rl_eval (a := -1) (b := 0) (by norm_num)
    simp only [zero_add, neg_add_cancel, Real.exp_zero, Real.deriv_exp] at hexp
    simp_rw [Real.deriv_exp]; rw [hexp]
  have hrhs : EqOn (neutralLinearRhs (fun _ : Fin 1 ↦ 1) 0 (fun _ ↦ 1) 0
      (soncorCandidate 0 0 (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) Real.exp (1 / 2) (fun _ ↦ 1) 0))
      (fun _ ↦ (1 : ℝ)) (Ioo 0 1) := fun s hs ↦ by
    have hsm : s - (1 : ℝ) ∈ Icc (-delayRadius (fun _ : Fin 1 ↦ (1 : ℝ))) 0 :=
      ⟨by linarith [hs.1, le_delayRadius (fun _ : Fin 1 ↦ (1 : ℝ)) 0], by linarith [hs.2]⟩
    have hweq : soncorCandidate (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 1) Real.exp
        (1 / 2) (fun _ ↦ 1) 0 (s - 1) = 1 := hvol.2.1 hsm
    simp only [neutralLinearRhs_def, zero_apply, zero_add, Fin.sum_univ_one, one_apply_eq_self,
      hweq]; norm_num
  dsimp only [r, F, φ] at hw1 hw0
  rw [neutralDiff_def, neutralDiff_def, hw1, hw0] at hvol1
  simp only [Pi.zero_apply, zero_apply, Finset.sum_const_zero, sub_zero] at hvol1
  change 1 + Real.exp (-1) * ((Real.exp 1 - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)) =
    1 + psiRiemannLiouvilleIntegral (1 / 2) 0 Real.exp (neutralLinearRhs (fun _ : Fin 1 ↦ 1) 0
      (fun _ ↦ 1) 0 (soncorCandidate 0 0 (fun _ ↦ 1) (fun _ ↦ 1) Real.exp (1 / 2)
      (fun _ ↦ 1) 0)) 1 at hvol1
  rw [psiRiemannLiouvilleIntegral_congr hrhs,
    psiRiemannLiouvilleIntegral_const (by norm_num) zero_le_one hψ01 (1 : ℝ),
    Real.exp_zero, smul_eq_mul, mul_one, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hvol1
  have hpos : 0 < (Real.exp 1 - 1) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)) _)
      (Real.Gamma_pos_of_pos (by norm_num))
  have hexp_eq : Real.exp (-1) = 1 := mul_right_cancel₀ hpos.ne' (by linarith)
  have hexp_lt : Real.exp (-1) < 1 := by simp
  linarith

end TheoremEssentialTwoAndSoncor

/-! ### 6. Lemma 11 (`main.tex` lines 494–504) -/

section LemmaEql

/-- Counterexample to Lemma 11 (`main.tex` lines 494–504) for
$\beta = \alpha \in (0, 1)$. -/
theorem lemma_eql_counterexample_singular :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1) ∧
      IsFractionalScale id 0 1 ∧
      (id (1 : ℝ) - id 0) *
          ‖delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 (fun _ ↦ 1) id (1 / 2) (1 / 2) 1 0‖ <
        ∫ s in Ioo (0 : ℝ) 1,
          ‖delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 (fun _ ↦ 1) id (1 / 2) (1 / 2) 1 s‖ *
            deriv id s := by
  let r : Fin 1 → ℝ := fun _ ↦ 1
  have heval_oo : ∀ s ∈ Ioo (0 : ℝ) 1,
      delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 r id (1 / 2) (1 / 2) 1 s =
        (1 - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) := fun s hs ↦ by
    rw [delayedMittagLeffler_def, ite_eq_left ⟨zero_le_one, hs.1.le⟩,
      show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl,
      delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one (by linarith [hs.2])
        (by linarith [hs.1])]
    simp_rw [Finset.sum_singleton]
    have hbox : ∀ k : ℕ, delayedMittagLefflerTerm (0 : Fin 1 → ℝ) 0 0 r id (1 / 2) (1 / 2) 1 s k 0 =
        if k = 0 then (1 - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) else 0 := fun k ↦ by
      rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left hs.2.le,
        delayedMatrixCoeff_zero_delays, ite_eq_left rfl]
      cases k with
      | zero => norm_num
      | succ j =>
        rw [ite_eq_right (Nat.succ_ne_zero j), zero_pow (Nat.succ_ne_zero j), smul_zero]
    exact (tsum_congr hbox).trans (tsum_ite_eq 0 _)
  have heval0 : delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 r id (1 / 2) (1 / 2) 1 0 =
      1 / Real.Gamma (1 / 2) := by
    rw [delayedMittagLeffler_def, ite_eq_left ⟨zero_le_one, le_rfl⟩, sub_zero,
      show r = fun _ : Fin 1 ↦ (1 : ℝ) from rfl,
      delayBox_fin1_const_pair (c := (1 : ℝ)) zero_lt_one le_rfl (by norm_num)]
    refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
    · rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
        delayedMittagLefflerTerm_def, delaySum_zero, delaySum_fin1_const, Nat.cast_one, one_mul,
        add_zero, zero_add, ite_eq_left zero_le_one, ite_eq_left le_rfl,
        delayedMatrixCoeff_zero_delays, delayedMatrixCoeff_zero_delays, ite_eq_left rfl,
        ite_eq_right fin1_zero_ne_one.symm, zero_pow hk, smul_zero, zero_add, smul_zero]
    · rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
        delayedMittagLefflerTerm_def, delaySum_zero, delaySum_fin1_const, Nat.cast_one, one_mul,
        add_zero, zero_add, ite_eq_left zero_le_one, ite_eq_left (by norm_num : (0 : ℝ) + 1 ≤ 1),
        delayedMatrixCoeff_zero_delays, delayedMatrixCoeff_zero_delays, ite_eq_left rfl,
        ite_eq_right fin1_zero_ne_one.symm, smul_zero, add_zero]; norm_num
  have hrhs : (id (1 : ℝ) - id 0) * ‖delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 r id (1 / 2)
      (1 / 2) 1 0‖ = 1 / Real.Gamma (1 / 2) := by
    rw [heval0, id_eq, id_eq, sub_zero, one_mul, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_pos (Real.Gamma_pos_of_pos (by norm_num))]
  have hlhs : (∫ s in Ioo (0 : ℝ) 1,
      ‖delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 r id (1 / 2) (1 / 2) 1 s‖ * deriv id s) =
      2 / Real.Gamma (1 / 2) := by
    have hcongr : Set.EqOn
        (fun s ↦ ‖delayedMittagLeffler (0 : Fin 1 → ℝ) 0 0 r id (1 / 2) (1 / 2) 1 s‖ *
          deriv id s)
        (fun s ↦ (1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) * deriv id s)
        (Ioo 0 1) := fun s hs ↦ by
      dsimp only
      rw [heval_oo s hs, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
        abs_of_pos (Real.Gamma_pos_of_pos (by norm_num))]; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hconst := psiRiemannLiouvilleIntegral_const (E := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      zero_le_one (isFractionalScale_id 0 1) (1 : ℝ)
    have hG32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have heq_int : (∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) * deriv id s) =
        1 / Real.Gamma (3 / 2) := by
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hconst
      simpa [psiRiemannLiouvilleIntegral_def, smul_eq_mul] using hconst
    rw [heq_int, hG32]; ring
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1, ?_⟩
  dsimp only [r] at hrhs hlhs
  rw [hrhs, hlhs]; exact div_lt_div_of_pos_right (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))

private lemma neg_one_coeff (k : ℕ) (ι : Fin 1 → ℕ) :
    delayedMatrixCoeff (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (k + 1) ι =
      if k = 0 then (-1 : ℝ) ^ ι 0 else 0 := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl]
    suffices hsuff : ∀ n ι', ι' 0 = n →
        delayedMatrixCoeff (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0 1 ι' = (-1 : ℝ) ^ n from
      hsuff (ι 0) ι rfl
    intro n
    induction n with
    | zero =>
      intro ι' h0; rw [(fin1_iota_eq_zero_iff ι').mpr h0, delayedMatrixCoeff_one_zero]; norm_num
    | succ m ihn =>
      intro ι' hm
      have hn0 : ι' ≠ 0 := fun h ↦ by simp [h] at hm
      rw [delayedMatrixCoeff_one_eq_sum, ite_eq_right hn0, zero_add, Fin.sum_univ_one,
        ite_eq_left (by omega : 0 < ι' 0), ihn _ (by simp [hm]), pow_succ']
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), delayedMatrixCoeff_succ_succ]
    have hfun : (fun ι' : Fin 1 → ℕ ↦ (0 : ℝ) *
        delayedMatrixCoeff (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (j + 1) ι' +
        ∑ m : Fin 1, if 0 < ι' m then (0 : Fin 1 → ℝ) m *
          delayedMatrixCoeff (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (j + 1)
            (Function.update ι' m (ι' m - 1)) else 0) = 0 := by ext ι'; simp
    rw [hfun, neutralResolve_zero_fun]

private lemma neg_one_kernel_eval {s : ℝ} (hs0 : 0 ≤ s) (hs45 : s ≤ 4 / 5) :
    delayedMittagLeffler (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (fun _ ↦ 1 / 2) id (1 / 2) 1 (4 / 5) s =
      if s ≤ 3 / 10 then 0 else 1 := by
  have hr_pos : (0 : ℝ) < 1 / 2 := by norm_num
  rw [delayedMittagLeffler_def, ite_eq_left ⟨by norm_num, hs0⟩]
  by_cases hs3 : s ≤ 3 / 10
  · rw [ite_eq_left hs3,
      delayBox_fin1_const_pair (c := (1 / 2 : ℝ)) hr_pos (by linarith) (by linarith)]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
      delayedMittagLefflerTerm_def, delaySum_zero, delaySum_fin1_const, Nat.cast_one, one_mul,
      add_zero, ite_eq_left hs45, ite_eq_left (by linarith : s + 1 / 2 ≤ 4 / 5)]
    cases k with
    | zero => rw [neg_one_coeff, neg_one_coeff]; simp
    | succ j => rw [neg_one_coeff, neg_one_coeff]; simp
  · rw [ite_eq_right hs3, delayBox_fin1_const_singleton (c := (1 / 2 : ℝ)) hr_pos (by linarith)
      (by linarith [not_le.mp hs3])]
    simp_rw [Finset.sum_singleton]
    refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
    · rw [delayedMittagLefflerTerm_def]; split_ifs <;> simp [neg_one_coeff, hk]
    · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left hs45, neg_one_coeff,
        ite_eq_left rfl]; norm_num

/-- Counterexample to Lemma 11 (`main.tex` lines 494–504) for $\beta = 1$ and
$A_0 = -1$. -/
theorem lemma_eql_counterexample_negative_A :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ _ : Fin 1, (0 : ℝ) < 1 / 2) ∧
      IsFractionalScale id 0 (4 / 5) ∧
      (id (4 / 5 : ℝ) - id 0) * ‖delayedMittagLeffler (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0
          (fun _ ↦ 1 / 2) id (1 / 2) 1 (4 / 5) 0‖ <
        ∫ s in Ioo (0 : ℝ) (4 / 5),
          ‖delayedMittagLeffler (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (fun _ ↦ 1 / 2) id
            (1 / 2) 1 (4 / 5) s‖ * deriv id s := by
  let r : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let A : Fin 1 → ℝ := fun _ ↦ -1
  have hder : ∀ x : ℝ, deriv id x = 1 := fun x ↦ deriv_id x
  have hcongr_sub : Set.EqOn
      (fun s ↦ ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s)
      (fun _ ↦ (1 : ℝ)) (Ioo (3 / 10) (4 / 5)) := fun s hs ↦ by
    dsimp only [A, r]
    rw [neg_one_kernel_eval (by linarith [hs.1]) hs.2.le, ite_eq_right (not_le.mpr hs.1), hder s]
    simp
  have hint_all : IntegrableOn
      (fun s ↦ ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s)
      (Ioo (0 : ℝ) (4 / 5)) := by
    have hstep_meas : AEStronglyMeasurable (fun s : ℝ ↦ if s ≤ (3 / 10 : ℝ) then (0 : ℝ) else 1)
        (volume.restrict (Ioo (0 : ℝ) (4 / 5))) :=
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    have hae : (fun s ↦ if s ≤ (3 / 10 : ℝ) then (0 : ℝ) else 1)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) (4 / 5))]
        fun s ↦ ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [A, r]
      rw [neg_one_kernel_eval hs.1.le hs.2.le, hder s, mul_one]; split_ifs <;> simp
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
      (hstep_meas.congr hae) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [A, r]
    rw [Real.norm_eq_abs, hder s, mul_one, abs_norm, neg_one_kernel_eval hs.1.le hs.2.le]
    split_ifs <;> norm_num
  have hle_set : ∫ s in Ioo (3 / 10 : ℝ) (4 / 5),
        ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s ≤
      ∫ s in Ioo (0 : ℝ) (4 / 5),
        ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s :=
    setIntegral_mono_set hint_all (Eventually.of_forall fun s ↦ by
      change 0 ≤ ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s
      rw [hder s, mul_one]; exact norm_nonneg _)
      (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_left (by norm_num) hx)
  have heval_sub : ∫ s in Ioo (3 / 10 : ℝ) (4 / 5),
        ‖delayedMittagLeffler A 0 0 r id (1 / 2) 1 (4 / 5) s‖ * deriv id s = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_sub, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, isFractionalScale_id 0 (4 / 5), ?_⟩
  dsimp only [A, r] at hle_set heval_sub
  rw [neg_one_kernel_eval le_rfl (by norm_num), ite_eq_left (by norm_num), norm_zero, mul_zero]
  linarith
end LemmaEql
/-! ### 7. Remark 14 (`main.tex` lines 541–543) -/
section RemarkKk

/-- Counterexample to strict inequality `‖z t‖ < ε` in Remark 14. -/
theorem remarkkk_counterexample_strict_ineq :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    let w : ℝ → ℝ := fun _ ↦ 0
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧ IsFractionalScale id 0 1 ∧
      ContDiffOn ℝ 1 w (Icc (-delayRadius r) 1) ∧
      IsUlamHyersResidual (1 / 2) 1 1 id r 0 0 0 g w ∧
      ¬ ∃ z : ℝ → ℝ, (∀ t ∈ Ioo 0 1, ‖z t‖ < 1) ∧
        ∀ t ∈ Ioo 0 1,
          psiCaputoDeriv (1 / 2) 0 id (neutralDiff r 0 w) t =
            neutralSemilinearRhs r 0 0 g w t + z t := by
  intro r g w
  have hnd : neutralDiff r (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) w = 0 := by
    ext s; simp [neutralDiff_def, w]
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1,
    contDiffOn_const, ?_, ?_⟩
  · refine isUlamHyersResidual_of_contDiffOn (by norm_num) (by norm_num) (isFractionalScale_id 0 1)
      continuousOn_const (by rw [hnd]; exact contDiffOn_const) fun t _ ↦ ?_
    rw [hnd, psiCaputoDeriv_zero]; simp [neutralSemilinearRhs_def, g]
  · rintro ⟨z, hz_lt, hz_eq⟩
    have hz_half := hz_eq (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hnd, psiCaputoDeriv_zero] at hz_half
    simp only [neutralSemilinearRhs_def, zero_apply, Finset.sum_const_zero, add_zero, zero_add,
      g, Pi.zero_apply] at hz_half
    have h1 : z (1 / 2) = 1 := by linarith
    have hlt := hz_lt (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [h1, norm_one] at hlt; linarith

/-- Counterexample to `z ∈ C^1([0, T], E)` in Remark 14 (`main.tex` lines 541–543). -/
theorem remarkkk_counterexample_not_contDiff :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let w : ℝ → ℝ := id
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧ IsFractionalScale id 0 1 ∧
      ContDiffOn ℝ 1 w (Icc (-delayRadius r) 1) ∧
      IsUlamHyersResidual (1 / 2) 1 10 id r 0 0 0 g w ∧
      ¬ ∃ z : ℝ → ℝ, ContDiffOn ℝ 1 z (Icc 0 1) ∧
        ∀ t ∈ Ioo 0 1,
          psiCaputoDeriv (1 / 2) 0 id (neutralDiff r 0 w) t =
            neutralSemilinearRhs r 0 0 g w t + z t := by
  intro r g w
  have hnd : neutralDiff r (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) w = id := by
    ext s; simp [neutralDiff_def, w]
  have hcap_eval : ∀ t ∈ Ioo (0 : ℝ) 1,
      psiCaputoDeriv (1 / 2) 0 id (neutralDiff r 0 w) t =
        (1 / Real.Gamma (3 / 2)) * t ^ (1 / 2 : ℝ) := fun t ht ↦ by
    rw [hnd]
    have hp := psiCaputoDeriv_sub_rpow (α := 1 / 2) (β := 1) (a := 0) (x := t) (ψ := id)
      (by norm_num) zero_lt_one ht.1 (isFractionalScale_id 0 t)
    have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
      rw [show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hfun : (fun s : ℝ ↦ (id s - id 0) ^ (1 : ℝ)) = id := by ext s; simp
    rw [hfun] at hp
    rw [hp, hG2]; norm_num [one_div]
  have hG32_ge : (1 / 2 : ℝ) ≤ Real.Gamma (3 / 2) := by
    have hrec : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi :=
      (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [Real.two_le_pi])
    rw [hrec, Real.Gamma_one_half_eq]; linarith
  have hG32_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, isFractionalScale_id 0 1,
    contDiffOn_id, ?_, ?_⟩
  · refine isUlamHyersResidual_of_contDiffOn (by norm_num) (by norm_num) (isFractionalScale_id 0 1)
      continuousOn_id (by rw [hnd]; exact contDiffOn_id) fun t ht ↦ ?_
    rw [hcap_eval t ht]
    simp only [neutralSemilinearRhs_def, Pi.zero_apply, zero_apply, Finset.sum_const_zero,
      add_zero, sub_zero, g]
    have hsqrt_le : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
    have hinv_le : 1 / Real.Gamma (3 / 2) ≤ 2 := by rw [div_le_iff₀ hG32_pos]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hG32_pos.le)
      (Real.rpow_nonneg ht.1.le _))]
    calc (1 / Real.Gamma (3 / 2)) * t ^ (1 / 2 : ℝ)
        ≤ 2 * 1 := mul_le_mul hinv_le hsqrt_le (Real.rpow_nonneg ht.1.le _) (by norm_num)
      _ ≤ 10 := by norm_num
  · rintro ⟨z, hz_c1, hz_eq⟩
    have hz_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, z t = (1 / Real.Gamma (3 / 2)) * t ^ (1 / 2 : ℝ) :=
      fun t ht ↦ by
        have h1 := hz_eq t ht; rw [hcap_eval t ht] at h1
        simp only [neutralSemilinearRhs_def, Pi.zero_apply, zero_apply, Finset.sum_const_zero,
          add_zero, zero_add, g] at h1
        linarith
    have hseq_mem : ∀ n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have hsq : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
      exact ⟨div_pos zero_lt_one hden, (div_lt_one hden).mpr (by linarith)⟩
    have hseq_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) atTop
        (𝓝[Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hsq_top : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        have hlim_inv : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hsq_top
        simpa only [one_div] using hlim_inv,
        Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n)⟩
    have hz_seq0 : Tendsto (fun n : ℕ ↦ z ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)) atTop (𝓝 (z 0)) :=
      (hz_c1.continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hseq_tend
    have hz_seq_zero : Tendsto (fun n : ℕ ↦ z ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hval : (fun n : ℕ ↦ z ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)) =
          fun n : ℕ ↦ (1 / Real.Gamma (3 / 2)) * ((n + 2 : ℕ) : ℝ)⁻¹ := by
        ext n; have hn2 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by positivity
        rw [hz_Ioo _ (hseq_mem n), ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_sq hn2, one_div, one_div]
      rw [hval]
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 2))).const_mul (1 / Real.Gamma (3 / 2))
    have hz0 : z 0 = 0 := tendsto_nhds_unique hz_seq0 hz_seq_zero
    have hdiff0 : HasDerivWithinAt z (derivWithin z (Icc 0 1) 0) (Icc 0 1) 0 :=
      ((hz_c1.differentiableOn one_ne_zero) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
    have hseq_ne : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) atTop
        (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_tend.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun n ↦ ⟨Ioo_subset_Icc_self (hseq_mem n), (hseq_mem n).1.ne'⟩⟩
    have hslope_seq : Tendsto (fun n : ℕ ↦ slope z 0 ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)) atTop
        (𝓝 (derivWithin z (Icc 0 1) 0)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hdiff0).comp hseq_ne
    have hslope_eq : (fun n : ℕ ↦ slope z 0 ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)) =
        fun n : ℕ ↦ (1 / Real.Gamma (3 / 2)) * ((n + 2 : ℕ) : ℝ) := by
      ext n; have hn2 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by positivity
      rw [slope_def_field, hz_Ioo _ (hseq_mem n), hz0, sub_zero, sub_zero,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hn2]
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hslope_eq] at hslope_seq
    exact not_tendsto_atTop_of_tendsto_nhds hslope_seq ((tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2)).const_mul_atTop (one_div_pos.mpr hG32_pos))
end RemarkKk
end
end Papers.arxiv_2206_10002
