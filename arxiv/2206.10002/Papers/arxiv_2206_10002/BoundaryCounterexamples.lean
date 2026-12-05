module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "The
   $\mu$-neutral fractional multi-delayed differential equations", arXiv:2206.10002 (v1),
   https://arxiv.org/abs/2206.10002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10002.FullRepresentation
public import Papers.arxiv_2206_10002.SystemDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Boundary Counterexamples for Nonconstant History Beyond the Delay Radius

Constructs explicit $1$-dimensional scalar counterexamples showing that even the $-r_m$-anchored
repaired kernel formulas `homHistoryKernelSol` (**Theorem 8**) and
`variationOfConstantsSol` (**Corollary 9**) fail to solve the linear
$\mu$-neutral fractional multi-delayed system when the initial history $\varphi$ is nonconstant,
$A \neq 0$, and $T > r_m$, even for $\mu = \mathrm{id}$, $B = F = g = 0$, $d = 1$, $r_0 = 1$,
$A_0 = 1$, $\alpha = 1/2$, $T = 2$, and $\varphi = \mathrm{id}$.

## Main declarations

- `Papers.arxiv_2206_10002.homHistoryKernelSol_counterexample_nonconst_phi_gt_delay`:
  counterexample showing `homHistoryKernelSol` fails on $(0, 2)$ for $\varphi = \mathrm{id}$,
  $r_0 = 1$, $A_0 = 1$, $B = F_0 = g = 0$, $\mu = \mathrm{id}$, and $\alpha = 1/2$.
- `Papers.arxiv_2206_10002.variationOfConstantsSol_counterexample_nonconst_phi_gt_delay`:
  matching counterexample for `variationOfConstantsSol`.

## References

* Mustafa Aydin and Nazim I. Mahmudov, *The $\mu$-neutral fractional multi-delayed differential
  equations*, `arXiv:2206.10002v1` (2022), Section 2.2, Theorem 8 and
  Corollary 9.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section Helpers

private lemma fin1_iota_eq_zero_iff (ι : Fin 1 → ℕ) : ι = 0 ↔ ι 0 = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ funext fun m ↦ by rw [Fin.eq_zero m]; exact h⟩

private lemma fin1_iota_eq_one_iff (ι : Fin 1 → ℕ) : ι = (fun _ ↦ 1) ↔ ι 0 = 1 :=
  ⟨fun h ↦ by simp [h], fun h ↦ funext fun m ↦ by rw [Fin.eq_zero m]; exact h⟩

private lemma fin1_zero_ne_one : (0 : Fin 1 → ℕ) ≠ (fun _ ↦ 1) := fun h ↦ by
  have := congrFun h 0; norm_num at this

private lemma delaySum_fin1_const (c : ℝ) (ι : Fin 1 → ℕ) :
    delaySum (fun _ : Fin 1 ↦ c) ι = (ι 0 : ℝ) * c := by
  rw [delaySum_def, Fin.sum_univ_one]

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

private lemma unit_pure_delayedMatrixCoeff (k : ℕ) (ι : Fin 1 → ℕ) :
    delayedMatrixCoeff (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (k + 1) ι =
      if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl]
    suffices hsuff : ∀ n (ι' : Fin 1 → ℕ), ι' 0 = n →
        delayedMatrixCoeff (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 1 ι' = 1 from
      hsuff (ι 0) ι rfl
    intro n
    induction n with
    | zero =>
      intro ι' h0
      rw [(fin1_iota_eq_zero_iff ι').mpr h0, delayedMatrixCoeff_one_zero]
    | succ m ih =>
      intro ι' hm
      have hne : ι' ≠ 0 := fun h ↦ by simp [h] at hm
      rw [delayedMatrixCoeff_one_eq_sum, ite_eq_right hne, zero_add, Fin.sum_univ_one,
        ite_eq_left (by omega : 0 < ι' 0), one_mul, ih _ (by simp [hm])]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), delayedMatrixCoeff_succ_succ]
    have hfun : (fun ι' : Fin 1 → ℕ ↦ (0 : ℝ →L[ℝ] ℝ) *
        delayedMatrixCoeff (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (j + 1) ι' +
        ∑ m : Fin 1, if 0 < ι' m then (0 : Fin 1 → (ℝ →L[ℝ] ℝ)) m *
          delayedMatrixCoeff (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (j + 1)
            (Function.update ι' m (ι' m - 1)) else 0) = 0 := by
      funext ι'; simp
    rw [hfun, neutralResolve_zero_fun]

private lemma psiCaputoDeriv_id_neg_one {s : ℝ} (hs : -1 < s) :
    psiCaputoDeriv (1 / 2) (-1) id id s = (1 / Real.Gamma (3 / 2)) * (s + 1) ^ (1 / 2 : ℝ) := by
  have hfn : (fun t : ℝ ↦ (id t - id (-1)) ^ (1 : ℝ)) = fun t ↦ t + 1 := by
    ext t; simp [Real.rpow_one]
  have hder : ∀ t : ℝ, deriv (fun u : ℝ ↦ (id u - id (-1)) ^ (1 : ℝ)) t = deriv id t := by
    intro t
    rw [hfn, deriv_id t, (hasDerivAt_id' t |>.add_const (1 : ℝ)).deriv]
  have heq : psiCaputoDeriv (1 / 2) (-1) id id s =
      psiCaputoDeriv (1 / 2) (-1) id (fun t ↦ (id t - id (-1)) ^ (1 : ℝ)) s := by
    rw [psiCaputoDeriv_def, psiCaputoDeriv_def]
    exact psiRiemannLiouvilleIntegral_congr fun t _ ↦ by rw [hder t]
  rw [heq, psiCaputoDeriv_sub_rpow (α := 1 / 2) (β := 1) (a := -1) (x := s) (ψ := id)
    (by norm_num) zero_lt_one hs (isFractionalScale_id (-1) s)]
  have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [hG2]
  norm_num [one_div]

private lemma dml_unit_at_one {s : ℝ} (hs1 : -1 < s) (hs0 : s < 0) :
    delayedMittagLeffler (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id
        (1 / 2) (1 / 2) 1 (s + 1) =
      ((-s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨zero_le_one, by linarith⟩,
    show (1 : ℝ) - (s + 1) = -s by ring,
    delayBox_fin1_const_singleton (c := (1 : ℝ)) zero_lt_one (by linarith) (by linarith)]
  simp_rw [Finset.sum_singleton]
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left (by linarith),
      unit_pure_delayedMatrixCoeff (j + 1) 0, ite_eq_right (Nat.succ_ne_zero j), smul_zero]
  · rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left (by linarith),
      unit_pure_delayedMatrixCoeff 0 0, ite_eq_left rfl]
    norm_num

private lemma dml_unit_at_two {s : ℝ} (hs1 : -1 < s) (hs0 : s < 0) :
    delayedMittagLeffler (fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 0 (fun _ ↦ 1) id
        (1 / 2) (1 / 2) 2 (s + 1) =
      ((1 - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) +
        (-s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨by norm_num, by linarith⟩,
    show (2 : ℝ) - (s + 1) = 1 - s by ring,
    delayBox_fin1_const_pair (c := (1 : ℝ)) zero_lt_one (by linarith) (by linarith)]
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
      delayedMittagLefflerTerm_def, unit_pure_delayedMatrixCoeff (j + 1) 0,
      unit_pure_delayedMatrixCoeff (j + 1) (fun _ ↦ 1), ite_eq_right (Nat.succ_ne_zero j)]
    simp
  · rw [Finset.sum_pair fin1_zero_ne_one, delayedMittagLefflerTerm_def,
      delayedMittagLefflerTerm_def, delaySum_zero, delaySum_fin1_const, Nat.cast_one, one_mul,
      add_zero, ite_eq_left (by linarith), ite_eq_left (by linarith : s + 1 + 1 ≤ 2),
      unit_pure_delayedMatrixCoeff 0 0, unit_pure_delayedMatrixCoeff 0 (fun _ ↦ 1),
      ite_eq_left rfl, ← add_smul]
    norm_num
    rw [show (2 : ℝ) - (s + 1) = 1 - s by ring, show (2 : ℝ) - (s + 1 + 1) = -s by ring]

end Helpers

section Counterexamples

/-- Counterexample showing `homHistoryKernelSol` (**Theorem 8**) fails
when the initial history $\varphi$ is nonconstant, $A \neq 0$, and $T > r_m$, even in the scalar
$1$-dimensional case with $\mu = \mathrm{id}$, $B = F = g = 0$, $r_0 = 1$, $A_0 = 1$,
$\alpha = 1/2$, $T = 2$, and $\varphi = \mathrm{id}$. -/
theorem homHistoryKernelSol_counterexample_nonconst_phi_gt_delay :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let A : Fin 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ 1
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧
      IsFractionalScale id 0 2 ∧ ContDiffOn ℝ 1 id (Icc (-delayRadius r) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 2 id r A 0 0 id 0
        (homHistoryKernelSol A 0 0 r id (1 / 2) id) := by
  intro r A
  let w := homHistoryKernelSol A 0 0 r id (1 / 2) id
  have hψ02 : IsFractionalScale id 0 2 := isFractionalScale_id 0 2
  refine ⟨by norm_num, by norm_num, fun _ ↦ zero_lt_one, hψ02, contDiffOn_id, fun hsol ↦ ?_⟩
  have hvol := (isLinearNeutralSol_iff_volterra (by norm_num) (by norm_num) hψ02
    (fun _ ↦ zero_le_one) continuousOn_const).mp hsol
  have hvol2 := hvol.2.2 2 ⟨by norm_num, le_rfl⟩
  change neutralDiff r A w 2 =
    neutralDiff r A w 0 + psiRiemannLiouvilleIntegral (1 / 2) 0 id
      (neutralLinearRhs r 0 0 0 w) 2 at hvol2
  have hrhs0 : neutralLinearRhs r (0 : ℝ →L[ℝ] ℝ) 0 (0 : ℝ → ℝ) w = 0 := by
    ext s; simp [neutralLinearRhs_def]
  rw [hrhs0, psiRiemannLiouvilleIntegral_zero, add_zero] at hvol2
  have hw0 : w 0 = 0 := homHistoryKernelSol_of_nonpos A 0 0 r id (1 / 2) id le_rfl
  have hw_neg1 : w (-1) = -1 :=
    homHistoryKernelSol_of_nonpos A 0 0 r id (1 / 2) id (by norm_num)
  have hnd_diff : w 2 - w 1 = 1 := by
    have h2 : neutralDiff r A w 2 = w 2 - w 1 := by
      simp only [neutralDiff_def, Fin.sum_univ_one, A, r, one_apply_eq_self]
      norm_num
    have h0 : neutralDiff r A w 0 = 1 := by
      simp only [neutralDiff_def, Fin.sum_univ_one, A, r, one_apply_eq_self]
      norm_num [hw0, hw_neg1]
    rw [h2, h0] at hvol2
    exact hvol2
  have hconst_pos : ∀ t : ℝ, 0 < t → constHistoryKernelSol A 0 0 r id (1 / 2) id t = 0 := by
    intro t ht
    rw [constHistoryKernelSol_def, ite_eq_right (not_le.mpr ht), id_eq, map_zero]
  let hval : ℝ → ℝ := fun s ↦ (1 / Real.Gamma (3 / 2)) * (s + 1) ^ (1 / 2 : ℝ)
  let f₁ : ℝ → ℝ := fun s ↦ ((-s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) * hval s
  let gdiff : ℝ → ℝ := fun s ↦ ((1 - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) * hval s
  have hh_cont : ContinuousOn hval (Icc (-1 : ℝ) 0) :=
    continuousOn_const.mul ((continuous_id.add continuous_const).rpow_const
      fun _ ↦ Or.inr (by norm_num)).continuousOn
  have hf1_int : IntegrableOn f₁ (Ioo (-1 : ℝ) 0) := by
    have hrl := psiRiemannLiouvilleIntegrable_of_continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
      (isFractionalScale_id (-1) 0) hh_cont
    rw [psiRiemannLiouvilleIntegrable_iff] at hrl
    refine hrl.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp only [f₁, id_eq, zero_sub, deriv_id, mul_one, smul_eq_mul]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hg_cont : ContinuousOn gdiff (Icc (-1 : ℝ) 0) := by
    refine ContinuousOn.mul ?_ hh_cont
    refine ContinuousOn.div_const ?_ _
    exact (continuousOn_const.sub continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (by dsimp at hs ⊢; linarith [hs.2])
  have hg_int : IntegrableOn gdiff (Ioo (-1 : ℝ) 0) :=
    hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hw1 : w 1 = ∫ s in Ioo (-1 : ℝ) 0, f₁ s := by
    dsimp only [w]
    rw [homHistoryKernelSol_def, hconst_pos 1 zero_lt_one, ite_eq_right (by norm_num), zero_add,
      Fin.sum_univ_one]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp only [r, A, Pi.zero_apply, zero_apply, zero_add, deriv_id, one_smul, one_apply_eq_self,
      psiCaputoDeriv_id_neg_one hs.1]
    rw [dml_unit_at_one hs.1 hs.2, smul_apply, one_apply_eq_self, smul_eq_mul]
  have hw2 : w 2 = ∫ s in Ioo (-1 : ℝ) 0, (gdiff s + f₁ s) := by
    dsimp only [w]
    rw [homHistoryKernelSol_def, hconst_pos 2 (by norm_num), ite_eq_right (by norm_num), zero_add,
      Fin.sum_univ_one]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp only [r, A, Pi.zero_apply, zero_apply, zero_add, deriv_id, one_smul, one_apply_eq_self,
      psiCaputoDeriv_id_neg_one hs.1]
    rw [dml_unit_at_two hs.1 hs.2, smul_apply, one_apply_eq_self, smul_eq_mul]
    dsimp only [gdiff, f₁, hval]
    ring
  have hw_sub : w 2 - w 1 = ∫ s in Ioo (-1 : ℝ) 0, gdiff s := by
    rw [hw2, hw1, integral_add hg_int hf1_int, add_sub_cancel_right]
  let C : ℝ := (1 / Real.Gamma (1 / 2)) * (1 / Real.Gamma (3 / 2))
  have hG12_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG32_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hle_C : ∀ s ∈ Ioo (-1 : ℝ) 0, gdiff s ≤ C := fun s hs ↦ by
    have hpow1 : (1 - s) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith [hs.2])]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hs.2]) (by norm_num))
    have hpow2 : (s + 1) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num)
    have hdiv1 : (1 - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) ≤ 1 / Real.Gamma (1 / 2) :=
      div_le_div_of_nonneg_right hpow1 hG12_pos.le
    have hmul2 : hval s ≤ 1 / Real.Gamma (3 / 2) := by
      dsimp only [hval]
      simpa using mul_le_mul_of_nonneg_left hpow2 (one_div_nonneg.mpr hG32_pos.le)
    have h2_nn : 0 ≤ hval s :=
      mul_nonneg (one_div_nonneg.mpr hG32_pos.le) (Real.rpow_nonneg (by linarith [hs.1]) _)
    exact mul_le_mul hdiv1 hmul2 h2_nn (one_div_nonneg.mpr hG12_pos.le)
  have hint_C : IntegrableOn (fun _ : ℝ ↦ C) (Ioo (-1 : ℝ) 0) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hbound : ∫ s in Ioo (-1 : ℝ) 0, gdiff s ≤ C := by
    calc ∫ s in Ioo (-1 : ℝ) 0, gdiff s
        ≤ ∫ _ in Ioo (-1 : ℝ) 0, C := setIntegral_mono_on hg_int hint_C measurableSet_Ioo hle_C
      _ = C := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]
          norm_num
  have hC_eq : C = 2 / Real.pi := by
    have hG32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_pos_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp only [C]
    rw [hG32, Real.Gamma_one_half_eq]
    field_simp [hpi_ne, hpi_pos_ne]
    linarith [hsq]
  have hC_lt : C < 1 := by
    rw [hC_eq, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  linarith

/-- Counterexample showing `variationOfConstantsSol` (**Corollary 9**) fails
when the initial history $\varphi$ is nonconstant, $A \neq 0$, and $T > r_m$, even in the scalar
$1$-dimensional case with $\mu = \mathrm{id}$, $B = F = g = 0$, $r_0 = 1$, $A_0 = 1$,
$\alpha = 1/2$, $T = 2$, and $\varphi = \mathrm{id}$. -/
theorem variationOfConstantsSol_counterexample_nonconst_phi_gt_delay :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let A : Fin 1 → (ℝ →L[ℝ] ℝ) := fun _ ↦ 1
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (∀ m, 0 < r m) ∧
      IsFractionalScale id 0 2 ∧ ContDiffOn ℝ 1 id (Icc (-delayRadius r) 0) ∧
      ¬ IsLinearNeutralSol (1 / 2) 2 id r A 0 0 id 0
        (variationOfConstantsSol A 0 0 r id (1 / 2) id 0) := by
  intro r A
  have heq : variationOfConstantsSol A 0 0 r id (1 / 2) id 0 =
      homHistoryKernelSol A 0 0 r id (1 / 2) id := by
    ext t
    simp [variationOfConstantsSol_def, inhomNeutralSol_def]
  rw [heq]
  exact homHistoryKernelSol_counterexample_nonconst_phi_gt_delay

end Counterexamples

end

end Papers.arxiv_2206_10002
