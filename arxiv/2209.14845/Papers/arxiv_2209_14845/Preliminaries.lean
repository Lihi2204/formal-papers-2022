module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. Dutta, A. K. Das, "Computation
   of a new error bound for tensor complementarity problem with P tensor", arXiv:2209.14845,
   https://arxiv.org/abs/2209.14845. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14845.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Preliminary Lemmas and Literature Results (`arXiv:2209.14845`, Section 2)

Formalizes the analytic properties of `opT`, `opF`, `alphaT`, and `alphaF`, together with the
preliminary results cited in Section 2 of Deb–Dutta–Das:

- **Lemma 2.1** (`isPTensor_iff_alphaT_pos`, `isPTensor_iff_alphaF_pos`, Song–Qi 2015).
- **Corollary 2.1** (`IsStrongPTensor.isPTensor`, `IsStrongPTensor.alphaT_pos`,
  `IsStrongPTensor.alphaF_pos`, Zheng et al. 2019).
- **Theorem 2.1** (`tcpSolutionSet_nonempty_and_compact_of_isPTensor`, Bai–Huang–Wang 2016).
- **Theorem 2.2** (`IsStrongPTensor.existsUnique_isTCPSolution`, Bai–Huang–Wang 2016).
- **Theorem 2.3** (`song_qi_solution_bound`, Song–Qi 2015).
- **Theorem 2.4** (`zheng_zhang_huang_error_bound`, Zheng–Zhang–Huang 2019).
-/

public section

namespace Papers.arxiv_2209_14845

open scoped Topology
open Complementarity

section HomogeneityAndContinuity

variable {m : ℕ} {ι : Type*} [Fintype ι]

private lemma l2_norm_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) :
    0 < ‖WithLp.toLp 2 x‖ := by
  rw [norm_pos_iff]
  intro h0
  exact hx (congrArg WithLp.ofLp h0)

/-- Positive homogeneity of degree `1` for `opT A` when `1 ≤ m`. -/
theorem opT_smul_of_pos (hm : 1 ≤ m) (A : (Fin m → ι) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) : opT A (t • x) = t • opT A x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    rw [opT_of_ne_zero A htx, opT_of_ne_zero A hx, tensorMulVec_smul hm]
    have hnorm : ‖WithLp.toLp 2 (t • x)‖ = t * ‖WithLp.toLp 2 x‖ := by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht.le]
    rw [hnorm, Real.mul_rpow ht.le (norm_nonneg _), smul_smul, smul_smul,
      ← Real.rpow_natCast t (m - 1), Nat.cast_sub hm, Nat.cast_one]
    congr 1
    have hpow : t ^ ((2 : ℝ) - (m : ℝ)) * t ^ ((m : ℝ) - 1) = t := by
      rw [← Real.rpow_add ht, show ((2 : ℝ) - (m : ℝ)) + ((m : ℝ) - 1) = 1 by ring,
        Real.rpow_one]
    calc (t ^ ((2 : ℝ) - (m : ℝ)) * ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ))) *
            t ^ ((m : ℝ) - 1)
        = (t ^ ((2 : ℝ) - (m : ℝ)) * t ^ ((m : ℝ) - 1)) *
            ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) := by ring
      _ = t * ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) := by rw [hpow]

/-- Positive homogeneity of degree `1` for `opF A` when `2 ≤ m`. -/
theorem opF_smul_of_pos (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) : opF A (t • x) = t • opF A x := by
  ext i
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  simp only [opF_apply, Pi.smul_apply, smul_eq_mul, tensorMulVec_smul hm1]
  rw [signedRpow_mul_of_pos (pow_pos ht (m - 1))]
  congr 1
  rw [← Real.rpow_natCast t (m - 1), ← Real.rpow_mul ht.le, Nat.cast_sub hm1, Nat.cast_one,
    mul_one_div_cancel hm_ne, Real.rpow_one]

/-- Continuity of `opT A` on the unit `ℓ∞` sphere `Metric.sphere 0 1`. -/
theorem continuousOn_opT_sphere (A : (Fin m → ι) → ℝ) :
    ContinuousOn (opT A) (Metric.sphere (0 : ι → ℝ) 1) := by
  have hl2_cont : Continuous (fun x : ι → ℝ ↦ ‖WithLp.toLp 2 x‖) := by
    have heq : (fun x : ι → ℝ ↦ ‖WithLp.toLp 2 x‖) =
        fun x : ι → ℝ ↦ Real.sqrt (∑ i : ι, ‖x i‖ ^ 2) := by
      ext x; rw [PiLp.norm_eq_of_L2]
    rw [heq]
    refine Real.continuous_sqrt.comp ?_
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_norm.comp (continuous_apply a)).pow 2).add ih
  have hscalar : ContinuousOn (fun x : ι → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)))
      (Metric.sphere (0 : ι → ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hl2_cont.comp continuous_subtype_val).rpow continuous_const fun x ↦ Or.inl ?_
    have hx := x.2
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : (x : ι → ℝ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
    exact (l2_norm_pos_of_ne_zero hx0).ne'
  have hcont : ContinuousOn
      (fun x : ι → ℝ ↦ (‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ))) • tensorMulVec A x)
      (Metric.sphere (0 : ι → ℝ) 1) :=
    hscalar.smul (continuous_tensorMulVec_right A).continuousOn
  refine hcont.congr fun x hx ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
  exact opT_of_ne_zero A hx0

/-- Global continuity of `opF A` when `2 ≤ m`. -/
theorem continuous_opF (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) : Continuous (opF A) := by
  have hp_pos : 0 < 1 / ((m : ℝ) - 1) := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  refine continuous_pi fun i ↦ ?_
  simp_rw [opF_apply]
  exact (continuous_signedRpow hp_pos).comp
    ((continuous_apply i).comp (continuous_tensorMulVec_right A))

theorem opF_norm_le_opFInfNorm_mul (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    ‖opF A x‖ ≤ opFInfNorm A * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    have hF0 : opF A 0 = 0 := by ext i; simp [opF_apply, tensorMulVec_zero_right hm]
    simp [hF0]
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : ι → ℝ := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_cancel₀ hnx_pos.ne']
    have hmem : u ∈ Metric.sphere (0 : ι → ℝ) 1 := by simpa [Metric.mem_sphere] using hu_norm
    have hcont : ContinuousOn (fun z : ι → ℝ ↦ ‖opF A z‖) (Metric.sphere (0 : ι → ℝ) 1) :=
      (continuous_norm.comp (continuous_opF hm A)).continuousOn
    have hu_le : ‖opF A u‖ ≤ opFInfNorm A := by
      rw [opFInfNorm_def]
      exact le_csSup ((isCompact_sphere (0 : ι → ℝ) 1).bddAbove_image hcont)
        (Set.mem_image_of_mem _ hmem)
    have hxu : x = ‖x‖ • u := by
      ext j; simp [u, mul_inv_cancel_left₀ hnx_pos.ne']
    conv_lhs => rw [hxu]
    rw [opF_smul_of_pos hm A hnx_pos u, norm_smul, Real.norm_of_nonneg hnx_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_le hnx_pos.le

end HomogeneityAndContinuity

section AttainmentAndBounds

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma sphere_pi_nonempty : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
  refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
  norm_num

/-- Every vector `y : ι → ℝ` on a nonempty finite index type attains `‖y‖ = |y i₀|` at some
coordinate `i₀ : ι`. -/
theorem exists_norm_eq_abs_apply (y : ι → ℝ) : ∃ i₀ : ι, ‖y‖ = |y i₀| := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : ι ↦ ‖y i‖₊)
  refine ⟨i₀, ?_⟩
  rw [Pi.norm_def, hi₀, coe_nnNorm, Real.norm_eq_abs]

private lemma continuous_sup_mul_of_continuousOn {f : (ι → ℝ) → (ι → ℝ)}
    {s : Set (ι → ℝ)} (hf : ContinuousOn f s) :
    ContinuousOn (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * f x i) s := by
  have h_each : ∀ i ∈ (Finset.univ : Finset ι),
      ContinuousOn (fun x : ι → ℝ ↦ x i * f x i) s := fun i _ ↦
    (continuous_apply i).continuousOn.mul
      ((continuous_apply i).continuousOn.comp hf (fun _ _ ↦ Set.mem_univ _))
  convert ContinuousOn.finset_sup' Finset.univ_nonempty h_each using 1
  ext x
  simp

/-- Attainment of `alphaT A` at a unit `ℓ∞` vector. -/
theorem exists_isMinOn_sphere_alphaT (A : (Fin m → ι) → ℝ) :
    ∃ x ∈ Metric.sphere (0 : ι → ℝ) 1,
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opT A x i) = alphaT A := by
  let g : (ι → ℝ) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opT A x i
  have hcont : ContinuousOn g (Metric.sphere (0 : ι → ℝ) 1) :=
    continuous_sup_mul_of_continuousOn (continuousOn_opT_sphere A)
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn sphere_pi_nonempty hcont
  rw [alphaT_def]
  exact ⟨x, hx, le_antisymm
    (le_csInf (sphere_pi_nonempty.image g) fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmin hy)
    (csInf_le ⟨g x, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmin hy⟩ (Set.mem_image_of_mem g hx))⟩

/-- Attainment of `alphaF A` at a unit `ℓ∞` vector when `2 ≤ m`. -/
theorem exists_isMinOn_sphere_alphaF (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) :
    ∃ x ∈ Metric.sphere (0 : ι → ℝ) 1,
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i) = alphaF A := by
  let g : (ι → ℝ) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i
  have hcont : ContinuousOn g (Metric.sphere (0 : ι → ℝ) 1) :=
    continuous_sup_mul_of_continuousOn (continuous_opF hm A).continuousOn
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn sphere_pi_nonempty hcont
  rw [alphaF_def]
  exact ⟨x, hx, le_antisymm
    (le_csInf (sphere_pi_nonempty.image g) fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmin hy)
    (csInf_le ⟨g x, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmin hy⟩ (Set.mem_image_of_mem g hx))⟩

/-- `alphaT A` lower-bounds `max_i x_i (T_A x)_i` on `‖x‖ = 1`. -/
theorem alphaT_le_max_of_norm_eq_one (A : (Fin m → ι) → ℝ) {x : ι → ℝ} (hx : ‖x‖ = 1) :
    alphaT A ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opT A x i := by
  let g : (ι → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i * opT A z i
  have hcont : ContinuousOn g (Metric.sphere (0 : ι → ℝ) 1) :=
    continuous_sup_mul_of_continuousOn (continuousOn_opT_sphere A)
  have hmem : x ∈ Metric.sphere (0 : ι → ℝ) 1 := by simpa [Metric.mem_sphere] using hx
  rw [alphaT_def]
  exact csInf_le ((isCompact_sphere (0 : ι → ℝ) 1).bddBelow_image hcont)
    (Set.mem_image_of_mem g hmem)

/-- `alphaF A` lower-bounds `max_i x_i (F_A x)_i` on `‖x‖ = 1` when `2 ≤ m`. -/
theorem alphaF_le_max_of_norm_eq_one (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) {x : ι → ℝ}
    (hx : ‖x‖ = 1) :
    alphaF A ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i := by
  let g : (ι → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i * opF A z i
  have hcont : ContinuousOn g (Metric.sphere (0 : ι → ℝ) 1) :=
    continuous_sup_mul_of_continuousOn (continuous_opF hm A).continuousOn
  have hmem : x ∈ Metric.sphere (0 : ι → ℝ) 1 := by simpa [Metric.mem_sphere] using hx
  rw [alphaF_def]
  exact csInf_le ((isCompact_sphere (0 : ι → ℝ) 1).bddBelow_image hcont)
    (Set.mem_image_of_mem g hmem)

/-- Lower bound for `alphaF A` from a uniform lower bound on `Metric.sphere 0 1`. -/
theorem le_alphaF_of_forall_sphere (A : (Fin m → ι) → ℝ) {c : ℝ}
    (hc : ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1,
      c ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i) :
    c ≤ alphaF A := by
  rw [alphaF_def]
  refine le_csInf (sphere_pi_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

/-- Equation (14) of Zheng et al. (2019) / Equation (3.13) of Deb–Dutta–Das:
`α(F_A) ‖x‖_∞² ≤ max_i x_i (F_A x)_i` for every `x : ι → ℝ`. -/
theorem alphaF_mul_norm_sq_le_max (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    alphaF A * ‖x‖ ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i := by
  by_cases hx : x = 0
  · subst hx; obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (0 : ℝ) * opF A 0 i :=
      (by simp : (0 : ℝ) ≤ (0 : ℝ) * opF A 0 i₀).trans
        (Finset.le_sup' (fun i : ι ↦ (0 : ℝ) * opF A 0 i) (Finset.mem_univ i₀))
    simp
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : ι → ℝ := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_cancel₀ hnx_pos.ne']
    have h1 := alphaF_le_max_of_norm_eq_one hm A hu_norm
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
    have hscale : ‖x‖ ^ 2 *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ u i * opF A u i) =
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : ι ↦ u i * opF A u i)
      have hcoord : ∀ i : ι, ‖x‖ ^ 2 * (u i * opF A u i) = x i * opF A x i := fun i ↦ by
        have hxu : x = ‖x‖ • u := by
          ext j; simp [u, mul_inv_cancel_left₀ hnx_pos.ne']
        conv_rhs => rw [hxu, opF_smul_of_pos hm A hnx_pos u]
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hi₀, hcoord i₀]
      refine le_antisymm ?_ ?_
      · exact Finset.le_sup' (fun i : ι ↦ x i * opF A x i) (Finset.mem_univ i₀)
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
        rw [← hcoord i, ← hcoord i₀, ← hi₀]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : ι ↦ u j * opF A u j) (Finset.mem_univ i)) (sq_nonneg ‖x‖)
    linarith

/-- Attainment of `opFInfNorm A` on `Metric.sphere 0 1` when `2 ≤ m`. -/
theorem exists_isMaxOn_sphere_opFInfNorm (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) :
    ∃ x ∈ Metric.sphere (0 : ι → ℝ) 1, ‖opF A x‖ = opFInfNorm A := by
  have hcont : ContinuousOn (fun x : ι → ℝ ↦ ‖opF A x‖) (Metric.sphere (0 : ι → ℝ) 1) :=
    (continuous_norm.comp (continuous_opF hm A)).continuousOn
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMaxOn sphere_pi_nonempty hcont
  rw [opFInfNorm_def]
  exact ⟨x, hx, le_antisymm
    (le_csSup ⟨‖opF A x‖, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmax hy⟩ (Set.mem_image_of_mem _ hx))
    (csSup_le (sphere_pi_nonempty.image _) fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmax hy)⟩

theorem opFInfNorm_nonneg (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) : 0 ≤ opFInfNorm A := by
  obtain ⟨x, _, hmax⟩ := exists_isMaxOn_sphere_opFInfNorm hm A
  rw [← hmax]; exact norm_nonneg _

private lemma finset_prod_nonneg_le {κ : Type*} (s : Finset κ) (f g : κ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Equation (3.3) of Deb–Dutta–Das / Theorem 3.2 of Zheng et al. (2019):
`‖A x^{m - 1}‖_∞^{1 / (m - 1)} ≤ ‖A‖_∞^{1 / (m - 1)} ‖x‖_∞` for `2 ≤ m`. -/
theorem norm_tensorMulVec_rpow_le (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    ‖tensorMulVec A x‖ ^ (1 / ((m : ℝ) - 1)) ≤
      tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) * ‖x‖ := by
  have hm1 : 1 ≤ m := by omega
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have hnorm_le : ‖tensorMulVec A x‖ ≤ tensorInfNorm A * ‖x‖ ^ (m - 1) := by
    obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs_apply (tensorMulVec A x)
    rw [hi₀, tensorMulVec_apply_rowSubtensor]
    calc |∑ α : Fin (m - 1) → ι, rowSubtensor A i₀ α * ∏ j : Fin (m - 1), x (α j)|
        ≤ ∑ α : Fin (m - 1) → ι, |rowSubtensor A i₀ α * ∏ j : Fin (m - 1), x (α j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin (m - 1) → ι, |rowSubtensor A i₀ α| * ‖x‖ ^ (m - 1) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hcoord_le : ∀ j ∈ (Finset.univ : Finset (Fin (m - 1))), |x (α j)| ≤ ‖x‖ :=
            fun j _ ↦ by simpa using norm_le_pi_norm x (α j)
          calc ∏ j : Fin (m - 1), |x (α j)|
              ≤ ∏ _j : Fin (m - 1), ‖x‖ :=
                finset_prod_nonneg_le Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) hcoord_le
            _ = ‖x‖ ^ (m - 1) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (∑ α : Fin (m - 1) → ι, |rowSubtensor A i₀ α|) * ‖x‖ ^ (m - 1) := by
          rw [Finset.sum_mul]
      _ ≤ tensorInfNorm A * ‖x‖ ^ (m - 1) :=
          mul_le_mul_of_nonneg_right (row_abs_sum_le_tensorInfNorm A i₀)
            (pow_nonneg (norm_nonneg x) _)
  calc ‖tensorMulVec A x‖ ^ p
      ≤ (tensorInfNorm A * ‖x‖ ^ (m - 1)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le
    _ = tensorInfNorm A ^ p * (‖x‖ ^ (m - 1)) ^ p :=
        Real.mul_rpow (tensorInfNorm_nonneg A) (pow_nonneg (norm_nonneg x) _)
    _ = tensorInfNorm A ^ p * ‖x‖ := by
        congr 1
        rw [← Real.rpow_natCast ‖x‖ (m - 1), ← Real.rpow_mul (norm_nonneg x),
          Nat.cast_sub hm1, Nat.cast_one, mul_one_div_cancel hm_ne, Real.rpow_one]

/-- Every `P`-tensor on a nonempty finite index type has `0 < tensorInfNorm A`. -/
theorem IsPTensor.tensorInfNorm_pos {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) :
    0 < tensorInfNorm A := by
  by_contra hle
  have h0 : tensorInfNorm A = 0 := le_antisymm (not_lt.mp hle) (tensorInfNorm_nonneg A)
  obtain ⟨i, hi⟩ := hA (fun _ ↦ (1 : ℝ)) (fun h ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; have := congrFun h i₀; norm_num at this)
  have hrow : (∑ α : Fin (m - 1) → ι, |rowSubtensor A i α|) = 0 :=
    le_antisymm (h0 ▸ row_abs_sum_le_tensorInfNorm A i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hAi : tensorMulVec A (fun _ ↦ (1 : ℝ)) i = 0 := by
    rw [tensorMulVec_apply_rowSubtensor]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hα : |rowSubtensor A i α| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hrow α (Finset.mem_univ α)
    simp [abs_eq_zero.mp hα]
  rw [hAi, mul_zero] at hi
  exact lt_irrefl 0 hi

/-- Every `P`-tensor on a nonempty finite index type has even order `m`. -/
theorem IsPTensor.even_order {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) : Even m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, rfl⟩
  · classical
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let x : ι → ℝ := Pi.single i₀ (1 : ℝ)
    have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 i₀; simp [x] at this
    obtain ⟨i, hi⟩ := hA x hx_ne
    have hii₀ : i = i₀ := by
      by_contra hne; simp [x, Pi.single_eq_of_ne hne] at hi
    subst hii₀
    have hpos1 : 0 < tensorMulVec A x i := by simpa [x] using hi
    have hnx_ne : (-1 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx_ne
    obtain ⟨j, hj⟩ := hA ((-1 : ℝ) • x) hnx_ne
    have hji : j = i := by
      by_contra hne; simp [x, Pi.single_eq_of_ne hne] at hj
    subst hji
    have hpos2 : 0 < (-1 : ℝ) ^ m * tensorMulVec A x j := by
      rw [tensorMulVec_smul hm, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at hj
      have hxj : x j = 1 := by simp [x]
      rw [hxj, mul_one, ← mul_assoc] at hj
      conv_rhs => lhs; rw [← Nat.sub_add_cancel hm, pow_succ']
      exact hj
    have hpow_pos : 0 < (-1 : ℝ) ^ m := pos_of_mul_pos_left hpos2 hpos1.le
    rcases Nat.even_or_odd m with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hpow_pos; norm_num at hpow_pos

/-- Upper bound `‖F_A x‖_∞ ≤ ‖A‖_∞^{1 / (m - 1)} ‖x‖_∞` for `2 ≤ m`. -/
theorem opF_norm_le_tensorInfNorm_rpow_mul (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    ‖opF A x‖ ≤ tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) * ‖x‖ := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs_apply (opF A x)
  rw [hi₀, opF_apply, abs_signedRpow hp_pos.ne']
  calc |tensorMulVec A x i₀| ^ p
      ≤ ‖tensorMulVec A x‖ ^ p := Real.rpow_le_rpow (abs_nonneg _)
        (by simpa using norm_le_pi_norm (tensorMulVec A x) i₀) hp_pos.le
    _ ≤ tensorInfNorm A ^ p * ‖x‖ := norm_tensorMulVec_rpow_le hm A x

/-- Upper bound `α(F_A) ≤ ‖A‖_∞^{1 / (m - 1)}` for `2 ≤ m`. -/
theorem alphaF_le_tensorInfNorm_rpow (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) :
    alphaF A ≤ tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) := by
  let x : ι → ℝ := fun _ ↦ 1
  have hx : ‖x‖ = 1 := by
    dsimp only [x]
    rw [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    norm_num
  refine (alphaF_le_max_of_norm_eq_one hm A hx).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  calc x i * opF A x i
      ≤ |x i * opF A x i| := le_abs_self _
    _ = |opF A x i| := by simp [x]
    _ ≤ ‖opF A x‖ := by simpa using norm_le_pi_norm (opF A x) i
    _ ≤ tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) * ‖x‖ :=
        opF_norm_le_tensorInfNorm_rpow_mul hm A x
    _ = tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) := by rw [hx, mul_one]

/-- Upper bound on `‖akdResidual A q z u‖_∞` in terms of `‖u - z‖_∞` at a solution `z`. -/
theorem akdResidual_norm_le_max_mul (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) {q z : ι → ℝ}
    (hz : IsTCPSolution A q z) (u : ι → ℝ) :
    ‖akdResidual A q z u‖ ≤ max 1 (tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) * ‖u - z‖ := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  set M : ℝ := max 1 (tensorInfNorm A ^ p)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  have h1M : 1 ≤ M := le_max_left _ _
  have hAM : tensorInfNorm A ^ p ≤ M := le_max_right _ _
  have hz_sol := isTCPSolution_iff.mp hz
  set v : ι → ℝ := akdResidual A q z u
  obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs_apply v
  rw [hi₀, abs_le]
  have huz_abs : |u i₀ - z i₀| ≤ ‖u - z‖ := by
    simpa [Pi.sub_apply] using norm_le_pi_norm (u - z) i₀
  have huz_le_M : ‖u - z‖ ≤ M * ‖u - z‖ := by nlinarith [norm_nonneg (u - z)]
  have hF_abs : |opF A (u - z) i₀| ≤ tensorInfNorm A ^ p * ‖u - z‖ :=
    (by simpa using norm_le_pi_norm (opF A (u - z)) i₀ :
      |opF A (u - z) i₀| ≤ ‖opF A (u - z)‖).trans
      (opF_norm_le_tensorInfNorm_rpow_mul hm A (u - z))
  have hF_le_M : tensorInfNorm A ^ p * ‖u - z‖ ≤ M * ‖u - z‖ :=
    mul_le_mul_of_nonneg_right hAM (norm_nonneg (u - z))
  have hvi_eq : v i₀ = min (u i₀)
      (opF A (u - z) i₀ + signedRpow p (tensorMulVec A z i₀ + q i₀)) := by
    dsimp only [v]; rw [akdResidual_eq_min, opF_apply]
  have hw_nn : 0 ≤ signedRpow p (tensorMulVec A z i₀ + q i₀) :=
    (signedRpow_nonneg_iff p _).mpr (hz_sol.2.1 i₀)
  constructor
  · rw [hvi_eq]
    refine le_min ?_ ?_
    · have h1 := (abs_le.mp huz_abs).1; linarith [hz_sol.1 i₀]
    · have h1 := (abs_le.mp hF_abs).1; linarith
  · rw [hvi_eq]
    rcases (hz_sol.1 i₀).eq_or_lt with hz0 | hz_pos
    · refine (min_le_left _ _).trans ?_
      have h2 := (abs_le.mp huz_abs).2; linarith
    · refine (min_le_right _ _).trans ?_
      have hcomp := hz_sol.2.2 i₀
      simp only [Pi.add_apply] at hcomp
      have hw0 : tensorMulVec A z i₀ + q i₀ = 0 :=
        (mul_eq_zero.mp hcomp).resolve_left hz_pos.ne'
      rw [hw0, signedRpow_zero, add_zero]
      exact (abs_le.mp hF_abs).2.trans hF_le_M

end AttainmentAndBounds

section StrongPTensorFintype

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- **Corollary 2.1** (Zheng et al. 2019): every strong `P`-tensor of order `m ≥ 2` is a
`P`-tensor. -/
theorem IsStrongPTensor.isPTensor (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsStrongPTensor A) :
    IsPTensor A := by
  rw [isStrongPTensor_def] at hA
  intro x hx
  obtain ⟨i, hi⟩ := hA x 0 hx
  exact ⟨i, by simpa [tensorMulVec_zero_right hm] using hi⟩

/-- **Theorem 2.1** (Bai–Huang–Wang 2016): for any `q` and any `P`-tensor `A` of order `m ≥ 2`,
the solution set of `TCP(q, A)` is nonempty and compact. -/
theorem tcpSolutionSet_nonempty_and_compact_of_isPTensor (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsPTensor A) (q : ι → ℝ) :
    (tcpSolutionSet A q).Nonempty ∧ IsCompact (tcpSolutionSet A q) :=
  hA.nonempty_and_isCompact_tcpSolutionSet hm q

/-- **Theorem 2.2** (Bai–Huang–Wang 2016): if `A` is a strong `P`-tensor of order `m ≥ 2`, then
`TCP(q, A)` has global uniqueness and solvability (`∃! x, IsTCPSolution A q x`). -/
theorem IsStrongPTensor.existsUnique_isTCPSolution (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsStrongPTensor A) (q : ι → ℝ) : ∃! x : ι → ℝ, IsTCPSolution A q x := by
  obtain ⟨x, hx⟩ := (hA.isPTensor hm).nonempty_tcpSolutionSet hm q
  refine ⟨x, mem_tcpSolutionSet.mp hx, fun y hy ↦ ?_⟩
  by_contra hyx
  rw [isStrongPTensor_def] at hA
  obtain ⟨i, hi⟩ := hA y x hyx
  rw [isTCPSolution_iff] at hy
  have hx' := isTCPSolution_iff.mp (mem_tcpSolutionSet.mp hx)
  have hle : (y i - x i) * (tensorMulVec A y i - tensorMulVec A x i) ≤ 0 := by
    have hyi := hy.2.2 i
    have hxi := hx'.2.2 i
    simp only [Pi.add_apply] at hyi hxi
    have h1 : (y i - x i) * (tensorMulVec A y i - tensorMulVec A x i) =
        -(y i * (tensorMulVec A x i + q i)) - x i * (tensorMulVec A y i + q i) := by
      linear_combination hyi + hxi
    rw [h1]
    have h2 := mul_nonneg (hy.1 i) (hx'.2.1 i)
    have h3 := mul_nonneg (hx'.1 i) (hy.2.1 i)
    simp only [Pi.add_apply] at h2 h3
    linarith
  linarith

end StrongPTensorFintype

section Section2Results

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Lemma 2.1(a)** (Song–Qi 2015): `A` is a `P`-tensor if and only if `0 < alphaT A`. -/
theorem isPTensor_iff_alphaT_pos (hm : 1 ≤ m) (A : (Fin m → ι) → ℝ) :
    IsPTensor A ↔ 0 < alphaT A := by
  constructor
  · intro hP
    obtain ⟨x, hx_sph, hmin⟩ := exists_isMinOn_sphere_alphaT A
    rw [Metric.mem_sphere, dist_zero_right] at hx_sph
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_sph; norm_num at hx_sph
    obtain ⟨i, hi⟩ := hP x hx0
    have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) :=
      Real.rpow_pos_of_pos (l2_norm_pos_of_ne_zero hx0) _
    have hTi : 0 < x i * opT A x i := by
      rw [opT_of_ne_zero A hx0, Pi.smul_apply, smul_eq_mul,
        show x i * (‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) * tensorMulVec A x i) =
          ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) * (x i * tensorMulVec A x i) by ring]
      exact mul_pos hnorm_pos hi
    rw [← hmin]
    exact hTi.trans_le (Finset.le_sup' (fun j : ι ↦ x j * opT A x j) (Finset.mem_univ i))
  · intro hα x hx
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : ι → ℝ := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_cancel₀ hnx_pos.ne']
    have hmax := hα.trans_le (alphaT_le_max_of_norm_eq_one A hu_norm)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : ι ↦ u j * opT A u j)
    rw [hi] at hmax
    have hxu : x = ‖x‖ • u := by ext j; simp [u, mul_inv_cancel_left₀ hnx_pos.ne']
    have hTx : x i * opT A x i = ‖x‖ ^ 2 * (u i * opT A u i) := by
      conv_lhs => rw [hxu, opT_smul_of_pos hm A hnx_pos u]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hTx_pos : 0 < x i * opT A x i := by
      rw [hTx]; exact mul_pos (sq_pos_of_pos hnx_pos) hmax
    rw [opT_of_ne_zero A hx, Pi.smul_apply, smul_eq_mul,
      show x i * (‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) * tensorMulVec A x i) =
        ‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ)) * (x i * tensorMulVec A x i) by ring] at hTx_pos
    exact ⟨i, pos_of_mul_pos_right hTx_pos
      (Real.rpow_pos_of_pos (l2_norm_pos_of_ne_zero hx) _).le⟩

/-- **Lemma 2.1(b)** (Song–Qi 2015): when `2 ≤ m`, `A` is a `P`-tensor if and only if
`0 < alphaF A`. -/
theorem isPTensor_iff_alphaF_pos (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) :
    IsPTensor A ↔ 0 < alphaF A := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  constructor
  · intro hP
    obtain ⟨x, hx_sph, hmin⟩ := exists_isMinOn_sphere_alphaF hm A
    rw [Metric.mem_sphere, dist_zero_right] at hx_sph
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_sph; norm_num at hx_sph
    obtain ⟨i, hi⟩ := hP x hx0
    have hFi : 0 < x i * opF A x i := by
      rw [opF_apply]
      rcases lt_trichotomy (x i) 0 with hxi | hxi0 | hxi
      · have hAi : tensorMulVec A x i < 0 := neg_of_mul_pos_right hi hxi.le
        exact mul_pos_of_neg_of_neg hxi ((signedRpow_neg_iff p _).mpr hAi)
      · rw [hxi0, zero_mul] at hi; exact absurd hi (lt_irrefl 0)
      · have hAi : 0 < tensorMulVec A x i := pos_of_mul_pos_right hi hxi.le
        exact mul_pos hxi ((signedRpow_pos_iff p _).mpr hAi)
    rw [← hmin]
    exact hFi.trans_le (Finset.le_sup' (fun j : ι ↦ x j * opF A x j) (Finset.mem_univ i))
  · intro hα x hx
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmax := (mul_pos hα (sq_pos_of_pos hnx_pos)).trans_le (alphaF_mul_norm_sq_le_max hm A x)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : ι ↦ x j * opF A x j)
    rw [hi, opF_apply] at hmax
    refine ⟨i, ?_⟩
    rcases lt_trichotomy (x i) 0 with hxi | hxi0 | hxi
    · have hFi : signedRpow p (tensorMulVec A x i) < 0 := neg_of_mul_pos_right hmax hxi.le
      exact mul_pos_of_neg_of_neg hxi ((signedRpow_neg_iff p _).mp hFi)
    · rw [hxi0, zero_mul] at hmax; exact absurd hmax (lt_irrefl 0)
    · have hFi : 0 < signedRpow p (tensorMulVec A x i) := pos_of_mul_pos_right hmax hxi.le
      exact mul_pos hxi ((signedRpow_pos_iff p _).mp hFi)

/-- **Corollary 2.1(a)** (Zheng et al. 2019): `0 < alphaT A` for a strong `P`-tensor. -/
theorem IsStrongPTensor.alphaT_pos (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsStrongPTensor A) :
    0 < alphaT A :=
  (isPTensor_iff_alphaT_pos (by omega) A).mp (hA.isPTensor hm)

/-- **Corollary 2.1(b)** (Zheng et al. 2019): `0 < alphaF A` for a strong `P`-tensor. -/
theorem IsStrongPTensor.alphaF_pos (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsStrongPTensor A) :
    0 < alphaF A :=
  (isPTensor_iff_alphaF_pos hm A).mp (hA.isPTensor hm)

/-- **Theorem 2.3** (Song–Qi 2015): solution norm bounds for `TCP(q, A)` when `A` is a
`P`-tensor of order `m ≥ 2` and `x` solves `TCP(q, A)`. -/
theorem song_qi_solution_bound (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q x : ι → ℝ} (hx : IsTCPSolution A q x) :
    ‖posPart (-q)‖ ^ (1 / ((m : ℝ) - 1)) / opFInfNorm A ≤ ‖x‖ ∧
      ‖x‖ ≤ ‖posPart (-q)‖ ^ (1 / ((m : ℝ) - 1)) / alphaF A := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hF_pos : 0 < opFInfNorm A := by
    obtain ⟨u, hu_sph, hmin⟩ := exists_isMinOn_sphere_alphaF hm A
    rw [Metric.mem_sphere, dist_zero_right] at hu_sph
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : ι ↦ u j * opF A u j)
    have h1 : alphaF A ≤ ‖opF A u‖ := by
      rw [← hmin, hi]
      calc u i * opF A u i ≤ |u i * opF A u i| := le_abs_self _
        _ = |u i| * |opF A u i| := abs_mul _ _
        _ ≤ 1 * ‖opF A u‖ := mul_le_mul
          (by simpa [hu_sph] using norm_le_pi_norm u i)
          (by simpa using norm_le_pi_norm (opF A u) i) (abs_nonneg _) zero_le_one
        _ = ‖opF A u‖ := one_mul _
    exact hα_pos.trans_le (h1.trans (by
      have h2 := opF_norm_le_opFInfNorm_mul hm A u; rwa [hu_sph, mul_one] at h2))
  have hx_sol := isTCPSolution_iff.mp hx
  constructor
  · rw [div_le_iff₀ hF_pos]
    obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs_apply (posPart (-q))
    have hq_nn : 0 ≤ posPart (-q) i₀ := by rw [posPart_apply]; exact le_max_right _ _
    have hq_le_A : posPart (-q) i₀ ≤ |tensorMulVec A x i₀| := by
      rw [posPart_apply]
      have hAi : -q i₀ ≤ tensorMulVec A x i₀ := by
        have := hx_sol.2.1 i₀; simp only [Pi.add_apply] at this; linarith
      exact (max_le_max hAi (le_refl 0)).trans (max_le (le_abs_self _) (abs_nonneg _))
    calc ‖posPart (-q)‖ ^ p
        = (posPart (-q) i₀) ^ p := by rw [hi₀, abs_of_nonneg hq_nn]
      _ ≤ |tensorMulVec A x i₀| ^ p := Real.rpow_le_rpow hq_nn hq_le_A hp_pos.le
      _ = |opF A x i₀| := by rw [opF_apply, abs_signedRpow hp_pos.ne']
      _ ≤ ‖opF A x‖ := by simpa using norm_le_pi_norm (opF A x) i₀
      _ ≤ opFInfNorm A * ‖x‖ := opF_norm_le_opFInfNorm_mul hm A x
      _ = ‖x‖ * opFInfNorm A := mul_comm _ _
  · rw [le_div_iff₀ hα_pos]
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.rpow_nonneg (norm_nonneg _) p]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmax := (mul_pos hα_pos (sq_pos_of_pos hnx_pos)).trans_le
        (alphaF_mul_norm_sq_le_max hm A x)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : ι ↦ x j * opF A x j)
      rw [hi] at hmax
      have hxi_pos : 0 < x i :=
        lt_of_le_of_ne (hx_sol.1 i) fun h0 ↦ by rw [← h0, zero_mul] at hmax; exact lt_irrefl 0 hmax
      have hFi_pos : 0 < opF A x i := pos_of_mul_pos_right hmax hxi_pos.le
      have hAi_pos : 0 < tensorMulVec A x i :=
        (signedRpow_pos_iff p _).mp (opF_apply A x i ▸ hFi_pos)
      have hcomp := hx_sol.2.2 i
      simp only [Pi.add_apply] at hcomp
      have hAi_eq : tensorMulVec A x i = -q i := by
        have hsum0 : tensorMulVec A x i + q i = 0 :=
          (mul_eq_zero.mp hcomp).resolve_left hxi_pos.ne'
        linarith
      have hFi_le : opF A x i ≤ ‖posPart (-q)‖ ^ p := by
        rw [opF_apply, hAi_eq, signedRpow_of_nonneg hp_pos.ne' (by linarith : 0 ≤ -q i)]
        have hq_le : -q i ≤ ‖posPart (-q)‖ := by
          have h1 : -q i = posPart (-q) i := by
            rw [posPart_apply]
            exact (max_eq_left (by linarith : (0 : ℝ) ≤ -q i)).symm
          rw [h1]
          exact (le_abs_self _).trans (by simpa using norm_le_pi_norm (posPart (-q)) i)
        exact Real.rpow_le_rpow (by linarith) hq_le hp_pos.le
      have hxi_le : x i ≤ ‖x‖ :=
        (le_abs_self _).trans (by simpa using norm_le_pi_norm x i)
      have hprod_le : alphaF A * ‖x‖ ^ 2 ≤ ‖x‖ * ‖posPart (-q)‖ ^ p := by
        calc alphaF A * ‖x‖ ^ 2
            ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ x j * opF A x j) :=
              alphaF_mul_norm_sq_le_max hm A x
          _ = x i * opF A x i := hi
          _ ≤ ‖x‖ * ‖posPart (-q)‖ ^ p :=
              mul_le_mul hxi_le hFi_le hFi_pos.le (norm_nonneg x)
      nlinarith [sq ‖x‖]

/-- **Theorem 2.4** (Zheng–Zhang–Huang 2019, quoted in Deb–Dutta–Das Eq. 2.11):
two-sided global error bound in terms of `v = akdResidual A q z u` and `alphaF A`. -/
theorem zheng_zhang_huang_error_bound (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q z : ι → ℝ} (hz : IsTCPSolution A q z) (u : ι → ℝ) :
    zzhLowerBound A (akdResidual A q z u) ≤ ‖u - z‖ ∧
      ‖u - z‖ ≤ zzhUpperBound A (akdResidual A q z u) := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hA_nonneg : 0 ≤ tensorInfNorm A ^ p := Real.rpow_nonneg (tensorInfNorm_nonneg A) p
  have h1A_pos : 0 < 1 + tensorInfNorm A ^ p := by linarith
  set v : ι → ℝ := akdResidual A q z u
  have hz_sol := isTCPSolution_iff.mp hz
  constructor
  · rw [zzhLowerBound_def, one_div, inv_mul_eq_div, div_le_iff₀ h1A_pos]
    have hmax_le : max 1 (tensorInfNorm A ^ p) ≤ 1 + tensorInfNorm A ^ p :=
      max_le (by linarith) (by linarith)
    calc ‖v‖
        ≤ max 1 (tensorInfNorm A ^ p) * ‖u - z‖ := akdResidual_norm_le_max_mul hm A hz u
      _ ≤ (1 + tensorInfNorm A ^ p) * ‖u - z‖ :=
          mul_le_mul_of_nonneg_right hmax_le (norm_nonneg (u - z))
      _ = ‖u - z‖ * (1 + tensorInfNorm A ^ p) := mul_comm _ _
  · rw [zzhUpperBound_def]
    by_cases huz : u = z
    · subst huz
      have hv0 : v = 0 := by
        ext i
        dsimp only [v]
        rw [akdResidual_eq_min, sub_self, tensorMulVec_zero_right hm]
        simp only [Pi.zero_apply, signedRpow_zero, zero_add]
        rcases (hz_sol.1 i).eq_or_lt with hz0 | hz_pos
        · rw [← hz0]; exact min_eq_left ((signedRpow_nonneg_iff p _).mpr (hz_sol.2.1 i))
        · have hcomp := hz_sol.2.2 i
          simp only [Pi.add_apply] at hcomp
          have hw0 : tensorMulVec A u i + q i = 0 :=
            (mul_eq_zero.mp hcomp).resolve_left hz_pos.ne'
          rw [hw0, signedRpow_zero]; exact min_eq_right (hz_sol.1 i)
      simp [hv0]
    · have huz_ne : u - z ≠ 0 := sub_ne_zero.mpr huz
      have hnuz_pos : 0 < ‖u - z‖ := norm_pos_iff.mpr huz_ne
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : ι ↦ (u - z) i * opF A (u - z) i)
      let w : ι → ℝ := fun i ↦ signedRpow p (tensorMulVec A z i + q i)
      let y : ι → ℝ := fun i ↦ u i - v i
      let x : ι → ℝ := fun i ↦ opF A (u - z) i + w i - v i
      have hmin : v t = min (u t) (opF A (u - z) t + w t) := by
        dsimp only [v, w]; rw [akdResidual_eq_min, opF_apply]
      have hy_nn : 0 ≤ y t := by
        simp only [y, v, akdResidual_apply, sub_sub_cancel]; exact le_max_left _ _
      have hx_nn : 0 ≤ x t := by
        have hle : v t ≤ opF A (u - z) t + w t := hmin ▸ min_le_right _ _
        change v t ≤ opF A (u - z) t + w t at hle
        dsimp only [x]; linarith
      have hyx_zero : y t * x t = 0 := by
        rcases le_total (u t) (opF A (u - z) t + w t) with hle | hge
        · have hvt : v t = u t := hmin.trans (min_eq_left hle); simp [y, hvt]
        · have hvt : v t = opF A (u - z) t + w t := hmin.trans (min_eq_right hge)
          simp [x, w, hvt]
      have hcomp_prod : (y t - z t) * (x t - w t) ≤ 0 := by
        have hzw : z t * w t = 0 := by
          have hcomp := hz_sol.2.2 t
          simp only [Pi.add_apply] at hcomp
          rcases mul_eq_zero.mp hcomp with hz0 | hw0
          · simp [hz0]
          · simp [w, hw0]
        have hcalc : (y t - z t) * (x t - w t) =
            y t * x t - z t * x t - y t * w t + z t * w t := by ring
        rw [hcalc, hyx_zero, hzw]
        have hw_nn : 0 ≤ w t := (signedRpow_nonneg_iff p _).mpr (hz_sol.2.1 t)
        have h1 := mul_nonneg (hz_sol.1 t) hx_nn
        have h2 := mul_nonneg hy_nn hw_nn
        linarith
      have hconn : (u t - z t) * opF A (u - z) t ≤
          v t * opF A (u - z) t + (u t - z t) * v t - v t ^ 2 := by
        have hyz : y t - z t = u t - z t - v t := by simp [y]; ring
        have hxw : x t - w t = opF A (u - z) t - v t := by simp [x]; ring
        rw [hyz, hxw] at hcomp_prod
        linarith
      have hquad : alphaF A * ‖u - z‖ ^ 2 ≤ (1 + tensorInfNorm A ^ p) * ‖v‖ * ‖u - z‖ := by
        have hvt_le : |v t| ≤ ‖v‖ := by simpa using norm_le_pi_norm v t
        have huz_le : |u t - z t| ≤ ‖u - z‖ := by
          simpa [Pi.sub_apply] using norm_le_pi_norm (u - z) t
        have hFt_le : |opF A (u - z) t| ≤ tensorInfNorm A ^ p * ‖u - z‖ :=
          (by simpa using norm_le_pi_norm (opF A (u - z)) t :
            |opF A (u - z) t| ≤ ‖opF A (u - z)‖).trans
            (opF_norm_le_tensorInfNorm_rpow_mul hm A (u - z))
        have hterm1 : v t * opF A (u - z) t ≤ ‖v‖ * (tensorInfNorm A ^ p * ‖u - z‖) :=
          (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul hvt_le hFt_le (abs_nonneg _) (norm_nonneg v)))
        have hterm2 : (u t - z t) * v t ≤ ‖u - z‖ * ‖v‖ :=
          (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul huz_le hvt_le (abs_nonneg _) (norm_nonneg _)))
        have h1 := alphaF_mul_norm_sq_le_max hm A (u - z)
        rw [ht] at h1
        have hvsq : 0 ≤ v t ^ 2 := sq_nonneg (v t)
        calc alphaF A * ‖u - z‖ ^ 2
            ≤ (u - z) t * opF A (u - z) t := h1
          _ = (u t - z t) * opF A (u - z) t := rfl
          _ ≤ v t * opF A (u - z) t + (u t - z t) * v t - v t ^ 2 := hconn
          _ ≤ ‖v‖ * (tensorInfNorm A ^ p * ‖u - z‖) + ‖u - z‖ * ‖v‖ - 0 :=
              sub_le_sub (add_le_add hterm1 hterm2) hvsq
          _ = (1 + tensorInfNorm A ^ p) * ‖v‖ * ‖u - z‖ := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
      nlinarith [sq ‖u - z‖]

end Section2Results

end Papers.arxiv_2209_14845
