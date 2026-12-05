module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl Henrik
   Johansson, "Observer Design for the State Estimation of Epidemic Processes",
   arXiv:2207.11977, https://arxiv.org/abs/2207.11977v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11977.ObserverArchitectures
public import Papers.arxiv_2207_11977.RiccatiLMI
public import Papers.arxiv_2207_11977.SidartheVConstruction
public import Papers.arxiv_2207_11977.SystemObservability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SIDARTHE-V Observer Convergence, Non-Vacuity, and Clamped Realization

This module connects the concrete SIDARTHE-V epidemic model and arithmetic positivity certificates
from `Papers.arxiv_2207_11977.SidartheVConstruction` with the general nonlinear observer,
observability, detectability, and Riccati/LMI framework in
`Papers.arxiv_2207_11977.SystemObservability`, `Papers.arxiv_2207_11977.ObserverArchitectures`,
and `Papers.arxiv_2207_11977.RiccatiLMI`, in Lean with standard axioms.

## Main declarations

* **Matrix & ODE correspondences**: `sidartheVM_eq_proposedM`, `sidartheVN_eq_proposedN`,
  `sidartheVAriMatrix_eq_standardAriMatrix`, `sidartheVRhs_eq_plantRhs`,
  `isPlantTrajectory_sidartheV_iff`,
  `isPlantTrajectory_sidartheV_massSimplex_of_hasDerivWithinAt`,
  `existsUnique_sidartheV_global_simplex_sol`.
* **Observability, detectability & Hurwitz stability**: `sidartheVA_sidartheVC_isObservable`,
  `sidartheVA_sidartheVC_isHurwitzDetectable`, `sidartheVM_isHurwitzStable`.
* **Lipschitz, ARI & LMI feasibility**: `sidartheVF_isLipschitzOn_massSimplex`,
  `sidartheVF_isLipschitzOn_boxCube`, `sidartheV_not_isLipschitzOn_boxCube_one`,
  `sidartheV_standardAri_one_posDef`, `sidartheV_standardAri_sqrt5_posDef`,
  `sidartheV_standardLmi_one_feasible`, `sidartheV_standardLmi_sqrt5_feasible`.
* **SIDARTHE-V observer convergence**: `sidartheV_observer_exp_decay_of_norm_v_le_one`,
  `sidartheV_observer_tendsto_zero_of_norm_v_le_one`,
  `sidartheV_observer_exp_decay_of_v_mem_boxCube`,
  `sidartheV_observer_tendsto_zero_of_v_mem_boxCube`,
  `sidartheV_observer_exp_decay_on_simplex_ball`,
  `sidartheV_observer_tendsto_zero_on_simplex_ball`.
* **Joint non-vacuity, clamped realization & errata strengthenings**:
  `sidartheV_joint_observer_nonvacuity`, `sidartheVFClamped`, `sidartheVFClamped_def`,
  `sidartheVFClamped_apply`, `sidartheVFClamped_eq_on_boxCube`,
  `sidartheVFClamped_isInnovationLipschitz`, `sidartheV_clamped_ari1_joint_nonvacuity`,
  `erratum_lipschitz_compute_jacobian_wrt_x_bounded_counterexample`,
  `erratum_thm3_counterexample_isGloballyObservable`.

## Source correspondence

- `arXiv-CDC22-25Jul22.tex`:
  - Section 5.1 and Section 6:
    SIDARTHE-V observability, Hurwitz stability of `M`, ARI/LMI feasibility at `ℓ = 1` and
    `ℓ = √5`, global simplex trajectories, conditional and local-basin observer convergence,
    non-vacuity witness, and clamped innovation-Lipschitz realization.
  - Section 2.1, eq. (3) and Section 5.2, Theorem 3: bounded-domain Erratum 1 witness and global
    observability / trajectory detectability of the Erratum 2 counterexample system.

## Formalization Notes

- No additional errata beyond those documented in `SystemObservability`, `ObserverArchitectures`,
  `RiccatiLMI`, and `SidartheVConstruction`.
-/

@[expose] public section

open Filter
open scoped Matrix MatrixOrder Topology InnerProductSpace RealInnerProductSpace
  Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_11977

/-! ### 1. Matrix and ODE Correspondences -/

section Correspondences

/-- Equality between `sidartheVM` and `proposedM sidartheVA sidartheVJ sidartheVL sidartheVC`. -/
theorem sidartheVM_eq_proposedM :
    sidartheVM = proposedM sidartheVA sidartheVJ sidartheVL sidartheVC := rfl

/-- Equality between `sidartheVN` and `proposedN sidartheVL sidartheVC`. -/
theorem sidartheVN_eq_proposedN :
    sidartheVN = proposedN sidartheVL sidartheVC := rfl

/-- Correspondence between `sidartheVAriMatrix P (ℓ ^ 2)` and `standardAriMatrix` for any
symmetric matrix `P`. -/
theorem sidartheVAriMatrix_eq_standardAriMatrix (P : Matrix (Fin 9) (Fin 9) ℝ)
    (hP : P.IsHermitian) (ℓ : ℝ) :
    sidartheVAriMatrix P (ℓ ^ 2) =
      standardAriMatrix sidartheVA sidartheVG sidartheVH sidartheVC
        sidartheVJ sidartheVL sidartheVK P ℓ := by
  have hPT : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  rw [sidartheVAriMatrix_def, standardAriMatrix_def, sidartheVM_eq_proposedM,
    sidartheVN_eq_proposedN]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, hPT]

/-- Equality between the explicit vector field `sidartheVRhs` and
`plantRhs sidartheVA sidartheVG sidartheVH sidartheVF`. -/
theorem sidartheVRhs_eq_plantRhs :
    sidartheVRhs = plantRhs sidartheVA sidartheVG sidartheVH sidartheVF := by
  funext x
  rw [sidartheVRhs_eq_matrix, plantRhs_apply]

/-- Characterization of SIDARTHE-V plant trajectories via `sidartheVRhs`. -/
theorem isPlantTrajectory_sidartheV_iff {X : Set (EuclideanSpace ℝ (Fin 9))}
    {x : ℝ → EuclideanSpace ℝ (Fin 9)} :
    IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF X x ↔
      (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ X) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (sidartheVRhs (x t)) (Set.Ici 0) t := by
  rw [isPlantTrajectory_iff, sidartheVRhs_eq_plantRhs]

/-- Forward invariance of the unit mass simplex `ODE.massSimplex (Fin 9) 1` for every
`[0, ∞)`-differentiable solution of the SIDARTHE-V ODE starting in the simplex. -/
theorem isPlantTrajectory_sidartheV_massSimplex_of_hasDerivWithinAt
    {x : ℝ → EuclideanSpace ℝ (Fin 9)} (hx₀ : x 0 ∈ ODE.massSimplex (Fin 9) 1)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (sidartheVRhs (x t)) (Set.Ici 0) t) :
    IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
      (ODE.massSimplex (Fin 9) 1) x := by
  rw [isPlantTrajectory_sidartheV_iff]
  refine ⟨fun t ht ↦ ?_, hx⟩
  have hcont : ContinuousOn x (Set.Icc 0 (t + 1)) := fun s hs ↦
    (hx s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Set.Ioo 0 (t + 1), HasDerivAt x (sidartheVRhs (x s)) s := fun s hs ↦
    (hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  exact sidartheVRhs_mem_massSimplex_of_sol hcont hderiv hx₀ t ⟨ht, by linarith⟩

/-- Global existence and uniqueness on `[0, ∞)` for the SIDARTHE-V ODE starting from any state
`x₀ ∈ ODE.massSimplex (Fin 9) 1`. -/
theorem existsUnique_sidartheV_global_simplex_sol {x₀ : EuclideanSpace ℝ (Fin 9)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 9) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 9),
      x 0 = x₀ ∧
      IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
        (ODE.massSimplex (Fin 9) 1) x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 9),
        y 0 = x₀ →
        IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
          (ODE.massSimplex (Fin 9) 1) y →
        Set.EqOn y x (Set.Ici 0) := by
  classical
  have hex : ∀ n : ℕ, ∃ x : ℝ → EuclideanSpace ℝ (Fin 9),
      ContinuousOn x (Set.Icc 0 ((n : ℝ) + 1)) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), x t ∈ ODE.massSimplex (Fin 9) 1) ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1),
        HasDerivWithinAt x (sidartheVRhs (x t)) (Set.Icc 0 ((n : ℝ) + 1)) t) ∧
      (∀ t ∈ Set.Ioo 0 ((n : ℝ) + 1), HasDerivAt x (sidartheVRhs (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 9),
        ContinuousOn y (Set.Icc 0 ((n : ℝ) + 1)) → y 0 = x₀ →
        (∀ t ∈ Set.Ioo 0 ((n : ℝ) + 1), HasDerivAt y (sidartheVRhs (y t)) t) →
        Set.EqOn y x (Set.Icc 0 ((n : ℝ) + 1)) := fun n ↦
    existsUnique_sidartheV_simplex_sol_on_Icc (by positivity) hx₀
  choose sol hsol_cont hsol_0 hsol_simp hsol_dIcc hsol_dIoo hsol_uniq using hex
  have hcompat : ∀ m n : ℕ, m ≤ n →
      Set.EqOn (sol n) (sol m) (Set.Icc 0 ((m : ℝ) + 1)) := by
    intro m n hmn
    have hsub : Set.Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Set.Icc 0 ((n : ℝ) + 1) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hsub_oo : Set.Ioo (0 : ℝ) ((m : ℝ) + 1) ⊆ Set.Ioo 0 ((n : ℝ) + 1) :=
      Set.Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact hsol_uniq m (sol n) ((hsol_cont n).mono hsub) (hsol_0 n)
      (fun t ht ↦ hsol_dIoo n t (hsub_oo ht))
  let x : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦ sol (⌈max t 0⌉₊) t
  have hx_eq_sol : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1), x t = sol n t := by
    intro n t ht
    let m : ℕ := ⌈max t 0⌉₊
    change sol m t = sol n t
    rcases le_total m n with hmn | hnm
    · exact (hcompat m n hmn ⟨ht.1, by
        have hm : t ≤ (m : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
        linarith⟩).symm
    · exact hcompat n m hnm ht
  have hx0 : x 0 = x₀ := by
    rw [hx_eq_sol 0 0 ⟨le_rfl, by norm_num⟩, hsol_0 0]
  have hx_traj : IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
      (ODE.massSimplex (Fin 9) 1) x := by
    rw [isPlantTrajectory_sidartheV_iff]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · let n : ℕ := ⌈max t 0⌉₊
      have ht_mem : t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) :=
        ⟨ht, by have hn : t ≤ (n : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _); linarith⟩
      rw [hx_eq_sol n t ht_mem]
      exact hsol_simp n t ht_mem
    · let n : ℕ := ⌈max t 0⌉₊
      have hn : t ≤ (n : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
      have hd := hsol_dIcc n t ht_mem
      have hcc_mem : Set.Icc (0 : ℝ) ((n : ℝ) + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))) self_mem_nhdsWithin)
          fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩
      have hd_ici : HasDerivWithinAt (sol n) (sidartheVRhs (sol n t)) (Set.Ici 0) t :=
        hd.mono_of_mem_nhdsWithin hcc_mem
      have hev : x =ᶠ[𝓝[Set.Ici 0] t] sol n := by
        have hopen : Set.Iio ((n : ℝ) + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith : t < (n : ℝ) + 1)
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_lt hs_ge
        exact hx_eq_sol n s ⟨hs_ge, hs_lt.le⟩
      exact hd_ici.congr_of_eventuallyEq hev (hx_eq_sol n t ht_mem)
  refine ⟨x, hx0, hx_traj, fun y hy0 hy_traj t ht ↦ ?_⟩
  rw [isPlantTrajectory_sidartheV_iff] at hy_traj
  let n : ℕ := ⌈max t 0⌉₊
  have hn : t ≤ (n : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
  have hsub_cc : Set.Icc (0 : ℝ) ((n : ℝ) + 1) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hy_cont_n : ContinuousOn y (Set.Icc 0 ((n : ℝ) + 1)) := fun s hs ↦
    (hy_traj.2 s hs.1).continuousWithinAt.mono hsub_cc
  have hy_deriv_n : ∀ s ∈ Set.Ioo 0 ((n : ℝ) + 1), HasDerivAt y (sidartheVRhs (y s)) s :=
    fun s hs ↦ (hy_traj.2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
  have heq := hsol_uniq n y hy_cont_n hy0 hy_deriv_n ht_mem
  rw [hx_eq_sol n t ht_mem]
  exact heq

end Correspondences

/-! ### 2. Observability, Complex PBH Detectability, and Hurwitz Stability -/

section ObservabilityAndHurwitz

private def sidartheVAZLoc : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![ ![-500, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -4141, 0, 0, 0, 0, 0, 0, 0]
     , ![0, 2988, -338, 0, 0, 0, 0, 0, 0], ![0, 25, 0, -5100, 0, 0, 0, 0, 0]
     , ![0, 0, 18, 3700, -370, 0, 0, 0, 0], ![0, 0, 0, 1200, 200, -1940, 0, 0, 0]
     , ![0, 1128, 320, 200, 120, 240, 0, 0, 0], ![0, 0, 0, 0, 50, 1700, 0, 0, 0]
     , ![500, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def sidartheVCZLoc : Matrix (Fin 7) (Fin 9) ℤ :=
  Matrix.of
    ![ ![0, 2988, 0, 4900, 0, 0, 0, 0, 0], ![0, 0, 10000, 0, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 10000, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 10000, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0, 10000, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 10000]
     , ![10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000] ]

private lemma sidartheVAQ_eq_lit :
    sidartheVAQ = Matrix.of
      ![ ![-(500 / 10000 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0]
       , ![0, -(2988 / 10000 + 25 / 10000 + 1128 / 10000), 0, 0, 0, 0, 0, 0, 0]
       , ![0, 2988 / 10000, -(18 / 10000 + 320 / 10000), 0, 0, 0, 0, 0, 0]
       , ![0, 25 / 10000, 0, -(3700 / 10000 + 1200 / 10000 + 200 / 10000), 0, 0, 0, 0, 0]
       , ![0, 0, 18 / 10000, 3700 / 10000, -(200 / 10000 + 120 / 10000 + 50 / 10000),
            0, 0, 0, 0]
       , ![0, 0, 0, 1200 / 10000, 200 / 10000, -(240 / 10000 + 1700 / 10000), 0, 0, 0]
       , ![0, 1128 / 10000, 320 / 10000, 200 / 10000, 120 / 10000, 240 / 10000, 0, 0, 0]
       , ![0, 0, 0, 0, 50 / 10000, 1700 / 10000, 0, 0, 0]
       , ![500 / 10000, 0, 0, 0, 0, 0, 0, 0, 0] ] := rfl

private lemma sidartheVCQ_eq_lit :
    sidartheVCQ = Matrix.of
      ![ ![0, 2988 / 10000, 0, 3700 / 10000 + 1200 / 10000, 0, 0, 0, 0, 0]
       , ![0, 0, 1, 0, 0, 0, 0, 0, 0]
       , ![0, 0, 0, 0, 1, 0, 0, 0, 0]
       , ![0, 0, 0, 0, 0, 1, 0, 0, 0]
       , ![0, 0, 0, 0, 0, 0, 0, 1, 0]
       , ![0, 0, 0, 0, 0, 0, 0, 0, 1]
       , ![1, 1, 1, 1, 1, 1, 1, 1, 1] ] := rfl

private lemma sidartheVAQ_eq_int_loc :
    sidartheVAQ = ((1 / 10000 : ℚ) • sidartheVAZLoc.map (Int.castRingHom ℚ)) := by
  rw [sidartheVAQ_eq_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sidartheVAZLoc]

private lemma sidartheVCQ_eq_int_loc :
    sidartheVCQ = ((1 / 10000 : ℚ) • sidartheVCZLoc.map (Int.castRingHom ℚ)) := by
  rw [sidartheVCQ_eq_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sidartheVCZLoc]

private lemma sidartheVCZ_mul_VAZ_row_1 :
    ∀ j : Fin 9, (sidartheVCZLoc * sidartheVAZLoc) 1 j =
      (![0, 29880000, -3380000, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) j := by decide

private lemma sidartheVCZ_mul_VAZ_row_5 :
    ∀ j : Fin 9, (sidartheVCZLoc * sidartheVAZLoc) 5 j =
      (![5000000, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) j := by decide

private lemma sidartheVAQ_sidartheVCQ_isObservable :
    Matrix.IsObservable sidartheVAQ sidartheVCQ := by
  rw [Matrix.isObservable_iff_forall_fin]
  intro v hv
  have h0 := hv ⟨0, by decide⟩
  have h1 := hv ⟨1, by decide⟩
  simp only [pow_zero, Matrix.mul_one, pow_one, sidartheVCQ_eq_int_loc, sidartheVAQ_eq_int_loc,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, Matrix.smul_mulVec] at h0 h1
  have h0z : (sidartheVCZLoc.map (Int.castRingHom ℚ)) *ᵥ v = 0 :=
    smul_eq_zero.mp h0 |>.resolve_left (by norm_num)
  have h1z : ((sidartheVCZLoc * sidartheVAZLoc).map (Int.castRingHom ℚ)) *ᵥ v = 0 :=
    smul_eq_zero.mp h1 |>.resolve_left (by norm_num)
  have hc0 := congrFun h0z 0
  have hc1 := congrFun h0z 1
  have hc2 := congrFun h0z 2
  have hc3 := congrFun h0z 3
  have hc4 := congrFun h0z 4
  have hc5 := congrFun h0z 5
  have hc6 := congrFun h0z 6
  have ha1 := congrFun h1z 1
  have ha5 := congrFun h1z 5
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Pi.zero_apply] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 ha1 ha5
  simp only [sidartheVCZLoc, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_succ] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
  simp_rw [sidartheVCZ_mul_VAZ_row_1] at ha1
  simp_rw [sidartheVCZ_mul_VAZ_row_5] at ha5
  norm_num at hc0 hc1 hc2 hc3 hc4 hc5 hc6 ha1 ha5
  have hv2 : v 2 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hv5 : v 5 = 0 := by linarith
  have hv7 : v 7 = 0 := by linarith
  have hv8 : v 8 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv3 : v 3 = 0 := by linarith
  have hv6 : v 6 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- Kalman observability of the real SIDARTHE-V linear pair `(sidartheVA, sidartheVC)`. -/
theorem sidartheVA_sidartheVC_isObservable :
    Matrix.IsObservable sidartheVA sidartheVC := by
  have hA : sidartheVA = sidartheVAQ.map (Rat.castHom ℝ) := rfl
  have hC : sidartheVC = sidartheVCQ.map (Rat.castHom ℝ) := rfl
  rw [hA, hC, Matrix.isObservable_map_iff (Rat.castHom ℝ) sidartheVAQ sidartheVCQ]
  exact sidartheVAQ_sidartheVCQ_isObservable

/-- Complex PBH detectability of the real SIDARTHE-V linear pair `(sidartheVA, sidartheVC)`. -/
theorem sidartheVA_sidartheVC_isHurwitzDetectable :
    IsHurwitzDetectable sidartheVA sidartheVC :=
  isHurwitzDetectable_of_isObservable sidartheVA_sidartheVC_isObservable

/-- Hurwitz stability of the SIDARTHE-V observer error matrix `sidartheVM`. -/
theorem sidartheVM_isHurwitzStable : Matrix.IsHurwitzStable sidartheVM := by
  have hneg : (-sidartheVAriMatrix sidartheVP₁ 1).PosDef := neg_sidartheVAriMatrix_one_posDef
  let B₁ : Matrix (Fin 9) (Fin 4) ℝ := sidartheVP₁ * sidartheVN * sidartheVG
  let B₂ : Matrix (Fin 5) (Fin 9) ℝ := sidartheVH - sidartheVK * sidartheVC
  have hB1 : (B₁ * B₁ᵀ).PosSemidef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 4) (R := ℝ)).mul_mul_conjTranspose_same B₁
  have hB2 : (B₂ᵀ * B₂).PosSemidef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 5) (R := ℝ)).conjTranspose_mul_mul_same B₂
  have hsum : -(sidartheVMᵀ * sidartheVP₁ + sidartheVP₁ * sidartheVM) =
      -sidartheVAriMatrix sidartheVP₁ 1 + (B₁ * B₁ᵀ + B₂ᵀ * B₂) := by
    rw [sidartheVAriMatrix_def, one_smul]
    dsimp only [B₁, B₂]
    abel
  have hdiss : (-(sidartheVMᵀ * sidartheVP₁ + sidartheVP₁ * sidartheVM)).PosDef := by
    rw [hsum]
    exact hneg.add_posSemidef (hB1.add hB2)
  exact isHurwitzStable_of_lyapunov_dissipation sidartheVP₁_posDef hdiss

end ObservabilityAndHurwitz

/-! ### 3. Lipschitz, ARI, and LMI Feasibility -/

section LipschitzAriLmi

/-- The SIDARTHE-V nonlinearity `sidartheVF ∘ H` has Lipschitz constant `1` on the unit mass
simplex `ODE.massSimplex (Fin 9) 1`. -/
theorem sidartheVF_isLipschitzOn_massSimplex :
    IsLipschitzOn sidartheVH sidartheVF (ODE.massSimplex (Fin 9) 1) 1 :=
  ⟨zero_le_one, sidartheVF_lipschitzOn_massSimplex⟩

/-- The SIDARTHE-V nonlinearity `sidartheVF ∘ H` has Lipschitz constant `√5` on the unit
hypercube `ODE.boxCube (Fin 9) 0 1`. -/
theorem sidartheVF_isLipschitzOn_boxCube :
    IsLipschitzOn sidartheVH sidartheVF (ODE.boxCube (Fin 9) 0 1) (Real.sqrt 5) :=
  ⟨Real.sqrt_nonneg _, sidartheVF_lipschitzOn_boxCube⟩

/-- The SIDARTHE-V nonlinearity `sidartheVF ∘ H` does not satisfy `IsLipschitzOn` with constant
`1` on `ODE.boxCube (Fin 9) 0 1`. -/
theorem sidartheV_not_isLipschitzOn_boxCube_one :
    ¬ IsLipschitzOn sidartheVH sidartheVF (ODE.boxCube (Fin 9) 0 1) 1 := by
  intro hlip
  obtain ⟨x, hx, xhat, hxhat, _, _, hlt⟩ := erratum_sidartheVF_not_lipschitzOne_on_boxCube
  linarith [hlip.2 x hx xhat hxhat]

/-- Standard ARI positivity for the SIDARTHE-V observer gains at `ℓ = 1` and `P = sidartheVP₁`. -/
theorem sidartheV_standardAri_one_posDef :
    (-(standardAriMatrix sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVP₁ 1)).PosDef := by
  rw [← sidartheVAriMatrix_eq_standardAriMatrix sidartheVP₁ sidartheVP₁_posDef.isHermitian, one_pow]
  exact neg_sidartheVAriMatrix_one_posDef

/-- Standard ARI positivity for the SIDARTHE-V observer gains at `ℓ = √5` and
`P = sidartheVP₅`. -/
theorem sidartheV_standardAri_sqrt5_posDef :
    (-(standardAriMatrix sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVP₅ (Real.sqrt 5))).PosDef := by
  rw [← sidartheVAriMatrix_eq_standardAriMatrix sidartheVP₅ sidartheVP₅_posDef.isHermitian,
    Real.sq_sqrt (by norm_num)]
  exact neg_sidartheVAriMatrix_five_posDef

/-- Feasibility of the standard observer LMIs for `(sidartheVA, sidartheVG, sidartheVH, sidartheVC)`
at Lipschitz constant `ℓ = 1`. -/
theorem sidartheV_standardLmi_one_feasible :
    ∃ (P Q : Matrix (Fin 9) (Fin 9) ℝ) (K : Matrix (Fin 5) (Fin 7) ℝ)
      (R S : Matrix (Fin 9) (Fin 7) ℝ),
      P.PosDef ∧ Q.PosDef ∧
        (-(standardLmiBlock₁ sidartheVA sidartheVG sidartheVC P Q R S)).PosDef ∧
        standardLmiBlock₂ sidartheVH sidartheVC K Q 1 ≤ 0 :=
  (standardAri_iff_standardLmi sidartheVA sidartheVG sidartheVH sidartheVC 1 one_pos).mp
    ⟨sidartheVP₁, sidartheVJ, sidartheVL, sidartheVK, sidartheVP₁_posDef,
      sidartheV_standardAri_one_posDef⟩

/-- Feasibility of the standard observer LMIs for `(sidartheVA, sidartheVG, sidartheVH, sidartheVC)`
at Lipschitz constant `ℓ = √5`. -/
theorem sidartheV_standardLmi_sqrt5_feasible :
    ∃ (P Q : Matrix (Fin 9) (Fin 9) ℝ) (K : Matrix (Fin 5) (Fin 7) ℝ)
      (R S : Matrix (Fin 9) (Fin 7) ℝ),
      P.PosDef ∧ Q.PosDef ∧
        (-(standardLmiBlock₁ sidartheVA sidartheVG sidartheVC P Q R S)).PosDef ∧
        standardLmiBlock₂ sidartheVH sidartheVC K Q (Real.sqrt 5) ≤ 0 :=
  (standardAri_iff_standardLmi sidartheVA sidartheVG sidartheVH sidartheVC
      (Real.sqrt 5) (by positivity)).mp
    ⟨sidartheVP₅, sidartheVJ, sidartheVL, sidartheVK, sidartheVP₅_posDef,
      sidartheV_standardAri_sqrt5_posDef⟩

end LipschitzAriLmi

/-! ### 4. SIDARTHE-V Observer Convergence -/

section ObserverConvergence

private lemma norm_sq_sidartheVF_sub_le_loc (z zhat : EuclideanSpace ℝ (Fin 5)) :
    ‖sidartheVF z - sidartheVF zhat‖ ^ 2 ≤
      ‖(1 / 2 : ℝ) • (z + zhat)‖ ^ 2 * ‖z - zhat‖ ^ 2 := by
  let m : EuclideanSpace ℝ (Fin 5) := (1 / 2 : ℝ) • (z + zhat)
  let d : EuclideanSpace ℝ (Fin 5) := z - zhat
  have hdiff (i : Fin 4) :
      (sidartheVF z - sidartheVF zhat) i = m 0 * d i.succ + m i.succ * d 0 := by
    simp only [PiLp.sub_apply, sidartheVF_apply, m, d, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul]
    ring
  have hcs : (∑ i : Fin 4, m i.succ * d i.succ) ^ 2 ≤
      (∑ i : Fin 4, m i.succ ^ 2) * (∑ i : Fin 4, d i.succ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 4 ↦ m i.succ)
      (fun i : Fin 4 ↦ d i.succ)
  have hsq_m : ‖m‖ ^ 2 = m 0 ^ 2 + ∑ i : Fin 4, m i.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have hsq_d : ‖d‖ ^ 2 = d 0 ^ 2 + ∑ i : Fin 4, d i.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [hdiff, add_sq, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin 4, (m 0 * d i.succ) ^ 2 = m 0 ^ 2 * ∑ i : Fin 4, d i.succ ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
  have h2 : ∑ i : Fin 4, 2 * (m 0 * d i.succ) * (m i.succ * d 0) =
      2 * (m 0 * d 0) * ∑ i : Fin 4, m i.succ * d i.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : ∑ i : Fin 4, (m i.succ * d 0) ^ 2 = d 0 ^ 2 * ∑ i : Fin 4, m i.succ ^ 2 := by
    simp only [mul_pow, mul_comm _ (d 0 ^ 2), ← Finset.mul_sum]
  rw [h1, h2, h3, hsq_m, hsq_d]
  nlinarith [sq_nonneg (m 0 * d 0 - ∑ i : Fin 4, m i.succ * d i.succ)]

private lemma norm_sidartheVF_sub_le (z zhat : EuclideanSpace ℝ (Fin 5)) :
    ‖sidartheVF z - sidartheVF zhat‖ ≤ ‖(1 / 2 : ℝ) • (z + zhat)‖ * ‖z - zhat‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact norm_sq_sidartheVF_sub_le_loc z zhat

private lemma norm_sidartheVH_le_loc (v : EuclideanSpace ℝ (Fin 9)) :
    ‖sidartheVH.toEuclideanLin v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [sidartheVH_toEuclideanLin_apply]
  have hinj : Function.Injective (Fin.castAdd 4 : Fin 5 → Fin 9) := Fin.castAdd_injective 5 4
  calc ∑ i : Fin 5, v (Fin.castAdd 4 i) ^ 2
      = ∑ j ∈ Finset.univ.image (Fin.castAdd 4), v j ^ 2 :=
        (Finset.sum_image (f := fun j ↦ v j ^ 2) fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ j : Fin 9, v j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma sidartheV_innovation_sub (x xhat : EuclideanSpace ℝ (Fin 9)) :
    sidartheVH.toEuclideanLin x -
      (sidartheVH.toEuclideanLin xhat +
        sidartheVK.toEuclideanLin (sidartheVC.toEuclideanLin x - sidartheVC.toEuclideanLin xhat)) =
      (sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (x - xhat) := by
  ext i
  have hsub : (x - xhat).ofLp = x.ofLp - xhat.ofLp := rfl
  have hvc : (WithLp.toLp 2 (sidartheVC *ᵥ x.ofLp) -
      WithLp.toLp 2 (sidartheVC *ᵥ xhat.ofLp)).ofLp =
      sidartheVC *ᵥ x.ofLp - sidartheVC *ᵥ xhat.ofLp := rfl
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.add_apply,
    WithLp.ofLp_toLp, hvc, Matrix.sub_mulVec, hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Pi.sub_apply]
  ring

private lemma tendsto_zero_of_exp_decay_loc {E : Type*} [NormedAddCommGroup E]
    {e : ℝ → E} {c α : ℝ} (hα : 0 < α)
    (hdec : ∀ t ∈ Set.Ici (0 : ℝ), ‖e t‖ ≤ c * Real.exp (-α * t) * ‖e 0‖) :
    Tendsto e atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
  have hbound : Tendsto (fun t : ℝ ↦ c * Real.exp (-α * t) * ‖e 0‖) atTop (𝓝 0) := by
    simpa using (hexp.const_mul c).mul_const ‖e 0‖
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hdec t ht

/-- Uniform exponential decay of the SIDARTHE-V estimation error on `ODE.massSimplex (Fin 9) 1`
for all trajectories whose innovation argument satisfies `‖v t‖ ≤ 1` for all `t ≥ 0`. -/
theorem sidartheV_observer_exp_decay_of_norm_v_le_one :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)} {y : ℝ → EuclideanSpace ℝ (Fin 7)}
        {v : ℝ → EuclideanSpace ℝ (Fin 5)},
        IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
          (ODE.massSimplex (Fin 9) 1) x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
          sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat →
        (∀ t ∈ Set.Ici (0 : ℝ), ‖v t‖ ≤ 1) →
        ∀ t ∈ Set.Ici (0 : ℝ), ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  obtain ⟨c, α, hc, hα, hdec⟩ := ari1_exp_decay_of_innovation_bound
    sidartheVP₁_posDef sidartheV_standardAri_one_posDef
  refine ⟨c, α, hc, hα, fun {x z xhat y v} hx hy hobs hv t ht ↦ ?_⟩
  refine hdec hx hy hobs (fun s hs ↦ ?_) t ht
  have hdiff : sidartheVH.toEuclideanLin (x s) - v s =
      (sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (x s - xhat s) := by
    rw [hobs.v_eq s hs, hy s hs]
    exact sidartheV_innovation_sub (x s) (xhat s)
  have hx_norm : ‖x s‖ ≤ 1 :=
    ODE.norm_le_of_mem_massSimplex zero_le_one ((isPlantTrajectory_iff.mp hx).1 s hs)
  have hm_norm : ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖ ≤ 1 := by
    calc ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖
        = (1 / 2 : ℝ) * ‖sidartheVH.toEuclideanLin (x s) + v s‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (‖sidartheVH.toEuclideanLin (x s)‖ + ‖v s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (‖x s‖ + ‖v s‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (norm_sidartheVH_le_loc (x s)) le_rfl)
            (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := by linarith [hv s hs]
      _ = 1 := by norm_num
  calc ‖sidartheVF (sidartheVH.toEuclideanLin (x s)) - sidartheVF (v s)‖
      ≤ ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖ *
          ‖sidartheVH.toEuclideanLin (x s) - v s‖ := norm_sidartheVF_sub_le _ _
    _ ≤ 1 * ‖sidartheVH.toEuclideanLin (x s) - v s‖ :=
        mul_le_mul_of_nonneg_right hm_norm (norm_nonneg _)
    _ = 1 * ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (x s - xhat s)‖ := by
        rw [hdiff]

/-- Asymptotic convergence `x(t) - xhat(t) → 0` for the SIDARTHE-V observer on
`ODE.massSimplex (Fin 9) 1` whenever `‖v t‖ ≤ 1` for all `t ≥ 0`. -/
theorem sidartheV_observer_tendsto_zero_of_norm_v_le_one
    {x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)} {y : ℝ → EuclideanSpace ℝ (Fin 7)}
    {v : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
      (ODE.massSimplex (Fin 9) 1) x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t))
    (hobs : IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat)
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), ‖v t‖ ≤ 1) :
    Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hα, hdec⟩ := sidartheV_observer_exp_decay_of_norm_v_le_one
  exact tendsto_zero_of_exp_decay_loc hα (hdec hx hy hobs hv)

/-- Uniform exponential decay of the SIDARTHE-V estimation error on `ODE.boxCube (Fin 9) 0 1`
for all trajectories whose innovation argument lies in `ODE.boxCube (Fin 5) (-1) 1`. -/
theorem sidartheV_observer_exp_decay_of_v_mem_boxCube :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)} {y : ℝ → EuclideanSpace ℝ (Fin 7)}
        {v : ℝ → EuclideanSpace ℝ (Fin 5)},
        IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
          (ODE.boxCube (Fin 9) 0 1) x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
          sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat →
        (∀ t ∈ Set.Ici (0 : ℝ), v t ∈ ODE.boxCube (Fin 5) (-1) 1) →
        ∀ t ∈ Set.Ici (0 : ℝ), ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  obtain ⟨c, α, hc, hα, hdec⟩ := ari1_exp_decay_of_innovation_bound
    sidartheVP₅_posDef sidartheV_standardAri_sqrt5_posDef
  refine ⟨c, α, hc, hα, fun {x z xhat y v} hx hy hobs hv t ht ↦ ?_⟩
  refine hdec hx hy hobs (fun s hs ↦ ?_) t ht
  have hdiff : sidartheVH.toEuclideanLin (x s) - v s =
      (sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (x s - xhat s) := by
    rw [hobs.v_eq s hs, hy s hs]
    exact sidartheV_innovation_sub (x s) (xhat s)
  have hm_norm : ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖ ≤ Real.sqrt 5 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      EuclideanSpace.real_norm_sq_eq]
    have hxt := (isPlantTrajectory_iff.mp hx).1 s hs
    have hvt := hv s hs
    have hentry (i : Fin 5) :
        (((1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)) i) ^ 2 ≤ 1 := by
      have hxi := hxt (Fin.castAdd 4 i)
      have hvi := hvt i
      have hmi : -1 ≤ ((1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)) i ∧
          ((1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)) i ≤ 1 := by
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sidartheVH_toEuclideanLin_apply]
        constructor <;> linarith [hxi.1, hxi.2, hvi.1, hvi.2]
      simpa only [one_pow] using sq_le_sq' hmi.1 hmi.2
    calc ∑ i : Fin 5, (((1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)) i) ^ 2
        ≤ ∑ _i : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hentry i
      _ = 5 := by simp
  calc ‖sidartheVF (sidartheVH.toEuclideanLin (x s)) - sidartheVF (v s)‖
      ≤ ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖ *
          ‖sidartheVH.toEuclideanLin (x s) - v s‖ := norm_sidartheVF_sub_le _ _
    _ ≤ Real.sqrt 5 * ‖sidartheVH.toEuclideanLin (x s) - v s‖ :=
        mul_le_mul_of_nonneg_right hm_norm (norm_nonneg _)
    _ = Real.sqrt 5 * ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (x s - xhat s)‖ := by
        rw [hdiff]

/-- Asymptotic convergence `x(t) - xhat(t) → 0` for the SIDARTHE-V observer on
`ODE.boxCube (Fin 9) 0 1` whenever `v t ∈ ODE.boxCube (Fin 5) (-1) 1` for all `t ≥ 0`. -/
theorem sidartheV_observer_tendsto_zero_of_v_mem_boxCube
    {x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)} {y : ℝ → EuclideanSpace ℝ (Fin 7)}
    {v : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
      (ODE.boxCube (Fin 9) 0 1) x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t))
    (hobs : IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat)
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), v t ∈ ODE.boxCube (Fin 5) (-1) 1) :
    Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hα, hdec⟩ := sidartheV_observer_exp_decay_of_v_mem_boxCube
  exact tendsto_zero_of_exp_decay_loc hα (hdec hx hy hobs hv)

private def sidartheVHZLoc : Matrix (Fin 5) (Fin 9) ℤ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def sidartheVKZLoc : Matrix (Fin 5) (Fin 7) ℤ :=
  Matrix.of
    ![ ![-9283, -3876, -3876, -3876, -3876, -3876, 3876]
     , ![4916, -1103, -1103, -1103, -1103, -1103, 1103], ![0, 8329, 0, 0, 0, 0, 0]
     , ![14001, 672, 672, 672, 672, 672, -672], ![0, 0, 8329, 0, 0, 0, 0] ]

private def sidartheVHKCZLoc : Matrix (Fin 5) (Fin 9) ℤ :=
  (10 ^ 8 : ℤ) • sidartheVHZLoc - sidartheVKZLoc * sidartheVCZLoc

private lemma sidartheVHQ_eq_lit :
    sidartheVHQ = Matrix.of (fun (i : Fin 5) (j : Fin 9) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0) :=
  rfl

private lemma sidartheVKQ_eq_lit :
    sidartheVKQ = Matrix.of
      ![ ![-9283 / 10000, -3876 / 10000, -3876 / 10000, -3876 / 10000,
            -3876 / 10000, -3876 / 10000, 3876 / 10000]
       , ![4916 / 10000, -1103 / 10000, -1103 / 10000, -1103 / 10000,
            -1103 / 10000, -1103 / 10000, 1103 / 10000]
       , ![0, 8329 / 10000, 0, 0, 0, 0, 0]
       , ![14001 / 10000, 672 / 10000, 672 / 10000, 672 / 10000,
            672 / 10000, 672 / 10000, -672 / 10000]
       , ![0, 0, 8329 / 10000, 0, 0, 0, 0] ] := rfl

private lemma sidartheVHQ_eq_int_loc :
    sidartheVHQ = sidartheVHZLoc.map (Int.castRingHom ℚ) := by
  rw [sidartheVHQ_eq_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sidartheVHZLoc]

private lemma sidartheVKQ_eq_int_loc :
    sidartheVKQ = ((1 / 10000 : ℚ) • sidartheVKZLoc.map (Int.castRingHom ℚ)) := by
  rw [sidartheVKQ_eq_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sidartheVKZLoc]

private lemma sidartheVHKCQ_eq_int_loc :
    sidartheVHQ - sidartheVKQ * sidartheVCQ =
      ((1 / 10 ^ 8 : ℚ) • sidartheVHKCZLoc.map (Int.castRingHom ℚ)) := by
  rw [sidartheVHQ_eq_int_loc, sidartheVKQ_eq_int_loc, sidartheVCQ_eq_int_loc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
  ext i j
  simp only [sidartheVHKCZLoc, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
    smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

private lemma sidartheVHKCZLoc_sum_sq_le :
    ∑ i : Fin 5, ∑ j : Fin 9, sidartheVHKCZLoc i j ^ 2 ≤ (2 * 10 ^ 8 : ℤ) ^ 2 := by
  decide

private lemma norm_toEuclideanLin_le_of_sum_sq_loc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∑ i, ∑ j, M i j ^ 2 ≤ C ^ 2)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hrow (i : Fin m) : (M.toEuclideanLin v i) ^ 2 ≤ (∑ j, M i j ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j, M i j * v j) ^ 2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)
  calc ∑ i : Fin m, (M.toEuclideanLin v i) ^ 2
      ≤ ∑ i : Fin m, (∑ j, M i j ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i, ∑ j, M i j ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ C ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)

private lemma norm_sidartheVHKC_le (u : EuclideanSpace ℝ (Fin 9)) :
    ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin u‖ ≤ 2 * ‖u‖ := by
  have hH : sidartheVH = sidartheVHQ.map (Rat.castHom ℝ) := rfl
  have hK : sidartheVK = sidartheVKQ.map (Rat.castHom ℝ) := rfl
  have hC : sidartheVC = sidartheVCQ.map (Rat.castHom ℝ) := rfl
  have hHKC : sidartheVH - sidartheVK * sidartheVC =
      ((1 / 10 ^ 8 : ℝ) • sidartheVHKCZLoc.map (Int.castRingHom ℝ)) := by
    have hQ := congrArg (Matrix.map · (Rat.castHom ℝ)) sidartheVHKCQ_eq_int_loc
    rw [hH, hK, hC]
    ext i j
    have hij := congrFun (congrFun hQ i) j
    simpa [Matrix.mul_apply] using hij
  have hZ : ∑ i : Fin 5, ∑ j : Fin 9, (sidartheVHKCZLoc i j : ℝ) ^ 2 ≤
      ((2 * 10 ^ 8 : ℝ) ^ 2) := by
    exact_mod_cast sidartheVHKCZLoc_sum_sq_le
  have hsum : ∑ i : Fin 5, ∑ j : Fin 9, (sidartheVH - sidartheVK * sidartheVC) i j ^ 2 ≤
      (2 : ℝ) ^ 2 := by
    rw [hHKC]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast, mul_pow,
      ← Finset.mul_sum]
    nlinarith
  exact norm_toEuclideanLin_le_of_sum_sq_loc _ (by positivity) hsum u

private lemma sidartheVP5_eq_diag :
    sidartheVP₅ = Matrix.diagonal ![2, 2, 2, 2, 2, 2, 1, 2, 2] := rfl

private lemma inner_sidartheVP5_eq_sum (u : EuclideanSpace ℝ (Fin 9)) :
    ⟪u, sidartheVP₅.toEuclideanLin u⟫_ℝ =
      ∑ i : Fin 9, (![2, 2, 2, 2, 2, 2, 1, 2, 2] : Fin 9 → ℝ) i * u i ^ 2 := by
  rw [sidartheVP5_eq_diag]
  have hdot := Matrix.inner_toEuclideanCLM
    (Matrix.diagonal (![2, 2, 2, 2, 2, 2, 1, 2, 2] : Fin 9 → ℝ)) u u
  simp only [Matrix.toEuclideanCLM_apply] at hdot
  rw [hdot, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec_diagonal]
  ring

private lemma norm_sq_le_inner_sidartheVP5 (u : EuclideanSpace ℝ (Fin 9)) :
    ‖u‖ ^ 2 ≤ ⟪u, sidartheVP₅.toEuclideanLin u⟫_ℝ := by
  rw [EuclideanSpace.real_norm_sq_eq, inner_sidartheVP5_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : (1 : ℝ) ≤ (![2, 2, 2, 2, 2, 2, 1, 2, 2] : Fin 9 → ℝ) i := by
    fin_cases i <;> norm_num
  nlinarith [sq_nonneg (u i)]

private lemma inner_sidartheVP5_le_two_mul_norm_sq (u : EuclideanSpace ℝ (Fin 9)) :
    ⟪u, sidartheVP₅.toEuclideanLin u⟫_ℝ ≤ 2 * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, inner_sidartheVP5_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h2 : (![2, 2, 2, 2, 2, 2, 1, 2, 2] : Fin 9 → ℝ) i ≤ 2 := by
    fin_cases i <;> norm_num
  nlinarith [sq_nonneg (u i)]

private lemma sidartheV_lyapunov_deriv_le_of_pointwise_bound
    {e_val : EuclideanSpace ℝ (Fin 9)} {fdiff : EuclideanSpace ℝ (Fin 4)}
    (hbound : ‖fdiff‖ ≤
      Real.sqrt 5 * ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val‖) :
    2 * ⟪e_val, sidartheVP₅.toEuclideanLin
      (sidartheVM.toEuclideanLin e_val +
        (sidartheVN * sidartheVG).toEuclideanLin fdiff)⟫_ℝ ≤ 0 := by
  let P : Matrix (Fin 9) (Fin 9) ℝ := sidartheVP₅
  let M : Matrix (Fin 9) (Fin 9) ℝ := sidartheVM
  let N : Matrix (Fin 9) (Fin 4) ℝ := sidartheVN * sidartheVG
  let ξ : Fin 9 → ℝ := e_val.ofLp
  let ftilde : Fin 4 → ℝ := fdiff.ofLp
  have hP : P.PosDef := sidartheVP₅_posDef
  have hPT : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).eq
  let Γ : Matrix (Fin 4) (Fin 9) ℝ := (P * sidartheVN * sidartheVG)ᵀ
  have hΓT : Γᵀ = P * sidartheVN * sidartheVG := Matrix.transpose_transpose _
  have he'_dot : ⟪e_val, P.toEuclideanLin (M.toEuclideanLin e_val + N.toEuclideanLin fdiff)⟫_ℝ =
      ξ ⬝ᵥ (P * M) *ᵥ ξ + ξ ⬝ᵥ (Γᵀ *ᵥ ftilde) := by
    have he'_ofLp : P *ᵥ (M.toEuclideanLin e_val + N.toEuclideanLin fdiff).ofLp =
        (P * M) *ᵥ ξ + Γᵀ *ᵥ ftilde := by
      change (P.toEuclideanLin (M.toEuclideanLin e_val + N.toEuclideanLin fdiff)).ofLp =
        (P * M) *ᵥ ξ + Γᵀ *ᵥ ftilde
      simp only [M, N, Γ, map_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rfl
    simpa only [Matrix.toEuclideanCLM_apply, he'_ofLp, dotProduct_add] using
      Matrix.inner_toEuclideanCLM P e_val (M.toEuclideanLin e_val + N.toEuclideanLin fdiff)
  have hlin : 2 * (ξ ⬝ᵥ (P * M) *ᵥ ξ) = ξ ⬝ᵥ (Mᵀ * P + P * M) *ᵥ ξ := by
    have hMT : ξ ⬝ᵥ (Mᵀ * P) *ᵥ ξ = ξ ⬝ᵥ (P * M) *ᵥ ξ := by
      calc ξ ⬝ᵥ (Mᵀ * P) *ᵥ ξ
          = (ξ ᵥ* Mᵀ) ⬝ᵥ (P *ᵥ ξ) := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = (M *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = ((M *ᵥ ξ) ᵥ* P) ⬝ᵥ ξ := Matrix.dotProduct_mulVec _ P _
        _ = (Pᵀ *ᵥ (M *ᵥ ξ)) ⬝ᵥ ξ := by rw [Matrix.mulVec_transpose]
        _ = (P *ᵥ (M *ᵥ ξ)) ⬝ᵥ ξ := by rw [hPT]
        _ = ξ ⬝ᵥ (P * M) *ᵥ ξ := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
    rw [Matrix.add_mulVec, dotProduct_add, hMT]
    ring
  have hyoung : 2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) ≤
      (Γ *ᵥ ξ) ⬝ᵥ (Γ *ᵥ ξ) + ftilde ⬝ᵥ ftilde := by
    have hswap : ξ ⬝ᵥ (Γᵀ *ᵥ ftilde) = (Γ *ᵥ ξ) ⬝ᵥ ftilde := by
      calc ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)
          = (ξ ᵥ* Γᵀ) ⬝ᵥ ftilde := Matrix.dotProduct_mulVec ξ Γᵀ ftilde
        _ = (Γ *ᵥ ξ) ⬝ᵥ ftilde := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hsq : 0 ≤ ∑ i : Fin 4, ((Γ *ᵥ ξ) i - ftilde i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [hswap]
    simp only [dotProduct] at hsq ⊢
    have hexp : ∑ i : Fin 4, ((Γ *ᵥ ξ) i - ftilde i) ^ 2 =
        ∑ i : Fin 4, (Γ *ᵥ ξ) i * (Γ *ᵥ ξ) i + ∑ i : Fin 4, ftilde i * ftilde i -
          2 * ∑ i : Fin 4, (Γ *ᵥ ξ) i * ftilde i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hGamma_term : (Γ *ᵥ ξ) ⬝ᵥ (Γ *ᵥ ξ) =
      ξ ⬝ᵥ ((P * sidartheVN * sidartheVG) * (P * sidartheVN * sidartheVG)ᵀ) *ᵥ ξ := by
    calc (Γ *ᵥ ξ) ⬝ᵥ (Γ *ᵥ ξ)
        = (ξ ᵥ* Γᵀ) ⬝ᵥ (Γ *ᵥ ξ) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ξ ⬝ᵥ (Γᵀ *ᵥ (Γ *ᵥ ξ)) := by rw [← Matrix.dotProduct_mulVec]
      _ = ξ ⬝ᵥ (Γᵀ * Γ) *ᵥ ξ := by rw [Matrix.mulVec_mulVec]
      _ = ξ ⬝ᵥ ((P * sidartheVN * sidartheVG) * (P * sidartheVN * sidartheVG)ᵀ) *ᵥ ξ := by
          rw [hΓT]
  have hf_dot : ftilde ⬝ᵥ ftilde = ‖fdiff‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    dsimp only [ftilde]
    simp_rw [sq]
  have hHKC_dot : ((sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val).ofLp ⬝ᵥ
        ((sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val).ofLp =
      ξ ⬝ᵥ ((sidartheVH - sidartheVK * sidartheVC)ᵀ *
        (sidartheVH - sidartheVK * sidartheVC)) *ᵥ ξ := by
    have hHKC : ((sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val).ofLp =
        (sidartheVH - sidartheVK * sidartheVC) *ᵥ ξ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ξ]
    rw [hHKC]
    calc ((sidartheVH - sidartheVK * sidartheVC) *ᵥ ξ) ⬝ᵥ
          ((sidartheVH - sidartheVK * sidartheVC) *ᵥ ξ)
        = (ξ ᵥ* (sidartheVH - sidartheVK * sidartheVC)ᵀ) ⬝ᵥ
            ((sidartheVH - sidartheVK * sidartheVC) *ᵥ ξ) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ξ ⬝ᵥ ((sidartheVH - sidartheVK * sidartheVC)ᵀ *
            (sidartheVH - sidartheVK * sidartheVC)) *ᵥ ξ := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hsq_bound : ‖fdiff‖ ^ 2 ≤
      5 * ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val‖ ^ 2 := by
    have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hbound
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hW_bound : ftilde ⬝ᵥ ftilde ≤
      ξ ⬝ᵥ ((5 : ℝ) • ((sidartheVH - sidartheVK * sidartheVC)ᵀ *
        (sidartheVH - sidartheVK * sidartheVC))) *ᵥ ξ := by
    rw [hf_dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hHKC_dot]
    have hnorm : ((sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val).ofLp ⬝ᵥ
          ((sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val).ofLp =
        ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin e_val‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct]; simp_rw [sq]
    rw [hnorm]
    exact hsq_bound
  have hari_nonpos : ξ ⬝ᵥ (sidartheVAriMatrix P 5) *ᵥ ξ ≤ 0 := by
    have hnonneg : 0 ≤ ξ ⬝ᵥ ((-sidartheVAriMatrix P 5) *ᵥ ξ) := by
      simpa only [star_trivial] using
        neg_sidartheVAriMatrix_five_posDef.posSemidef.dotProduct_mulVec_nonneg ξ
    rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg
    linarith
  have hsum : 2 * ⟪e_val, P.toEuclideanLin (M.toEuclideanLin e_val + N.toEuclideanLin fdiff)⟫_ℝ ≤
      ξ ⬝ᵥ (sidartheVAriMatrix P 5) *ᵥ ξ := by
    rw [he'_dot, mul_add, hlin, sidartheVAriMatrix_def]
    simp only [Matrix.add_mulVec, dotProduct_add, M]
    rw [← hGamma_term]
    linarith
  exact hsum.trans hari_nonpos

/-- Unconditional uniform local-basin exponential decay of the SIDARTHE-V estimation error on
`ODE.massSimplex (Fin 9) 1` whenever the initial error satisfies `‖x 0 - xhat 0‖ ≤ 1 / 2`. -/
theorem sidartheV_observer_exp_decay_on_simplex_ball :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)} {y : ℝ → EuclideanSpace ℝ (Fin 7)}
        {v : ℝ → EuclideanSpace ℝ (Fin 5)},
        IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
          (ODE.massSimplex (Fin 9) 1) x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
          sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat →
        ‖x 0 - xhat 0‖ ≤ 1 / 2 →
        ∀ t ∈ Set.Ici (0 : ℝ), ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  obtain ⟨c, α, hc, hα, hdec_ari⟩ := ari1_exp_decay_of_innovation_bound
    sidartheVP₅_posDef sidartheV_standardAri_sqrt5_posDef
  refine ⟨c, α, hc, hα, fun {x z xhat y v} hx hy hobs hinit t ht ↦ ?_⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦ x t - xhat t
  have herr := (hasDerivWithinAt_proposed_error hx hy hobs).2
  let e' : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦
    sidartheVM.toEuclideanLin (e t) +
      (sidartheVN * sidartheVG).toEuclideanLin (sidartheVF (sidartheVH.toEuclideanLin (x t)) -
        sidartheVF (v t))
  have he_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt e (e' t) (Set.Ici 0) t := fun t ht ↦ by
    simpa only [e', sidartheVM_eq_proposedM, sidartheVN_eq_proposedN] using herr t ht
  have he_cont : ContinuousOn e (Set.Ici (0 : ℝ)) := fun t ht ↦
    (he_deriv t ht).continuousWithinAt
  let V : ℝ → ℝ := fun t ↦ ⟪e t, sidartheVP₅.toEuclideanLin (e t)⟫_ℝ
  let V' : ℝ → ℝ := fun t ↦ 2 * ⟪e t, sidartheVP₅.toEuclideanLin (e' t)⟫_ℝ
  have hV_cont : ContinuousOn V (Set.Ici (0 : ℝ)) :=
    he_cont.inner
      (sidartheVP₅.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn he_cont)
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦ by
    have hes : HasDerivWithinAt e (e' s) (Set.Ici s) s :=
      (he_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)
    have hPes : HasDerivWithinAt (fun t ↦ sidartheVP₅.toEuclideanLin (e t))
        (sidartheVP₅.toEuclideanLin (e' s)) (Set.Ici s) s :=
      sidartheVP₅.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hes
    have hinner := HasDerivWithinAt.inner ℝ hes hPes
    refine hinner.congr_deriv ?_
    dsimp only [V']
    have hsymm : ⟪e' s, sidartheVP₅.toEuclideanLin (e s)⟫_ℝ =
        ⟪e s, sidartheVP₅.toEuclideanLin (e' s)⟫_ℝ := by
      have h1 := Matrix.inner_toEuclideanCLM sidartheVP₅ (e' s) (e s)
      have h2 := Matrix.inner_toEuclideanCLM sidartheVP₅ (e s) (e' s)
      have hPT : sidartheVP₅ᵀ = sidartheVP₅ :=
        (Matrix.isHermitian_iff_isSymm.mp sidartheVP₅_posDef.isHermitian).eq
      simp only [Matrix.toEuclideanCLM_apply] at h1 h2
      rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT, dotProduct_comm]
    rw [hsymm]
    ring
  have hV0 : V 0 < 1 := by
    have hle := inner_sidartheVP5_le_two_mul_norm_sq (e 0)
    have hsq : ‖e 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hinit
    change V 0 ≤ 2 * ‖e 0‖ ^ 2 at hle
    linarith
  have hbound_of_V_le : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ 1 →
      ‖sidartheVF (sidartheVH.toEuclideanLin (x s)) - sidartheVF (v s)‖ ≤
        Real.sqrt 5 * ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (e s)‖ := by
    intro s hs hVs
    have he_norm_sq : ‖e s‖ ^ 2 ≤ 1 := (norm_sq_le_inner_sidartheVP5 (e s)).trans hVs
    have he_norm : ‖e s‖ ≤ 1 := by
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      exact he_norm_sq
    have hdiff : sidartheVH.toEuclideanLin (x s) - v s =
        (sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (e s) := by
      rw [hobs.v_eq s hs, hy s hs]
      exact sidartheV_innovation_sub (x s) (xhat s)
    have hmid_eq : (1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s) =
        sidartheVH.toEuclideanLin (x s) -
          (1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) - v s) := by
      ext i
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hx_norm : ‖x s‖ ≤ 1 :=
      ODE.norm_le_of_mem_massSimplex zero_le_one ((isPlantTrajectory_iff.mp hx).1 s hs)
    have hm_norm : ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖ ≤ Real.sqrt 5 := by
      have h2_le_sqrt5 : (2 : ℝ) ≤ Real.sqrt 5 :=
        Real.le_sqrt_of_sq_le (by norm_num)
      calc ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖
          = ‖sidartheVH.toEuclideanLin (x s) -
              (1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) - v s)‖ := by rw [hmid_eq]
        _ ≤ ‖sidartheVH.toEuclideanLin (x s)‖ +
              ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) - v s)‖ := norm_sub_le _ _
        _ ≤ ‖x s‖ + (1 / 2 : ℝ) *
              ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (e s)‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
            exact add_le_add (norm_sidartheVH_le_loc (x s)) le_rfl
        _ ≤ 1 + (1 / 2 : ℝ) * (2 * ‖e s‖) := by
            gcongr
            exact norm_sidartheVHKC_le (e s)
        _ ≤ 1 + (1 / 2 : ℝ) * (2 * 1) := by gcongr
        _ = 2 := by norm_num
        _ ≤ Real.sqrt 5 := h2_le_sqrt5
    calc ‖sidartheVF (sidartheVH.toEuclideanLin (x s)) - sidartheVF (v s)‖
        ≤ ‖(1 / 2 : ℝ) • (sidartheVH.toEuclideanLin (x s) + v s)‖ *
            ‖sidartheVH.toEuclideanLin (x s) - v s‖ := norm_sidartheVF_sub_le _ _
      _ ≤ Real.sqrt 5 * ‖sidartheVH.toEuclideanLin (x s) - v s‖ :=
          mul_le_mul_of_nonneg_right hm_norm (norm_nonneg _)
      _ = Real.sqrt 5 * ‖(sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (e s)‖ := by
          rw [hdiff]
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ 1 → V' s ≤ 0 := fun s hs hVs ↦
    sidartheV_lyapunov_deriv_le_of_pointwise_bound (hbound_of_V_le s hs hVs)
  have hV_lt := (ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
    hV_cont hV_deriv hV0 hdec).1
  exact hdec_ari hx hy hobs (fun s hs ↦ hbound_of_V_le s hs (hV_lt s hs).le) t ht

/-- Unconditional local-basin asymptotic convergence `x(t) - xhat(t) → 0` for the SIDARTHE-V
observer on `ODE.massSimplex (Fin 9) 1` whenever `‖x 0 - xhat 0‖ ≤ 1 / 2`. -/
theorem sidartheV_observer_tendsto_zero_on_simplex_ball
    {x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)} {y : ℝ → EuclideanSpace ℝ (Fin 7)}
    {v : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
      (ODE.massSimplex (Fin 9) 1) x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t))
    (hobs : IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat)
    (hinit : ‖x 0 - xhat 0‖ ≤ 1 / 2) :
    Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hα, hdec⟩ := sidartheV_observer_exp_decay_on_simplex_ball
  exact tendsto_zero_of_exp_decay_loc hα (hdec hx hy hobs hinit)

end ObserverConvergence

/-! ### 5. Joint Non-Vacuity, Clamped Realization, and Errata Strengthenings -/

section NonVacuityAndErrata

private def sidartheVJZLoc : Matrix (Fin 9) (Fin 7) ℤ :=
  Matrix.of
    ![ ![0, 0, 0, 0, 0, 0, 0], ![1041222, 0, 0, 0, 0, 0, 0], ![0, 7771, 0, 0, 0, 0, 0]
     , ![0, 0, 0, 0, 0, 0, 0], ![0, -202, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]
     , ![-404200, 0, 0, 0, -11936, -11936, 11936]
     , ![0, 0, 0, 0, 11508, 0, 0], ![0, 0, 0, 0, 0, 11508, 0] ]

private def sidartheVLZLoc : Matrix (Fin 9) (Fin 7) ℤ :=
  Matrix.of
    ![ ![-33467, -775, -14559, -20955, -23914, 1190938, 0]
     , ![33467, -998836, -956678, -1117653, -1272438, -462617, 0]
     , ![0, -97224, 0, 0, 0, 0, 0]
     , ![0, -51274, -962807, 3025176, 3563921, 0, 0]
     , ![0, -22362, -297965, 0, 0, 0, 0], ![0, -1708, -32065, -49320, 0, 0, 0]
     , ![0, 367216, 442257, 190293, 148359, -1278999, 0]
     , ![0, 0, 0, 0, 10000, 0, 0], ![0, 0, 0, 0, 0, 10000, 0] ]

private def sidartheVMZLoc : Matrix (Fin 9) (Fin 9) ℤ :=
  (10 ^ 8 : ℤ) • sidartheVAZLoc - sidartheVLZLoc * sidartheVCZLoc * sidartheVAZLoc -
    (10 ^ 4 : ℤ) • (sidartheVJZLoc * sidartheVCZLoc)

private lemma sidartheVJQ_eq_lit :
    sidartheVJQ = Matrix.of
      ![ ![0, 0, 0, 0, 0, 0, 0], ![1041222 / 10000, 0, 0, 0, 0, 0, 0]
       , ![0, 7771 / 10000, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]
       , ![0, -202 / 10000, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]
       , ![-404200 / 10000, 0, 0, 0, -11936 / 10000, -11936 / 10000, 11936 / 10000]
       , ![0, 0, 0, 0, 11508 / 10000, 0, 0], ![0, 0, 0, 0, 0, 11508 / 10000, 0] ] := rfl

private lemma sidartheVLQ_eq_lit :
    sidartheVLQ = Matrix.of
      ![ ![-33467 / 10000, -775 / 10000, -14559 / 10000, -20955 / 10000,
            -23914 / 10000, 1190938 / 10000, 0]
       , ![33467 / 10000, -998836 / 10000, -956678 / 10000, -1117653 / 10000,
            -1272438 / 10000, -462617 / 10000, 0]
       , ![0, -97224 / 10000, 0, 0, 0, 0, 0]
       , ![0, -51274 / 10000, -962807 / 10000, 3025176 / 10000, 3563921 / 10000, 0, 0]
       , ![0, -22362 / 10000, -297965 / 10000, 0, 0, 0, 0]
       , ![0, -1708 / 10000, -32065 / 10000, -49320 / 10000, 0, 0, 0]
       , ![0, 367216 / 10000, 442257 / 10000, 190293 / 10000,
            148359 / 10000, -1278999 / 10000, 0]
       , ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0] ] := rfl

private lemma sidartheVJQ_eq_int_loc :
    sidartheVJQ = ((1 / 10000 : ℚ) • sidartheVJZLoc.map (Int.castRingHom ℚ)) := by
  rw [sidartheVJQ_eq_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sidartheVJZLoc]

private lemma sidartheVLQ_eq_int_loc :
    sidartheVLQ = ((1 / 10000 : ℚ) • sidartheVLZLoc.map (Int.castRingHom ℚ)) := by
  rw [sidartheVLQ_eq_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sidartheVLZLoc]

private lemma sidartheVMQ_eq_int_loc :
    sidartheVMQ = ((1 / 10 ^ 12 : ℚ) • sidartheVMZLoc.map (Int.castRingHom ℚ)) := by
  have hMQ : sidartheVMQ =
      sidartheVAQ - sidartheVLQ * sidartheVCQ * sidartheVAQ - sidartheVJQ * sidartheVCQ := rfl
  rw [hMQ, sidartheVAQ_eq_int_loc, sidartheVLQ_eq_int_loc, sidartheVCQ_eq_int_loc,
    sidartheVJQ_eq_int_loc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
  ext i j
  simp only [sidartheVMZLoc, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
    smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

private lemma sidartheVHKCZLoc_col7 :
    ∀ i : Fin 5, sidartheVHKCZLoc i 7 = 0 := by decide

private lemma sidartheVMZLoc_col7 :
    ∀ i : Fin 9, sidartheVMZLoc i 7 = (if i = 7 then -1150800000000 else 0) := by decide

private def sidartheVE7 (c : ℝ) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 (fun i : Fin 9 ↦ if i = 7 then c else 0)

private lemma sidartheVHKC_single7 (c : ℝ) :
    (sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (sidartheVE7 c) = 0 := by
  have hH : sidartheVH = sidartheVHQ.map (Rat.castHom ℝ) := rfl
  have hK : sidartheVK = sidartheVKQ.map (Rat.castHom ℝ) := rfl
  have hC : sidartheVC = sidartheVCQ.map (Rat.castHom ℝ) := rfl
  have hHKC : sidartheVH - sidartheVK * sidartheVC =
      ((1 / 10 ^ 8 : ℝ) • sidartheVHKCZLoc.map (Int.castRingHom ℝ)) := by
    have hQ := congrArg (Matrix.map · (Rat.castHom ℝ)) sidartheVHKCQ_eq_int_loc
    rw [hH, hK, hC]
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun hQ i) j
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hHKC, WithLp.ofLp_toLp,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply]
  have hcol : (sidartheVHKCZLoc.map (Int.castRingHom ℝ) *ᵥ (sidartheVE7 c).ofLp) i = 0 := by
    change ∑ j : Fin 9, (sidartheVHKCZLoc i j : ℝ) * (if j = 7 then c else 0) = 0
    rw [Finset.sum_eq_single (7 : Fin 9)]
    · simp [sidartheVHKCZLoc_col7 i]
    · intro j _ hj; simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hcol, mul_zero]

private lemma sidartheVM_single7 (c : ℝ) :
    sidartheVM.toEuclideanLin (sidartheVE7 c) = (-11508 / 10000 : ℝ) • sidartheVE7 c := by
  have hA : sidartheVA = sidartheVAQ.map (Rat.castHom ℝ) := rfl
  have hL : sidartheVL = sidartheVLQ.map (Rat.castHom ℝ) := rfl
  have hC : sidartheVC = sidartheVCQ.map (Rat.castHom ℝ) := rfl
  have hJ : sidartheVJ = sidartheVJQ.map (Rat.castHom ℝ) := rfl
  have hM : sidartheVM = sidartheVMQ.map (Rat.castHom ℝ) := by
    have hMdef : sidartheVM =
        sidartheVA - sidartheVL * sidartheVC * sidartheVA - sidartheVJ * sidartheVC := rfl
    have hMQdef : sidartheVMQ =
        sidartheVAQ - sidartheVLQ * sidartheVCQ * sidartheVAQ - sidartheVJQ * sidartheVCQ := rfl
    rw [hMdef, hMQdef, hA, hL, hC, hJ]
    ext i j
    simp [Matrix.mul_apply]
  have hMZ : sidartheVM = ((1 / 10 ^ 12 : ℝ) • sidartheVMZLoc.map (Int.castRingHom ℝ)) := by
    have hQ := congrArg (Matrix.map · (Rat.castHom ℝ)) sidartheVMQ_eq_int_loc
    rw [hM]; ext i j; simpa using congrFun (congrFun hQ i) j
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hMZ, WithLp.ofLp_toLp,
    Matrix.smul_mulVec, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  have hcol : (sidartheVMZLoc.map (Int.castRingHom ℝ) *ᵥ (sidartheVE7 c).ofLp) i =
      (if i = 7 then -1150800000000 else 0 : ℝ) * c := by
    change ∑ j : Fin 9, (sidartheVMZLoc i j : ℝ) * (if j = 7 then c else 0) = _
    rw [Finset.sum_eq_single (7 : Fin 9)]
    · simp only [↓reduceIte]
      rw [sidartheVMZLoc_col7 i]
      split_ifs <;> simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hcol]
  by_cases hi : i = 7
  · subst hi; simp only [sidartheVE7, ↓reduceIte]; norm_num; ring
  · simp [sidartheVE7, hi]

private lemma sidartheV_explicit_observer_witness :
    ∃ (x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)) (y : ℝ → EuclideanSpace ℝ (Fin 7))
      (v : ℝ → EuclideanSpace ℝ (Fin 5)),
      x 0 = WithLp.toLp 2 ![9 / 10, 1 / 10, 0, 0, 0, 0, 0, 0, 0] ∧
      IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
        (ODE.massSimplex (Fin 9) 1) x ∧
      (∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), v t = sidartheVH.toEuclideanLin (x t)) ∧
      IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
        sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat ∧
      x 0 - xhat 0 ≠ 0 ∧ ‖x 0 - xhat 0‖ = 1 / 2 ∧ Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 ![9 / 10, 1 / 10, 0, 0, 0, 0, 0, 0, 0]
  have hx₀ : x₀ ∈ ODE.massSimplex (Fin 9) 1 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [x₀]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, x₀]; norm_num
  obtain ⟨x, hx0, hx_traj, -⟩ := existsUnique_sidartheV_global_simplex_sol hx₀
  let lam : ℝ := -11508 / 10000
  let e₀ : EuclideanSpace ℝ (Fin 9) := sidartheVE7 (1 / 2)
  let e : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦ Real.exp (lam * t) • e₀
  let z : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦ sidartheVN.toEuclideanLin (x t) - e t
  let xhat : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦ x t - e t
  let v : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ sidartheVH.toEuclideanLin (x t)
  let y : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ sidartheVC.toEuclideanLin (x t)
  have he_deriv : ∀ t : ℝ, HasDerivAt e (lam • e t) t := fun t ↦ by
    have hre : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul lam).exp)
    simpa [e, mul_smul] using hre.smul_const e₀
  have hMe : ∀ t : ℝ, sidartheVM.toEuclideanLin (e t) = lam • e t := fun t ↦ by
    rw [map_smul, sidartheVM_single7, smul_comm]
  have hHKCe : ∀ t : ℝ,
      (sidartheVH - sidartheVK * sidartheVC).toEuclideanLin (e t) = 0 := fun t ↦ by
    rw [map_smul, sidartheVHKC_single7, smul_zero]
  have hx_d := (isPlantTrajectory_iff.mp hx_traj).2
  have hz_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z
        ((proposedM sidartheVA sidartheVJ sidartheVL sidartheVC).toEuclideanLin (z t) +
          (proposedM sidartheVA sidartheVJ sidartheVL sidartheVC * sidartheVL +
            sidartheVJ).toEuclideanLin (y t) +
          (proposedN sidartheVL sidartheVC * sidartheVG).toEuclideanLin (sidartheVF (v t)))
        (Set.Ici 0) t := by
    intro t ht
    have hNx : HasDerivWithinAt (fun s ↦ sidartheVN.toEuclideanLin (x s))
        (sidartheVN.toEuclideanLin (plantRhs sidartheVA sidartheVG sidartheVH sidartheVF (x t)))
        (Set.Ici 0) t :=
      sidartheVN.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (hx_d t ht)
    refine (hNx.sub (he_deriv t).hasDerivWithinAt).congr_deriv ?_
    rw [← sidartheVM_eq_proposedM, ← sidartheVN_eq_proposedN, ← hMe t]
    have hid : sidartheVN * sidartheVA - sidartheVM * sidartheVN -
        (sidartheVM * sidartheVL + sidartheVJ) * sidartheVC = 0 := by
      rw [sidartheVM_eq_proposedM, sidartheVN_eq_proposedN, proposedM_def, proposedN_def]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_mul,
        Matrix.mul_assoc]
      abel
    symm
    ext i
    have hNA : (sidartheVN * sidartheVA - sidartheVM * sidartheVN -
        (sidartheVM * sidartheVL + sidartheVJ) * sidartheVC) *ᵥ (x t).ofLp = 0 := by
      rw [hid, Matrix.zero_mulVec]
    have hi0 := congrFun hNA i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply] at hi0
    simp only [z, y, v, plantRhs_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.sub_apply, PiLp.add_apply]
    have hz_ofLp : (WithLp.toLp 2 (sidartheVN *ᵥ (x t).ofLp) - e t).ofLp =
        sidartheVN *ᵥ (x t).ofLp - (e t).ofLp := rfl
    have hrhs_ofLp : (WithLp.toLp 2 (sidartheVA *ᵥ (x t).ofLp) +
        WithLp.toLp 2 (sidartheVG *ᵥ
          (sidartheVF (WithLp.toLp 2 (sidartheVH *ᵥ (x t).ofLp))).ofLp)).ofLp =
        sidartheVA *ᵥ (x t).ofLp +
          sidartheVG *ᵥ (sidartheVF (WithLp.toLp 2 (sidartheVH *ᵥ (x t).ofLp))).ofLp := rfl
    rw [hz_ofLp, hrhs_ofLp]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.sub_apply,
      Pi.add_apply]
    linarith
  have hxhat_eq : ∀ t ∈ Set.Ici (0 : ℝ), xhat t = z t + sidartheVL.toEuclideanLin (y t) := by
    intro t _
    ext i
    simp only [xhat, z, y, PiLp.sub_apply, PiLp.add_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    have hN_apply : (sidartheVN *ᵥ (x t).ofLp) i =
        (x t) i - ((sidartheVL * sidartheVC) *ᵥ (x t).ofLp) i := by
      have hNdef : sidartheVN = 1 - sidartheVL * sidartheVC := rfl
      rw [hNdef, Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [hN_apply, Matrix.mulVec_mulVec]
    ring
  have hv_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      v t = sidartheVH.toEuclideanLin (xhat t) +
        sidartheVK.toEuclideanLin (y t - sidartheVC.toEuclideanLin (xhat t)) := by
    intro t _
    have hvsub : sidartheVH.toEuclideanLin (x t) -
        (sidartheVH.toEuclideanLin (xhat t) +
          sidartheVK.toEuclideanLin (y t - sidartheVC.toEuclideanLin (xhat t))) = 0 := by
      have hyx : y t = sidartheVC.toEuclideanLin (x t) := rfl
      rw [hyx, sidartheV_innovation_sub]
      have hxx : x t - xhat t = e t := by ext i; simp [xhat]
      rw [hxx, hHKCe t]
    exact sub_eq_zero.mp hvsub
  have hobs : IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat :=
    isProposedObserverTrajectory_iff.mpr ⟨hz_deriv, hv_eq, hxhat_eq⟩
  have hdiff_eq : (fun t ↦ x t - xhat t) = e := by ext t i; simp [xhat]
  have he0_norm : ‖e 0‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hsq : ∑ i : Fin 9, (e 0 i) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      simp only [e, mul_zero, Real.exp_zero, one_smul, e₀, sidartheVE7]
      rw [Finset.sum_eq_single (7 : Fin 9)]
      · norm_num
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact hsq
  have he0_ne : e 0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at he0_norm; norm_num at he0_norm
  have htend : Tendsto e atTop (𝓝 0) := by
    have hlam : lam < 0 := by norm_num [lam]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlam tendsto_id)
    simpa [e, zero_smul] using hexp.smul_const e₀
  refine ⟨x, z, xhat, y, v, hx0, hx_traj, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hobs, ?_, ?_, ?_⟩
  · have h0 : x 0 - xhat 0 = e 0 := congrFun hdiff_eq 0
    rw [h0]; exact he0_ne
  · have h0 : x 0 - xhat 0 = e 0 := congrFun hdiff_eq 0
    rw [h0]; exact he0_norm
  · rw [hdiff_eq]; exact htend

/-- Joint non-vacuity witness for the SIDARTHE-V plant and proposed observer: starting from a
non-trivial simplex initial state `x₀` and a non-zero initial error `x 0 - xhat 0` of norm
`1 / 2` in the 8th compartment, the global plant trajectory and an explicit observer trajectory
jointly satisfy `IsPlantTrajectory` on `ODE.massSimplex (Fin 9) 1` and
`IsProposedObserverTrajectory` with exponential convergence `x(t) - xhat(t) → 0`. -/
theorem sidartheV_joint_observer_nonvacuity :
    ∃ (x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)) (y : ℝ → EuclideanSpace ℝ (Fin 7))
      (v : ℝ → EuclideanSpace ℝ (Fin 5)),
      x 0 = WithLp.toLp 2 ![9 / 10, 1 / 10, 0, 0, 0, 0, 0, 0, 0] ∧
      IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVF
        (ODE.massSimplex (Fin 9) 1) x ∧
      (∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t)) ∧
      IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
        sidartheVJ sidartheVL sidartheVK sidartheVF y z v xhat ∧
      x 0 - xhat 0 ≠ 0 ∧ ‖x 0 - xhat 0‖ = 1 / 2 ∧ Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  obtain ⟨x, z, xhat, y, v, hx0, hx_traj, hy, -, hobs, hne, hnorm, htend⟩ :=
    sidartheV_explicit_observer_witness
  exact ⟨x, z, xhat, y, v, hx0, hx_traj, hy, hobs, hne, hnorm, htend⟩

/-- Clamped SIDARTHE-V nonlinearity `sidartheVF (ODE.clampCube 0 1 z)` agreeing with `sidartheVF`
on `[0, 1]^5` and globally `√5`-Lipschitz on `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def sidartheVFClamped (z : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 4) :=
  sidartheVF (ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) z)

/-- Defining equality for `sidartheVFClamped`. -/
theorem sidartheVFClamped_def (z : EuclideanSpace ℝ (Fin 5)) :
    sidartheVFClamped z = sidartheVF (ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) z) := rfl

/-- Coordinatewise evaluation formula for `sidartheVFClamped`. -/
@[simp, grind =]
theorem sidartheVFClamped_apply (z : EuclideanSpace ℝ (Fin 5)) (i : Fin 4) :
    sidartheVFClamped z i =
      (Set.projIcc (0 : ℝ) 1 zero_le_one (z 0) : ℝ) *
        (Set.projIcc (0 : ℝ) 1 zero_le_one (z i.succ) : ℝ) := by
  rw [sidartheVFClamped_def, sidartheVF_apply, ODE.clampCube_apply, ODE.clampCube_apply]

/-- `sidartheVFClamped (sidartheVH x)` agrees with `sidartheVF (sidartheVH x)` on
`ODE.boxCube (Fin 9) 0 1`. -/
theorem sidartheVFClamped_eq_on_boxCube {x : EuclideanSpace ℝ (Fin 9)}
    (hx : x ∈ ODE.boxCube (Fin 9) 0 1) :
    sidartheVFClamped (sidartheVH.toEuclideanLin x) =
      sidartheVF (sidartheVH.toEuclideanLin x) := by
  rw [sidartheVFClamped_def, ODE.clampCube_eq_self]
  intro i
  rw [sidartheVH_toEuclideanLin_apply]
  exact hx (Fin.castAdd 4 i)

/-- The clamped SIDARTHE-V nonlinearity `sidartheVFClamped` satisfies global `IsInnovationLipschitz`
with constant `√5` on `ODE.boxCube (Fin 9) 0 1`. -/
theorem sidartheVFClamped_isInnovationLipschitz :
    IsInnovationLipschitz sidartheVH sidartheVC sidartheVK sidartheVFClamped
      (ODE.boxCube (Fin 9) 0 1) (Real.sqrt 5) := by
  refine isInnovationLipschitz_of_global_lipschitz _ _ _ _ (Real.sqrt_nonneg 5) fun z₁ z₂ ↦ ?_
  let w₁ : EuclideanSpace ℝ (Fin 5) := ODE.clampCube zero_le_one z₁
  let w₂ : EuclideanSpace ℝ (Fin 5) := ODE.clampCube zero_le_one z₂
  have hw₁ : w₁ ∈ ODE.boxCube (Fin 5) 0 1 := ODE.clampCube_mem_boxCube zero_le_one z₁
  have hw₂ : w₂ ∈ ODE.boxCube (Fin 5) 0 1 := ODE.clampCube_mem_boxCube zero_le_one z₂
  have hmid : ‖(1 / 2 : ℝ) • (w₁ + w₂)‖ ≤ Real.sqrt 5 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      EuclideanSpace.real_norm_sq_eq]
    have hentry (i : Fin 5) : (((1 / 2 : ℝ) • (w₁ + w₂)) i) ^ 2 ≤ 1 := by
      have hmi : 0 ≤ ((1 / 2 : ℝ) • (w₁ + w₂)) i ∧ ((1 / 2 : ℝ) • (w₁ + w₂)) i ≤ 1 := by
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        constructor <;> linarith [(hw₁ i).1, (hw₁ i).2, (hw₂ i).1, (hw₂ i).2]
      simpa only [one_pow] using sq_le_sq' (by linarith [hmi.1]) hmi.2
    calc ∑ i : Fin 5, (((1 / 2 : ℝ) • (w₁ + w₂)) i) ^ 2
        ≤ ∑ _i : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hentry i
      _ = 5 := by simp
  have hclip : ‖w₁ - w₂‖ ≤ ‖z₁ - z₂‖ := by
    simpa [dist_eq_norm] using
      (ODE.lipschitzWith_one_clampCube (ι := Fin 5) zero_le_one).dist_le_mul z₁ z₂
  calc ‖sidartheVFClamped z₁ - sidartheVFClamped z₂‖
      = ‖sidartheVF w₁ - sidartheVF w₂‖ := rfl
    _ ≤ ‖(1 / 2 : ℝ) • (w₁ + w₂)‖ * ‖w₁ - w₂‖ := norm_sidartheVF_sub_le w₁ w₂
    _ ≤ Real.sqrt 5 * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hmid (norm_nonneg _)
    _ ≤ Real.sqrt 5 * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left hclip (Real.sqrt_nonneg 5)

/-- Joint non-vacuity witness instantiating every hypothesis of `ari1_exp_decay` on
`ODE.boxCube (Fin 9) 0 1` for the clamped SIDARTHE-V nonlinearity `sidartheVFClamped` at
`ℓ = √5`, with non-zero initial estimation error. -/
theorem sidartheV_clamped_ari1_joint_nonvacuity :
    ∃ (x z xhat : ℝ → EuclideanSpace ℝ (Fin 9)) (y : ℝ → EuclideanSpace ℝ (Fin 7))
      (v : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVFClamped
        (ODE.boxCube (Fin 9) 0 1) x ∧
      (∀ t ∈ Set.Ici (0 : ℝ), y t = sidartheVC.toEuclideanLin (x t)) ∧
      IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
        sidartheVJ sidartheVL sidartheVK sidartheVFClamped y z v xhat ∧
      sidartheVP₅.PosDef ∧
      (-(standardAriMatrix sidartheVA sidartheVG sidartheVH sidartheVC
        sidartheVJ sidartheVL sidartheVK sidartheVP₅ (Real.sqrt 5))).PosDef ∧
      IsInnovationLipschitz sidartheVH sidartheVC sidartheVK sidartheVFClamped
        (ODE.boxCube (Fin 9) 0 1) (Real.sqrt 5) ∧
      x 0 - xhat 0 ≠ 0 := by
  obtain ⟨x, z, xhat, y, v, -, hx_traj, hy, hv, hobs, hne, -, -⟩ :=
    sidartheV_explicit_observer_witness
  have hx_mem_box : ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ ODE.boxCube (Fin 9) 0 1 := fun t ht ↦
    ODE.massSimplex_subset_boxCube (Fin 9) 1 ((isPlantTrajectory_iff.mp hx_traj).1 t ht)
  have hx_clamped : IsPlantTrajectory sidartheVA sidartheVG sidartheVH sidartheVFClamped
      (ODE.boxCube (Fin 9) 0 1) x := by
    rw [isPlantTrajectory_iff]
    refine ⟨hx_mem_box, fun t ht ↦ ?_⟩
    have hd := (isPlantTrajectory_iff.mp hx_traj).2 t ht
    refine hd.congr_deriv ?_
    simp only [plantRhs_apply, sidartheVFClamped_eq_on_boxCube (hx_mem_box t ht)]
  have hobs_clamped : IsProposedObserverTrajectory sidartheVA sidartheVG sidartheVH sidartheVC
      sidartheVJ sidartheVL sidartheVK sidartheVFClamped y z v xhat := by
    rw [isProposedObserverTrajectory_iff] at hobs ⊢
    refine ⟨fun t ht ↦ ?_, hobs.2.1, hobs.2.2⟩
    have hzd := hobs.1 t ht
    rwa [hv t ht, ← sidartheVFClamped_eq_on_boxCube (hx_mem_box t ht), ← hv t ht] at hzd
  exact ⟨x, z, xhat, y, v, hx_clamped, hy, hobs_clamped, sidartheVP₅_posDef,
    sidartheV_standardAri_sqrt5_posDef, sidartheVFClamped_isInnovationLipschitz, hne⟩

/-- Bounded-domain strengthening (`X = ODE.boxCube (Fin 2) (-1) 1`) of the Jacobian-norm erratum
counterexample showing that `sup_{x ∈ X} ‖D_x(f(Hx))‖` does not bound the Lipschitz constant of
`f` with respect to `Hx`. -/
theorem erratum_lipschitz_compute_jacobian_wrt_x_bounded_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) (-1) 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (2 : ℝ) • z
    let Df_x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    (∀ x ∈ X, HasFDerivAt (fun u ↦ f (H.toEuclideanLin u)) (Df_x x) x) ∧
      sSup ((fun x ↦ ‖Df_x x‖) '' X) = 1 ∧
      ¬ IsLipschitzOn H f X 1 ∧ IsLipschitzOn H f X 2 := by
  intro X H f Df_x
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hx0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ X := fun i ↦ by
    fin_cases i <;> norm_num
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun u ↦ f (H.toEuclideanLin u)) (Df_x x) x := fun x ↦ by
    have heq : (fun u ↦ f (H.toEuclideanLin u)) = id := by
      funext u; ext i
      simp only [f, H, PiLp.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, id_eq]
      ring
    rw [heq]
    exact hasFDerivAt_id x
  refine ⟨fun x _ ↦ hderiv x, ?_, ?_, ?_⟩
  · have himg : (fun x ↦ ‖Df_x x‖) '' X = {(1 : ℝ)} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩; exact ContinuousLinearMap.norm_id
      · rintro rfl; exact ⟨0, h0X, ContinuousLinearMap.norm_id⟩
    rw [himg, csSup_singleton]
  · intro hlip
    have hbd := hlip.2 (WithLp.toLp 2 ![1, 0]) hx0 0 h0X
    rw [sub_zero] at hbd
    have hH1 : ‖H.toEuclideanLin (WithLp.toLp 2 ![1, 0])‖ = 1 / 2 := by
      have hvec : H.toEuclideanLin (WithLp.toLp 2 ![1, 0]) =
          (1 / 2 : ℝ) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) := by
        ext i; simp [H, Matrix.toEuclideanLin]
      rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnorm1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        norm_num
      rw [hnorm1, mul_one]
    have hf1 : ‖f (H.toEuclideanLin (WithLp.toLp 2 ![1, 0])) - f (H.toEuclideanLin 0)‖ = 1 := by
      rw [map_zero, show f 0 = 0 by simp [f], sub_zero]
      have hvec : f (H.toEuclideanLin (WithLp.toLp 2 ![1, 0])) =
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) := by
        ext i; simp [f, H, Matrix.toEuclideanLin]
      rw [hvec, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      norm_num
    rw [hH1, hf1] at hbd
    linarith
  · refine ⟨by norm_num, fun x _ xhat _ ↦ ?_⟩
    have hdiff : f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat) =
        (2 : ℝ) • (H.toEuclideanLin x - H.toEuclideanLin xhat) := by
      ext i; simp [f]; ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), ← map_sub]

/-- Global observability and trajectory detectability on `ODE.boxCube (Fin 2) (-1) 1` for the
nonlinear cubic counterexample system (`A = [[-1, 1], [0, -10]]`, `C = [[1, 0]]`,
`f(z) = [0.01 * z₁^3]`). -/
theorem erratum_thm3_counterexample_isGloballyObservable :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) (-1) 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -10]]
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ !₂[(1 / 100 : ℝ) * (z 1) ^ 3]
    IsGloballyObservable A G H C f X ∧ IsTrajectoryDetectable A G H C f X := by
  intro X A G H C f
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hobs : IsGloballyObservable A G H C f X := by
    intro x xhat hx hxhat hy
    have h0_eq : ∀ t ∈ Set.Ici (0 : ℝ), x t 0 = xhat t 0 := fun t ht ↦ by
      have hyt := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hy t ht)
      simpa [C, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hyt
    have hdx : HasDerivWithinAt (fun t ↦ x t 0) (x 0 1 - x 0 0) (Set.Ici 0) 0 := by
      have hd0 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivWithinAt
        0 ((isPlantTrajectory_iff.mp hx).2 0 h0_mem))
      refine hd0.congr_deriv ?_
      simp [A, G, H, plantRhs_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two]
      ring
    have hdxhat : HasDerivWithinAt (fun t ↦ xhat t 0) (xhat 0 1 - xhat 0 0) (Set.Ici 0) 0 := by
      have hd0 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivWithinAt
        0 ((isPlantTrajectory_iff.mp hxhat).2 0 h0_mem))
      refine hd0.congr_deriv ?_
      simp [A, G, H, plantRhs_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two]
      ring
    have hdx_congr : HasDerivWithinAt (fun t ↦ x t 0) (xhat 0 1 - xhat 0 0) (Set.Ici 0) 0 :=
      hdxhat.congr h0_eq (h0_eq 0 h0_mem)
    have hd_eq : x 0 1 - x 0 0 = xhat 0 1 - xhat 0 0 :=
      (uniqueDiffOn_Ici (0 : ℝ) 0 h0_mem).eq_deriv (Set.Ici 0) hdx hdx_congr
    have h1_eq : x 0 1 = xhat 0 1 := by linarith [h0_eq 0 h0_mem]
    ext i
    fin_cases i
    · exact h0_eq 0 h0_mem
    · exact h1_eq
  exact ⟨hobs, hobs.isTrajectoryDetectable⟩

end NonVacuityAndErrata

end Papers.arxiv_2207_11977
