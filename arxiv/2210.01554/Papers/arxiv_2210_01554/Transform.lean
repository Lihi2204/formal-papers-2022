module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v1),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Basic
public import Papers.arxiv_2210_01554.Stratification
public import Papers.arxiv_2210_01554.Transform.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Heavy-Tailed Student-Like Transformation and Vanishing Boundary Regularity

Formalization of Appendix A (`paper.tex:1780-1861`) of Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v1`), under
standard Lean axioms:

- Re-exports `studentMap1D`, `studentMap`, `studentJac1D`, `studentJac`, `transIntegrand`, and
  `cubeIntegral_transIntegrand` from `Papers.«arxiv-2210.01554».Transform.Defs`.
- Proves boundary vanishing regularity $f_{g,\psi} \in \mathcal{C}^r_0([0, 1]^s)$ (`prop:Rs`,
  `paper.tex:1799-1820`) literally for $s = 1$ under coordinate-product polynomial decay
  (`eq:cond_g`, `prop_Rs_oneDim`) and for all $s$ under radial polynomial decay
  (`prop_Rs_radial`), with explicit finite decay exponent $c_{r,s,\tau} = (s + r)(1 + 1/\tau)$
  decreasing in $\tau$ (`paper.tex:1855-1861`, `prop_Rs_radial_of_exponent`).

## Main declarations

- `Papers.«arxiv-2210.01554».prop_Rs_radial_of_exponent`,
  `Papers.«arxiv-2210.01554».prop_Rs_radial`, `Papers.«arxiv-2210.01554».prop_Rs_oneDim`.

## Source correspondence & errata

- `paper.tex:1780-1861` (`\label{sub:relevance_vanish}`, `\label{prop:Rs}`, `\label{eq:cond_g}`,
  `\label{eq:f_trans}`, `\label{eq:comp_deriv0}`, `\label{eq:comp_deriv}`).
- In `eq:f_trans` (`paper.tex:1816`), $(1 - u)^{\tau + 1}$ is corrected to $(1 - u_i)^{\tau + 1}$
  in `studentJac`. In `eq:cond_g` (`paper.tex:1802-1805`) and Remark (`paper.tex:1855-1861`),
  $\prod_{i=1}^s |x_i|^c$ fails along coordinate axes when $s \ge 2$; `prop_Rs_oneDim` formalizes
  literal $s = 1$ while `prop_Rs_radial` and `prop_Rs_radial_of_exponent` use $\|x\|^c$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped BigOperators Topology Nat

namespace Papers.arxiv_2210_01554

/-! ### Multivariate Derivative Estimates & Boundary Vanishing (`prop:Rs`) -/

section BoundaryVanishing

private def coordProj (s : ℕ) (idx : Fin s) : (Fin s → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj idx

private lemma contDiffOn_studentMap {s : ℕ} (τ : ℝ) :
    ContDiffOn ℝ ⊤ (studentMap τ) (interior (QMC.unitCube s)) := by
  rw [studentMap_def]
  exact contDiffOn_pi.mpr fun idx ↦
    (contDiffOn_studentMap1D τ).comp (coordProj s idx).contDiff.contDiffOn
      fun y hy ↦ mem_interior_unitCube_iff.mp hy idx

private lemma contDiffOn_studentJac {s : ℕ} (τ : ℝ) :
    ContDiffOn ℝ ⊤ (studentJac τ) (interior (QMC.unitCube s)) := by
  rw [studentJac_def]
  exact contDiffOn_prod fun idx _ ↦
    (contDiffOn_studentJac1D τ).comp (coordProj s idx).contDiff.contDiffOn
      fun y hy ↦ mem_interior_unitCube_iff.mp hy idx

private lemma iteratedFDeriv_cast_apply {s i d : ℕ} (h : d = i)
    (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) (w : Fin i → Fin s → ℝ) :
    iteratedFDeriv ℝ i g x w = iteratedFDeriv ℝ d g x (fun j ↦ w (Fin.cast h j)) := by
  subst h; rfl

private lemma norm_iteratedFDeriv_le_sum_partialDeriv {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    {r i : ℕ} (hg : ContDiff ℝ r g) (hi : i ≤ r) (x : Fin s → ℝ) :
    ‖iteratedFDeriv ℝ i g x‖ ≤
      ∑ f : Fin i → Fin s, |partialDeriv (countFun f) g x| := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  let M := iteratedFDeriv ℝ i g x
  have hv : v = fun j : Fin i ↦ ∑ k : Fin s, v j k • Pi.single k (1 : ℝ) := by
    funext j
    ext k
    simp [Pi.single_apply]
  change ‖M v‖ ≤ _
  conv_lhs => rw [hv]
  rw [M.map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [M.map_smul_univ, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  have hprod_le : |∏ j : Fin i, v j (f j)| ≤ ∏ j : Fin i, ‖v j‖ := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
      norm_le_pi_norm (v j) (f j)
  have hdir_eq : M (fun j : Fin i ↦ Pi.single (f j) (1 : ℝ)) =
      partialDeriv (countFun f) g x := by
    have hdeg : (countFun f).degree = i := degree_countFun f
    let f' : Fin (countFun f).degree → Fin s := fun j ↦ f (Fin.cast hdeg j)
    have hcf' : countFun (dirIndex (countFun f)) = countFun f' := by
      rw [countFun_dirIndex]
      ext a
      simp only [countFun_apply, f']
      refine Finset.card_bij (fun j _ ↦ Fin.cast hdeg.symm j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ (finCongr hdeg.symm).injective h)
        (fun k hk ↦ ⟨Fin.cast hdeg k, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
    obtain ⟨σ, hσ⟩ := exists_perm_of_countFun_eq hcf'
    have hgi : ContDiffAt ℝ i g x := (hg.of_le (by exact_mod_cast hi)).contDiffAt
    have hperm := iteratedFDeriv_perm (hdeg.symm ▸ hgi) σ (dirTuple (countFun f))
    have hvσ : (fun j : Fin (countFun f).degree ↦ Pi.single (f' j) (1 : ℝ)) =
        dirTuple (countFun f) ∘ σ := by
      funext j
      simp only [Function.comp_apply, dirTuple_apply, ← hσ]
    have hcast_eq : M (fun j : Fin i ↦ Pi.single (f j) (1 : ℝ)) =
        iteratedFDeriv ℝ (countFun f).degree g x
          (fun j : Fin (countFun f).degree ↦ Pi.single (f' j) (1 : ℝ)) :=
      iteratedFDeriv_cast_apply hdeg g x (fun j : Fin i ↦ Pi.single (f j) (1 : ℝ))
    rw [hcast_eq, hvσ, hperm, partialDeriv_def]
  rw [hdir_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)

private lemma norm_iteratedFDerivWithin_comp_proj_le {s k : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ k h (Ioo (0 : ℝ) 1)) {u : Fin s → ℝ}
    (hu : u ∈ interior (QMC.unitCube s)) (idx : Fin s) :
    ‖iteratedFDerivWithin ℝ k (fun y : Fin s → ℝ ↦ h (y idx)) (interior (QMC.unitCube s)) u‖ ≤
      |iteratedDeriv k h (u idx)| := by
  let Ω := interior (QMC.unitCube s)
  let P : (Fin s → ℝ) →L[ℝ] ℝ := coordProj s idx
  let U : Set (Fin s → ℝ) := P ⁻¹' Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_Ioo.preimage P.continuous
  have hΩ_sub : Ω ⊆ U := fun y hy ↦ mem_interior_unitCube_iff.mp hy idx
  have huU : u ∈ U := hΩ_sub hu
  have hfun : (fun y : Fin s → ℝ ↦ h (y idx)) = h ∘ P := rfl
  rw [hfun, iteratedFDerivWithin_of_isOpen k isOpen_interior hu,
    ← iteratedFDerivWithin_of_isOpen k hU_open huU,
    P.iteratedFDerivWithin_comp_right hh (uniqueDiffOn_Ioo 0 1) hU_open.uniqueDiffOn huU le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hP_norm : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      exact norm_le_pi_norm v idx
  have hprod : ∏ _ : Fin k, ‖P‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg P) fun _ _ ↦ hP_norm
  have hnorm_eq : ‖iteratedFDerivWithin ℝ k h (Ioo (0 : ℝ) 1) (u idx)‖ =
      |iteratedDeriv k h (u idx)| := by
    rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioo (mem_interior_unitCube_iff.mp hu idx),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  calc
    ‖iteratedFDerivWithin ℝ k h (Ioo (0 : ℝ) 1) (P u)‖ * ∏ _ : Fin k, ‖P‖
      ≤ ‖iteratedFDerivWithin ℝ k h (Ioo (0 : ℝ) 1) (u idx)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = |iteratedDeriv k h (u idx)| := by rw [mul_one, hnorm_eq]

private lemma norm_iteratedFDerivWithin_pi_le {s j : ℕ} {F : Fin s → ℝ → ℝ}
    {u : Fin s → ℝ} (hu : u ∈ interior (QMC.unitCube s))
    (hF : ∀ idx, ContDiffAt ℝ j (F idx) (u idx)) :
    ‖iteratedFDerivWithin ℝ j (fun (y : Fin s → ℝ) idx ↦ F idx (y idx))
        (interior (QMC.unitCube s)) u‖ ≤
      ∑ idx : Fin s,
        ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx (y idx))
          (interior (QMC.unitCube s)) u‖ := by
  let Φ : (Fin s → ℝ) → (Fin s → ℝ) := fun y idx ↦ F idx (y idx)
  have hΦ_at : ContDiffAt ℝ j Φ u :=
    contDiffAt_pi.mpr fun idx ↦ (hF idx).comp u (coordProj s idx).contDiff.contDiffAt
  change ‖iteratedFDerivWithin ℝ j Φ (interior (QMC.unitCube s)) u‖ ≤ _
  rw [iteratedFDerivWithin_of_isOpen j isOpen_interior hu]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun idx ↦ ?_
  have hcomp := (coordProj s idx).iteratedFDeriv_comp_left hΦ_at (i := j) le_rfl
  have hproj : (iteratedFDeriv ℝ j Φ u v) idx =
      iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx (y idx))
        (interior (QMC.unitCube s)) u v := by
    rw [iteratedFDerivWithin_of_isOpen j isOpen_interior hu]
    exact (DFunLike.congr_fun hcomp v).symm
  rw [hproj]
  have hle1 : ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx (y idx))
        (interior (QMC.unitCube s)) u v‖ ≤
      ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx (y idx))
        (interior (QMC.unitCube s)) u‖ * ∏ l : Fin j, ‖v l‖ :=
    ContinuousMultilinearMap.le_opNorm _ _
  have hle2 : ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx (y idx))
        (interior (QMC.unitCube s)) u‖ ≤
      ∑ idx' : Fin s, ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx' (y idx'))
        (interior (QMC.unitCube s)) u‖ :=
    Finset.single_le_sum
      (f := fun idx' : Fin s ↦
        ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ F idx' (y idx'))
          (interior (QMC.unitCube s)) u‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ idx)
  exact hle1.trans (mul_le_mul_of_nonneg_right hle2
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private lemma exists_bound_iteratedFDerivWithin_comp_studentMap {s r : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {g : (Fin s → ℝ) → ℝ} (hg : ContDiff ℝ r g) :
    ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧ ∀ k ≤ r, ∀ u ∈ interior (QMC.unitCube s),
      ‖iteratedFDerivWithin ℝ k (g ∘ studentMap τ) (interior (QMC.unitCube s)) u‖ ≤
        A k * (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|) *
          (1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ)) := by
  classical
  let Ω := interior (QMC.unitCube s)
  choose Cmap hCmap_nonneg hCmap_bound using
    fun a ↦ exists_bound_iteratedDeriv_studentMap1D_norm (s := s) hτ a
  let Mmap : ℝ := max 1 ((s : ℝ) * (Finset.range (r + 1)).fold max 0 Cmap)
  have hMmap_ge : 1 ≤ Mmap := le_max_left _ _
  refine ⟨fun k ↦ (k ! : ℝ) * Mmap ^ k, fun k ↦ by positivity, fun k hk u hu ↦ ?_⟩
  let D : ℝ := Mmap * (1 + ‖studentMap τ u‖) ^ (1 + 1 / τ)
  have hψ_cd : ContDiffOn ℝ r (studentMap τ) Ω :=
    (contDiffOn_studentMap τ).of_le le_top
  have hD_bound (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j (studentMap τ) Ω u‖ ≤ D ^ j := by
    have hjr : j ≤ r := hjk.trans hk
    have hop : ‖iteratedFDerivWithin ℝ j (studentMap τ) Ω u‖ ≤
        ∑ idx : Fin s,
          ‖iteratedFDerivWithin ℝ j (fun y : Fin s → ℝ ↦ studentMap1D τ (y idx)) Ω u‖ := by
      rw [studentMap_def]
      exact norm_iteratedFDerivWithin_pi_le (F := fun _ ↦ studentMap1D τ) hu fun idx ↦
        ((contDiffOn_studentMap1D τ).of_le le_top).contDiffAt
          (isOpen_Ioo.mem_nhds (mem_interior_unitCube_iff.mp hu idx))
    have hterm_le : ∀ idx : Fin s,
        ‖iteratedFDerivWithin ℝ j (fun y ↦ studentMap1D τ (y idx)) Ω u‖ ≤
          Cmap j * (1 + ‖studentMap τ u‖) ^ (((j : ℝ) + τ) / τ) := fun idx ↦
      (norm_iteratedFDerivWithin_comp_proj_le ((contDiffOn_studentMap1D τ).of_le le_top)
        hu idx).trans (hCmap_bound j hu idx)
    have hC_le_fold : Cmap j ≤ (Finset.range (r + 1)).fold max 0 Cmap := by
      rw [Finset.le_fold_max]
      exact Or.inr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjr), le_rfl⟩
    have hsC_le_M : (s : ℝ) * Cmap j ≤ Mmap :=
      (mul_le_mul_of_nonneg_left hC_le_fold (Nat.cast_nonneg s)).trans (le_max_right _ _)
    have hM_le_pow : Mmap ≤ Mmap ^ j := le_self_pow₀ hMmap_ge (by omega)
    have hbase_ge1 : 1 ≤ 1 + ‖studentMap τ u‖ := by linarith [norm_nonneg (studentMap τ u)]
    have hexp_le : ((j : ℝ) + τ) / τ ≤ (1 + 1 / τ) * (j : ℝ) := by
      have hj_ge1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
      rw [add_div, div_self hτ.ne', add_mul, one_mul, one_div_mul_eq_div]
      linarith
    have hrpow_le : (1 + ‖studentMap τ u‖) ^ (((j : ℝ) + τ) / τ) ≤
        ((1 + ‖studentMap τ u‖) ^ (1 + 1 / τ)) ^ j := by
      rw [← Real.rpow_natCast ((1 + ‖studentMap τ u‖) ^ (1 + 1 / τ)) j,
        ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
    calc
      ‖iteratedFDerivWithin ℝ j (studentMap τ) Ω u‖
        ≤ ∑ _idx : Fin s, Cmap j * (1 + ‖studentMap τ u‖) ^ (((j : ℝ) + τ) / τ) :=
          hop.trans (Finset.sum_le_sum fun idx _ ↦ hterm_le idx)
      _ = ((s : ℝ) * Cmap j) * (1 + ‖studentMap τ u‖) ^ (((j : ℝ) + τ) / τ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ Mmap ^ j * ((1 + ‖studentMap τ u‖) ^ (1 + 1 / τ)) ^ j :=
          mul_le_mul (hsC_le_M.trans hM_le_pow) hrpow_le
            (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by linarith) j)
      _ = D ^ j := (mul_pow _ _ _).symm
  have hcomp := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hψ_cd (by exact_mod_cast hk)
    uniqueDiffOn_univ isOpen_interior.uniqueDiffOn (mapsTo_univ _ _) hu
    (C := ∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
      |partialDeriv (countFun f) g (studentMap τ u)|)
    (D := D)
    (fun i hik ↦ by
      rw [iteratedFDerivWithin_univ]
      refine (norm_iteratedFDeriv_le_sum_partialDeriv hg (hik.trans hk)
        (studentMap τ u)).trans ?_
      exact Finset.single_le_sum
        (f := fun l ↦ ∑ f : Fin l → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|)
        (fun l _ ↦ Finset.sum_nonneg fun f _ ↦
          abs_nonneg (partialDeriv (countFun f) g (studentMap τ u)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hik.trans hk))))
    hD_bound
  have hD_pow : D ^ k = Mmap ^ k * (1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ)) := by
    dsimp only [D]
    rw [mul_pow, ← Real.rpow_natCast ((1 + ‖studentMap τ u‖) ^ (1 + 1 / τ)) k,
      ← Real.rpow_mul (by linarith [norm_nonneg (studentMap τ u)]), mul_comm (1 + 1 / τ)]
  calc
    ‖iteratedFDerivWithin ℝ k (g ∘ studentMap τ) Ω u‖
      ≤ (k ! : ℝ) * (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|) * D ^ k := hcomp
    _ = (k ! : ℝ) * Mmap ^ k *
          (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
            |partialDeriv (countFun f) g (studentMap τ u)|) *
          (1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ)) := by
        rw [hD_pow]; ring

private lemma exists_bound_iteratedFDerivWithin_studentJac {s r : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : ℕ → ℝ, (∀ d, 0 ≤ B d) ∧ ∀ d ≤ r, ∀ u ∈ interior (QMC.unitCube s),
      ‖iteratedFDerivWithin ℝ d (studentJac τ) (interior (QMC.unitCube s)) u‖ ≤
        B d * (1 + ‖studentMap τ u‖) ^ ((s : ℝ) * (1 + 1 / τ) + (d : ℝ) / τ) := by
  classical
  let Ω := interior (QMC.unitCube s)
  choose Cjac hCjac_nonneg hCjac_bound using
    fun b ↦ exists_bound_iteratedDeriv_studentJac1D_norm (s := s) hτ b
  let Mjac : ℝ := max 1 ((Finset.range (r + 1)).fold max 0 Cjac)
  have hMjac_ge : 1 ≤ Mjac := le_max_left _ _
  refine ⟨fun d ↦ ((Finset.univ : Finset (Fin s)).sym d).sum
      (fun p ↦ ((p : Multiset (Fin s)).countPerms : ℝ)) * Mjac ^ s,
    fun d ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (pow_nonneg (by linarith) s),
    fun d hd u hu ↦ ?_⟩
  have hprod_cd : ∀ idx ∈ (Finset.univ : Finset (Fin s)),
      ContDiffOn ℝ r (fun y : Fin s → ℝ ↦ studentJac1D τ (y idx)) Ω := fun idx _ ↦
    ((contDiffOn_studentJac1D τ).of_le le_top).comp
      (coordProj s idx).contDiff.contDiffOn
      fun y hy ↦ mem_interior_unitCube_iff.mp hy idx
  have hprod := norm_iteratedFDerivWithin_prod_le hprod_cd isOpen_interior.uniqueDiffOn hu
    (by exact_mod_cast hd)
  rw [studentJac_def]
  refine hprod.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hcnt_sum : ∑ idx : Fin s, (Multiset.count idx (p : Multiset (Fin s)) : ℝ) = d := by
    have hcard : ∀ m : Multiset (Fin s),
        ∑ idx : Fin s, Multiset.count idx m = Multiset.card m := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        simp [Multiset.count_cons, Finset.sum_add_distrib, ih]
    have hnat : ∑ idx : Fin s, Multiset.count idx (p : Multiset (Fin s)) = d :=
      (hcard (p : Multiset (Fin s))).trans p.2
    exact_mod_cast hnat
  have hcnt_le : ∀ idx : Fin s, Multiset.count idx (p : Multiset (Fin s)) ≤ r := fun idx ↦
    (Multiset.count_le_card idx (p : Multiset (Fin s))).trans ((le_of_eq p.2).trans hd)
  have hfac_le : ∀ idx ∈ (Finset.univ : Finset (Fin s)),
      ‖iteratedFDerivWithin ℝ (Multiset.count idx (p : Multiset (Fin s)))
        (fun y ↦ studentJac1D τ (y idx)) Ω u‖ ≤
        Mjac * (1 + ‖studentMap τ u‖) ^
          (((Multiset.count idx (p : Multiset (Fin s)) : ℝ) + 1 + τ) / τ) := fun idx _ ↦ by
    refine (norm_iteratedFDerivWithin_comp_proj_le
      ((contDiffOn_studentJac1D τ).of_le le_top) hu idx).trans ?_
    refine (hCjac_bound _ hu idx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith [norm_nonneg (studentMap τ u)]) _)
    calc
      Cjac (Multiset.count idx (p : Multiset (Fin s)))
        ≤ (Finset.range (r + 1)).fold max 0 Cjac := by
            rw [Finset.le_fold_max]
            exact Or.inr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (hcnt_le idx)), le_rfl⟩
      _ ≤ Mjac := le_max_right _ _
  have hprod_bound :
      ∏ idx : Fin s, ‖iteratedFDerivWithin ℝ (Multiset.count idx (p : Multiset (Fin s)))
        (fun y ↦ studentJac1D τ (y idx)) Ω u‖ ≤
        Mjac ^ s * (1 + ‖studentMap τ u‖) ^ ((s : ℝ) * (1 + 1 / τ) + (d : ℝ) / τ) := by
    calc
      ∏ idx : Fin s, ‖iteratedFDerivWithin ℝ (Multiset.count idx (p : Multiset (Fin s)))
          (fun y ↦ studentJac1D τ (y idx)) Ω u‖
        ≤ ∏ idx : Fin s, (Mjac * (1 + ‖studentMap τ u‖) ^
            (((Multiset.count idx (p : Multiset (Fin s)) : ℝ) + 1 + τ) / τ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac_le
      _ = (∏ _idx : Fin s, Mjac) *
            ∏ idx : Fin s, (1 + ‖studentMap τ u‖) ^
              (((Multiset.count idx (p : Multiset (Fin s)) : ℝ) + 1 + τ) / τ) :=
          Finset.prod_mul_distrib
      _ = Mjac ^ s * (1 + ‖studentMap τ u‖) ^
            ∑ idx : Fin s,
              (((Multiset.count idx (p : Multiset (Fin s)) : ℝ) + 1 + τ) / τ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos (by linarith [norm_nonneg (studentMap τ u)])]
      _ = Mjac ^ s * (1 + ‖studentMap τ u‖) ^ ((s : ℝ) * (1 + 1 / τ) + (d : ℝ) / τ) := by
          congr 2
          have hsum_eq : ∑ idx : Fin s,
              (((Multiset.count idx (p : Multiset (Fin s)) : ℝ) + 1 + τ) / τ) =
              ((∑ idx : Fin s, (Multiset.count idx (p : Multiset (Fin s)) : ℝ)) +
                (s : ℝ) * (1 + τ)) / τ := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [hsum_eq, hcnt_sum]
          field_simp [hτ.ne']
          ring
  exact mul_le_mul_of_nonneg_left hprod_bound (Nat.cast_nonneg _)

private lemma exists_bound_iteratedFDeriv_transIntegrand {s r : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {g : (Fin s → ℝ) → ℝ} (hg : ContDiff ℝ r g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ r, ∀ u ∈ interior (QMC.unitCube s),
      ‖iteratedFDeriv ℝ m (fun y ↦ g (studentMap τ y) * studentJac τ y) u‖ ≤
        K * (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|) *
          (1 + ‖studentMap τ u‖) ^ radialDecayExponent r s τ := by
  classical
  let Ω := interior (QMC.unitCube s)
  obtain ⟨A_coeff, hA_nonneg, hψ_comp_le⟩ :=
    exists_bound_iteratedFDerivWithin_comp_studentMap hτ hg
  obtain ⟨B_coeff, hB_nonneg, hjac_le⟩ :=
    exists_bound_iteratedFDerivWithin_studentJac (s := s) (r := r) hτ
  let K : ℝ := ∑ m ∈ Finset.range (r + 1),
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * A_coeff k * B_coeff (m - k)
  refine ⟨K, Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nonneg k)) (hB_nonneg (m - k)), ?_⟩
  intro m hm u hu
  have hcomp_cd : ContDiffOn ℝ r (g ∘ studentMap τ) Ω :=
    hg.contDiffOn.comp ((contDiffOn_studentMap τ).of_le le_top) (mapsTo_univ _ _)
  have hjac_cd : ContDiffOn ℝ r (studentJac τ) Ω :=
    (contDiffOn_studentJac τ).of_le le_top
  rw [← iteratedFDerivWithin_of_isOpen m isOpen_interior hu]
  refine (norm_iteratedFDerivWithin_mul_le hcomp_cd hjac_cd isOpen_interior.uniqueDiffOn hu
    (by exact_mod_cast hm)).trans ?_
  have hK_term : ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * A_coeff k * B_coeff (m - k) ≤ K :=
    Finset.single_le_sum
      (f := fun m' ↦
        ∑ k ∈ Finset.range (m' + 1), (m'.choose k : ℝ) * A_coeff k * B_coeff (m' - k))
      (fun m' _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nonneg k)) (hB_nonneg (m' - k)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hbase_ge1 : 1 ≤ 1 + ‖studentMap τ u‖ := by linarith [norm_nonneg (studentMap τ u)]
  have hcg_nonneg : 0 ≤ ∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
      |partialDeriv (countFun f) g (studentMap τ u)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_le : ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (g ∘ studentMap τ) Ω u‖ *
        ‖iteratedFDerivWithin ℝ (m - k) (studentJac τ) Ω u‖ ≤
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * A_coeff k * B_coeff (m - k)) *
        (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|) *
        (1 + ‖studentMap τ u‖) ^ radialDecayExponent r s τ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h1 := hψ_comp_le k (hkm.trans hm) u hu
    have h2 := hjac_le (m - k) ((Nat.sub_le m k).trans hm) u hu
    have hexp_le :
        (k : ℝ) * (1 + 1 / τ) + ((s : ℝ) * (1 + 1 / τ) + ((m - k : ℕ) : ℝ) / τ) ≤
          radialDecayExponent r s τ := by
      have hm_le : (m : ℝ) ≤ r := Nat.cast_le.mpr hm
      have hsub_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hmk_nonneg : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by linarith
      rw [radialDecayExponent_def, hsub_cast]
      have h1_le : ((m : ℝ) - (k : ℝ)) / τ ≤ ((m : ℝ) - (k : ℝ)) * (1 + 1 / τ) := by
        rw [mul_add, mul_one, mul_one_div]
        linarith
      nlinarith [one_div_pos.mpr hτ]
    have hrpow_prod : (1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ)) *
        (1 + ‖studentMap τ u‖) ^ ((s : ℝ) * (1 + 1 / τ) + ((m - k : ℕ) : ℝ) / τ) ≤
        (1 + ‖studentMap τ u‖) ^ radialDecayExponent r s τ := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
    have hA_k : 0 ≤ A_coeff k := hA_nonneg k
    have hB_mk : 0 ≤ B_coeff (m - k) := hB_nonneg (m - k)
    have hleft_nonneg : 0 ≤ (m.choose k : ℝ) *
        (A_coeff k * (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|) *
          (1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ))) :=
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg hA_k hcg_nonneg) (Real.rpow_nonneg (by linarith) _))
    have hfac_nonneg : 0 ≤ (m.choose k : ℝ) * A_coeff k * B_coeff (m - k) *
        (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
          |partialDeriv (countFun f) g (studentMap τ u)|) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA_k) hB_mk) hcg_nonneg
    calc
      (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (g ∘ studentMap τ) Ω u‖ *
          ‖iteratedFDerivWithin ℝ (m - k) (studentJac τ) Ω u‖
        ≤ (m.choose k : ℝ) *
            (A_coeff k * (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
              |partialDeriv (countFun f) g (studentMap τ u)|) *
              (1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ))) *
            (B_coeff (m - k) *
              (1 + ‖studentMap τ u‖) ^ ((s : ℝ) * (1 + 1 / τ) + ((m - k : ℕ) : ℝ) / τ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (norm_nonneg _) hleft_nonneg
      _ = ((m.choose k : ℝ) * A_coeff k * B_coeff (m - k)) *
            (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
              |partialDeriv (countFun f) g (studentMap τ u)|) *
            ((1 + ‖studentMap τ u‖) ^ ((k : ℝ) * (1 + 1 / τ)) *
              (1 + ‖studentMap τ u‖) ^ ((s : ℝ) * (1 + 1 / τ) + ((m - k : ℕ) : ℝ) / τ)) := by
          ring
      _ ≤ ((m.choose k : ℝ) * A_coeff k * B_coeff (m - k)) *
            (∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
              |partialDeriv (countFun f) g (studentMap τ u)|) *
            (1 + ‖studentMap τ u‖) ^ radialDecayExponent r s τ :=
          mul_le_mul_of_nonneg_left hrpow_prod hfac_nonneg
  refine hsum_le.trans ?_
  gcongr

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_studentMap_cobounded_of_mem_frontier {s : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {u₀ : Fin s → ℝ} (hu₀ : u₀ ∈ frontier (QMC.unitCube s)) :
    Tendsto (studentMap τ) (𝓝[interior (QMC.unitCube s)] u₀) (cobounded (Fin s → ℝ)) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hu₀_cube : u₀ ∈ QMC.unitCube s := by
    simpa [isCompact_unitCube.isClosed.closure_eq] using frontier_subset_closure hu₀
  obtain ⟨i₀, hi₀⟩ := (mem_frontier_unitCube_iff hu₀_cube).mp hu₀
  have hcoord_tendsto :
      Tendsto (fun u : Fin s → ℝ ↦ u i₀) (𝓝[interior (QMC.unitCube s)] u₀) (𝓝 (u₀ i₀)) :=
    (continuous_apply i₀).continuousWithinAt
  have habs_tendsto : Tendsto (fun u : Fin s → ℝ ↦ |studentMap1D τ (u i₀)|)
      (𝓝[interior (QMC.unitCube s)] u₀) atTop := by
    rcases hi₀ with h0 | h1
    · have hgt :
          Tendsto (fun u : Fin s → ℝ ↦ u i₀)
            (𝓝[interior (QMC.unitCube s)] u₀) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h0 ▸ hcoord_tendsto, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
        exact (mem_interior_unitCube_iff.mp hu i₀).1
      exact tendsto_abs_atBot_atTop.comp ((tendsto_studentMap1D_nhdsGT_zero hτ).comp hgt)
    · have hlt :
          Tendsto (fun u : Fin s → ℝ ↦ u i₀)
            (𝓝[interior (QMC.unitCube s)] u₀) (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h1 ▸ hcoord_tendsto, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
        exact (mem_interior_unitCube_iff.mp hu i₀).2
      exact tendsto_abs_atTop_atTop.comp ((tendsto_studentMap1D_nhdsLT_one hτ).comp hlt)
  refine tendsto_atTop_mono (fun u ↦ ?_) habs_tendsto
  rw [← studentMap_apply τ u i₀, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (studentMap τ u) i₀

private lemma tendsto_iteratedFDeriv_transIntegrand_zero {s r : ℕ} (hr : 1 ≤ r) {τ : ℝ}
    (hτ : 0 < τ) {g : (Fin s → ℝ) → ℝ} (hg : ContDiff ℝ r g)
    (hdecay : ∀ α : MultiIndex s, α.degree ≤ r →
      Tendsto (fun x : Fin s → ℝ ↦ |partialDeriv α g x| * ‖x‖ ^ radialDecayExponent r s τ)
        (cobounded (Fin s → ℝ)) (𝓝 0))
    {u₀ : Fin s → ℝ} (hu₀ : u₀ ∈ frontier (QMC.unitCube s)) {m : ℕ} (hm : m ≤ r) :
    Tendsto (iteratedFDeriv ℝ m (fun y ↦ g (studentMap τ y) * studentJac τ y))
      (𝓝[interior (QMC.unitCube s)] u₀) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨K, hK, hK_bound⟩ := exists_bound_iteratedFDeriv_transIntegrand hτ hg
  set c : ℝ := radialDecayExponent r s τ
  have hc_pos : 0 < c := radialDecayExponent_pos hr hτ
  let cg : (Fin s → ℝ) → ℝ := fun x ↦
    ∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s, |partialDeriv (countFun f) g x|
  have hcob : Tendsto (fun x : Fin s → ℝ ↦ cg x * (1 + ‖x‖) ^ c)
      (cobounded (Fin s → ℝ)) (𝓝 0) := by
    have hdom : Tendsto (fun x : Fin s → ℝ ↦ cg x * ((2 : ℝ) ^ c * ‖x‖ ^ c))
        (cobounded (Fin s → ℝ)) (𝓝 0) := by
      have hsum : Tendsto (fun x : Fin s → ℝ ↦
          ∑ i ∈ Finset.range (r + 1), ∑ f : Fin i → Fin s,
            (2 : ℝ) ^ c * (|partialDeriv (countFun f) g x| * ‖x‖ ^ c))
          (cobounded (Fin s → ℝ)) (𝓝 0) :=
        tendsto_finset_sum_zero (Finset.range (r + 1)) fun i hi ↦
          tendsto_finset_sum_zero Finset.univ fun f _ ↦ by
            simpa only [mul_zero] using (hdecay (countFun f) (by
              rw [degree_countFun]
              exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))).const_mul ((2 : ℝ) ^ c)
      refine hsum.congr fun x ↦ ?_
      simp only [cg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun x ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Real.rpow_nonneg (by linarith [norm_nonneg x]) c)) ?_
    have hev_norm : ∀ᶠ x : Fin s → ℝ in cobounded (Fin s → ℝ), 1 ≤ ‖x‖ := by
      have hmem : (Metric.closedBall (0 : Fin s → ℝ) 1)ᶜ ∈ cobounded (Fin s → ℝ) :=
        (Metric.hasBasis_cobounded_compl_closedBall (0 : Fin s → ℝ)).mem_of_mem trivial
      filter_upwards [hmem] with x hx
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    filter_upwards [hev_norm] with x hx
    have h1x : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hrpow : (1 + ‖x‖) ^ c ≤ (2 : ℝ) ^ c * ‖x‖ ^ c := by
      rw [← Real.mul_rpow (by norm_num) (norm_nonneg x)]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg x]) h1x hc_pos.le
    exact mul_le_mul_of_nonneg_left hrpow
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hlim :
      Tendsto (fun u : Fin s → ℝ ↦ K * (cg (studentMap τ u) * (1 + ‖studentMap τ u‖) ^ c))
        (𝓝[interior (QMC.unitCube s)] u₀) (𝓝 0) := by
    have h1 := (hcob.comp (tendsto_studentMap_cobounded_of_mem_frontier hτ hu₀)).const_mul K
    rw [mul_zero] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simpa only [cg, c, mul_assoc] using hK_bound m hm u hu

private lemma contDiffOn_unitCube_of_zero_boundary_jet {s r : ℕ}
    {f : (Fin s → ℝ) → ℝ} (hf_cd : ContDiffOn ℝ r f (interior (QMC.unitCube s)))
    (hf_zero : ∀ u ∉ interior (QMC.unitCube s), f u = 0)
    (htend : ∀ u₀ ∈ frontier (QMC.unitCube s), ∀ m ≤ r,
      Tendsto (iteratedFDeriv ℝ m f) (𝓝[interior (QMC.unitCube s)] u₀) (𝓝 0)) :
    IsVanishingCr r f := by
  classical
  let Ω := interior (QMC.unitCube s)
  let J : (Fin s → ℝ) → FormalMultilinearSeries ℝ (Fin s → ℝ) ℝ := fun u m ↦
    if u ∈ Ω then iteratedFDeriv ℝ m f u else 0
  have hΩ_open : IsOpen Ω := isOpen_interior
  have hΩ_conv : Convex ℝ Ω := convex_unitCube.interior
  have hcl : closure Ω = QMC.unitCube s := closure_interior_unitCube
  have hJ_eq : ∀ m ≤ r, Set.EqOn (fun u ↦ J u m) (iteratedFDeriv ℝ m f) Ω :=
    fun _ _ _ hu ↦ by simp [J, hu]
  have hJ_c : ∀ m ≤ r, ContinuousOn (fun u ↦ J u m) (QMC.unitCube s) := by
    intro m hm u hu
    by_cases huΩ : u ∈ Ω
    · have hcont_Ω : ContinuousOn (fun y ↦ J y m) Ω := by
        refine ((hf_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm)
          hΩ_open.uniqueDiffOn).congr fun y hy ↦ ?_)
        have hJm : J y m = iteratedFDeriv ℝ m f y := hJ_eq m hm hy
        rw [hJm, iteratedFDerivWithin_of_isOpen m hΩ_open hy]
      exact (hcont_Ω.continuousAt (hΩ_open.mem_nhds huΩ)).continuousWithinAt
    · have hu_fr : u ∈ frontier (QMC.unitCube s) := by
        rw [frontier, isCompact_unitCube.isClosed.closure_eq]
        exact ⟨hu, huΩ⟩
      have hJu : J u m = 0 := by simp [J, huΩ]
      rw [ContinuousWithinAt, hJu]
      have hunion : QMC.unitCube s = Ω ∪ (QMC.unitCube s \ Ω) :=
        (Set.union_sdiff_cancel interior_subset).symm
      rw [hunion, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · refine (htend u hu_fr m hm).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hJ_eq m hm hy).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [J, hy.2]
  have hft : HasFTaylorSeriesUpToOn (r : WithTop ℕ∞) f J (QMC.unitCube s) := by
    rw [← hcl]
    refine ⟨?_, fun m hm x hx ↦ ?_, fun m hm ↦ by
      rw [hcl]; exact hJ_c m (by exact_mod_cast hm)⟩
    · intro x hx
      rw [hcl] at hx
      by_cases hxΩ : x ∈ Ω
      · simp [J, hxΩ, iteratedFDeriv_zero_eq_comp]
      · simp [J, hxΩ, hf_zero x hxΩ]
    · have hmr : m < r := by exact_mod_cast hm
      have hdiff_Ω : DifferentiableOn ℝ (fun y ↦ J y m) Ω := by
        refine ((hf_cd.differentiableOn_iteratedFDerivWithin
          (m := m) (by exact_mod_cast hmr) hΩ_open.uniqueDiffOn).congr fun y hy ↦ ?_)
        have hJm : J y m = iteratedFDeriv ℝ m f y := hJ_eq m hmr.le hy
        rw [hJm, iteratedFDerivWithin_of_isOpen m hΩ_open hy]
      have hfderiv_eq : Set.EqOn (fderiv ℝ (fun y ↦ J y m))
          (fun y ↦ (J y (m + 1)).curryLeft) Ω := by
        intro y hy
        have hcongr : (fun z ↦ J z m) =ᶠ[𝓝 y] iteratedFDeriv ℝ m f :=
          Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hy) fun z hz ↦ hJ_eq m hmr.le hz
        rw [hcongr.fderiv_eq, fderiv_iteratedFDeriv]
        have hJm1 : J y (m + 1) = iteratedFDeriv ℝ (m + 1) f y := hJ_eq (m + 1) hmr hy
        change (iteratedFDeriv ℝ (m + 1) f y).curryLeft = (J y (m + 1)).curryLeft
        rw [hJm1]
      have htend_fd : Tendsto (fderiv ℝ (fun y ↦ J y m)) (𝓝[Ω] x)
          (𝓝 ((J x (m + 1)).curryLeft)) := by
        have hcont_cur : ContinuousOn (fun y ↦ (J y (m + 1)).curryLeft) (QMC.unitCube s) :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ Fin s → ℝ) ℝ
            ).continuous.comp_continuousOn (hJ_c (m + 1) hmr)
        rw [hcl] at hx
        refine ((hcont_cur x hx).mono_left (nhdsWithin_mono x interior_subset)).congr' ?_
        exact eventually_nhdsWithin_of_forall fun y hy ↦ (hfderiv_eq hy).symm
      rw [hcl] at hx
      exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff_Ω hΩ_conv hΩ_open
        (fun y hy ↦ (hJ_c m hmr.le y (hcl ▸ hy)).mono interior_subset) htend_fd
  refine isVanishingCr_iff.mpr ⟨hft.contDiffOn, fun α hα u hu ↦ ?_⟩
  have hu_cube : u ∈ QMC.unitCube s := by
    simpa [isCompact_unitCube.isClosed.closure_eq] using frontier_subset_closure hu
  have heq := (hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hα)
    uniqueDiffOn_unitCube hu_cube).symm
  have huΩ : u ∉ Ω := hu.2
  rw [partialDerivCube_def, partialDerivWithin_def, heq]
  simp [J, huΩ]

/-- **Boundary vanishing regularity with explicit finite decay exponent (`paper.tex:1855-1861`)**:
for $r \ge 1$, $\tau > 0$, and $g \in \mathcal{C}^r(\mathbb{R}^s) \cap L^1(\mathbb{R}^s)$
satisfying $\lim_{\|x\|\to\infty} |D^\alpha g(x)| \|x\|^{c_{r,s,\tau}} = 0$ for all
$|\alpha| \le r$ with $c_{r,s,\tau} = (s + r)(1 + 1/\tau)$, we have
$f_{g,\psi} \in \mathcal{C}^r_0([0, 1]^s)$ and
$\mathcal{I}(f_{g,\psi}) = \int_{\mathbb{R}^s} g(x)\,\mathrm{d}x$. -/
theorem prop_Rs_radial_of_exponent {s r : ℕ} (hr : 1 ≤ r) {τ : ℝ} (hτ : 0 < τ)
    {g : (Fin s → ℝ) → ℝ} (hg : ContDiff ℝ r g) (hg_int : Integrable g volume)
    (hdecay : ∀ α : MultiIndex s, α.degree ≤ r →
      Tendsto (fun x : Fin s → ℝ ↦ |partialDeriv α g x| * ‖x‖ ^ radialDecayExponent r s τ)
        (cobounded (Fin s → ℝ)) (𝓝 0)) :
    IsVanishingCr r (transIntegrand τ g) ∧
      cubeIntegral (transIntegrand τ g) = ∫ x, g x := by
  let Ω := interior (QMC.unitCube s)
  let raw : (Fin s → ℝ) → ℝ := fun y ↦ g (studentMap τ y) * studentJac τ y
  have hraw_cd : ContDiffOn ℝ r raw Ω :=
    (hg.contDiffOn.comp ((contDiffOn_studentMap τ).of_le le_top) (mapsTo_univ _ _)).mul
      ((contDiffOn_studentJac τ).of_le le_top)
  have hf_cd : ContDiffOn ℝ r (transIntegrand τ g) Ω :=
    hraw_cd.congr fun y hy ↦ transIntegrand_of_mem_interior τ g hy
  have hf_zero : ∀ u ∉ Ω, transIntegrand τ g u = 0 := fun u hu ↦
    transIntegrand_of_notMem_interior τ g hu
  have htend : ∀ u₀ ∈ frontier (QMC.unitCube s), ∀ m ≤ r,
      Tendsto (iteratedFDeriv ℝ m (transIntegrand τ g)) (𝓝[Ω] u₀) (𝓝 0) := by
    intro u₀ hu₀ m hm
    refine (tendsto_iteratedFDeriv_transIntegrand_zero hr hτ hg hdecay hu₀ hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← iteratedFDerivWithin_of_isOpen m isOpen_interior hu,
      ← iteratedFDerivWithin_of_isOpen m isOpen_interior hu]
    exact iteratedFDerivWithin_congr
      (fun y hy ↦ (transIntegrand_of_mem_interior τ g hy).symm) hu m
  exact ⟨contDiffOn_unitCube_of_zero_boundary_jet hf_cd hf_zero htend,
    (cubeIntegral_transIntegrand hτ hg_int).2⟩

/-- **Boundary vanishing regularity under radial polynomial decay (`prop:Rs`,
`paper.tex:1799-1820`)**: for $r \ge 1$, $\tau > 0$, and
$g \in \mathcal{C}^r(\mathbb{R}^s) \cap L^1(\mathbb{R}^s)$ satisfying
$\lim_{\|x\|\to\infty} |D^\alpha g(x)| \|x\|^c = 0$ for all $|\alpha| \le r$ and all $c > 0$,
we have $f_{g,\psi} \in \mathcal{C}^r_0([0, 1]^s)$ and
$\mathcal{I}(f_{g,\psi}) = \int_{\mathbb{R}^s} g(x)\,\mathrm{d}x$. -/
theorem prop_Rs_radial {s r : ℕ} (hr : 1 ≤ r) {τ : ℝ} (hτ : 0 < τ)
    {g : (Fin s → ℝ) → ℝ} (hg : ContDiff ℝ r g) (hg_int : Integrable g volume)
    (hdecay : ∀ α : MultiIndex s, α.degree ≤ r → ∀ c : ℝ, 0 < c →
      Tendsto (fun x : Fin s → ℝ ↦ |partialDeriv α g x| * ‖x‖ ^ c)
        (cobounded (Fin s → ℝ)) (𝓝 0)) :
    IsVanishingCr r (transIntegrand τ g) ∧
      cubeIntegral (transIntegrand τ g) = ∫ x, g x :=
  prop_Rs_radial_of_exponent hr hτ hg hg_int fun α hα ↦
    hdecay α hα (radialDecayExponent r s τ) (radialDecayExponent_pos hr hτ)

/-- **Literal one-dimensional Proposition `prop:Rs` (`paper.tex:1799-1820`)**: for $s = 1$,
$r \ge 1$, $\tau > 0$, and $g \in \mathcal{C}^r(\mathbb{R}^1) \cap L^1(\mathbb{R}^1)$ satisfying
`eq:cond_g` ($\lim_{\|x\|\to\infty} |D^\alpha g(x)| \prod_{i=1}^1 |x_i|^c = 0$ for all
$|\alpha| \le r$ and $c > 0$), we have $f_{g,\psi} \in \mathcal{C}^r_0([0, 1]^1)$ and
$\mathcal{I}(f_{g,\psi}) = \int_{\mathbb{R}^1} g(x)\,\mathrm{d}x$. -/
theorem prop_Rs_oneDim {r : ℕ} (hr : 1 ≤ r) {τ : ℝ} (hτ : 0 < τ)
    {g : (Fin 1 → ℝ) → ℝ} (hg : ContDiff ℝ r g) (hg_int : Integrable g volume)
    (hdecay : ∀ α : MultiIndex 1, α.degree ≤ r → ∀ c : ℝ, 0 < c →
      Tendsto (fun x : Fin 1 → ℝ ↦ |partialDeriv α g x| * ∏ i : Fin 1, |x i| ^ c)
        (cobounded (Fin 1 → ℝ)) (𝓝 0)) :
    IsVanishingCr r (transIntegrand τ g) ∧
      cubeIntegral (transIntegrand τ g) = ∫ x, g x := by
  refine prop_Rs_radial hr hτ hg hg_int fun α hα c hc ↦ ?_
  refine (hdecay α hα c hc).congr fun x ↦ ?_
  have hnorm : ‖x‖ = |x 0| :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
      rw [Fin.eq_zero i]; exact le_rfl) (norm_le_pi_norm x 0)
  simp [hnorm]

end BoundaryVanishing

end Papers.arxiv_2210_01554
