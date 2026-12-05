module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13357.LinfEstimates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Section 4 (Part III): Joint Non-Vacuity Witness and Section 4 Errata Counterexamples

Formalizes the joint non-vacuity witness and compiling source-errata counterexamples for Section 4
(`\label{sec:Linf}`) of Kopteva and Stynes (`arXiv:2202.13357`, DOI
`10.1007/s10915-022-01936-2`):

1. **`the_Linf_joint_witness`**: exhibits nontrivial data ($\Omega = (0, \pi)$, $T = 1$,
   $\alpha = (1, 1/2)$, $q = (1, 1)$, $\mathcal{L}u = -u'' + u$ with $\lambda = 1$, $u \equiv 0$,
   $u_h(x, t) = t \sin x$, $\mathcal{E}(t) = C t$) satisfying all hypotheses of `the_Linf`
   jointly with $u_h(\pi/2, 1) - u(\pi/2, 1) \ne 0$.
2. **`elliptic_pos_sign_counterexample`** (`L574`): shows that the printed positive second-order
   sign $+\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2$ violates the comparison principle on
   $\Omega = (0, \pi)$, $T = 1$, via $v(x, t) = (x - \pi/2)^2 - t$.
3. **`lem_max_pr_pointwise_reg_counterexample`** (`L581–588`): shows that pointwise-in-$x$ and
   pointwise-in-$t$ regularity without joint continuity / uniform $t \to 0^+$ control on
   $\overline{\Omega}$ is insufficient, via the heat-kernel derivative
   $v(x, t) = 16 - x t^{-3/2} e^{-x^2/(4t)}$ on $(0, 1) \times [0, 1]$.

## Main declarations

- `Papers.«arxiv-2202.13357».the_Linf_joint_witness`
- `Papers.«arxiv-2202.13357».elliptic_pos_sign_counterexample`
- `Papers.«arxiv-2202.13357».lem_max_pr_pointwise_reg_counterexample`

## Source correspondence & errata

* `MultitermL1_apostV18.tex` (`L574–600`):
  1. `L574` writes $+\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2 u$ (`a_k > 0`), which has the opposite
     sign from the subdiffusion elliptic operator (`elliptic_pos_sign_counterexample`);
     `ellipticOp` uses $-\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2 u$.
  2. `L581–588` omits boundedness of $\Omega$, joint continuity of $v$ on
     $\overline{\Omega} \times (0, T]$, and uniform initial/boundary control as $t \to 0^+$
     (`lem_max_pr_pointwise_reg_counterexample`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section WitnessesAndCounterexamples

private lemma hasFDerivAt_proj0_comp {g : ℝ → ℝ} {g' : ℝ}
    (x : EuclideanSpace ℝ (Fin 1)) (hg : HasDerivAt g g' (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (g' • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x :=
  hg.comp_hasFDerivAt x
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt

private lemma isBounded_Ioo_euclidean1 {a b : ℝ}
    {U : Opens (EuclideanSpace ℝ (Fin 1))}
    (hU : ∀ x, x ∈ U ↔ x 0 ∈ Ioo a b) :
    Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 1))) := by
  let R : ℝ := max |a| |b| + 1
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := R)).subset ?_
  intro x hx
  have hmem : x 0 ∈ Ioo a b := (hU x).mp hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have habs : |x 0| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, hmem.1, le_max_left |a| |b|],
     by linarith [le_abs_self b, hmem.2, le_max_right |a| |b|]⟩
  linarith

private lemma frontier_Ioo_euclidean1 {a b : ℝ} (hab : a < b)
    {U : Opens (EuclideanSpace ℝ (Fin 1))}
    (hU : ∀ x, x ∈ U ↔ x 0 ∈ Ioo a b)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ frontier (U : Set (EuclideanSpace ℝ (Fin 1)))) :
    x 0 = a ∨ x 0 = b := by
  have hcl_sub : closure (U : Set (EuclideanSpace ℝ (Fin 1))) ⊆ {y | y 0 ∈ Icc a b} := by
    refine closure_minimal ?_
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
    intro y hy
    exact Ioo_subset_Icc_self ((hU y).mp hy)
  have hx_cc : x 0 ∈ Icc a b := hcl_sub hx.1
  have hx_not : x 0 ∉ Ioo a b := by
    intro hmem
    have hmemU : x ∈ interior (U : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [U.isOpen.interior_eq]
      exact (hU x).mpr hmem
    exact hx.2 hmemU
  rcases hx_cc.1.eq_or_lt with rfl | hgt
  · exact Or.inl rfl
  · rcases hx_cc.2.eq_or_lt with hEq | hlt
    · exact Or.inr hEq
    · exact absurd ⟨hgt, hlt⟩ hx_not

private lemma exa4Domain_isBounded :
    Bornology.IsBounded (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))) :=
  isBounded_Ioo_euclidean1 mem_exa4Domain_iff

private lemma frontier_exa4Domain_mem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ frontier (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) :
    x 0 = 0 ∨ x 0 = Real.pi :=
  frontier_Ioo_euclidean1 Real.pi_pos mem_exa4Domain_iff hx

/-- **Joint non-vacuity witness for `the_Linf`**: on $\Omega = (0, \pi)$, $T = 1$,
$\alpha = (1, 1/2)$, $q = (1, 1)$, $\mathcal{L} u = -u'' + u$ ($\lambda = 1$), $u \equiv 0$,
$u_h(x, t) = t \sin x$, and $\mathcal{E}(t) = C t$, every hypothesis of `the_Linf` holds
jointly with $u_h(\pi/2, 1) - u(\pi/2, 1) \ne 0$. -/
theorem the_Linf_joint_witness :
    let d : ℕ := 1
    let T : ℝ := 1
    let Ω := exa4Domain
    let α : Fin 2 → ℝ := ![1, 1 / 2]
    let q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    let a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 1]
    let b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 0]
    let c : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    let lam : ℝ := 1
    let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ↦ 0
    let uh : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ t * Real.sin (x 0)
    let f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ↦ 0
    let C : ℝ := 1 + Real.Gamma 2 / Real.Gamma (3 / 2) + 2 + 1
    let EE : ℝ → ℝ := fun t ↦ C * t
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    StrictAnti α ∧ (∀ i, 0 < α i) ∧ α 0 ≤ 1 ∧ (∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t) ∧
    (∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) ∧ (∀ k, ∀ x ∈ Ω, 0 ≤ a k x) ∧ 0 ≤ lam ∧
    (∀ x ∈ Ω, lam ≤ c x) ∧
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
    (∀ x ∈ Ω, TimeContLipOn T (α 0) (u x)) ∧
    ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T) ∧
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x) ∧
    (∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x)) ∧
    ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T) ∧
    (∀ x ∈ Ω, uh x 0 = u x 0) ∧
    (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t) ∧
    (∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _)) ∧
    (∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤) ∧
    TimeContLipOn T (α 0) EE ∧ (∀ t ∈ Icc 0 T, 0 ≤ EE t) ∧
    (∀ t ∈ Ioc 0 T, (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        multitermCaputoDeriv α q EE t + lam * EE t) ∧
    ∃ x₀ ∈ Ω, uh x₀ 1 - u x₀ 1 ≠ 0 := by
  intro d T Ω α q a b c lam u uh f C EE
  have hα_anti : StrictAnti α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [α]
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t := fun i _ _ ↦ by fin_cases i <;> norm_num [q]
  have hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t := fun _ _ ↦ by
    simp [Fin.sum_univ_two, q]
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hid_half : ∀ t ∈ Ioc (0 : ℝ) 1, timeFracDeriv (1 / 2) (id : ℝ → ℝ) t =
      Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) := fun t ht ↦ by
    have hc : timeFracDeriv (1 / 2) (id : ℝ → ℝ) t =
        timeFracDeriv (1 / 2) (fun s : ℝ ↦ (max s 0) ^ (1 : ℝ)) t :=
      timeFracDeriv_congr ht.1 (by simp) (by simp [ht.1.le]) fun s hs ↦ by simp [hs.1.le]
    rw [hc, timeFracDeriv_max_rpow (by norm_num) (by norm_num) (by norm_num) ht.1]
    norm_num
  have hid_one : ∀ t ∈ Ioc (0 : ℝ) 1, timeFracDeriv 1 (id : ℝ → ℝ) t = 1 := fun t _ ↦ by
    rw [timeFracDeriv_one,
      (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)]
  have hell_uh : ∀ (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      ellipticOp a b c (fun y ↦ uh y t) x = 2 * t * Real.sin (x 0) := by
    intro x t
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hf1 : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun z ↦ uh z t)
        ((t * Real.cos (y 0)) • proj0) y := fun y ↦
      hasFDerivAt_proj0_comp y ((Real.hasDerivAt_sin (y 0)).const_mul t)
    have hf1_eq : fderiv ℝ (fun z ↦ uh z t) = fun y ↦ (t * Real.cos (y 0)) • proj0 := by
      ext y v; rw [(hf1 y).fderiv]
    have hf2 : HasFDerivAt (fun y ↦ (t * Real.cos (y 0)) • proj0)
        (((-t * Real.sin (x 0)) • proj0).smulRight proj0) x := by
      have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ t * Real.cos (y 0))
          ((-t * Real.sin (x 0)) • proj0) x :=
        hasFDerivAt_proj0_comp x
          (((Real.hasDerivAt_cos (x 0)).const_mul t).congr_deriv (by ring))
      exact hcos.smul_const proj0
    dsimp only [d]
    rw [ellipticOp_apply, Fin.sum_univ_one, Fin.sum_univ_one, hf1_eq, hf2.fderiv]
    simp only [a, b, c, uh, proj0, EuclideanSpace.single, Matrix.cons_val_zero,
      ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
      PiLp.single_eq_same, smul_eq_mul, mul_one, zero_mul, add_zero]
    ring
  have hres_eq : ∀ (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ}, t ∈ Ioc 0 1 →
      ellipticPdeResidual α q a b c uh f x t =
        (1 + Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) + 2 * t) * Real.sin (x 0) := by
    intro x t ht
    have huh_eq : uh x = Real.sin (x 0) • (id : ℝ → ℝ) := by
      ext s; simp [uh, smul_eq_mul, mul_comm]
    rw [ellipticPdeResidual_apply, multitermCaputoDeriv_apply, Fin.sum_univ_two, huh_eq,
      timeFracDeriv_smul, timeFracDeriv_smul]
    simp only [α, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, one_mul, hid_one t ht, hid_half t ht, hell_uh, f]
    ring
  have hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _) := fun t ht ↦ by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 + Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) + 2 * t) * Real.sin (x 0)) :=
      continuous_const.mul (Real.continuous_sin.comp (PiLp.continuous_apply 2 _ 0))
    exact hc.continuousOn.congr fun x _ ↦ hres_eq x ht
  have hres_bd : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, |ellipticPdeResidual α q a b c uh f x t| ≤ C :=
    fun t ht x _ ↦ by
      rw [hres_eq x ht, abs_mul]
      have hG2 : 0 ≤ Real.Gamma 2 := (Real.Gamma_pos_of_pos zero_lt_two).le
      have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      have ht0 : 0 ≤ t := ht.1.le
      have hpos : 0 ≤ 1 + Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) + 2 * t := by
        positivity
      have ht_sqrt : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by norm_num)
      have h1 : 1 + Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) + 2 * t ≤ C := by
        have hm : Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) ≤
            Real.Gamma 2 / Real.Gamma (3 / 2) :=
          mul_le_of_le_one_right (div_nonneg hG2 hG32.le) ht_sqrt
        dsimp only [C]; linarith [ht.2]
      rw [abs_of_nonneg hpos]
      calc (1 + Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) + 2 * t) * |Real.sin (x 0)|
          ≤ (1 + Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) + 2 * t) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hpos
        _ ≤ C := by linarith
  have hC_nn : 0 ≤ C := by
    have hG2 : 0 ≤ Real.Gamma 2 := (Real.Gamma_pos_of_pos zero_lt_two).le
    have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    dsimp only [C]; positivity
  refine ⟨exa4Domain_isBounded, hα_anti, hα_pos, by norm_num [α], hq_nn, hq_sum,
    fun k _ _ ↦ by fin_cases k; simp [a], by norm_num [lam], fun _ _ ↦ by simp [c, lam],
    fun _ _ _ _ ↦ contDiffAt_const, fun _ _ ↦ timeContLipOn_const 1 (α 0) 0,
    continuousOn_const,
    fun t _ x _ ↦ ((contDiff_const.mul (Real.contDiff_sin.comp hcoord)).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt,
    fun x _ ↦ timeContLipOn_of_continuousOn_of_contDiffOn
      (continuousOn_id.mul continuousOn_const) ((contDiff_id.mul contDiff_const).contDiffOn),
    (continuous_snd.mul (Real.continuous_sin.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst))).continuousOn,
    fun x _ ↦ by simp [u, uh],
    fun x hx t _ ↦ by
      rcases frontier_exa4Domain_mem hx with hx0 | hxpi
      · simp [uh, u, hx0]
      · simp [uh, u, hxpi],
    fun x _ t _ ↦ by simp [u, ellipticOp_apply, f],
    hres_cont,
    fun t ht ↦ eLpNorm_top_ne_top_of_forall
      ((hres_cont t ht).aestronglyMeasurable Ω.isOpen.measurableSet) (hres_bd t ht),
    timeContLipOn_of_continuousOn_of_contDiffOn (continuousOn_const.mul continuousOn_id)
      ((contDiff_const.mul contDiff_id).contDiffOn),
    fun t ht ↦ mul_nonneg hC_nn ht.1,
    fun t ht ↦ ?_,
    ⟨EuclideanSpace.single 0 (Real.pi / 2), ?_, ?_⟩⟩
  · have hleft := eLpNorm_top_toReal_le_of_forall
      ((hres_cont t ht).aestronglyMeasurable Ω.isOpen.measurableSet) hC_nn (hres_bd t ht)
    have hEE_eq : EE = C • (id : ℝ → ℝ) := by ext s; simp [EE]
    have hright : C ≤ multitermCaputoDeriv α q EE t + lam * EE t := by
      rw [multitermCaputoDeriv_apply, Fin.sum_univ_two, hEE_eq, timeFracDeriv_smul,
        timeFracDeriv_smul]
      simp only [α, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, one_mul, hid_one t ht, hid_half t ht, lam, Pi.smul_apply, id_eq]
      have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      have h1 : 0 ≤ C * (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) :=
        mul_nonneg hC_nn (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos zero_lt_two).le hG32.le)
          (Real.rpow_nonneg ht.1.le _))
      have h2 : 0 ≤ C * t := mul_nonneg hC_nn ht.1.le
      linarith
    exact hleft.trans hright
  · exact (mem_exa4Domain_iff _).mpr
      (by simp [EuclideanSpace.single, half_pos Real.pi_pos, half_lt_self Real.pi_pos])
  · simp [uh, u, EuclideanSpace.single]

/-- **Counterexample to the printed Section 4 elliptic sign (`MultitermL1_apostV18.tex:574`)**:
when $+\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2$ is used instead of $-\sum_{k=1}^d a_k(x)\,
\partial_{x_k}^2$, the smooth function $v(x, t) = (x - \pi/2)^2 - t$ on $\Omega = (0, \pi)$,
$T = 1$ with $\alpha_1 = 1$, $q_1 = 1$, $a_1 = 1$, $b_1 = 0$, $c = 1 \ge \lambda = 1$ satisfies
$(D_t^{\bar\alpha} + \mathcal{L}_{\mathrm{pos}}) v \ge 0$ on $\Omega \times (0, 1]$, $v(\cdot, 0)
\ge 0$ on $\Omega$, and $v \ge 0$ on $\partial\Omega \times [0, 1]$, yet
$v(\pi/2, 1) = -1 < 0$. -/
theorem elliptic_pos_sign_counterexample :
    let d : ℕ := 1
    let T : ℝ := 1
    let Ω := exa4Domain
    let α : Fin 1 → ℝ := ![1]
    let q : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
    let a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 1]
    let b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 0]
    let c : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    let lam : ℝ := 1
    let v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ (x 0 - Real.pi / 2) ^ 2 - t
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    StrictAnti α ∧ (∀ i, 0 < α i) ∧ α 0 ≤ 1 ∧ (∀ i, ContinuousOn (q i) (Icc 0 T)) ∧
    (∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) ∧ (∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) ∧
    (∀ k, ContinuousOn (a k) (closure Ω)) ∧ (∀ k, ∀ x ∈ closure Ω, 0 < a k x) ∧
    (∀ k, ContinuousOn (b k) (closure Ω)) ∧ ContinuousOn c (closure Ω) ∧
    0 ≤ lam ∧ (∀ x ∈ closure Ω, lam ≤ c x) ∧
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x) ∧
    (∀ x ∈ Ω, TimeContLipOn T (α 0) (v x)) ∧
    ContinuousOn (Function.uncurry v) (closure (Ω : Set _) ×ˢ Icc 0 T) ∧
    (∀ x ∈ Ω, 0 ≤ v x 0) ∧
    (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, 0 ≤ v x t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, 0 ≤ multitermCaputoDeriv α q (v x) t +
      (∑ k : Fin d, a k x * fderiv ℝ (fderiv ℝ (fun y ↦ v y t)) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
        ∑ k : Fin d, b k x * fderiv ℝ (fun y ↦ v y t) x (EuclideanSpace.single k 1) +
        c x * v x t)) ∧
    ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioc 0 T, v x₀ t₀ < 0 := by
  intro d T Ω α q a b c lam v
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hv_space : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ v y t) := fun t ↦
    ((hcoord.sub contDiff_const).pow 2).sub contDiff_const
  have hpi2 : (1 : ℝ) < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  refine ⟨exa4Domain_isBounded, fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
    fun i ↦ by fin_cases i; norm_num [α], by norm_num [α],
    fun i ↦ by fin_cases i; exact continuousOn_const,
    fun i _ _ ↦ by fin_cases i; norm_num [q],
    fun _ _ ↦ by simp [q],
    fun k ↦ by fin_cases k; exact continuousOn_const,
    fun k _ _ ↦ by fin_cases k; norm_num [a],
    fun k ↦ by fin_cases k; exact continuousOn_const,
    continuousOn_const, by norm_num [lam], fun _ _ ↦ by norm_num [c, lam],
    fun t _ x _ ↦ ((hv_space t).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt,
    fun x _ ↦ timeContLipOn_of_continuousOn_of_contDiffOn
      (continuousOn_const.sub continuousOn_id) ((contDiff_const.sub contDiff_id).contDiffOn),
    (((PiLp.continuous_apply 2 _ 0).comp continuous_fst |>.sub continuous_const).pow 2 |>.sub
      continuous_snd).continuousOn,
    fun x _ ↦ by dsimp only [v]; rw [sub_zero]; exact sq_nonneg _,
    fun x hx t ht ↦ ?_,
    fun x _ t ht ↦ ?_,
    ⟨EuclideanSpace.single 0 (Real.pi / 2), ?_, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  · dsimp only [v]
    rcases frontier_exa4Domain_mem hx with hx0 | hxpi
    · rw [hx0, zero_sub, neg_sq]; linarith [ht.2]
    · rw [hxpi, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]; linarith [ht.2]
  · let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hf1 : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun z ↦ v z t)
        ((2 * (y 0 - Real.pi / 2)) • proj0) y := fun y ↦
      hasFDerivAt_proj0_comp y
        (((((hasDerivAt_id' (y 0)).sub_const (Real.pi / 2)).pow 2).sub_const t).congr_deriv
          (by ring))
    have hf1_eq : fderiv ℝ (fun z ↦ v z t) = fun y ↦ (2 * (y 0 - Real.pi / 2)) • proj0 := by
      ext y w; rw [(hf1 y).fderiv]
    have hf2 : HasFDerivAt (fun y ↦ (2 * (y 0 - Real.pi / 2)) • proj0)
        (((2 : ℝ) • proj0).smulRight proj0) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * (y 0 - Real.pi / 2))
          ((2 : ℝ) • proj0) x :=
        hasFDerivAt_proj0_comp x
          ((((hasDerivAt_id' (x 0)).sub_const (Real.pi / 2)).const_mul 2).congr_deriv (by ring))
      exact hlin.smul_const proj0
    have hd_time : timeFracDeriv 1 (v x) t = -1 := by
      rw [timeFracDeriv_one]
      have hd : HasDerivAt (v x) (-1) t :=
        ((hasDerivAt_id' t).const_sub ((x 0 - Real.pi / 2) ^ 2)).congr_deriv (by ring)
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)
    dsimp only [d]
    rw [multitermCaputoDeriv_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      hf1_eq, hf2.fderiv]
    simp only [α, q, Matrix.cons_val_zero, smul_eq_mul, one_mul, hd_time,
      a, b, c, proj0, EuclideanSpace.single, ContinuousLinearMap.smulRight_apply, smul_apply,
      EuclideanSpace.coe_proj, PiLp.single_eq_same, mul_one, zero_mul, v]
    linarith [sq_nonneg (x 0 - Real.pi / 2), ht.2]
  · exact (mem_exa4Domain_iff _).mpr
      (by simp [EuclideanSpace.single, half_pos Real.pi_pos, half_lt_self Real.pi_pos])
  · simp [v, EuclideanSpace.single]

/-- **Counterexample showing Section 4 `lem_max_pr` (`MultitermL1_apostV18.tex:581–588`) needs
joint continuity / uniform $t \to 0^+$ control on $\overline{\Omega}$**:
on $\Omega = (0, 1) \subset \mathbb{R}^1$ and $T = 1$, with $\alpha_1 = 1$, $q_1 = 1$, $a_1 = 1$,
$b_1 = 0$, $c = 0$, $\lambda = 0$, the heat-kernel derivative
$$v(x, t) = \begin{cases} 16 & t \le 0, \\ 16 - x t^{-3/2} e^{-x^2 / (4 t)} & t > 0 \end{cases}$$
satisfies $(D_t^1 - \partial_x^2) v = 0$ on $\Omega \times (0, 1]$, $v(\cdot, t) \in
C^\infty(\Omega)$ for every $t \in (0, 1]$, $v(x, \cdot) \in C^0([0, 1]) \cap C^\infty((0, 1])$
(hence `TimeContLipOn 1 1 (v x)` and $\lim_{t \to 0^+} v(x, t) = 16 \ge 0$) for every
$x \in \Omega$, $v(x, 0) = 16 \ge 0$ on $\Omega$, and $v(x, t) \ge 0$ on $\partial\Omega \times
[0, 1]$, yet $v(1/4, 1/64) = 16 - 128 e^{-1} < 0$. -/
theorem lem_max_pr_pointwise_reg_counterexample :
    let d : ℕ := 1
    let T : ℝ := 1
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨{x | x 0 ∈ Ioo 0 1}, isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩
    let α : Fin 1 → ℝ := ![1]
    let q : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
    let a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 1]
    let b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 0]
    let c : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    let lam : ℝ := 0
    let v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦
      if t ≤ 0 then 16 else 16 - (x 0 / t ^ (3 / 2 : ℝ)) * Real.exp (-(x 0) ^ 2 / (4 * t))
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    StrictAnti α ∧ (∀ i, 0 < α i) ∧ α 0 ≤ 1 ∧ (∀ i, ContinuousOn (q i) (Icc 0 T)) ∧
    (∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) ∧ (∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) ∧
    (∀ k, ContinuousOn (a k) (closure Ω)) ∧ (∀ k, ∀ x ∈ closure Ω, 0 < a k x) ∧
    (∀ k, ContinuousOn (b k) (closure Ω)) ∧ ContinuousOn c (closure Ω) ∧
    0 ≤ lam ∧ (∀ x ∈ closure Ω, lam ≤ c x) ∧
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x) ∧
    (∀ x ∈ Ω, TimeContLipOn T (α 0) (v x) ∧ Tendsto (v x) (𝓝[>] 0) (𝓝 16)) ∧
    (∀ x ∈ Ω, 0 ≤ v x 0) ∧
    (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, 0 ≤ v x t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      0 ≤ multitermCaputoDeriv α q (v x) t + ellipticOp a b c (fun y ↦ v y t) x) ∧
    ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioc 0 T, v x₀ t₀ < 0 := by
  intro d T Ω α q a b c lam v
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isBounded_Ioo_euclidean1 (fun _ ↦ Iff.rfl)
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have htend : ∀ {r : ℝ}, 0 < r → Tendsto
      (fun t : ℝ ↦ (r / t ^ (3 / 2 : ℝ)) * Real.exp (-r ^ 2 / (4 * t))) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have hbd : ∀ t ∈ Ioi (0 : ℝ),
        ‖(r / t ^ (3 / 2 : ℝ)) * Real.exp (-r ^ 2 / (4 * t))‖ ≤ (32 / r ^ 3) * t ^ (1 / 2 : ℝ) := by
      intro t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      let u : ℝ := r ^ 2 / (4 * t)
      have hu_pos : 0 < u := by positivity
      have hexp : u ^ 2 / 2 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith [hu_pos]
      have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
        rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hu_pos)]
        calc (Real.exp u)⁻¹ * u ^ 2 = (Real.exp u)⁻¹ * (2 * (u ^ 2 / 2)) := by ring
          _ ≤ (Real.exp u)⁻¹ * (2 * Real.exp u) := by gcongr
          _ = 2 := by field_simp [(Real.exp_pos u).ne']
      have hnonneg : 0 ≤ (r / t ^ (3 / 2 : ℝ)) * Real.exp (-r ^ 2 / (4 * t)) :=
        mul_nonneg (div_nonneg hr.le (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg,
        show -r ^ 2 / (4 * t) = -u by dsimp only [u]; ring]
      have hrpow : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring]
      have ht2 : t ^ 2 / t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
        have h1 : t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
        have h2 : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
        rw [hrpow, sq]
        calc t * t / (t * t ^ (1 / 2 : ℝ)) = t / t ^ (1 / 2 : ℝ) := by field_simp [ht_pos.ne']
          _ = (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) / t ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add ht_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one]
          _ = t ^ (1 / 2 : ℝ) := by field_simp [h2]
      calc (r / t ^ (3 / 2 : ℝ)) * Real.exp (-u)
          ≤ (r / t ^ (3 / 2 : ℝ)) * (2 / u ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_neg (div_nonneg hr.le (Real.rpow_nonneg ht_pos.le _))
        _ = (32 / r ^ 3) * (t ^ 2 / t ^ (3 / 2 : ℝ)) := by
            dsimp only [u]; field_simp [hr.ne', ht_pos.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
            ring
        _ = (32 / r ^ 3) * t ^ (1 / 2 : ℝ) := by rw [ht2]
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (32 / r ^ 3) * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (32 / r ^ 3)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim_rhs (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ hbd _ ht))
  have hv_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (v x) ∧ Tendsto (v x) (𝓝[>] 0) (𝓝 16) := by
    intro x hx
    have hx_pos : 0 < x 0 := hx.1
    have hlim : Tendsto (v x) (𝓝[>] 0) (𝓝 16) := by
      have h16 : Tendsto (fun t : ℝ ↦ 16 - (x 0 / t ^ (3 / 2 : ℝ)) *
          Real.exp (-(x 0) ^ 2 / (4 * t))) (𝓝[>] 0) (𝓝 (16 - 0)) :=
        tendsto_const_nhds.sub (htend hx_pos)
      rw [sub_zero] at h16
      exact h16.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simp [v, not_le.mpr (mem_Ioi.mp ht)])
    have hcd_ioc : ContDiffOn ℝ 1 (v x) (Ioc 0 T) := by
      have hpow : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) (Ioc 0 T) := fun t ht ↦
        (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt
      have hexp : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.exp (-(x 0) ^ 2 / (4 * t))) (Ioc 0 T) :=
        ContDiffOn.exp (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
          fun t ht ↦ by linarith [ht.1])
      have hsm : ContDiffOn ℝ 1 (fun t : ℝ ↦
          16 - (x 0 / t ^ (3 / 2 : ℝ)) * Real.exp (-(x 0) ^ 2 / (4 * t))) (Ioc 0 T) :=
        contDiffOn_const.sub ((contDiffOn_const.div hpow fun t ht ↦
          (Real.rpow_pos_of_pos ht.1 _).ne').mul hexp)
      exact hsm.congr fun t ht ↦ by simp [v, not_le.mpr ht.1]
    have hcont : ContinuousOn (v x) (Icc 0 T) := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [show Icc (0 : ℝ) 1 = insert 0 (Ioc (0 : ℝ) 1) from (insert_left_Ioc zero_le_one).symm,
          continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
        simpa [v] using hlim
      · exact (hcd_ioc.continuousOn t ⟨ht0, ht.2⟩).mono_of_mem_nhdsWithin (mem_of_superset
          (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)) self_mem_nhdsWithin)
          fun _ hs ↦ ⟨hs.1, hs.2.2⟩)
    exact ⟨timeContLipOn_of_continuousOn_of_contDiffOn hcont hcd_ioc, hlim⟩
  refine ⟨hΩ_bdd, fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
    fun i ↦ by fin_cases i; norm_num [α], by norm_num [α],
    fun i ↦ by fin_cases i; exact continuousOn_const,
    fun i _ _ ↦ by fin_cases i; norm_num [q],
    fun _ _ ↦ by simp [q],
    fun k ↦ by fin_cases k; exact continuousOn_const,
    fun k _ _ ↦ by fin_cases k; norm_num [a],
    fun k ↦ by fin_cases k; exact continuousOn_const,
    continuousOn_const, by norm_num [lam], fun _ _ ↦ by norm_num [c, lam],
    fun t ht x _ ↦ ?_,
    hv_time,
    fun x _ ↦ by simp [v],
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    ⟨EuclideanSpace.single 0 (1 / 4), ?_, 1 / 64, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · have ht_pos : 0 < t := ht.1
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 1) ↦
        16 - (y 0 / t ^ (3 / 2 : ℝ)) * Real.exp (-(y 0) ^ 2 / (4 * t))) :=
      contDiff_const.sub ((hcoord.div_const _).mul
        (((hcoord.pow 2).neg.div_const (4 * t)).exp))
    have hcd2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦
        16 - (y 0 / t ^ (3 / 2 : ℝ)) * Real.exp (-(y 0) ^ 2 / (4 * t))) x :=
      (hsm.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
    refine hcd2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [v, not_le.mpr ht_pos]
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [v]
    · have hfr : x 0 = 0 ∨ x 0 = 1 := frontier_Ioo_euclidean1 zero_lt_one (fun _ ↦ Iff.rfl) hx
      rcases hfr with hx0 | hx1
      · simp [v, not_le.mpr ht_pos, hx0]
      · dsimp only [v]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr h ht_pos)), hx1, sub_nonneg]
        let y : ℝ := 1 / (4 * t)
        let s : ℝ := Real.sqrt y
        have hy_pos : 0 < y := by positivity
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
        have hy_eq : y = s ^ 2 := (Real.sq_sqrt hy_pos.le).symm
        have hpoly : s ^ 3 < 1 + y + y ^ 2 / 2 := by
          rw [hy_eq]
          nlinarith [sq_nonneg (s * (s - 1)), sq_nonneg s]
        have hexp : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
          have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 3
          simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial] using hsum
        have ht_inv : (1 : ℝ) / t ^ (3 / 2 : ℝ) = 8 * s ^ 3 := by
          have h4 : (4 * y) ^ (3 / 2 : ℝ) = 8 * s ^ 3 := by
            have h4eq : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            have hy3 : y ^ (3 / 2 : ℝ) = s ^ 3 := by
              rw [hy_eq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
              norm_num
            rw [Real.mul_rpow (by norm_num) hy_pos.le, h4eq, hy3]
          calc (1 : ℝ) / t ^ (3 / 2 : ℝ) = t⁻¹ ^ (3 / 2 : ℝ) := by
                rw [one_div, Real.inv_rpow ht_pos.le]
            _ = (4 * y) ^ (3 / 2 : ℝ) := by rw [show t⁻¹ = 4 * y by dsimp only [y]; ring]
            _ = 8 * s ^ 3 := h4
        have hmul : (8 * s ^ 3) * Real.exp (-y) < 8 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos y)]
          have hlt : s ^ 3 < Real.exp y := hpoly.trans_le hexp
          linarith
        rw [show -(1 : ℝ) ^ 2 / (4 * t) = -y by dsimp only [y]; ring, ht_inv]
        linarith
  · have ht_pos : 0 < t := ht.1
    let r : ℝ := x 0
    have htime : timeFracDeriv 1 (v x) t =
        -(r * t ^ (-(3 / 2 : ℝ)) * (-(3 / 2) * t⁻¹ + r ^ 2 / (4 * t ^ 2)) *
          Real.exp (-r ^ 2 / (4 * t))) := by
      rw [timeFracDeriv_one]
      let g : ℝ → ℝ := fun s ↦ 16 - (r * s ^ (-(3 / 2 : ℝ))) * Real.exp (-r ^ 2 / (4 * s))
      have heq : v x =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [v, g, r, not_le.mpr (mem_Ioi.mp hs), div_eq_mul_inv, Real.rpow_neg (mem_Ioi.mp hs).le]
      have hd_pow : HasDerivAt (fun s : ℝ ↦ r * s ^ (-(3 / 2 : ℝ)))
          (r * (-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul r
      have hd_arg : HasDerivAt (fun s : ℝ ↦ -r ^ 2 / (4 * s)) (r ^ 2 / (4 * t ^ 2)) t := by
        have hd_inv : HasDerivAt (fun s : ℝ ↦ (-r ^ 2 / 4) * s⁻¹)
            ((-r ^ 2 / 4) * (-t ^ 2)⁻¹) t :=
          ((hasDerivAt_inv ht_pos.ne').const_mul (-r ^ 2 / 4)).congr_deriv
            (by field_simp [ht_pos.ne'])
        exact (hd_inv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv
          (by field_simp [ht_pos.ne'])
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r ^ 2 / (4 * s)))
          (Real.exp (-r ^ 2 / (4 * t)) * (r ^ 2 / (4 * t ^ 2))) t := hd_arg.exp
      have hd_g : HasDerivAt g (-(r * (-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1)) *
          Real.exp (-r ^ 2 / (4 * t)) +
          r * t ^ (-(3 / 2 : ℝ)) * (Real.exp (-r ^ 2 / (4 * t)) * (r ^ 2 / (4 * t ^ 2))))) t :=
        (hd_pow.mul hd_exp).const_sub 16
      have hpow_m1 : t ^ (-(3 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ := by
        rw [Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]
      rw [(hd_g.congr_of_eventuallyEq heq).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t),
        hpow_m1]
      ring
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hf1 : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun z ↦ v z t)
        ((-t ^ (-(3 / 2 : ℝ)) * (1 - (y 0) ^ 2 / (2 * t)) *
          Real.exp (-(y 0) ^ 2 / (4 * t))) • proj0) y := fun y ↦ by
      let ψ : ℝ → ℝ := fun z ↦ 16 - (z * t ^ (-(3 / 2 : ℝ))) * Real.exp (-z ^ 2 / (4 * t))
      have hd_exp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / (4 * t)))
          (Real.exp (-(y 0) ^ 2 / (4 * t)) * (-y 0 / (2 * t))) (y 0) := by
        have hd_arg : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (4 * t)) (-y 0 / (2 * t)) (y 0) := by
          have h1 := (((hasDerivAt_id' (y 0)).pow 2).neg).div_const (4 * t)
          refine h1.congr_deriv ?_
          field_simp [ht_pos.ne']; ring
        exact hd_arg.exp
      have hd_ψ : HasDerivAt ψ (-t ^ (-(3 / 2 : ℝ)) * (1 - (y 0) ^ 2 / (2 * t)) *
          Real.exp (-(y 0) ^ 2 / (4 * t))) (y 0) := by
        have hmul := ((hasDerivAt_id' (y 0)).mul_const (t ^ (-(3 / 2 : ℝ)))).mul hd_exp
        refine (hmul.const_sub 16).congr_deriv ?_
        ring
      have hψ_eq : (fun z ↦ v z t) = fun z ↦ ψ (z 0) := by
        ext z; simp [v, ψ, not_le.mpr ht_pos, div_eq_mul_inv, Real.rpow_neg ht_pos.le]
      rw [hψ_eq]
      exact hasFDerivAt_proj0_comp y hd_ψ
    have hf1_eq : fderiv ℝ (fun z ↦ v z t) = fun y ↦
        (-t ^ (-(3 / 2 : ℝ)) * (1 - (y 0) ^ 2 / (2 * t)) *
          Real.exp (-(y 0) ^ 2 / (4 * t))) • proj0 := by
      ext y w; rw [(hf1 y).fderiv]
    have hf2 : HasFDerivAt (fun y ↦ (-t ^ (-(3 / 2 : ℝ)) * (1 - (y 0) ^ 2 / (2 * t)) *
        Real.exp (-(y 0) ^ 2 / (4 * t))) • proj0)
        (((-r * t ^ (-(3 / 2 : ℝ)) * (-(3 / 2) * t⁻¹ + r ^ 2 / (4 * t ^ 2)) *
          Real.exp (-r ^ 2 / (4 * t))) • proj0).smulRight proj0) x := by
      let φ : ℝ → ℝ := fun z ↦ -t ^ (-(3 / 2 : ℝ)) * (1 - z ^ 2 / (2 * t)) *
        Real.exp (-z ^ 2 / (4 * t))
      have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2 / (2 * t)) (-r / t) r := by
        have h1 := (((hasDerivAt_id' r).pow 2).div_const (2 * t)).const_sub 1
        refine h1.congr_deriv ?_
        field_simp [ht_pos.ne']; ring
      have hd2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / (4 * t)))
          (Real.exp (-r ^ 2 / (4 * t)) * (-r / (2 * t))) r := by
        have h1 := (((hasDerivAt_id' r).pow 2).neg).div_const (4 * t)
        refine (h1.congr_deriv ?_).exp
        field_simp [ht_pos.ne']; ring
      have hd_φ : HasDerivAt φ
          (-r * t ^ (-(3 / 2 : ℝ)) * (-(3 / 2) * t⁻¹ + r ^ 2 / (4 * t ^ 2)) *
            Real.exp (-r ^ 2 / (4 * t))) r := by
        refine ((hd1.const_mul (-t ^ (-(3 / 2 : ℝ)))).mul hd2).congr_deriv ?_
        field_simp [ht_pos.ne']; ring
      exact (hasFDerivAt_proj0_comp x hd_φ).smul_const proj0
    dsimp only [d]
    rw [multitermCaputoDeriv_apply, Fin.sum_univ_one, ellipticOp_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, hf1_eq, hf2.fderiv]
    simp only [α, q, a, b, c, Matrix.cons_val_zero, smul_eq_mul, one_mul, htime, proj0,
      EuclideanSpace.single, ContinuousLinearMap.smulRight_apply, smul_apply,
      EuclideanSpace.coe_proj, PiLp.single_eq_same, mul_one, zero_mul, add_zero]
    linarith
  · change (EuclideanSpace.single 0 (1 / 4) : EuclideanSpace ℝ (Fin 1)) 0 ∈ Ioo 0 1
    simp [EuclideanSpace.single, PiLp.single_eq_same]; norm_num
  · dsimp only [v]
    rw [ite_eq_right_iff.mpr (by norm_num)]
    simp only [EuclideanSpace.single, PiLp.single_eq_same]
    have h64 : ((1 / 64 : ℝ) ^ (3 / 2 : ℝ)) = 1 / 512 := by
      rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 8) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      norm_num
    have hexp1 : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    rw [h64, show -(1 / 4 : ℝ) ^ 2 / (4 * (1 / 64)) = -1 by norm_num]
    linarith

end WitnessesAndCounterexamples

end Papers.arxiv_2202_13357
