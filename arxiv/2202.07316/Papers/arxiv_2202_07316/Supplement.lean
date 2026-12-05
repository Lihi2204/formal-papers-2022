module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_07316.BasicProperties
public import Papers.arxiv_2202_07316.Decomposable
public import Papers.arxiv_2202_07316.Defs
public import Papers.arxiv_2202_07316.OptimalityConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Basic

/-!
# Supplementary Remarks, Subproblem Equivalence, and Joint Convergence Witnesses

Formalization of remaining remarks, equivalence identities, Example 3.2 KKT optimality, and a
concrete non-degenerate infinite-trajectory joint non-vacuity witness for Theorem 4.5 from
*Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization*
(`arXiv:2202.07316`):
- **Section 2 Remark (`main.tex` line 262)**: discontinuity of `ex2_7_f` at `0` for `λ ≠ 0`, so
  `ex2_7_f` is neither upper-$C^k$ (`not_isUpperCkOn_ex2_7_f_zero`) nor lower-$C^k$ near `0` and
  admits no first-order model on any set containing `0` when `λ > 0`
  (`not_isFirstOrderModelOn_ex2_7_f_zero`), even though `ex2_7_f` is a weak uniform CN function
  (`isWeakUniformCNOn_ex2_7_f`);
- **Section 3 Remarks (`main.tex` lines 481, 529, 550, 568, 683)**:
  - translation identity `(· - z*) '' T₁(z*) = T(z*)` (`image_sub_shiftedTangentCone`);
  - global optimality sufficiency for `(WCNPP)`, `(UCNP)`, and `(LCNP)` over
    `T₁(x*, y*) ∩ X(g)`;
  - Example 3.2 `(WCNP)` KKT feasibility and optimality at `(0, 0, 0, 1, 0, 1)` for `λ ≥ 1`,
    contrasted with `(LCNP)` non-existence and KKT failure (`example3_2_wcnp_kkt_and_no_lcnp`);
- **Section 4 Subproblem Attainment & Theorem 4.5 Joint Non-Vacuity (`main.tex` lines 856–857,
  968–981)**:
  - if `(x*, y*) ∈ X(f)` minimizes `(CNP)` for a decomposable CN form, then every block
    projection `(x_j*, y_j*)` minimizes `(CNP)_j`;
  - concrete 2-block strongly/uniformly convex decomposable CN program `witnessTwoBlockProg` with
    explicit closed-form infinite `IsAlg1Trajectory` (`witnessTwoBlockZSeq`,
    `witnessTwoBlockAlphaSeq`, `witnessTwoBlockSigmaSeq`), verifying jointly all hypotheses of
    `theorem4_5_part2a`, `theorem4_5_part2b`, `theorem4_5_part2c_licq`, and
    `theorem4_5_part2c_nonneg`.

## Main declarations

* `Papers.arxiv_2202_07316.not_continuousAt_ex2_7_f_zero`,
  `Papers.arxiv_2202_07316.not_isUpperCkOn_ex2_7_f_zero`,
  `Papers.arxiv_2202_07316.not_isFirstOrderModelOn_ex2_7_f_zero`:
  Section 2 Remark (`main.tex:262`).
* `Papers.arxiv_2202_07316.image_sub_shiftedTangentCone`: `T₁(z*) - z* = T(z*)`.
* `Papers.arxiv_2202_07316.globalOpt_of_isMinOn_wcnp1_inter`,
  `Papers.arxiv_2202_07316.globalOpt_of_isMinOn_ucnp1_inter`,
  `Papers.arxiv_2202_07316.globalOpt_of_isMinOn_lcnp1_inter`: Section 3 subproblems on
  `T₁(z*) ∩ X(g)`.
* `Papers.arxiv_2202_07316.example3_2_wcnp_kkt_and_no_lcnp`: Example 3.2 `(WCNP)` KKT check.
* `Papers.arxiv_2202_07316.blockSubproblem_isMinOn_of_isGlobalOptCNP`: `(CNP)_j` attainment.
* `Papers.arxiv_2202_07316.theorem4_5_joint_witness`: joint non-vacuity witness for
  `theorem4_5_part2a`, `theorem4_5_part2b`, `theorem4_5_part2c_licq`, and
  `theorem4_5_part2c_nonneg`.

## Source correspondence

- `main.tex`, lines 262, 481, 528–572, 680–684, 850–857, and
  968–981.
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Discontinuity and Non-Upper-$C^k$ / Non-First-Order-Model of `ex2_7_f` -/

section Ex27Discontinuity

private lemma tendsto_ex2_7_seq :
    Tendsto (fun n : ℕ ↦ (WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0] :
      EuclideanSpace ℝ (Fin 2))) atTop (𝓝 0) := by
  have hpi : Tendsto (fun n : ℕ ↦ ![1 / ((n : ℝ) + 1), (0 : ℝ)]) atTop
      (𝓝 (0 : EuclideanSpace ℝ (Fin 2)).ofLp) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    · simp
  have ht := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi
  have h0 : WithLp.toLp 2 (0 : EuclideanSpace ℝ (Fin 2)).ofLp = (0 : EuclideanSpace ℝ (Fin 2)) :=
    rfl
  simpa [Function.comp_def, h0] using ht

private lemma ex2_7_f_seq_val (lam : ℝ) (n : ℕ) :
    ex2_7_f lam (WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]) =
      (1 / ((n : ℝ) + 1) - 1) ^ 2 + lam := by
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hl0 : (l0Norm (WithLp.toLp 2 ![1 / ((n : ℝ) + 1), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) :
      ℝ) = 1 := by
    rw [l0Norm_def, Fin.sum_univ_two]
    simp [hpos]
  rw [ex2_7_f_def, hl0]
  change (1 / ((n : ℝ) + 1) + 0 - 1) ^ 2 + lam * 1 = _
  ring

private lemma ex2_7_f_zero_val (lam : ℝ) : ex2_7_f lam 0 = 1 := by
  have hl0 : (l0Norm (0 : EuclideanSpace ℝ (Fin 2)) : ℝ) = 0 := by
    rw [l0Norm_def, Fin.sum_univ_two]; simp
  rw [ex2_7_f_def, hl0]
  change ((0 : ℝ) + 0 - 1) ^ 2 + lam * 0 = 1
  norm_num

/-- **Section 2 Remark (`main.tex` line 262, discontinuity)**: for `λ ≠ 0`, `ex2_7_f lam` is not
continuous at `0` (hence not locally Lipschitz at `0`), whereas `ex2_7_f lam` is weak uniform CN
when `0 < λ` (`isWeakUniformCNOn_ex2_7_f`). -/
theorem not_continuousAt_ex2_7_f_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ ContinuousAt (ex2_7_f lam) 0 := by
  intro hcont
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]
  have ht1 : Tendsto (fun n ↦ ex2_7_f lam (xSeq n)) atTop (𝓝 (ex2_7_f lam 0)) :=
    hcont.tendsto.comp tendsto_ex2_7_seq
  rw [ex2_7_f_zero_val] at ht1
  have hlim_seq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) - 1) ^ 2 + lam) atTop (𝓝 (1 + lam)) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((ht0.sub_const 1).pow 2).add_const lam
  have ht2 : Tendsto (fun n ↦ ex2_7_f lam (xSeq n)) atTop (𝓝 (1 + lam)) := by
    simpa only [xSeq, ex2_7_f_seq_val] using hlim_seq
  exact hlam (by linarith [tendsto_nhds_unique ht1 ht2])

/-- **Section 2 Remark (`main.tex` line 262, no upper-$C^k$ representation)**: for `λ > 0` and any
open set `U` containing `0`, `ex2_7_f lam` is not upper-$C^k$ on `U` (`IsUpperCkOn.{0, v}`). -/
theorem not_isUpperCkOn_ex2_7_f_zero.{v} {lam : ℝ} (hlam : 0 < lam)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U) (k : ℕ) :
    ¬ IsUpperCkOn.{0, v} U k (ex2_7_f lam) := by
  rw [isUpperCkOn_def, isLowerCkOn_def]
  rintro ⟨_, hloc⟩
  obtain ⟨δ, hδ, S, _, _, _, F, hF_cont, _, _, hmax⟩ := hloc 0 h0
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]
  have hx_tend : Tendsto xSeq atTop (𝓝 0) := tendsto_ex2_7_seq
  obtain ⟨s₀, hs₀_eq, _⟩ := hmax 0 (Metric.mem_ball_self hδ)
  have hs₀_neg : F 0 s₀ = -1 := by
    have : (-ex2_7_f lam) 0 = -1 := by simp [ex2_7_f_zero_val]
    linarith [hs₀_eq]
  have hcont_s₀ : ContinuousAt (fun x ↦ F x s₀) 0 := by
    have hca : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × S ↦ F p.1 p.2) (0, s₀) :=
      hF_cont.continuousAt (IsOpen.mem_nhds (Metric.isOpen_ball.prod isOpen_univ)
        ⟨Metric.mem_ball_self hδ, mem_univ s₀⟩)
    have hmk : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, s₀)) 0 :=
      ContinuousAt.prodMk continuousAt_id continuousAt_const
    exact hca.comp (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, s₀)) hmk
  have ht_val : Tendsto (fun n ↦ F (xSeq n) s₀) atTop (𝓝 (-1)) := by
    rw [← hs₀_neg]; exact hcont_s₀.tendsto.comp hx_tend
  have hev_ball : ∀ᶠ n in atTop, xSeq n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ :=
    hx_tend (Metric.ball_mem_nhds 0 hδ)
  have hev_t : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / ((n : ℝ) + 1) < 1 - Real.sqrt (1 - min (1 / 2) (lam / 4)) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hm_lt : 1 - min (1 / 2 : ℝ) (lam / 4) < 1 := by
      have : 0 < min (1 / 2 : ℝ) (lam / 4) := lt_min (by norm_num) (by linarith)
      linarith
    have hsqrt_lt : Real.sqrt (1 - min (1 / 2 : ℝ) (lam / 4)) < 1 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hm_lt)
    exact ht0 (Iio_mem_nhds (by linarith))
  have hev_le : ∀ᶠ n in atTop, F (xSeq n) s₀ ≤ -(1 + lam / 2) := by
    filter_upwards [hev_ball, hev_t] with n hn_ball hn_t
    obtain ⟨_, _, hle_all⟩ := hmax (xSeq n) hn_ball
    have hle := hle_all s₀
    have hval : ex2_7_f lam (xSeq n) = (1 / ((n : ℝ) + 1) - 1) ^ 2 + lam := ex2_7_f_seq_val lam n
    have hneg : (-ex2_7_f lam) (xSeq n) = -((1 / ((n : ℝ) + 1) - 1) ^ 2 + lam) := by
      change -(ex2_7_f lam (xSeq n)) = _; rw [hval]
    have hm_nn : 0 ≤ 1 - min (1 / 2 : ℝ) (lam / 4) := by
      linarith [min_le_left (1 / 2 : ℝ) (lam / 4)]
    have hrt : Real.sqrt (1 - min (1 / 2 : ℝ) (lam / 4)) < 1 - 1 / ((n : ℝ) + 1) := by linarith
    have hsq : 1 - min (1 / 2 : ℝ) (lam / 4) ≤ (1 / ((n : ℝ) + 1) - 1) ^ 2 := by
      have hpos_r : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := le_trans (Real.sqrt_nonneg _) hrt.le
      calc 1 - min (1 / 2 : ℝ) (lam / 4)
          = (Real.sqrt (1 - min (1 / 2 : ℝ) (lam / 4))) ^ 2 := (Real.sq_sqrt hm_nn).symm
        _ ≤ (1 - 1 / ((n : ℝ) + 1)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (1 - min (1 / 2 : ℝ) (lam / 4))]
        _ = (1 / ((n : ℝ) + 1) - 1) ^ 2 := by ring
    have hm_le : min (1 / 2 : ℝ) (lam / 4) ≤ lam / 4 := min_le_right _ _
    linarith
  have hlim_le : (-1 : ℝ) ≤ -(1 + lam / 2) := le_of_tendsto ht_val hev_le
  linarith

/-- **Section 2 Remark (`main.tex` line 262, no first-order model)**: for `λ > 0` and any set
`ω` containing `0`, `ex2_7_f lam` admits no Noll first-order model `φ` on `ω`, because `(M1)`,
convexity of `φ(·, 0)` (hence continuity), and `(M2)` along `x_j = (1/(j+1), 0) → 0` imply
`1 + λ = lim_{j → ∞} f(x_j) ≤ φ(0, 0) = f(0) = 1`. -/
theorem not_isFirstOrderModelOn_ex2_7_f_zero {lam : ℝ} (hlam : 0 < lam)
    {ω : Set (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ω)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsFirstOrderModelOn ω (ex2_7_f lam) φ := by
  rw [isFirstOrderModelOn_def]
  rintro ⟨hconv, hm1, hm2, _⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]
  have hx_tend : Tendsto xSeq atTop (𝓝 0) := tendsto_ex2_7_seq
  obtain ⟨ε, _, hε_tend, hε_le⟩ := hm2 0 h0 xSeq hx_tend
  have hcont_φ : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y 0) :=
    continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ (hconv 0 h0))
  have hφ_tend : Tendsto (fun n ↦ φ (xSeq n) 0 + ε n * ‖xSeq n - 0‖) atTop (𝓝 (ex2_7_f lam 0)) := by
    have h1 : Tendsto (fun n ↦ φ (xSeq n) 0) atTop (𝓝 (ex2_7_f lam 0)) := by
      rw [← (hm1 0 h0).1]; exact (hcont_φ.tendsto 0).comp hx_tend
    have h2 : Tendsto (fun n ↦ ε n * ‖xSeq n - 0‖) atTop (𝓝 ((0 : ℝ) * 0)) :=
      hε_tend.mul ((hx_tend.sub tendsto_const_nhds).norm.trans (by simp))
    have hadd := h1.add h2
    simpa only [mul_zero, add_zero] using hadd
  have hf_tend : Tendsto (fun n ↦ ex2_7_f lam (xSeq n)) atTop (𝓝 (1 + lam)) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun n : ℕ ↦ ex2_7_f lam (xSeq n)) =
        fun n : ℕ ↦ (1 / ((n : ℝ) + 1) - 1) ^ 2 + lam := by
      ext n; exact ex2_7_f_seq_val lam n
    rw [heq]; simpa using ((ht0.sub_const 1).pow 2).add_const lam
  have hle := le_of_tendsto_of_tendsto' hf_tend hφ_tend hε_le
  rw [ex2_7_f_zero_val] at hle
  linarith

end Ex27Discontinuity

/-! ### 2. Section 3 Translation Identity, `T₁ ∩ X(g)` Subproblems, and Example 3.2 KKT -/

section Section3Supplements

variable {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]

/-- **`main.tex` line 481**: translation identity `(· - z*) '' T₁(x*, y*) = T(x*, y*)`. -/
theorem image_sub_shiftedTangentCone (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (zStar : EuclideanSpace ℝ (ι ⊕ κ)) :
    (fun z ↦ z - zStar) '' shiftedTangentCone P zStar = tangentDirCone P zStar := by
  ext d; refine ⟨?_, fun hd ↦ ⟨zStar + d, mem_shiftedTangentCone_iff.mpr (by simpa using hd),
    add_sub_cancel_left zStar d⟩⟩
  rintro ⟨z, hz, rfl⟩; exact mem_shiftedTangentCone_iff.mp hz

/-- **`main.tex` line 529 (`(WCNPP)` over `T₁ ∩ X(g)`)**: if `(x*, y*) ∈ X(f)` minimizes
`G₁` over `T₁(x*, y*) ∩ X(g)`, then `(x*, y*)` is globally optimal for `(CNP)` and `x*` is
globally optimal for `(CNO)`. -/
theorem globalOpt_of_isMinOn_wcnp1_inter
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {f : EuclideanSpace ℝ ι → ℝ}
    {B : EuclideanSpace ℝ (ι ⊕ κ) → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hwcn : IsWeakUniformCNFormWithOn P univ univ f B)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    (hmin : IsMinOn (wcnp1Obj P B (pairEmb xStar yStar))
      (shiftedTangentCone P (pairEmb xStar yStar) ∩ cnFeasibleSet P univ univ)
      (pairEmb xStar yStar)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hcn := (isWeakUniformCNFormWithOn_def P univ univ f B ▸ hwcn).1
  have hsub := cnFeasibleSet_subset_shiftedTangentCone hcn (mem_cnPointSet_iff.mp hzStar).1 hdiffEq
  refine theorem3_3 hwcn hzStar (Set.disjoint_left.mpr fun z hzFeas hdesc ↦ ?_)
  have hle : wcnp1Obj P B zStar zStar ≤ wcnp1Obj P B zStar z := hmin ⟨hsub hzFeas, hzFeas⟩
  have hz0 : wcnp1Obj P B zStar zStar = 0 := by simp [wcnp1Obj_apply, wcnpObj_apply]
  rw [hz0, wcnp1Obj_apply, wcnpObj_apply] at hle
  exact absurd (mem_weakDescentSet_iff.mp hdesc) (not_lt_of_ge hle)

/-- **`main.tex` line 550 (`(UCNP)` over `T₁ ∩ X(g)`)**: if `(x*, y*) ∈ X(f)` minimizes the
uniform quadratic model over `T₁(x*, y*) ∩ X(g)`, then `(x*, y*)` is globally optimal for `(CNP)`
and `x*` is globally optimal for `(CNO)`. -/
theorem globalOpt_of_isMinOn_ucnp1_inter
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f)
    (hdiffObj : ∀ z : EuclideanSpace ℝ (ι ⊕ κ), DifferentiableAt ℝ P.obj z)
    {ρ : ℝ} (hρ : 0 < ρ)
    (huc : ∀ z d : EuclideanSpace ℝ (ι ⊕ κ),
      ⟪∇ P.obj z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    (hmin : IsMinOn (fun z ↦ ucnpObj P ρ (pairEmb xStar yStar) (z - pairEmb xStar yStar))
      (shiftedTangentCone P (pairEmb xStar yStar) ∩ cnFeasibleSet P univ univ)
      (pairEmb xStar yStar)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hsub := cnFeasibleSet_subset_shiftedTangentCone hcn (mem_cnPointSet_iff.mp hzStar).1 hdiffEq
  refine corollary3_4 hcn hdiffObj hρ huc hzStar (Set.disjoint_left.mpr fun z hzFeas hdesc ↦ ?_)
  have hle : ucnpObj P ρ zStar (zStar - zStar) ≤ ucnpObj P ρ zStar (z - zStar) :=
    hmin ⟨hsub hzFeas, hzFeas⟩
  have hz0 : ucnpObj P ρ zStar (zStar - zStar) = 0 := by simp [ucnpObj_apply]
  rw [hz0, ucnpObj_apply] at hle
  exact absurd (mem_uniformDescentSet_iff.mp hdesc) (not_lt_of_ge hle)

/-- **`main.tex` line 568 (`(LCNP)` over `T₁ ∩ X(g)`)**: if `(x*, y*) ∈ X(f)` minimizes
`⟪∇ g(x*, y*), z - z*⟫` over `T₁(x*, y*) ∩ X(g)`, then `(x*, y*)` is globally optimal for `(CNP)`
and `x*` is globally optimal for `(CNO)`. -/
theorem globalOpt_of_isMinOn_lcnp1_inter
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    (hmin : IsMinOn (fun z ↦ lcnpObj P (pairEmb xStar yStar) (z - pairEmb xStar yStar))
      (shiftedTangentCone P (pairEmb xStar yStar) ∩ cnFeasibleSet P univ univ)
      (pairEmb xStar yStar)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hsub := cnFeasibleSet_subset_shiftedTangentCone hcn (mem_cnPointSet_iff.mp hzStar).1 hdiffEq
  refine corollary3_5 hcn hzStar hdiffObj (Set.disjoint_left.mpr fun z hzFeas hdesc ↦ ?_)
  have hle : lcnpObj P zStar (zStar - zStar) ≤ lcnpObj P zStar (z - zStar) :=
    hmin ⟨hsub hzFeas, hzFeas⟩
  have hz0 : lcnpObj P zStar (zStar - zStar) = 0 := by simp [lcnpObj_apply]
  rw [hz0, lcnpObj_apply] at hle
  exact absurd (mem_linearDescentSet_iff.mp hdesc) (not_lt_of_ge hle)

private noncomputable def basisVec' {γ : Type*} [DecidableEq γ]
    (k : γ) : EuclideanSpace ℝ γ := WithLp.toLp 2 (Pi.single k 1)

private lemma basisVec'_apply {γ : Type*} [DecidableEq γ] (k t : γ) :
    basisVec' k t = if t = k then (1 : ℝ) else 0 := by
  simp [basisVec']

private lemma inner_basisVec'_left {γ : Type*} [Fintype γ] [DecidableEq γ]
    (k : γ) (d : EuclideanSpace ℝ γ) : ⟪basisVec' k, d⟫_ℝ = d k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single k]
  · simp [basisVec']
  · intro j _ hj; simp [basisVec', Pi.single_eq_of_ne hj]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma hasGradientAt_coord' {γ : Type*} [Fintype γ] [DecidableEq γ]
    (k : γ) (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k) (basisVec' k) z :=
  hasGradientAt_iff_hasFDerivAt.mpr ((PiLp.proj 2 (fun _ : γ ↦ ℝ) k).hasFDerivAt.congr_fderiv
    (by ext d; simp [InnerProductSpace.toDual_apply_apply, inner_basisVec'_left]))

private lemma hasGradientAt_add_fn {γ : Type*} [Fintype γ] {f₁ f₂ : EuclideanSpace ℝ γ → ℝ}
    {g₁ g₂ z : EuclideanSpace ℝ γ} (h₁ : HasGradientAt f₁ g₁ z) (h₂ : HasGradientAt f₂ g₂ z) :
    HasGradientAt (fun w ↦ f₁ w + f₂ w) (g₁ + g₂) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.add h₂.hasFDerivAt

private lemma hasGradientAt_sub_fn {γ : Type*} [Fintype γ] {f₁ f₂ : EuclideanSpace ℝ γ → ℝ}
    {g₁ g₂ z : EuclideanSpace ℝ γ} (h₁ : HasGradientAt f₁ g₁ z) (h₂ : HasGradientAt f₂ g₂ z) :
    HasGradientAt (fun w ↦ f₁ w - f₂ w) (g₁ - g₂) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact h₁.hasFDerivAt.sub h₂.hasFDerivAt

private lemma hasGradientAt_sq_fn {γ : Type*} [Fintype γ] {h : EuclideanSpace ℝ γ → ℝ}
    {g z : EuclideanSpace ℝ γ} (hh : HasGradientAt h g z) :
    HasGradientAt (fun w ↦ h w ^ 2) ((2 * h z) • g) z := by
  rw [hasGradientAt_iff_hasFDerivAt] at hh ⊢; simpa [smul_smul, mul_comm] using hh.pow 2

private lemma ex32Prog_obj_eq (lam : ℝ) :
    (ex32Prog lam).obj = fun w ↦
      (w (Sum.inl 0) + w (Sum.inl 1) - 1) ^ 2 + lam * (w (Sum.inr 0) ^ 2 + w (Sum.inr 2) ^ 2) :=
  rfl

private lemma ex32Prog_eqCon_eq (lam : ℝ) (i : Fin 6) :
    (ex32Prog lam).eqCon i =
      match i with
      | 0 => fun w ↦ (w (Sum.inl 0) + w (Sum.inr 0) - 1) ^ 2 - w (Sum.inr 1)
      | 1 => fun w ↦ w (Sum.inl 0) ^ 2 + (w (Sum.inr 0) - 1) ^ 2 - w (Sum.inr 1)
      | 2 => fun w ↦ w (Sum.inr 0) ^ 2 - w (Sum.inr 0)
      | 3 => fun w ↦ (w (Sum.inl 1) + w (Sum.inr 2) - 1) ^ 2 - w (Sum.inr 3)
      | 4 => fun w ↦ w (Sum.inl 1) ^ 2 + (w (Sum.inr 2) - 1) ^ 2 - w (Sum.inr 3)
      | 5 => fun w ↦ w (Sum.inr 2) ^ 2 - w (Sum.inr 2) := by
  fin_cases i <;> rfl

/-- **Example 3.2 (`main.tex` lines 680–686, `(WCNP)` KKT holds while `(LCNP)` fails at `z*`)**:
at `z* = (0, 0, 0, 1, 0, 1)`, the `(WCNP)` KKT conditions `(21)–(22)` hold with
`d* = (1/2, 1/2, 0, 0, 0, 0)` and `α* = 0`, whereas `(LCNP-EX9)(z*)` has no optimal solution
and the `(LCNP)` KKT conditions `(25)–(26)` have no nonnegative multiplier solution `α ≥ 0`
(indeed, the constraint gradients are linearly independent at `z*`, so the unique unrestricted
solution to `∇g(z*) + ∑ αᵢ ∇gᵢ(z*) = 0` has `α₀ = α₃ = -1 < 0`). -/
theorem example3_2_wcnp_kkt_and_no_lcnp (lam : ℝ) :
    let zStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) := pairEmb 0 (WithLp.toLp 2 ![0, 1, 0, 1])
    (∃ (dStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4)) (αStar : Fin 6 → ℝ),
      dStar ∈ tangentDirCone (ex32Prog lam) zStar ∧ (∀ i, 0 ≤ αStar i) ∧
      WithLp.toLp 2 (ex32Mat lam zStar *ᵥ dStar.ofLp) + ∇ (ex32Prog lam).obj zStar +
        ∑ i : Fin 6, αStar i • ∇ ((ex32Prog lam).eqCon i) zStar = 0 ∧
      ∀ i : Fin 6, αStar i * ⟪∇ ((ex32Prog lam).eqCon i) zStar, dStar⟫_ℝ = 0) ∧
    (∀ d ∈ tangentDirCone (ex32Prog lam) zStar,
      ¬ IsMinOn (lcnpObj (ex32Prog lam) zStar) (tangentDirCone (ex32Prog lam) zStar) d) ∧
    ¬ ∃ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) ∧
      ∇ (ex32Prog lam).obj zStar + ∑ i : Fin 6, α i • ∇ ((ex32Prog lam).eqCon i) zStar = 0 := by
  intro zStar
  have hobj_grad : ∇ (ex32Prog lam).obj zStar =
      (-2 : ℝ) • (basisVec' (Sum.inl 0) + basisVec' (Sum.inl 1)) := by
    have h01 := hasGradientAt_sq_fn (hasGradientAt_iff_hasFDerivAt.mpr
      ((hasGradientAt_add_fn (hasGradientAt_coord' (Sum.inl 0) zStar)
        (hasGradientAt_coord' (Sum.inl 1) zStar)).hasFDerivAt.sub_const 1))
    have hy0 := hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr (0 : Fin 4)) zStar)
    have hy2 := hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr (2 : Fin 4)) zStar)
    have hy : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦
        lam * (w (Sum.inr 0) ^ 2 + w (Sum.inr 2) ^ 2))
        (lam • ((2 * zStar (Sum.inr 0)) • basisVec' (Sum.inr 0) +
          (2 * zStar (Sum.inr 2)) • basisVec' (Sum.inr 2))) zStar := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasGradientAt_add_fn hy0 hy2).hasFDerivAt.const_mul lam
    have htot := (hasGradientAt_add_fn h01 hy).gradient
    have hsum01 : zStar (Sum.inl 0) + zStar (Sum.inl 1) - 1 = -1 := by simp [zStar]
    have hz0 : zStar (Sum.inr 0) = 0 := by simp [zStar]
    have hz2 : zStar (Sum.inr 2) = 0 := by simp [zStar]
    rw [ex32Prog_obj_eq]
    simpa [hsum01, hz0, hz2] using htot
  have hg_grad : ∀ i : Fin 6, ∇ ((ex32Prog lam).eqCon i) zStar =
      match i with
      | 0 => (-2 : ℝ) • (basisVec' (Sum.inl 0) + basisVec' (Sum.inr 0)) - basisVec' (Sum.inr 1)
      | 1 => (-2 : ℝ) • basisVec' (Sum.inr 0) - basisVec' (Sum.inr 1)
      | 2 => -basisVec' (Sum.inr 0)
      | 3 => (-2 : ℝ) • (basisVec' (Sum.inl 1) + basisVec' (Sum.inr 2)) - basisVec' (Sum.inr 3)
      | 4 => (-2 : ℝ) • basisVec' (Sum.inr 2) - basisVec' (Sum.inr 3)
      | 5 => -basisVec' (Sum.inr 2) := by
    have hlin0 : zStar (Sum.inl 0) + zStar (Sum.inr 0) - 1 = -1 := by simp [zStar]
    have hlin1 : zStar (Sum.inl 1) + zStar (Sum.inr 2) - 1 = -1 := by simp [zStar]
    have hx0 : zStar (Sum.inl 0) = 0 := by simp [zStar]
    have hx1 : zStar (Sum.inl 1) = 0 := by simp [zStar]
    have hy0 : zStar (Sum.inr 0) = 0 := by simp [zStar]
    have hy2 : zStar (Sum.inr 2) = 0 := by simp [zStar]
    intro i; rw [ex32Prog_eqCon_eq]; fin_cases i
    · have ha := hasGradientAt_sq_fn (hasGradientAt_iff_hasFDerivAt.mpr
        ((hasGradientAt_add_fn (hasGradientAt_coord' (Sum.inl 0) zStar)
          (hasGradientAt_coord' (Sum.inr 0) zStar)).hasFDerivAt.sub_const 1))
      simpa [hlin0] using
        (hasGradientAt_sub_fn ha (hasGradientAt_coord' (Sum.inr 1) zStar)).gradient
    · have ha := hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inl (0 : Fin 2)) zStar)
      have hb := hasGradientAt_sq_fn (hasGradientAt_iff_hasFDerivAt.mpr
        ((hasGradientAt_coord' (Sum.inr (0 : Fin 4)) zStar).hasFDerivAt.sub_const 1))
      simpa [hx0, hy0] using
        (hasGradientAt_sub_fn (hasGradientAt_add_fn ha hb)
          (hasGradientAt_coord' (Sum.inr 1) zStar)).gradient
    · simpa [hy0] using
        (hasGradientAt_sub_fn (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr 0) zStar))
          (hasGradientAt_coord' (Sum.inr 0) zStar)).gradient
    · have ha := hasGradientAt_sq_fn (hasGradientAt_iff_hasFDerivAt.mpr
        ((hasGradientAt_add_fn (hasGradientAt_coord' (Sum.inl 1) zStar)
          (hasGradientAt_coord' (Sum.inr 2) zStar)).hasFDerivAt.sub_const 1))
      simpa [hlin1] using
        (hasGradientAt_sub_fn ha (hasGradientAt_coord' (Sum.inr 3) zStar)).gradient
    · have ha := hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inl (1 : Fin 2)) zStar)
      have hb := hasGradientAt_sq_fn (hasGradientAt_iff_hasFDerivAt.mpr
        ((hasGradientAt_coord' (Sum.inr (2 : Fin 4)) zStar).hasFDerivAt.sub_const 1))
      simpa [hx1, hy2] using
        (hasGradientAt_sub_fn (hasGradientAt_add_fn ha hb)
          (hasGradientAt_coord' (Sum.inr 3) zStar)).gradient
    · simpa [hy2] using
        (hasGradientAt_sub_fn (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr 2) zStar))
          (hasGradientAt_coord' (Sum.inr 2) zStar)).gradient
  let dStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) := pairEmb (WithLp.toLp 2 ![1 / 2, 1 / 2]) 0
  refine ⟨⟨dStar, 0, ?_, fun _ ↦ le_rfl, ?_, fun _ ↦ by simp⟩, ?_, ?_⟩
  · rw [mem_tangentDirCone_iff]; intro i; rw [hg_grad i]; fin_cases i
    all_goals
      simp only [inner_sub_left, inner_smul_left, inner_add_left, inner_basisVec'_left,
        inner_neg_left, RCLike.conj_to_real]
      simp [dStar]
  · have hmv : ∀ k, (ex32Mat lam zStar *ᵥ dStar.ofLp) k =
        if k = Sum.inl 0 ∨ k = Sum.inl 1 then 2 else 0 := by
      intro k
      let u : Fin 2 ⊕ Fin 4 → ℝ :=
        fun j ↦ if j = Sum.inl 0 ∨ j = Sum.inl 1 then Real.sqrt 2 else 0
      change ((Matrix.vecMulVec u u + Matrix.diagonal fun j ↦
        if j = Sum.inr 0 ∨ j = Sum.inr 2 then 2 * lam else 0) *ᵥ dStar.ofLp) k = _
      rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
      have hd_inr : ∀ j : Fin 4, dStar.ofLp (Sum.inr j) = 0 := fun j ↦ by simp [dStar]
      have hdiag0 :
          (if k = Sum.inr 0 ∨ k = Sum.inr 2 then 2 * lam else 0) * dStar.ofLp k = 0 := by
        cases k with
        | inl i => simp
        | inr j => simp [hd_inr j]
      have hdot : u ⬝ᵥ dStar.ofLp = Real.sqrt 2 := by
        rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four]
        simp [u, dStar]; ring
      have hmv1 : (Matrix.vecMulVec u u *ᵥ dStar.ofLp) k = u k * (u ⬝ᵥ dStar.ofLp) := by
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, Finset.mul_sum]
      rw [hmv1, hdiag0, add_zero, hdot]; dsimp [u]; split_ifs with hk <;> simp
    rw [hobj_grad]; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    ext k; cases k with
    | inl j => fin_cases j <;> simp [hmv, basisVec']
    | inr j => fin_cases j <;> simp [hmv, basisVec']
  · intro d hd hmin
    let ray : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) := pairEmb (WithLp.toLp 2 ![1, 1]) 0
    have hray : ray ∈ tangentDirCone (ex32Prog lam) zStar := by
      rw [mem_tangentDirCone_iff]; intro i; rw [hg_grad i]; fin_cases i
      all_goals
        simp only [inner_sub_left, inner_smul_left, inner_add_left, inner_basisVec'_left,
          inner_neg_left, RCLike.conj_to_real]
        simp [ray]
    have hray_val : lcnpObj (ex32Prog lam) zStar ray = -4 := by
      rw [lcnpObj_apply, hobj_grad, inner_smul_left, inner_add_left, inner_basisVec'_left,
        inner_basisVec'_left]
      simp [ray]; norm_num
    let t : ℝ := max 1 (|lcnpObj (ex32Prog lam) zStar d| + 1)
    have ht_nn : 0 ≤ t := by positivity
    have hle := hmin (smul_mem_tangentDirCone ht_nn hray)
    change lcnpObj (ex32Prog lam) zStar d ≤ lcnpObj (ex32Prog lam) zStar (t • ray) at hle
    have hval_t : lcnpObj (ex32Prog lam) zStar (t • ray) =
        t * lcnpObj (ex32Prog lam) zStar ray := by
      rw [lcnpObj_apply, inner_smul_right, lcnpObj_apply]
    rw [hval_t, hray_val] at hle
    have h1 : 1 ≤ t := le_max_left _ _
    have h2 : |lcnpObj (ex32Prog lam) zStar d| + 1 ≤ t := le_max_right _ _
    have habs := neg_abs_le (lcnpObj (ex32Prog lam) zStar d)
    linarith
  · rintro ⟨α, hnn, hstat⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ v (Sum.inl 0)) hstat
    rw [hobj_grad, Fin.sum_univ_six] at h0
    simp only [hg_grad, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.zero_apply, smul_eq_mul, basisVec', Pi.single_apply] at h0
    simp only [Sum.inl.injEq, Fin.isValue, ↓reduceIte, mul_one, mul_zero,
      sub_zero, add_zero, neg_zero, reduceCtorEq] at h0
    have hnn0 := hnn 0
    have hne01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [hne01, ↓reduceIte, mul_zero, add_zero] at h0
    linarith

end Section3Supplements

/-! ### 3. Section 4 Subproblem Attainment and Theorem 4.5 Joint Non-Vacuity Witness -/

section Section4Supplements

/-- **`main.tex` lines 856–857 (`(CNP)_j` attainment)**: for a decomposable CN form, if
`z* = (x*, y*)` is a global minimizer of `(CNP)`, then for every block `j`, its projection
`blockProj z* j` is a global minimizer of subproblem `(CNP)_j` at fixed remaining blocks. -/
theorem blockSubproblem_isMinOn_of_isGlobalOptCNP
    {β : Type*} [DecidableEq β] {ιBlock κBlock ιConBlock : β → Type*}
    {P : NonlinearProgram (EuclideanSpace ℝ ((Σ j : β, ιBlock j) ⊕ (Σ j : β, κBlock j)))
      (Σ j : β, ιConBlock j) Empty}
    {gBlock : ∀ j : β, EuclideanSpace ℝ (ιBlock j ⊕ κBlock j) → ιConBlock j → ℝ}
    {f : EuclideanSpace ℝ (Σ j : β, ιBlock j) → ℝ}
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {zStar : EuclideanSpace ℝ ((Σ j : β, ιBlock j) ⊕ (Σ j : β, κBlock j))}
    (hopt : IsGlobalOptCNP P zStar) (j : β) :
    blockProj zStar j ∈ blockFeasibleSet gBlock j ∧
      IsMinOn (blockSliceObj P zStar j) (blockFeasibleSet gBlock j) (blockProj zStar j) := by
  rw [isGlobalOptCNP_iff] at hopt
  have hfeas_j := (cnFeasibleSet_iff_forall_block hdeconv).mp hopt.1
  refine ⟨hfeas_j j, fun w hw ↦ ?_⟩
  change P.obj (blockUpdate zStar j (blockProj zStar j)) ≤ P.obj (blockUpdate zStar j w)
  rw [blockUpdate_blockProj_self]
  refine hopt.2 (blockUpdate zStar j w) ?_
  rw [cnFeasibleSet_iff_forall_block hdeconv]; intro j'
  by_cases hj : j' = j
  · subst hj; simpa only [blockProj_blockUpdate_self] using hw
  · rw [blockProj_blockUpdate_of_ne zStar hj]; exact hfeas_j j'

/-- **`main.tex` lines 856–857 (`(CNP)_j` contrapositive)**: if for some block `j` the projection
`blockProj z* j` is not an optimal solution of subproblem `(CNP)_j` (e.g., `(CNP)_j` has no
optimal solution at `z*`), then `z*` is not globally optimal for `(CNP)` (nor `fstProj z*` for
`(CNO)` when `z* ∈ X(f)`). -/
theorem blockSubproblem_not_isGlobalOptCNP_of_not_isMinOn
    {β : Type*} [DecidableEq β] {ιBlock κBlock ιConBlock : β → Type*}
    {P : NonlinearProgram (EuclideanSpace ℝ ((Σ j : β, ιBlock j) ⊕ (Σ j : β, κBlock j)))
      (Σ j : β, ιConBlock j) Empty}
    {gBlock : ∀ j : β, EuclideanSpace ℝ (ιBlock j ⊕ κBlock j) → ιConBlock j → ℝ}
    {f : EuclideanSpace ℝ (Σ j : β, ιBlock j) → ℝ}
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {zStar : EuclideanSpace ℝ ((Σ j : β, ιBlock j) ⊕ (Σ j : β, κBlock j))}
    (j : β)
    (hno : ¬ (blockProj zStar j ∈ blockFeasibleSet gBlock j ∧
      IsMinOn (blockSliceObj P zStar j) (blockFeasibleSet gBlock j) (blockProj zStar j))) :
    ¬ IsGlobalOptCNP P zStar :=
  fun hopt ↦ hno (blockSubproblem_isMinOn_of_isGlobalOptCNP hdeconv hopt j)

/-- Two-block strongly/uniformly convex decomposable CN program over `β = Fin 2` with
`obj z = ‖z‖²` and `g_j(x_j, y_j) = c_j - x_j - y_j` (`c₀ = 2, c₁ = 4`). -/
noncomputable def witnessTwoBlockProg :
    NonlinearProgram (EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)))
      (Σ _ : Fin 2, Fin 1) Empty where
  obj z := ∑ j : Fin 2, (z (Sum.inl ⟨j, 0⟩) ^ 2 + z (Sum.inr ⟨j, 0⟩) ^ 2)
  eqCon p z :=
    let c : ℝ := if p.1 = 0 then 2 else 4
    c - z (Sum.inl ⟨p.1, 0⟩) - z (Sum.inr ⟨p.1, 0⟩)
  ineqCon e := e.elim

/-- Block constraint map `gBlock` of `witnessTwoBlockProg`. -/
def witnessTwoBlockCon (j : Fin 2)
    (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (_ : Fin 1) : ℝ :=
  (if j = 0 then (2 : ℝ) else 4) - w (Sum.inl 0) - w (Sum.inr 0)

/-- Target primal objective `f(x) = ∑_j (x_j² + (c_j - x_j)²)` represented by
`witnessTwoBlockProg`. -/
noncomputable def witnessTwoBlockObj (x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) : ℝ :=
  ∑ j : Fin 2, (x ⟨j, 0⟩ ^ 2 + ((if j = 0 then (2 : ℝ) else 4) - x ⟨j, 0⟩) ^ 2)

/-- Superexponential divisor sequence `P(0) = 1`, `P(k + 1) = (1 + 2^k) * P(k)` driving exact
closed-form Algorithm 1 iterates for `witnessTwoBlockProg`. -/
noncomputable def witnessDivisor : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + (2 : ℝ) ^ k) * witnessDivisor k

private lemma witnessDivisor_pow_le (k : ℕ) : (2 : ℝ) ^ k ≤ witnessDivisor k := by
  induction k with
  | zero => simp [witnessDivisor]
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ≤ 1 + (2 : ℝ) ^ k := by linarith
    calc (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      _ ≤ (1 + (2 : ℝ) ^ k) * witnessDivisor k := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      _ = witnessDivisor (k + 1) := rfl

private lemma witnessDivisor_pos (k : ℕ) : 0 < witnessDivisor k :=
  lt_of_lt_of_le (by positivity) (witnessDivisor_pow_le k)

/-- Explicit primal-auxiliary iterate sequence `z^k` of Algorithm 1 on `witnessTwoBlockProg`,
starting at `z^0 = 0` and converging to `z* = ((1, 1), (2, 2))`. -/
noncomputable def witnessTwoBlockZSeq (k : ℕ) :
    EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :=
  WithLp.toLp 2 (Sum.elim
    (fun p : Σ _ : Fin 2, Fin 1 ↦
      (if k = 0 then (0 : ℝ) else (if p.1 = 0 then 1 else 2) * (1 - 1 / witnessDivisor k)))
    (fun p : Σ _ : Fin 2, Fin 1 ↦
      (if k = 0 then (0 : ℝ) else (if p.1 = 0 then 1 else 2) * (1 - 1 / witnessDivisor k))))

/-- Explicit multiplier sequence `α^k` of Algorithm 1 on `witnessTwoBlockProg`. -/
noncomputable def witnessTwoBlockAlphaSeq (k : ℕ) (j : Fin 2) (_ : Fin 1) : ℝ :=
  (if j = 0 then (2 : ℝ) else 4) * (1 - 1 / witnessDivisor k)

/-- Exponential penalty sequence `σ_k = 2^k` (`σ_0 = 1`, `N = 2`). -/
noncomputable def witnessTwoBlockSigmaSeq (k : ℕ) : ℝ := (2 : ℝ) ^ k

private lemma witnessTwoBlockZSeq_block (k : ℕ) (j : Fin 2) :
    let u : ℝ := if k = 0 then 0 else (if j = 0 then 1 else 2) * (1 - 1 / witnessDivisor k)
    blockProj (witnessTwoBlockZSeq k) j = WithLp.toLp 2 (Sum.elim (fun _ ↦ u) (fun _ ↦ u)) := by
  ext s; cases s <;> simp [witnessTwoBlockZSeq]

private lemma witness_block_obj_hasGradientAt (_j : Fin 2)
    (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ u (Sum.inl 0) ^ 2 + u (Sum.inr 0) ^ 2)
      ((2 * w (Sum.inl 0)) • basisVec' (Sum.inl 0) + (2 * w (Sum.inr 0)) • basisVec' (Sum.inr 0))
      w :=
  hasGradientAt_add_fn (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inl 0) w))
    (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr 0) w))

private lemma witness_block_con_hasGradientAt (j : Fin 2)
    (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ witnessTwoBlockCon j u 0)
      (-(basisVec' (Sum.inl 0) + basisVec' (Sum.inr 0))) w := by
  have hc := (hasGradientAt_const w (if j = 0 then (2 : ℝ) else 4))
  have h1 := hasGradientAt_sub_fn hc (hasGradientAt_coord' (Sum.inl (0 : Fin 1)) w)
  have h2 := hasGradientAt_sub_fn h1 (hasGradientAt_coord' (Sum.inr (0 : Fin 1)) w)
  convert h2 using 1
  · ext u; simp [witnessTwoBlockCon]
  · abel

private lemma witness_joint_obj_hasGradientAt
    (z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1))) :
    HasGradientAt witnessTwoBlockProg.obj
      (WithLp.toLp 2 (Sum.elim (fun p ↦ 2 * z (Sum.inl p)) (fun p ↦ 2 * z (Sum.inr p)))) z := by
  have hsum : HasGradientAt (fun w :
      EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
      ((w (Sum.inl ⟨0, 0⟩) ^ 2 + w (Sum.inr ⟨0, 0⟩) ^ 2) +
       (w (Sum.inl ⟨1, 0⟩) ^ 2 + w (Sum.inr ⟨1, 0⟩) ^ 2)))
      (((2 * z (Sum.inl ⟨0, 0⟩)) • basisVec' (Sum.inl ⟨0, 0⟩) +
        (2 * z (Sum.inr ⟨0, 0⟩)) • basisVec' (Sum.inr ⟨0, 0⟩)) +
       ((2 * z (Sum.inl ⟨1, 0⟩)) • basisVec' (Sum.inl ⟨1, 0⟩) +
        (2 * z (Sum.inr ⟨1, 0⟩)) • basisVec' (Sum.inr ⟨1, 0⟩))) z :=
    hasGradientAt_add_fn
      (hasGradientAt_add_fn (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inl ⟨0, 0⟩) z))
        (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr ⟨0, 0⟩) z)))
      (hasGradientAt_add_fn (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inl ⟨1, 0⟩) z))
        (hasGradientAt_sq_fn (hasGradientAt_coord' (Sum.inr ⟨1, 0⟩) z)))
  have hfun : witnessTwoBlockProg.obj = fun w ↦
      ((w (Sum.inl ⟨0, 0⟩) ^ 2 + w (Sum.inr ⟨0, 0⟩) ^ 2) +
       (w (Sum.inl ⟨1, 0⟩) ^ 2 + w (Sum.inr ⟨1, 0⟩) ^ 2)) := by
    ext w; simp [witnessTwoBlockProg, Fin.sum_univ_two]
  rw [hfun]
  convert hsum using 1
  ext s; rcases s with ⟨j, i⟩ | ⟨j, i⟩ <;> fin_cases j <;> fin_cases i <;>
    simp [basisVec']

/-- **Joint Non-Vacuity Witness for Theorem 4.5**: `witnessTwoBlockProg` is a non-degenerate
2-block strongly/uniformly convex decomposable CN program whose explicit closed-form infinite
Algorithm 1 trajectory `(witnessTwoBlockZSeq, witnessTwoBlockAlphaSeq, witnessTwoBlockSigmaSeq)`
jointly satisfies all hypotheses of `theorem4_5_part2a`, `theorem4_5_part2b`,
`theorem4_5_part2b_separable`, `theorem4_5_part2c_licq`, and `theorem4_5_part2c_nonneg` at the
limit `z* = ((1, 1), (2, 2))` with positive multipliers `(2, 4)`, and whose limit satisfies
finite-termination optimality (`theorem4_5_part1`). -/
theorem theorem4_5_joint_witness :
    let xStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else 2
    let yStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else 2
    let zStar := pairEmb xStar yStar
    let αStar : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 2 else 4
    IsDecomposableCNFormOn witnessTwoBlockProg witnessTwoBlockCon univ univ witnessTwoBlockObj ∧
    IsAlg1Trajectory witnessTwoBlockProg witnessTwoBlockCon
      witnessTwoBlockZSeq witnessTwoBlockAlphaSeq witnessTwoBlockSigmaSeq 2 ∧
    (∃ π : ℝ, ∀ k : ℕ,
      alg1Merit witnessTwoBlockProg witnessTwoBlockCon
        (witnessTwoBlockZSeq k) (witnessTwoBlockSigmaSeq k) ≤ π) ∧
    (∀ π : ℝ, Bornology.IsBounded {z | witnessTwoBlockProg.obj z ≤ π}) ∧
    Tendsto witnessTwoBlockZSeq atTop (𝓝 zStar) ∧
    Tendsto (fun k ↦ witnessTwoBlockZSeq (k + 1) - witnessTwoBlockZSeq k) atTop (𝓝 0) ∧
    zStar ∈ cnPointSet witnessTwoBlockProg univ univ witnessTwoBlockObj ∧
    LinearIndependent ℝ (fun p : Σ _ : Fin 2, Fin 1 ↦ ∇ (witnessTwoBlockProg.eqCon p) zStar) ∧
    IsAlg1Step witnessTwoBlockProg witnessTwoBlockCon zStar zStar αStar αStar 1 ∧
    IsGlobalOptCNP witnessTwoBlockProg zStar ∧
    IsGlobalOptCNO witnessTwoBlockObj xStar := by
  intro xStar yStar zStar αStar
  have hdiffObj : ∀ z, DifferentiableAt ℝ witnessTwoBlockProg.obj z :=
    fun z ↦ (witness_joint_obj_hasGradientAt z).differentiableAt
  have hC1Obj : ContDiff ℝ 1 witnessTwoBlockProg.obj := by
    let p0 : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ ↦ ℝ) (Sum.inl ⟨0, 0⟩)
    let q0 : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ ↦ ℝ) (Sum.inr ⟨0, 0⟩)
    let p1 : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ ↦ ℝ) (Sum.inl ⟨1, 0⟩)
    let q1 : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ ↦ ℝ) (Sum.inr ⟨1, 0⟩)
    have hfun : witnessTwoBlockProg.obj =
        fun w ↦ (p0 w ^ 2 + q0 w ^ 2) + (p1 w ^ 2 + q1 w ^ 2) := by
      ext w; simp [witnessTwoBlockProg, Fin.sum_univ_two, p0, q0, p1, q1]
    rw [hfun]
    exact ((p0.contDiff.pow 2).add (q0.contDiff.pow 2)).add
      ((p1.contDiff.pow 2).add (q1.contDiff.pow 2))
  have hC1Eq : ∀ (j : Fin 2) (i : Fin 1),
      ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ witnessTwoBlockCon j w i) := by
    intro j i
    let pl : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) (Sum.inl 0)
    let pr : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) (Sum.inr 0)
    have hfun : (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ witnessTwoBlockCon j w i) =
        fun w ↦ (if j = 0 then (2 : ℝ) else 4) - (pl w + pr w) := by
      ext w; simp [witnessTwoBlockCon, pl, pr]; ring
    rw [hfun]
    exact (contDiff_const (c := if j = 0 then (2 : ℝ) else 4)).sub (pl.contDiff.add pr.contDiff)
  have hdeconv :
      IsDecomposableCNFormOn
        witnessTwoBlockProg witnessTwoBlockCon univ univ witnessTwoBlockObj := by
    rw [isDecomposableCNFormOn_def, isCNFormOn_def, jointSet_univ_univ]
    refine ⟨⟨convex_univ, convex_univ, inferInstance, ?_, ?_, fun x _ ↦ ?_⟩,
      fun j i z ↦ by fin_cases j <;> fin_cases i <;> rfl⟩
    · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only [witnessTwoBlockProg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hs1 : 0 ≤ a * b * (z₁ (Sum.inl ⟨j, 0⟩) - z₂ (Sum.inl ⟨j, 0⟩)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hs2 : 0 ≤ a * b * (z₁ (Sum.inr ⟨j, 0⟩) - z₂ (Sum.inr ⟨j, 0⟩)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hid : ∀ u v : ℝ, (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 =
          (a + b) * (a * u ^ 2 + b * v ^ 2) := fun u v ↦ by ring
      have h1 := hid (z₁ (Sum.inl ⟨j, 0⟩)) (z₂ (Sum.inl ⟨j, 0⟩))
      have h2 := hid (z₁ (Sum.inr ⟨j, 0⟩)) (z₂ (Sum.inr ⟨j, 0⟩))
      rw [hab, one_mul] at h1 h2; linarith
    · rintro ⟨j, i⟩; refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      change (if j = 0 then (2 : ℝ) else 4) -
          (a • z₁ + b • z₂) (Sum.inl ⟨j, 0⟩) - (a • z₁ + b • z₂) (Sum.inr ⟨j, 0⟩) ≤
        a * ((if j = 0 then (2 : ℝ) else 4) - z₁ (Sum.inl ⟨j, 0⟩) - z₁ (Sum.inr ⟨j, 0⟩)) +
        b * ((if j = 0 then (2 : ℝ) else 4) - z₂ (Sum.inl ⟨j, 0⟩) - z₂ (Sum.inr ⟨j, 0⟩))
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : (if j = 0 then (2 : ℝ) else 4) =
          (a + b) * (if j = 0 then (2 : ℝ) else 4) := by rw [hab, one_mul]
      linarith
    · let y : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
        WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 1 ↦
          (if p.1 = 0 then (2 : ℝ) else 4) - x p
      refine ⟨y, ?_, ?_, fun y' hy' ↦ ?_⟩
      · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, mem_univ _, ?_⟩
        rintro ⟨j, i⟩; fin_cases i; simp [witnessTwoBlockProg, y]
      · simp [witnessTwoBlockObj, witnessTwoBlockProg, Fin.sum_univ_two, y]
      · rw [mem_cnFeasibleSet_iff] at hy'
        have hy'eq : ∀ j : Fin 2, y' ⟨j, 0⟩ = (if j = 0 then (2 : ℝ) else 4) - x ⟨j, 0⟩ := by
          intro j; have hc := hy'.2.2 ⟨j, 0⟩
          simp only [witnessTwoBlockProg, pairEmb_apply_inl, pairEmb_apply_inr] at hc
          linarith
        simp [witnessTwoBlockObj, witnessTwoBlockProg, Fin.sum_univ_two, hy'eq]
  have htraj : IsAlg1Trajectory witnessTwoBlockProg witnessTwoBlockCon
      witnessTwoBlockZSeq witnessTwoBlockAlphaSeq witnessTwoBlockSigmaSeq 2 := by
    rw [isAlg1Trajectory_def]
    refine ⟨by simp [witnessTwoBlockSigmaSeq], by norm_num,
      fun k ↦ by simp [witnessTwoBlockSigmaSeq, pow_succ'], fun k ↦ ?_⟩
    rw [isAlg1Step_def]
    refine ⟨fun j ↦ ?_, fun j i ↦ ?_⟩
    · rw [gradient_augLagrangeBlock witnessTwoBlockProg witnessTwoBlockCon
        (gaussSeidelState (witnessTwoBlockZSeq k) (witnessTwoBlockZSeq (k + 1)) j) j
        (witnessTwoBlockAlphaSeq k j) (witnessTwoBlockSigmaSeq k)
        (blockProj (witnessTwoBlockZSeq (k + 1)) j) (hdiffObj _)
        (fun i ↦ (hC1Eq j i).differentiable one_ne_zero _)]
      have hgrad_obj :
          blockProj (∇ witnessTwoBlockProg.obj (blockUpdate
            (gaussSeidelState (witnessTwoBlockZSeq k) (witnessTwoBlockZSeq (k + 1)) j) j
            (blockProj (witnessTwoBlockZSeq (k + 1)) j))) j =
          ((2 * ((if j = 0 then (1 : ℝ) else 2) * (1 - 1 / witnessDivisor (k + 1)))) •
            (basisVec' (Sum.inl 0) + basisVec' (Sum.inr 0))) := by
        rw [(witness_joint_obj_hasGradientAt _).gradient]
        have hupd_inl : (blockUpdate
            (gaussSeidelState (witnessTwoBlockZSeq k) (witnessTwoBlockZSeq (k + 1)) j) j
            (blockProj (witnessTwoBlockZSeq (k + 1)) j)) (Sum.inl ⟨j, 0⟩) =
            (if j = 0 then (1 : ℝ) else 2) * (1 - 1 / witnessDivisor (k + 1)) := by
          rw [blockUpdate_def]
          simp [witnessTwoBlockZSeq]
        have hupd_inr : (blockUpdate
            (gaussSeidelState (witnessTwoBlockZSeq k) (witnessTwoBlockZSeq (k + 1)) j) j
            (blockProj (witnessTwoBlockZSeq (k + 1)) j)) (Sum.inr ⟨j, 0⟩) =
            (if j = 0 then (1 : ℝ) else 2) * (1 - 1 / witnessDivisor (k + 1)) := by
          rw [blockUpdate_def]
          simp [witnessTwoBlockZSeq]
        ext s; cases s with
        | inl i0 =>
          fin_cases i0
          rw [blockProj_apply_inl]
          change 2 * (blockUpdate _ j _ (Sum.inl ⟨j, 0⟩)) = _
          rw [hupd_inl, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
            basisVec'_apply, basisVec'_apply]
          norm_num
        | inr k0 =>
          fin_cases k0
          rw [blockProj_apply_inr]
          change 2 * (blockUpdate _ j _ (Sum.inr ⟨j, 0⟩)) = _
          rw [hupd_inr, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
            basisVec'_apply, basisVec'_apply]
          norm_num
      have hgrad_eq : ∇ (fun w ↦ witnessTwoBlockCon j w 0)
          (blockProj (witnessTwoBlockZSeq (k + 1)) j) =
          -(basisVec' (Sum.inl 0) + basisVec' (Sum.inr 0)) :=
        (witness_block_con_hasGradientAt j _).gradient
      have hcoeff :
          2 * ((if j = 0 then (1 : ℝ) else 2) * (1 - 1 / witnessDivisor (k + 1))) -
          (witnessTwoBlockAlphaSeq k j 0 + witnessTwoBlockSigmaSeq k *
            witnessTwoBlockCon j (blockProj (witnessTwoBlockZSeq (k + 1)) j) 0) = 0 := by
        have hd_pos : 0 < witnessDivisor k := witnessDivisor_pos k
        have hd_succ : witnessDivisor (k + 1) = (1 + (2 : ℝ) ^ k) * witnessDivisor k := rfl
        have hc_val : (if j = 0 then (2 : ℝ) else 4) =
            2 * (if j = 0 then (1 : ℝ) else 2) := by fin_cases j <;> norm_num
        simp only [witnessTwoBlockAlphaSeq, witnessTwoBlockSigmaSeq, witnessTwoBlockCon,
          blockProj_apply_inl, blockProj_apply_inr, witnessTwoBlockZSeq,
          Sum.elim_inl, Sum.elim_inr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hc_val, hd_succ]
        field_simp [hd_pos.ne', (show (0 : ℝ) < 1 + (2 : ℝ) ^ k by positivity).ne']
        ring
      rw [hgrad_obj, Fin.sum_univ_one, hgrad_eq, smul_neg, ← sub_eq_add_neg, ← sub_smul, hcoeff,
        zero_smul]
    · fin_cases i
      have hd_pos : 0 < witnessDivisor k := witnessDivisor_pos k
      have hd_succ : witnessDivisor (k + 1) = (1 + (2 : ℝ) ^ k) * witnessDivisor k := rfl
      have hc_val : (if j = 0 then (2 : ℝ) else 4) =
          2 * (if j = 0 then (1 : ℝ) else 2) := by fin_cases j <;> norm_num
      simp only [witnessTwoBlockAlphaSeq, witnessTwoBlockSigmaSeq, witnessTwoBlockCon,
        blockProj_apply_inl, blockProj_apply_inr, witnessTwoBlockZSeq,
        Sum.elim_inl, Sum.elim_inr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        hc_val, hd_succ]
      field_simp [hd_pos.ne', (show (0 : ℝ) < 1 + (2 : ℝ) ^ k by positivity).ne']
      ring
  have hmerit : ∃ π : ℝ, ∀ k : ℕ,
      alg1Merit witnessTwoBlockProg witnessTwoBlockCon
        (witnessTwoBlockZSeq k) (witnessTwoBlockSigmaSeq k) ≤ π := by
    refine ⟨40, fun k ↦ ?_⟩
    rw [alg1Merit_apply]
    have hd_ge : (2 : ℝ) ^ k ≤ witnessDivisor k := witnessDivisor_pow_le k
    have hd_pos : 0 < witnessDivisor k := witnessDivisor_pos k
    have hd_ge1 : 1 ≤ witnessDivisor k := le_trans (one_le_pow₀ (by norm_num)) hd_ge
    have hinv_le : 1 / witnessDivisor k ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
    have hinv_nn : 0 ≤ 1 / witnessDivisor k := div_nonneg zero_le_one hd_pos.le
    have hfactor : 0 ≤ 1 - 1 / witnessDivisor k ∧ 1 - 1 / witnessDivisor k ≤ 1 :=
      ⟨sub_nonneg.mpr hinv_le, by linarith⟩
    have hobj_le : witnessTwoBlockProg.obj (witnessTwoBlockZSeq k) ≤ 10 := by
      by_cases hk : k = 0
      · subst hk; simp [witnessTwoBlockProg, witnessTwoBlockZSeq]
      · have hval : witnessTwoBlockProg.obj (witnessTwoBlockZSeq k) =
            10 * (1 - 1 / witnessDivisor k) ^ 2 := by
          simp only [witnessTwoBlockProg, witnessTwoBlockZSeq, hk, ↓reduceIte, Fin.sum_univ_two,
            Sum.elim_inl, Sum.elim_inr]
          have hne1 : ¬ ((1 : Fin 2) = 0) := by decide
          simp only [hne1, ↓reduceIte]
          ring
        have hsq : (1 - 1 / witnessDivisor k) ^ 2 ≤ 1 := by nlinarith [hfactor.1, hfactor.2]
        rw [hval]; linarith
    have hpen_le : witnessTwoBlockSigmaSeq k *
        ∑ j : Fin 2, ∑ i : Fin 1,
          (witnessTwoBlockCon j (blockProj (witnessTwoBlockZSeq k) j) i) ^ 2 ≤ 20 := by
      by_cases hk : k = 0
      · subst hk; simp [witnessTwoBlockSigmaSeq, witnessTwoBlockCon, witnessTwoBlockZSeq]
        norm_num
      · simp only [witnessTwoBlockSigmaSeq, witnessTwoBlockCon, blockProj_apply_inl,
          blockProj_apply_inr, witnessTwoBlockZSeq, hk, ↓reduceIte, Fin.sum_univ_one,
          Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr]
        have hne1 : ¬ ((1 : Fin 2) = 0) := by decide
        simp only [hne1, ↓reduceIte]
        have hval : (2 - 1 * (1 - 1 / witnessDivisor k) - 1 * (1 - 1 / witnessDivisor k)) ^ 2 +
            (4 - 2 * (1 - 1 / witnessDivisor k) - 2 * (1 - 1 / witnessDivisor k)) ^ 2 =
            20 / (witnessDivisor k) ^ 2 := by ring
        rw [hval, show (2 : ℝ) ^ k * (20 / (witnessDivisor k) ^ 2) =
            20 * ((2 : ℝ) ^ k / (witnessDivisor k) ^ 2) by ring]
        have hratio : (2 : ℝ) ^ k / (witnessDivisor k) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hd_pos)]
          calc (2 : ℝ) ^ k ≤ witnessDivisor k := hd_ge
            _ ≤ (witnessDivisor k) ^ 2 := by nlinarith [hd_ge1]
        linarith
    linarith
  have hlevel : ∀ π : ℝ, Bornology.IsBounded {z | witnessTwoBlockProg.obj z ≤ π} := by
    intro π
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max π 0), fun z hz ↦ ?_⟩
    have hsq : ‖z‖ ^ 2 = witnessTwoBlockProg.obj z := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessTwoBlockProg, Fin.sum_univ_two]; ring
    have hle : ‖z‖ ^ 2 ≤ max π 0 := hsq.symm ▸ le_trans hz (le_max_left π 0)
    exact Real.le_sqrt_of_sq_le hle
  have hz_tend : Tendsto witnessTwoBlockZSeq atTop (𝓝 zStar) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / witnessDivisor k) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
        (fun k ↦ div_nonneg zero_le_one (witnessDivisor_pos k).le) fun k ↦
          div_le_div_of_nonneg_left zero_le_one (by positivity) (witnessDivisor_pow_le k)
    have hfac1 : Tendsto (fun k : ℕ ↦ 1 - 1 / witnessDivisor k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv0
    have hpi : Tendsto (fun k : ℕ ↦ (witnessTwoBlockZSeq k).ofLp) atTop (𝓝 zStar.ofLp) := by
      rw [tendsto_pi_nhds]; rintro (⟨j, i⟩ | ⟨j, i⟩) <;> fin_cases i
      · change Tendsto (fun k ↦ (witnessTwoBlockZSeq k).ofLp (Sum.inl ⟨j, 0⟩))
            atTop (𝓝 (zStar.ofLp (Sum.inl ⟨j, 0⟩)))
        have hev : ∀ᶠ k in atTop,
            (witnessTwoBlockZSeq k).ofLp (Sum.inl ⟨j, 0⟩) =
              (if j = 0 then (1 : ℝ) else 2) * (1 - 1 / witnessDivisor k) := by
          filter_upwards [eventually_ge_atTop 1] with k hk
          simp [witnessTwoBlockZSeq, Nat.ne_of_gt hk]
        rw [tendsto_congr' hev]
        simpa [zStar, xStar] using hfac1.const_mul (if j = 0 then (1 : ℝ) else 2)
      · change Tendsto (fun k ↦ (witnessTwoBlockZSeq k).ofLp (Sum.inr ⟨j, 0⟩))
            atTop (𝓝 (zStar.ofLp (Sum.inr ⟨j, 0⟩)))
        have hev : ∀ᶠ k in atTop,
            (witnessTwoBlockZSeq k).ofLp (Sum.inr ⟨j, 0⟩) =
              (if j = 0 then (1 : ℝ) else 2) * (1 - 1 / witnessDivisor k) := by
          filter_upwards [eventually_ge_atTop 1] with k hk
          simp [witnessTwoBlockZSeq, Nat.ne_of_gt hk]
        rw [tendsto_congr' hev]
        simpa [zStar, yStar] using hfac1.const_mul (if j = 0 then (1 : ℝ) else 2)
    have ht := (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).continuousAt.tendsto.comp hpi
    have hfn : (WithLp.toLp 2 ∘ fun k ↦ (witnessTwoBlockZSeq k).ofLp) = witnessTwoBlockZSeq := by
      ext k s; rfl
    have hz_eq : WithLp.toLp 2 zStar.ofLp = zStar := by ext s; rfl
    rwa [hfn, hz_eq] at ht
  have hstep_conv : Tendsto (fun k ↦ witnessTwoBlockZSeq (k + 1) - witnessTwoBlockZSeq k)
      atTop (𝓝 0) := by
    simpa using (hz_tend.comp (tendsto_add_atTop_nat 1)).sub hz_tend
  have hp2a := theorem4_5_part2a hdeconv htraj hC1Obj.continuous
    (fun j i ↦ (hC1Eq j i).continuous) hmerit hlevel
  have hzStar_feas := hp2a.2.2 zStar id strictMono_id hz_tend
  have hzStar_pt : zStar ∈ cnPointSet witnessTwoBlockProg univ univ witnessTwoBlockObj := by
    rw [mem_cnPointSet_iff]; refine ⟨hzStar_feas, ?_⟩
    simp [witnessTwoBlockObj, witnessTwoBlockProg, zStar, xStar, yStar, Fin.sum_univ_two]
    norm_num
  have hp2b := theorem4_5_part2b hdeconv htraj hC1Obj hC1Eq hmerit hlevel hstep_conv
    strictMono_id hz_tend
  obtain ⟨_, η, lam, hη, hsum_one, _, hstat_fj, _⟩ := hp2b
  have hp2b_sep := theorem4_5_part2b_separable hdeconv
    (objBlock := fun (_ : Fin 2) w ↦ w (Sum.inl 0) ^ 2 + w (Sum.inr 0) ^ 2)
    (fun z ↦ by simp [witnessTwoBlockProg, Fin.sum_univ_two])
    htraj hC1Obj hC1Eq hmerit hlevel strictMono_id hz_tend
  have hgrad_p : ∀ j : Fin 2, ∇ (witnessTwoBlockProg.eqCon ⟨j, 0⟩) zStar =
      -(basisVec' (Sum.inl ⟨j, 0⟩) + basisVec' (Sum.inr ⟨j, 0⟩)) := by
    intro j
    have heq_fn : witnessTwoBlockProg.eqCon ⟨j, 0⟩ =
        fun z ↦ witnessTwoBlockCon j (blockProj z j) 0 := funext fun z ↦ rfl
    have hg := (hasGradientAt_comp_blockProj
      (ψ := fun w ↦ witnessTwoBlockCon j w 0) (z := zStar) (j := j)
      ((hC1Eq j 0).differentiable one_ne_zero (blockProj zStar j))).gradient
    change ∇ (fun z ↦ witnessTwoBlockCon j (blockProj z j) 0) zStar = _ at hg
    rw [heq_fn, hg, (witness_block_con_hasGradientAt j _).gradient]
    ext s; rcases s with ⟨j', i'⟩ | ⟨j', i'⟩ <;> fin_cases i' <;>
      by_cases hj : j' = j <;> simp [hj, basisVec']
  have hlicq : LinearIndependent ℝ
      (fun p : Σ _ : Fin 2, Fin 1 ↦ ∇ (witnessTwoBlockProg.eqCon p) zStar) := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have hcoord := congr_arg
      (fun v : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        v (Sum.inl ⟨p.1, 0⟩)) hc
    simp only [Fintype.sum_sigma, Fin.sum_univ_one] at hcoord
    rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, PiLp.zero_apply, hgrad_p 0, hgrad_p 1] at hcoord
    have hneg_add : ∀ (a b t : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
        (-(basisVec' a + basisVec' b)) t =
          -(if t = a then (1 : ℝ) else 0) - (if t = b then 1 else 0) := by
      intro a b t
      rw [PiLp.neg_apply, PiLp.add_apply, basisVec'_apply, basisVec'_apply]
      ring
    rw [hneg_add, hneg_add] at hcoord
    rcases p with ⟨j, i⟩; fin_cases j <;> fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        ↓reduceIte, Fin.reduceEq, reduceCtorEq, false_and, neg_zero, sub_zero, mul_zero, add_zero]
        at hcoord
      simpa using hcoord
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        Fin.reduceEq, reduceCtorEq, false_and, neg_zero, sub_zero, mul_zero, zero_add,
        ↓reduceIte] at hcoord
      simpa using hcoord
  obtain ⟨_, _, _, hstat_kkt⟩ :=
    theorem4_5_part2c_licq hdeconv (fun j i ↦ (hC1Eq j i).differentiable one_ne_zero _)
      hlicq hη hsum_one hstat_fj
  have hstat_zStar : ∇ witnessTwoBlockProg.obj zStar +
      ∑ j : Fin 2, ∑ i : Fin 1, αStar j i • ∇ (witnessTwoBlockProg.eqCon ⟨j, i⟩) zStar = 0 := by
    rw [(witness_joint_obj_hasGradientAt zStar).gradient]
    ext s; rcases s with ⟨j, i⟩ | ⟨j, i⟩ <;> fin_cases j <;> fin_cases i <;>
      simp [zStar, xStar, yStar, αStar, hgrad_p, basisVec', Fin.sum_univ_two] <;>
      norm_num
  have hstep_fixed : IsAlg1Step witnessTwoBlockProg witnessTwoBlockCon
      zStar zStar αStar αStar 1 := by
    rw [isAlg1Step_def]; refine ⟨fun j ↦ ?_, fun j i ↦ ?_⟩
    · rw [gaussSeidelState_self, gradient_augLagrangeBlock witnessTwoBlockProg witnessTwoBlockCon
        zStar j (αStar j) 1 (blockProj zStar j) (hdiffObj _)
        (fun i ↦ (hC1Eq j i).differentiable one_ne_zero _), blockUpdate_blockProj_self]
      have hfeas_j : ∀ i : Fin 1, witnessTwoBlockCon j (blockProj zStar j) i = 0 := by
        intro i; fin_cases i
        fin_cases j <;> simp [witnessTwoBlockCon, zStar, xStar, yStar] <;> norm_num
      have hblock_stat : blockProj (∇ witnessTwoBlockProg.obj zStar) j +
          ∑ i : Fin 1, αStar j i •
            ∇ (fun w ↦ witnessTwoBlockCon j w i) (blockProj zStar j) = 0 := by
        have hprj := congr_arg (fun v ↦ blockProj v j) hstat_zStar
        rw [blockProj_add, blockProj_zero] at hprj
        rw [Fin.sum_univ_one]
        have hg0 : ∇ (fun w ↦ witnessTwoBlockCon j w 0) (blockProj zStar j) =
            blockProj (∇ (witnessTwoBlockProg.eqCon ⟨j, 0⟩) zStar) j := by
          rw [gradient_eqCon_eq_blockEmb hdeconv ((hC1Eq j 0).differentiable one_ne_zero _),
            blockProj_blockEmb_self]
        rw [hg0]
        have hne_sum :
            blockProj (∑ j' : Fin 2, ∑ i : Fin 1,
                αStar j' i • ∇ (witnessTwoBlockProg.eqCon ⟨j', i⟩) zStar) j =
              αStar j 0 • blockProj (∇ (witnessTwoBlockProg.eqCon ⟨j, 0⟩) zStar) j := by
          rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
          rw [blockProj_add, blockProj_smul, blockProj_smul]
          have hzero : ∀ j' : Fin 2, j' ≠ j →
              blockProj (∇ (witnessTwoBlockProg.eqCon ⟨j', 0⟩) zStar) j = 0 := by
            intro j' hj'
            rw [hgrad_p j']
            ext s; cases s with
            | inl i0 =>
              fin_cases i0
              rw [blockProj_apply_inl, PiLp.neg_apply, PiLp.add_apply,
                basisVec'_apply, basisVec'_apply]
              simp [hj'.symm]
            | inr k0 =>
              fin_cases k0
              rw [blockProj_apply_inr, PiLp.neg_apply, PiLp.add_apply,
                basisVec'_apply, basisVec'_apply]
              simp [hj'.symm]
          have hj_cases : j = 0 ∨ j = 1 := by omega
          rcases hj_cases with rfl | rfl
          · rw [hzero 1 (by decide), smul_zero, add_zero]
          · rw [hzero 0 (by decide), smul_zero, zero_add]
        rwa [hne_sum] at hprj
      simpa [hfeas_j] using hblock_stat
    · fin_cases i
      have hfeas_j : witnessTwoBlockCon j (blockProj zStar j) 0 = 0 := by
        fin_cases j <;> simp [witnessTwoBlockCon, zStar, xStar, yStar] <;> norm_num
      simp [hfeas_j]
  have hconvL_zStar : ConvexOn ℝ univ (fun z ↦ cnLagrangian witnessTwoBlockProg z
      (fun p : Σ j : Fin 2, Fin 1 ↦ αStar p.1 p.2)) := by
    have hcn := (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    rw [isCNFormOn_def, jointSet_univ_univ] at hcn
    have hfun : (fun z ↦ cnLagrangian witnessTwoBlockProg z
        (fun p : Σ j : Fin 2, Fin 1 ↦ αStar p.1 p.2)) =
        fun z ↦ witnessTwoBlockProg.obj z +
          ((2 : ℝ) * witnessTwoBlockProg.eqCon ⟨0, 0⟩ z +
           (4 : ℝ) * witnessTwoBlockProg.eqCon ⟨1, 0⟩ z) := by
      ext z; simp [cnLagrangian_apply, Fintype.sum_sigma, Fin.sum_univ_two, αStar]
    rw [hfun]
    exact hcn.2.2.2.1.add
      (((hcn.2.2.2.2.1 ⟨0, 0⟩).smul (by norm_num)).add
       ((hcn.2.2.2.2.1 ⟨1, 0⟩).smul (by norm_num)))
  have hpart1 := theorem4_5_part1 hdeconv hzStar_pt (hdiffObj zStar)
    (fun j i ↦ (hC1Eq j i).differentiable one_ne_zero _) hstep_fixed rfl hconvL_zStar
  have hopt_nonneg := theorem4_5_part2c_nonneg hdeconv hzStar_pt (hdiffObj zStar)
    (fun j i ↦ (hC1Eq j i).differentiable one_ne_zero _) (η := 1 / 7)
    (lam := fun j _ ↦ if j = 0 then (2 / 7 : ℝ) else 4 / 7) (by norm_num)
    (fun j _ ↦ by fin_cases j <;> norm_num) (by
      rw [(witness_joint_obj_hasGradientAt zStar).gradient]
      ext s; rcases s with ⟨j, i⟩ | ⟨j, i⟩ <;> fin_cases j <;> fin_cases i <;>
        simp [zStar, xStar, yStar, hgrad_p, basisVec', Fin.sum_univ_two] <;>
        norm_num)
  exact ⟨hdeconv, htraj, hmerit, hlevel, hz_tend, hstep_conv, hzStar_pt, hlicq,
    hstep_fixed, hopt_nonneg.1, hpart1.2.2⟩

end Section4Supplements

end Papers.arxiv_2202_07316
