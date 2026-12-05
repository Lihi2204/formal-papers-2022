module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Regularized Interior
   Point Methods for Constrained Optimization and Control", arXiv:2210.15825 (v1),
   https://arxiv.org/abs/2210.15825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15825.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexample to Unbounded-Derivative Barrier Complementarity (Lemma 4.2)

Constructs an explicit 1D $C^1$ nonlinear program with $C^1$ scalar barrier
$b_0(t) = -\ln t - t^3 / 3$ (for $t > 0$) and admissible parameters (`p.tol = 0`) satisfying
**all** standing assumptions `(A1)`, `(A2)` (`IsSubproblemWellPosed`), and `IsRIPMGenerated`, along
with an infinite Algorithm 3.1 iterate trajectory whose primal iterates satisfy $x_0^k \to +\infty$
and $-z_0^k \ge x_0^k$, so $\min\{x_0^k, -z_0^k\} \to +\infty$ and
$\min\{x^k, -z^k\} \not\to 0$.

## Main declarations

- `exists_lemma42_standing_hyps_witness`: Joint non-vacuity witness showing that all standing
  hypotheses of Section 4 (`ContDiff ℝ 1 f`, `ContDiff ℝ 1 c`, `∀ i, IsScalarBarrier (b i)`,
  `p.IsAdmissible`, `p.tol = 0`, `IsSubproblemWellPosed f c b p`, `IsRIPMGenerated f c b p tr`)
  are simultaneously satisfied.
- `counterexample_lemma42_unbounded_deriv`: Counterexample to Lemma 4.2
  (`TeX/Text/convergence.tex`, lines 34–46) when $b_i'$ is not bounded below on $[\delta, \infty)$.

## Source correspondence

Analyzes Lemma 4.2 (`TeX/Text/convergence.tex`, lines 34–46) of `arXiv:2210.15825v1` under the
paper's stated barrier assumptions (`TeX/Text/approach.tex`, line 23: $b_i' \le 0$ on
$(0, \infty)$).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_15825

/-! ### 1. Objective, Constraint, Barrier, and Admissible Parameters -/

private noncomputable def ceScalarObj (t : ℝ) : ℝ :=
  t ^ 4 * (2 + Real.sin (2 * Real.pi * t))

private noncomputable def ceScalarObjDeriv (t : ℝ) : ℝ :=
  4 * t ^ 3 * (2 + Real.sin (2 * Real.pi * t)) +
    2 * Real.pi * t ^ 4 * Real.cos (2 * Real.pi * t)

private lemma hasDerivAt_ceScalarObj (t : ℝ) :
    HasDerivAt ceScalarObj (ceScalarObjDeriv t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
    simpa using hasDerivAt_pow 4 t
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 + Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hmul).const_add 2).congr_deriv
      (by ring)
  exact (h1.mul h2).congr_deriv (by unfold ceScalarObjDeriv; ring)

private lemma ceScalarObj_ge_pow_four (t : ℝ) : t ^ 4 ≤ ceScalarObj t := by
  have hpow : 0 ≤ t ^ 4 := by
    have hsq : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [hsq]; exact sq_nonneg _
  have hsin : 1 ≤ 2 + Real.sin (2 * Real.pi * t) := by
    linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
  calc
    t ^ 4 = t ^ 4 * 1 := (mul_one _).symm
    _ ≤ t ^ 4 * (2 + Real.sin (2 * Real.pi * t)) := mul_le_mul_of_nonneg_left hsin hpow

private noncomputable def ceObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ceScalarObj (x.ofLp 0)

private lemma contDiff_ceObj : ContDiff ℝ 1 ceObj := by
  have hf₀ : ContDiff ℝ 1 ceScalarObj :=
    ((contDiff_id.pow 4).mul
      (contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  exact hf₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

private lemma gradient_ceObj (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ ceObj x = WithLp.toLp 2 (fun _ ↦ ceScalarObjDeriv (x.ofLp 0)) := by
  have hcomp := (hasDerivAt_ceScalarObj (x.ofLp 0)).comp_hasFDerivAt x
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord (0 : Fin 1) x))
  have hlin : ceScalarObjDeriv (x.ofLp 0) •
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single (0 : Fin 1) 1) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 (fun _ ↦ ceScalarObjDeriv (x.ofLp 0))) := by
    ext v
    simp [PiLp.inner_apply, mul_comm]
  rw [hlin] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

private def ceCon : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

private lemma contDiff_ceCon : ContDiff ℝ 1 ceCon := contDiff_const

private noncomputable def ceScalarBarrier : ℝ → WithTop ℝ :=
  fun t ↦ if 0 < t then ((-Real.log t - t ^ 3 / 3 : ℝ) : WithTop ℝ) else ⊤

private lemma realPart_ceScalarBarrier_of_pos {t : ℝ} (ht : 0 < t) :
    realPart ceScalarBarrier t = -Real.log t - t ^ 3 / 3 := by
  rw [realPart_def, ceScalarBarrier]; split_ifs; rfl

private lemma hasDerivAt_realPart_ceScalarBarrier {t : ℝ} (ht : 0 < t) :
    HasDerivAt (realPart ceScalarBarrier) (-t⁻¹ - t ^ 2) t := by
  have hev : realPart ceScalarBarrier =ᶠ[𝓝 t] fun s ↦ -Real.log s - s ^ 3 / 3 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact realPart_ceScalarBarrier_of_pos hs
  have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
    ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv (by ring)
  exact (((Real.hasDerivAt_log ht.ne').neg).sub hcube).congr_of_eventuallyEq hev

private lemma deriv_realPart_ceScalarBarrier {t : ℝ} (ht : 0 < t) :
    deriv (realPart ceScalarBarrier) t = -t⁻¹ - t ^ 2 :=
  (hasDerivAt_realPart_ceScalarBarrier ht).deriv

private lemma isScalarBarrier_ceScalarBarrier : IsScalarBarrier ceScalarBarrier := by
  refine ⟨?_, ?_, ?_, fun t ht ↦ ?_⟩
  · ext t; simp only [mem_effectiveDom_iff, ceScalarBarrier, mem_Ioi]
    split_ifs with ht <;> simp [ht]
  · have hlog : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht
    have hpoly : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ 3 / 3) (Set.Ioi 0) :=
      (contDiffOn_id.pow 3).div_const 3
    exact ((hlog.neg).sub hpoly).congr fun _ ht ↦ realPart_ceScalarBarrier_of_pos ht
  · have hlog_top : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hpoly_zero : Tendsto (fun t : ℝ ↦ -(t ^ 3 / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ -(t ^ 3 / 3)) 0 := by fun_prop
      have htend : Tendsto (fun t : ℝ ↦ -(t ^ 3 / 3)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        convert hcont.tendsto; norm_num
      exact htend.mono_left nhdsWithin_le_nhds
    refine (hlog_top.atTop_add hpoly_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [realPart_ceScalarBarrier_of_pos ht]; ring
  · rw [deriv_realPart_ceScalarBarrier ht]
    have h1 : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
    have h2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith

private noncomputable def ceBarrier : Fin 1 → ℝ → WithTop ℝ := fun _ ↦ ceScalarBarrier

private noncomputable def ceParams : RIPMParams 1 where
  eps0 := 1
  rho0 := 1
  mu0 := 1
  kappaRho := 1 / 2
  kappaMu := 1 / 2
  kappaEps := 1 / 2
  thetaRho := 1 / 2
  thetaMu := 1 / 2
  safeguardSet := {0}
  tol := 0

private lemma isAdmissible_ceParams : ceParams.IsAdmissible := by
  rw [RIPMParams.isAdmissible_iff]
  dsimp [ceParams]
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, Set.singleton_nonempty 0, Bornology.isBounded_singleton, le_rfl⟩

/-! ### 2. Subproblem Coercivity and Well-Posedness `(A2)` -/

private noncomputable def cePhi (μ t : ℝ) : ℝ :=
  ceScalarObj t + μ * (-Real.log t - t ^ 3 / 3)

private lemma cePhi_ge_at_one_of_small {μ t : ℝ} (hμ0 : 0 < μ) (ht0 : 0 < t)
    (htδ : t ≤ min (1 / 2 : ℝ) (Real.exp (-((|cePhi μ 1| + 1) / μ + 1 / 3)))) :
    cePhi μ 1 ≤ cePhi μ t := by
  have ht_half : t ≤ 1 / 2 := htδ.trans (min_le_left _ _)
  have ht_exp : t ≤ Real.exp (-((|cePhi μ 1| + 1) / μ + 1 / 3)) := htδ.trans (min_le_right _ _)
  have hlog : Real.log t ≤ -((|cePhi μ 1| + 1) / μ + 1 / 3) := by
    have := Real.log_le_log ht0 ht_exp
    rwa [Real.log_exp] at this
  have hobj : 0 ≤ ceScalarObj t := by
    have h4 : 0 ≤ t ^ 4 := by
      have : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    exact h4.trans (ceScalarObj_ge_pow_four t)
  have ht_nonneg : 0 ≤ t := ht0.le
  have ht3 : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
  have hbr : cePhi μ 1 / μ + 1 / 3 ≤ -Real.log t := by
    have habs : cePhi μ 1 ≤ |cePhi μ 1| + 1 := by linarith [le_abs_self (cePhi μ 1)]
    have hdiv : cePhi μ 1 / μ ≤ (|cePhi μ 1| + 1) / μ := div_le_div_of_nonneg_right habs hμ0.le
    linarith
  have hmul : μ * (cePhi μ 1 / μ) ≤ μ * (-Real.log t - t ^ 3 / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [mul_div_cancel₀ _ hμ0.ne'] at hmul
  change cePhi μ 1 ≤ ceScalarObj t + μ * (-Real.log t - t ^ 3 / 3)
  linarith

private lemma cePhi_ge_at_one_of_large {μ t : ℝ} (hμ1 : μ ≤ 1)
    (htM : max 2 (|cePhi μ 1| + 3) ≤ t) :
    cePhi μ 1 ≤ cePhi μ t := by
  have ht2 : 2 ≤ t := (le_max_left _ _).trans htM
  have ht_abs : |cePhi μ 1| + 3 ≤ t := (le_max_right _ _).trans htM
  have ht1 : 1 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  have ht_sq : 1 ≤ t ^ 2 := by nlinarith
  have ht_le_t3 : t ≤ t ^ 3 := by nlinarith
  have ht3_le_t4 : t ^ 3 ≤ t ^ 4 := by nlinarith
  have hbar_nonpos : -Real.log t - t ^ 3 / 3 ≤ 0 := by
    have : 0 ≤ Real.log t := Real.log_nonneg ht1
    have : 0 ≤ t ^ 3 := by positivity
    linarith
  have hmu_term : -(Real.log t + t ^ 3 / 3) ≤ μ * (-Real.log t - t ^ 3 / 3) := by
    have := mul_le_mul_of_nonpos_right hμ1 hbar_nonpos
    linarith
  have hobj := ceScalarObj_ge_pow_four t
  have h1_le : cePhi μ 1 ≤ |cePhi μ 1| := le_abs_self _
  change cePhi μ 1 ≤ ceScalarObj t + μ * (-Real.log t - t ^ 3 / 3)
  nlinarith

private lemma ceSubproblemWellPosed :
    IsSubproblemWellPosed ceObj ceCon ceBarrier ceParams := by
  intro ρ μ yHat hρ0 _ hμ0 hμ1 hyHat
  have hy0 : yHat = 0 := Set.mem_singleton_iff.1 hyHat
  set δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-((|cePhi μ 1| + 1) / μ + 1 / 3)))
  set M : ℝ := max 2 (|cePhi μ 1| + 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hM_ge_two : 2 ≤ M := le_max_left _ _
  have h1_mem : (1 : ℝ) ∈ Set.Icc δ M := ⟨hδ_le_one, by linarith⟩
  have hcont : ContinuousOn (cePhi μ) (Set.Icc δ M) := by
    have hobj_cont : Continuous ceScalarObj := by
      unfold ceScalarObj; fun_prop
    have hlog_cont : ContinuousOn Real.log (Set.Icc δ M) :=
      Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (hδ_pos.trans_le ht.1)
    have hpoly_cont : Continuous (fun t : ℝ ↦ t ^ 3 / 3) := by fun_prop
    exact hobj_cont.continuousOn.add
      (continuousOn_const.mul (hlog_cont.neg.sub hpoly_cont.continuousOn))
  obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, h1_mem⟩ hcont
  have htStar_pos : 0 < tStar := hδ_pos.trans_le htStar_mem.1
  have htStar_le_one : cePhi μ tStar ≤ cePhi μ 1 := htStar_min h1_mem
  have htStar_glob : ∀ t > 0, cePhi μ tStar ≤ cePhi μ t := by
    intro t ht
    by_cases hlt : t < δ
    · exact htStar_le_one.trans (cePhi_ge_at_one_of_small hμ0 ht hlt.le)
    · by_cases hgt : M < t
      · exact htStar_le_one.trans (cePhi_ge_at_one_of_large hμ1 hgt.le)
      · exact htStar_min ⟨not_lt.1 hlt, not_lt.1 hgt⟩
  let mkW : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ t), 0)
  have hb : ∀ i : Fin 1, IsScalarBarrier (ceBarrier i) := fun _ ↦ isScalarBarrier_ceScalarBarrier
  have hdom_iff : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      w.ofLp.1 ∈ effectiveDom (coordBarrier ceBarrier) ↔ 0 < w.ofLp.1.ofLp 0 := by
    intro w; rw [effectiveDom_coordBarrier hb]; simp
  have hobj_eq : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      0 < w.ofLp.1.ofLp 0 → w.ofLp.2 = 0 →
      proximalBarrierObj ceObj ceBarrier ρ μ w = cePhi μ (w.ofLp.1.ofLp 0) := by
    intro w hw hlam
    rw [proximalBarrierObj_apply, hlam, norm_zero, sq, mul_zero, mul_zero, add_zero,
      realPart_coordBarrier_eq_sum hb (fun i ↦ by fin_cases i; exact hw)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ceBarrier,
      realPart_ceScalarBarrier_of_pos hw]
    rfl
  refine ⟨mkW tStar, ⟨(hdom_iff _).2 htStar_pos, ?_⟩, fun w ⟨hw_dom, hw_eq⟩ ↦ ?_⟩
  · ext i; simp [mkW, ceCon, hy0]
  · have hw_pos : 0 < w.ofLp.1.ofLp 0 := (hdom_iff w).1 hw_dom
    have hw_lam : w.ofLp.2 = 0 := by
      have h0 : (proximalBarrierEqCon ceCon ρ yHat w).ofLp 0 = 0 := by rw [hw_eq]; rfl
      simp only [proximalBarrierEqCon_apply, ceCon, hy0, zero_sub, smul_neg, zero_add,
        WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        neg_eq_zero, mul_eq_zero, hρ0.ne', false_or] at h0
      ext i; fin_cases i; exact h0
    change proximalBarrierObj ceObj ceBarrier ρ μ (mkW tStar) ≤
      proximalBarrierObj ceObj ceBarrier ρ μ w
    rw [hobj_eq (mkW tStar) htStar_pos rfl, hobj_eq w hw_pos hw_lam]
    exact htStar_glob (w.ofLp.1.ofLp 0) hw_pos

/-! ### 3. Unbounded Primal-Dual Trajectory and Failure of Complementarity Convergence -/

private noncomputable def muSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 / 2 : ℝ) ^ k

private lemma muSeq_pos (k : ℕ) : 0 < muSeq k := by
  cases k with
  | zero => norm_num [muSeq]
  | succ k => simp only [muSeq]; positivity

private lemma muSeq_le_one (k : ℕ) : muSeq k ≤ 1 := by
  cases k with
  | zero => simp [muSeq]
  | succ k => exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma muSeq_succ_succ (k : ℕ) : muSeq (k + 2) = (1 / 2 : ℝ) * muSeq (k + 1) := by
  simp [muSeq, pow_succ']

private noncomputable def aSeq (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 2)

private lemma aSeq_ge_four (k : ℕ) : 4 ≤ aSeq k := by
  unfold aSeq
  have h1 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h1]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma sin_two_pi_aSeq (k : ℕ) : Real.sin (2 * Real.pi * aSeq k) = 0 := by
  have heq : 2 * Real.pi * aSeq k = ((2 * 2 ^ (k + 2) : ℕ) : ℝ) * Real.pi := by
    unfold aSeq; push_cast; ring
  rw [heq]; exact Real.sin_nat_mul_pi _

private lemma cos_two_pi_aSeq (k : ℕ) : Real.cos (2 * Real.pi * aSeq k) = 1 := by
  have heq : 2 * Real.pi * aSeq k = ((2 ^ (k + 2) : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold aSeq; push_cast; ring
  rw [heq]; exact Real.cos_nat_mul_two_pi _

private lemma sin_two_pi_aSeq_half (k : ℕ) : Real.sin (2 * Real.pi * (aSeq k + 1 / 2)) = 0 := by
  have heq : 2 * Real.pi * (aSeq k + 1 / 2) = ((2 * 2 ^ (k + 2) + 1 : ℕ) : ℝ) * Real.pi := by
    unfold aSeq; push_cast; ring
  rw [heq]; exact Real.sin_nat_mul_pi _

private lemma cos_two_pi_aSeq_half (k : ℕ) : Real.cos (2 * Real.pi * (aSeq k + 1 / 2)) = -1 := by
  have heq : 2 * Real.pi * (aSeq k + 1 / 2) = 2 * Real.pi * aSeq k + Real.pi := by ring
  rw [heq, Real.cos_add_pi, cos_two_pi_aSeq]

private noncomputable def gFun (k : ℕ) (t : ℝ) : ℝ :=
  ceScalarObjDeriv t + muSeq k * (-t⁻¹ - t ^ 2)

private lemma gFun_left_pos (k : ℕ) : 0 < gFun k (aSeq k) := by
  have ha : 4 ≤ aSeq k := aSeq_ge_four k
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hmu0 : 0 < muSeq k := muSeq_pos k
  have hmu1 : muSeq k ≤ 1 := muSeq_le_one k
  have hval : gFun k (aSeq k) =
      8 * aSeq k ^ 3 + 2 * Real.pi * aSeq k ^ 4 - muSeq k * ((aSeq k)⁻¹ + aSeq k ^ 2) := by
    unfold gFun ceScalarObjDeriv
    rw [sin_two_pi_aSeq, cos_two_pi_aSeq]; ring
  have hinv : (aSeq k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hmu_bound : muSeq k * ((aSeq k)⁻¹ + aSeq k ^ 2) ≤ 1 + aSeq k ^ 2 := by
    nlinarith [inv_pos.2 (by linarith : 0 < aSeq k)]
  have hsq : 0 ≤ aSeq k ^ 2 := sq_nonneg _
  have hcube : 0 ≤ aSeq k ^ 3 := by positivity
  have hpow4_pos : 0 ≤ aSeq k ^ 4 := by positivity
  have h1_le_3 : 1 ≤ aSeq k ^ 3 := by nlinarith
  have h2_le_3 : aSeq k ^ 2 ≤ aSeq k ^ 3 := by nlinarith
  have h3_le_4 : 4 * aSeq k ^ 3 ≤ aSeq k ^ 4 := by nlinarith
  have hpi_pow : 4 * aSeq k ^ 4 ≤ 2 * Real.pi * aSeq k ^ 4 := by nlinarith
  rw [hval]
  linarith

private lemma gFun_right_neg (k : ℕ) : gFun k (aSeq k + 1 / 2) < 0 := by
  have ha : 4 ≤ aSeq k := aSeq_ge_four k
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hmu0 : 0 < muSeq k := muSeq_pos k
  have hval : gFun k (aSeq k + 1 / 2) =
      8 * (aSeq k + 1 / 2) ^ 3 - 2 * Real.pi * (aSeq k + 1 / 2) ^ 4 -
        muSeq k * ((aSeq k + 1 / 2)⁻¹ + (aSeq k + 1 / 2) ^ 2) := by
    unfold gFun ceScalarObjDeriv
    rw [sin_two_pi_aSeq_half, cos_two_pi_aSeq_half]; ring
  have hpen : 0 < muSeq k * ((aSeq k + 1 / 2)⁻¹ + (aSeq k + 1 / 2) ^ 2) := by
    have : 0 < (aSeq k + 1 / 2)⁻¹ := inv_pos.2 (by linarith)
    nlinarith
  have hcube_pos : 0 < (aSeq k + 1 / 2) ^ 3 := by positivity
  have hpow4_pos : 0 < (aSeq k + 1 / 2) ^ 4 := by positivity
  have h3_le_4 : 4 * (aSeq k + 1 / 2) ^ 3 ≤ (aSeq k + 1 / 2) ^ 4 := by nlinarith
  have hpi_pow : 4 * (aSeq k + 1 / 2) ^ 4 ≤ 2 * Real.pi * (aSeq k + 1 / 2) ^ 4 := by nlinarith
  rw [hval]
  linarith

private lemma exists_root_gFun (k : ℕ) :
    ∃ t ∈ Set.Icc (aSeq k) (aSeq k + 1 / 2), gFun k t = 0 := by
  have hcont : ContinuousOn (gFun k) (Set.Icc (aSeq k) (aSeq k + 1 / 2)) := by
    have ha : 0 < aSeq k := by linarith [aSeq_ge_four k]
    have h1 : Continuous ceScalarObjDeriv := by unfold ceScalarObjDeriv; fun_prop
    have h2 : ContinuousOn (fun t : ℝ ↦ -t⁻¹ - t ^ 2) (Set.Icc (aSeq k) (aSeq k + 1 / 2)) :=
      (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc (aSeq k) (aSeq k + 1 / 2)) ↦
        ne_of_gt (ha.trans_le ht.1)).neg.sub (continuous_pow 2).continuousOn
    exact h1.continuousOn.add (continuousOn_const.mul h2)
  exact intermediate_value_Icc' (by linarith) hcont
    ⟨(gFun_right_neg k).le, (gFun_left_pos k).le⟩

private noncomputable def tSeq (k : ℕ) : ℝ :=
  Classical.choose (exists_root_gFun k)

private lemma tSeq_mem_Icc (k : ℕ) : tSeq k ∈ Set.Icc (aSeq k) (aSeq k + 1 / 2) :=
  (Classical.choose_spec (exists_root_gFun k)).1

private lemma gFun_tSeq (k : ℕ) : gFun k (tSeq k) = 0 :=
  (Classical.choose_spec (exists_root_gFun k)).2

private lemma tSeq_pos (k : ℕ) : 0 < tSeq k := by
  linarith [aSeq_ge_four k, (tSeq_mem_Icc k).1]

private noncomputable def ceTrace : RIPMTrace 1 1 where
  x := fun k ↦ WithLp.toLp 2 (fun _ ↦ tSeq k)
  y := fun _ ↦ 0
  z := fun k ↦ muSeq k • barrierGrad ceBarrier (WithLp.toLp 2 (fun _ ↦ tSeq k))
  yHat := fun _ ↦ 0
  lam := fun _ ↦ 0
  rho := fun _ ↦ 1
  mu := muSeq

private lemma neg_z_ceTrace_apply (k : ℕ) :
    (-(ceTrace.z k)).ofLp 0 = muSeq k * ((tSeq k)⁻¹ + (tSeq k) ^ 2) := by
  have hb : ∀ i : Fin 1, IsScalarBarrier (ceBarrier i) := fun _ ↦ isScalarBarrier_ceScalarBarrier
  have hx : ∀ i : Fin 1, 0 < (ceTrace.x k).ofLp i := fun i ↦ by fin_cases i; exact tSeq_pos k
  change -(muSeq k * (barrierGrad ceBarrier (ceTrace.x k)).ofLp 0) = _
  rw [barrierGrad_apply hb hx 0]
  change -(muSeq k * deriv (realPart ceScalarBarrier) (tSeq k)) = _
  rw [deriv_realPart_ceScalarBarrier (tSeq_pos k)]; ring

private lemma tSeq_le_neg_z (k : ℕ) : tSeq k ≤ (-(ceTrace.z k)).ofLp 0 := by
  rw [neg_z_ceTrace_apply]
  have hmem := tSeq_mem_Icc k
  have ht_pos : 0 < tSeq k := tSeq_pos k
  have hinv_nonneg : 0 ≤ (tSeq k)⁻¹ := inv_nonneg.2 ht_pos.le
  have hsq : aSeq k ^ 2 ≤ (tSeq k) ^ 2 := by nlinarith [hmem.1, aSeq_ge_four k]
  cases k with
  | zero =>
    have ha0 : aSeq 0 = 4 := by unfold aSeq; norm_num
    have hmu0 : muSeq 0 = 1 := rfl
    rw [ha0] at hmem hsq
    rw [hmu0]
    nlinarith [hmem.1, hmem.2]
  | succ k =>
    have hpow_eq : muSeq (k + 1) * (aSeq (k + 1)) ^ 2 = 8 * aSeq (k + 1) := by
      simp only [muSeq, aSeq]
      have hsplit : (2 : ℝ) ^ (k + 1 + 2) = 2 ^ k * 8 := by
        have : k + 1 + 2 = k + 3 := by omega
        rw [this, pow_add]; norm_num
      rw [hsplit]
      have hcancel : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (1 / 2 : ℝ) ^ k * (2 ^ k * 8) ^ 2 =
          ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * (8 * (2 ^ k * 8)) := by
          ring
        _ = 8 * (2 ^ k * 8) := by rw [hcancel, one_mul]
    have ha_ge := aSeq_ge_four (k + 1)
    have hmu_pos := muSeq_pos (k + 1)
    have h1 : muSeq (k + 1) * (aSeq (k + 1)) ^ 2 ≤
        muSeq (k + 1) * ((tSeq k.succ)⁻¹ + (tSeq k.succ) ^ 2) := by
      nlinarith
    linarith [hmem.2]

private lemma vecMin_ceTrace_apply (k : ℕ) :
    (vecMin (ceTrace.x k) (-ceTrace.z k)).ofLp 0 = tSeq k := by
  rw [vecMin_apply]; exact min_eq_left (tSeq_le_neg_z k)

private lemma norm_vecMin_ceTrace (k : ℕ) :
    ‖vecMin (ceTrace.x k) (-ceTrace.z k)‖ = tSeq k := by
  have hnorm : ‖vecMin (ceTrace.x k) (-ceTrace.z k)‖ =
      |(vecMin (ceTrace.x k) (-ceTrace.z k)).ofLp 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
  rw [hnorm, vecMin_ceTrace_apply, abs_of_pos (tSeq_pos k)]

private lemma ceTrace_subproblemEpsKKT (k : ℕ) :
    IsSubproblemEpsKKT ceObj ceCon ceBarrier (ceTrace.rho k) (ceTrace.mu k) (ceTrace.yHat k)
      (ceParams.innerTol k) (ceTrace.x k) (ceTrace.lam k) (ceTrace.y k) := by
  have hb : ∀ i : Fin 1, IsScalarBarrier (ceBarrier i) := fun _ ↦ isScalarBarrier_ceScalarBarrier
  have hx : ∀ i : Fin 1, 0 < (ceTrace.x k).ofLp i := fun i ↦ by fin_cases i; exact tSeq_pos k
  have htol : 0 ≤ ceParams.innerTol k := (RIPMParams.innerTol_pos isAdmissible_ceParams k).le
  refine ⟨?_, ?_, ?_⟩
  · rw [effectiveDom_coordBarrier hb]; exact hx
  · rw [gradient_proximalBarrierObj_add_adjoint
      (ContDiff.differentiable contDiff_ceObj one_ne_zero (ceTrace.x k))
      (ContDiff.differentiable contDiff_ceCon one_ne_zero (ceTrace.x k)) hb hx]
    have h1 : ∇ ceObj (ceTrace.x k) +
        (fderiv ℝ ceCon (ceTrace.x k)).adjoint (ceTrace.y k) +
        ceTrace.mu k • barrierGrad ceBarrier (ceTrace.x k) = 0 := by
      ext i
      fin_cases i
      have hf0 : (fderiv ℝ ceCon (ceTrace.x k)).adjoint (ceTrace.y k) = 0 := by
        unfold ceCon; rw [fderiv_const_apply]; simp
      rw [hf0, gradient_ceObj]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        WithLp.ofLp_zero, Pi.zero_apply, add_zero, smul_eq_mul]
      change ceScalarObjDeriv ((ceTrace.x k).ofLp 0) +
        ceTrace.mu k * (barrierGrad ceBarrier (ceTrace.x k)).ofLp 0 = 0
      rw [barrierGrad_apply hb hx 0]
      change ceScalarObjDeriv (tSeq k) + muSeq k * deriv (realPart ceScalarBarrier) (tSeq k) = 0
      rw [deriv_realPart_ceScalarBarrier (tSeq_pos k)]
      exact gFun_tSeq k
    have h2 : ceTrace.rho k • (ceTrace.lam k - ceTrace.y k) = 0 := by
      simp [ceTrace]
    rw [h1, h2]
    have hzero : (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1)))) = 0 := rfl
    rw [hzero, norm_zero]; exact htol
  · have heq0 : proximalBarrierEqCon ceCon (ceTrace.rho k) (ceTrace.yHat k)
        (WithLp.toLp 2 (ceTrace.x k, ceTrace.lam k)) = 0 := by
      ext i; simp [ceTrace, ceCon]
    rw [heq0, norm_zero]; exact htol

private lemma ceTrace_isRIPMGenerated :
    IsRIPMGenerated ceObj ceCon ceBarrier ceParams ceTrace := by
  refine ⟨⟨rfl, rfl, fun _ ↦ Set.mem_singleton 0, ceTrace_subproblemEpsKKT,
    fun _ ↦ rfl, rfl, fun k ↦ ?_, rfl, fun k ↦ ?_⟩, fun k hKKT ↦ ?_⟩
  · split_ifs with hcond
    · rfl
    · exfalso; apply hcond; simp [ceCon]
  · have hstep_gt : max ceParams.tol (ceParams.thetaMu * ‖vecMin (ceTrace.x k) (-ceTrace.z k)‖) <
        ‖vecMin (ceTrace.x (k + 1)) (-ceTrace.z (k + 1))‖ := by
      rw [norm_vecMin_ceTrace k, norm_vecMin_ceTrace (k + 1)]
      have h0 : ceParams.tol = 0 := rfl
      have hth : ceParams.thetaMu = 1 / 2 := rfl
      have hk := tSeq_mem_Icc k
      have hk1 := tSeq_mem_Icc (k + 1)
      have ha_succ : aSeq (k + 1) = 2 * aSeq k := by
        unfold aSeq; rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
      have ha4 := aSeq_ge_four k
      rw [h0, hth, max_eq_right (by linarith [tSeq_pos k])]
      linarith [hk.2, hk1.1]
    split_ifs with hcond
    · exact absurd hcond (not_le.2 hstep_gt)
    · change muSeq (k + 2) ∈ Set.Ioc 0 (ceParams.kappaMu * muSeq (k + 1))
      rw [muSeq_succ_succ k]
      exact ⟨mul_pos (by norm_num) (muSeq_pos (k + 1)), le_rfl⟩
  · have hmin_le : min ((ceTrace.x k).ofLp 0) ((-(ceTrace.z k)).ofLp 0) ≤ 0 := hKKT.2.2.2.2 0
    change min (tSeq k) ((-(ceTrace.z k)).ofLp 0) ≤ 0 at hmin_le
    rw [min_eq_left (tSeq_le_neg_z k)] at hmin_le
    exact not_lt.2 hmin_le (tSeq_pos k)

/-! ### 4. Main Counterexample Theorem -/

/-- Joint non-vacuity witness showing that all standing hypotheses of Section 4
(`ContDiff ℝ 1 f`, `ContDiff ℝ 1 c`, `∀ i, IsScalarBarrier (b i)`, `p.IsAdmissible`,
`p.tol = 0`, `IsSubproblemWellPosed f c b p`, and `IsRIPMGenerated f c b p tr`) are
simultaneously satisfied. -/
theorem exists_lemma42_standing_hyps_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (b : Fin 1 → ℝ → WithTop ℝ) (p : RIPMParams 1) (tr : RIPMTrace 1 1),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 c ∧ (∀ i : Fin 1, IsScalarBarrier (b i)) ∧
      p.IsAdmissible ∧ p.tol = 0 ∧ IsSubproblemWellPosed f c b p ∧
      IsRIPMGenerated f c b p tr :=
  ⟨ceObj, ceCon, ceBarrier, ceParams, ceTrace, contDiff_ceObj, contDiff_ceCon,
    fun _ ↦ isScalarBarrier_ceScalarBarrier, isAdmissible_ceParams, rfl, ceSubproblemWellPosed,
    ceTrace_isRIPMGenerated⟩

/-- Full counterexample to Lemma 4.2 (`TeX/Text/convergence.tex`, lines 34–46) without a lower
bound on barrier derivatives on `[δ, ∞)`: constructs $C^1$ functions `f, c`, a scalar barrier
`b₀(t) = -ln t - t^3 / 3`, admissible parameters `p` with `p.tol = 0`, and an infinite Algorithm
3.1 trajectory `tr` satisfying **all** standing assumptions `(A1)`, `(A2)`
(`IsSubproblemWellPosed`), and `IsRIPMGenerated`, for which `min{(tr.x k)_0, -(tr.z k)_0} → +∞`
and hence `¬ Tendsto (fun k ↦ vecMin (tr.x k) (-tr.z k)) atTop (𝓝 0)`. -/
theorem counterexample_lemma42_unbounded_deriv :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (b : Fin 1 → ℝ → WithTop ℝ) (p : RIPMParams 1) (tr : RIPMTrace 1 1),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 c ∧ (∀ i, IsScalarBarrier (b i)) ∧
      p.IsAdmissible ∧ p.tol = 0 ∧ IsSubproblemWellPosed f c b p ∧
      IsRIPMGenerated f c b p tr ∧
      Tendsto (fun k ↦ (vecMin (tr.x k) (-tr.z k)).ofLp 0) atTop atTop ∧
      ¬ Tendsto (fun k ↦ vecMin (tr.x k) (-tr.z k)) atTop (𝓝 0) := by
  have hatTop : Tendsto (fun k ↦ (vecMin (ceTrace.x k) (-ceTrace.z k)).ofLp 0) atTop atTop := by
    have ha_tendsto : Tendsto aSeq atTop atTop := by
      have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      have heq : aSeq = fun k : ℕ ↦ (4 : ℝ) * (2 : ℝ) ^ k := by
        ext k; unfold aSeq; rw [pow_add]; ring
      rw [heq]; exact hpow.const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono (fun k ↦ ?_) ha_tendsto
    rw [vecMin_ceTrace_apply]; exact (tSeq_mem_Icc k).1
  refine ⟨ceObj, ceCon, ceBarrier, ceParams, ceTrace, contDiff_ceObj, contDiff_ceCon,
    fun _ ↦ isScalarBarrier_ceScalarBarrier, isAdmissible_ceParams, rfl, ceSubproblemWellPosed,
    ceTrace_isRIPMGenerated, hatTop, fun hlim ↦ ?_⟩
  have hproj : Tendsto (fun k ↦ (vecMin (ceTrace.x k) (-ceTrace.z k)).ofLp 0) atTop (𝓝 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto.comp hlim
  exact not_tendsto_nhds_of_tendsto_atTop hatTop 0 hproj

end Papers.arxiv_2210_15825
