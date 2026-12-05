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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Joint Non-Vacuity Witnesses for Algorithm 3.1 (`arXiv:2210.15825v1`)

Concrete 1D (`n = 1, m = 1`) and 2D (`n = 2, m = 1`) central-path witnesses jointly inhabiting
`(A1)`, `(A2)` (`IsSubproblemWellPosed`), convex log barriers, `RIPMParams.IsAdmissible`, and
`IsRIPMGenerated` (`tol = 0`, bounded penalty/merit) or `IsRIPMFiniteTermination` (`tol = 1/4`).

## Main declarations

- `exists_admissible_ripmTrace_example`, `exists_admissible_ripmTrace_nondegenerate_fin2`,
  `exists_admissible_ripmFiniteTermination_fin2`,
  `exists_admissible_ripmStepSeq_posTol_feasible_limit_fin2`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_15825

private lemma isScalarBarrier_fin (k : ℕ) :
    ∀ _ : Fin k, IsScalarBarrier logScalarBarrier := fun _ ↦ isScalarBarrier_logScalarBarrier

private lemma norm_toLp1 (r : ℝ) : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ = |r| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma isSubproblemWellPosed_log1D (p : RIPMParams 1) :
    IsSubproblemWellPosed (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
      (fun x ↦ WithLp.toLp 2 (fun _ ↦ x.ofLp 0 - 1)) (fun _ ↦ logScalarBarrier) p := by
  intro ρ μ yHat hρ0 _ hμ0 _ _
  let y0 : ℝ := yHat.ofLp 0
  let φ : ℝ → ℝ := fun t ↦ t + (1 / (2 * ρ)) * (t - 1 + ρ * y0) ^ 2 - μ * Real.log t
  let C : ℝ := φ 1
  have hC_ge : 1 ≤ C := by
    have : 0 ≤ (1 / (2 * ρ)) * (1 - 1 + ρ * y0) ^ 2 := by positivity
    simp only [C, φ, Real.log_one, mul_zero, sub_zero]; linarith
  let δ : ℝ := min (1 / 2) (Real.exp (-((C + 1) / μ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  let M : ℝ := max 1 (max (2 * |1 - ρ * y0|) (8 * ρ * (μ + C + 1)))
  have h1_mem : (1 : ℝ) ∈ Set.Icc δ M :=
    ⟨(min_le_left _ _).trans (by norm_num), le_max_left _ _⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, h1_mem⟩
    ((continuousOn_id.add (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).add continuousOn_const).pow 2))).sub
      (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦
        ne_of_gt (lt_of_lt_of_le hδ_pos ht.1))))
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hδ_pos ht₀_mem.1
  have ht₀_le_C : φ t₀ ≤ C := ht₀_min h1_mem
  have hφ_min_all : ∀ t > 0, φ t₀ ≤ φ t := fun t ht ↦ by
    by_cases htδ : t < δ
    · have hmul : μ * Real.log t ≤ -(C + 1) := by
        calc μ * Real.log t ≤ μ * (-((C + 1) / μ)) := mul_le_mul_of_nonneg_left
              (by simpa using Real.log_le_log ht (htδ.le.trans (min_le_right _ _))) hμ0.le
          _ = -(C + 1) := by field_simp [hμ0.ne']
      have hsq : 0 ≤ (1 / (2 * ρ)) * (t - 1 + ρ * y0) ^ 2 := by positivity
      exact ht₀_le_C.trans (by dsimp only [φ]; linarith)
    · push Not at htδ
      by_cases htM : M < t
      · have h1t : 1 ≤ t := (le_max_left _ _).trans htM.le
        have h2a : 2 * |1 - ρ * y0| ≤ t :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans htM.le
        have h8ρ : 8 * ρ * (μ + C + 1) ≤ t :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans htM.le
        have hpos : 1 - ρ * y0 ≤ |1 - ρ * y0| := le_abs_self _
        have hneg : ρ * y0 - 1 ≤ |1 - ρ * y0| := by simpa [neg_sub] using neg_le_abs (1 - ρ * y0)
        have hquad : t ^ 2 / (8 * ρ) ≤ (1 / (2 * ρ)) * (t - 1 + ρ * y0) ^ 2 := by
          rw [show t ^ 2 / (8 * ρ) = (1 / (2 * ρ)) * (t / 2) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) (by positivity)
        have hdiv : μ + C + 1 ≤ t / (8 * ρ) := (le_div_iff₀ (by positivity)).2 (by linarith)
        have hmt : t * (μ + C + 1) ≤ t ^ 2 / (8 * ρ) :=
          (mul_le_mul_of_nonneg_left hdiv (by linarith)).trans_eq (by ring)
        have hlog : μ * Real.log t ≤ μ * t :=
          mul_le_mul_of_nonneg_left (le_trans (Real.log_le_sub_one_of_pos ht) (by linarith)) hμ0.le
        exact ht₀_le_C.trans (by dsimp only [φ]; nlinarith)
      · exact ht₀_min ⟨htδ, not_lt.1 htM⟩
  have hobj_eq : ∀ (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      0 < w.ofLp.1.ofLp 0 →
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.ofLp.1.ofLp 0 - 1) + ρ • (yHat - w.ofLp.2) = 0) →
      proximalBarrierObj (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
        (fun _ ↦ logScalarBarrier) ρ μ w = φ (w.ofLp.1.ofLp 0) := fun w hwt hweq ↦ by
    have hlam : w.ofLp.2.ofLp 0 = y0 + ρ⁻¹ * (w.ofLp.1.ofLp 0 - 1) := by
      have hi : (w.ofLp.1.ofLp 0 - 1) + ρ * (y0 - w.ofLp.2.ofLp 0) = 0 :=
        congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) hweq
      field_simp [hρ0.ne']; linarith
    have hnorm : ‖w.ofLp.2‖ ^ 2 = (y0 + ρ⁻¹ * (w.ofLp.1.ofLp 0 - 1)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs] using congrArg (· ^ 2) hlam
    have hbar : realPart (coordBarrier (fun _ : Fin 1 ↦ logScalarBarrier)) w.ofLp.1 =
        -Real.log (w.ofLp.1.ofLp 0) := by
      rw [realPart_coordBarrier_eq_sum (isScalarBarrier_fin 1) (fun i ↦ by fin_cases i; exact hwt),
        Fin.sum_univ_one, realPart_def]
      rw [logScalarBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd hwt h, WithTop.untopD_coe]
    rw [proximalBarrierObj_apply, hnorm, hbar]; dsimp only [φ]; field_simp [hρ0.ne']; ring
  let w₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ t₀), WithLp.toLp 2 (fun _ ↦ y0 + ρ⁻¹ * (t₀ - 1)))
  have hw₀_eq : proximalBarrierEqCon (fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ ↦ x.ofLp 0 - 1)) ρ yHat w₀ = 0 := by
    rw [proximalBarrierEqCon_apply]; ext i; fin_cases i
    simp [w₀, y0]; field_simp [hρ0.ne']; ring
  refine ⟨w₀, ⟨(effectiveDom_coordBarrier (isScalarBarrier_fin 1)).superset
      fun i ↦ by fin_cases i; exact ht₀_pos, hw₀_eq⟩, fun w ⟨hw_dom, hw_eq⟩ ↦ ?_⟩
  have hwt : 0 < w.ofLp.1.ofLp 0 :=
    (effectiveDom_coordBarrier (isScalarBarrier_fin 1)).subset hw_dom 0
  exact (hobj_eq w₀ ht₀_pos hw₀_eq).trans_le
    ((hφ_min_all (w.ofLp.1.ofLp 0) hwt).trans_eq (hobj_eq w hwt hw_eq).symm)

/-- Non-vacuity witness: on `min_{x ≥ 0} { x | x - 1 = 0 }` with `b_0(t) = -ln t` and `tol = 0`,
`(A1)`, `(A2)`, `IsAdmissible`, and `IsRIPMGenerated` hold on `x^k = 1`, `μ_k = (1/2)^k` (`k ≥ 1`),
`ρ_k = 1`, with feasible `x^0`, convergent primal sequence, and bounded dual sequences. -/
theorem exists_admissible_ripmTrace_example :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (b : Fin 1 → ℝ → WithTop ℝ) (p : RIPMParams 1) (tr : RIPMTrace 1 1),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 c ∧ (∀ i, IsScalarBarrier (b i)) ∧
      (∀ i, ConvexOn ℝ (Set.Ioi 0) (realPart (b i))) ∧
      p.IsAdmissible ∧ p.tol = 0 ∧ IsSubproblemWellPosed f c b p ∧
      IsRIPMGenerated f c b p tr ∧ IsNLPFeasible c (tr.x 0) ∧
      Tendsto tr.x atTop (𝓝 (tr.x 0)) ∧
      Bornology.IsBounded (Set.range tr.y) ∧ Bornology.IsBounded (Set.range tr.z) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0
  let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ x.ofLp 0 - 1)
  let b : Fin 1 → ℝ → WithTop ℝ := fun _ ↦ logScalarBarrier
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let p : RIPMParams 1 :=
    { eps0 := 1, rho0 := 1, mu0 := 1, kappaRho := 1 / 2, kappaMu := 1 / 2, kappaEps := 1 / 2,
      thetaRho := 1 / 2, thetaMu := 1 / 4, safeguardSet := Y, tol := 0 }
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let muSeq : ℕ → ℝ | 0 => 1 | k + 1 => (1 / 2 : ℝ) ^ k
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 (fun _ ↦ muSeq k - 1)
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 (fun _ ↦ -muSeq k)
  let tr : RIPMTrace 1 1 :=
    { x := fun _ ↦ x₁, y := ySeq, z := zSeq, yHat := ySeq, lam := ySeq,
      rho := fun _ ↦ 1, mu := muSeq }
  have hf_diff : ContDiff ℝ 1 f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hc_diff : ContDiff ℝ 1 c := by
    rw [show c = fun x ↦ x - WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) by ext x i; fin_cases i; simp [c]]
    exact ContDiff.sub contDiff_id contDiff_const
  have hb_bar : ∀ i, IsScalarBarrier (b i) := fun _ ↦ isScalarBarrier_logScalarBarrier
  have hp_adm : p.IsAdmissible := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩, Metric.isBounded_closedBall, le_rfl⟩ <;>
      norm_num [p]
  have hmu_pos : ∀ k, 0 < muSeq k | 0 => zero_lt_one | k + 1 => by positivity
  have hmu_le_one : ∀ k, muSeq k ≤ 1
    | 0 => le_rfl | k + 1 => pow_le_one₀ (by norm_num) (by norm_num)
  have hyHat : ∀ k, tr.yHat k ∈ Y := fun k ↦ by
    change ySeq k ∈ Y; rw [Metric.mem_closedBall, dist_zero_right, norm_toLp1, abs_le]
    constructor <;> linarith [hmu_pos k, hmu_le_one k]
  have hx₁_pos : ∀ l : Fin 1, 0 < x₁.ofLp l := fun l ↦ by fin_cases l; simp [x₁]
  have hgrad0 : ∀ k, ∇ f x₁ + (fderiv ℝ c x₁).adjoint (tr.y k) + tr.mu k • barrierGrad b x₁ =
      0 := fun k ↦ by
    ext i; fin_cases i
    rw [(hasGradientAt_coord (0 : Fin 1) x₁).gradient,
      adjoint_fderiv_eq_sum_smul_gradient (hc_diff.differentiable one_ne_zero x₁),
      Fin.sum_univ_one, (hasGradientAt_iff_hasFDerivAt.2
        ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord (0 : Fin 1) x₁)).sub_const
          1)).gradient]
    simp [tr, ySeq, x₁, b, barrierGrad_apply hb_bar hx₁_pos,
      deriv_realPart_logScalarBarrier zero_lt_one]
  have hstep_sub : ∀ k, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k)
      (p.innerTol k) (tr.x k) (tr.lam k) (tr.y k) := fun k ↦ by
    refine ⟨(effectiveDom_coordBarrier hb_bar).superset hx₁_pos, ?_, ?_⟩
    · rw [gradient_proximalBarrierObj_add_adjoint (hf_diff.differentiable one_ne_zero x₁)
        (hc_diff.differentiable one_ne_zero x₁) hb_bar hx₁_pos]
      simp [hgrad0 k, tr, (RIPMParams.innerTol_pos hp_adm k).le]
    · have hc0 : proximalBarrierEqCon c (tr.rho k) (tr.yHat k) (WithLp.toLp 2 (tr.x k, tr.lam k)) =
          0 := by ext i; fin_cases i; simp [proximalBarrierEqCon_apply, tr, c, x₁]
      rw [hc0, norm_zero]; exact (RIPMParams.innerTol_pos hp_adm k).le
  have hz_eq : ∀ k, tr.z k = tr.mu k • barrierGrad b (tr.x k) := fun k ↦ by
    ext i; fin_cases i; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      barrierGrad_apply hb_bar hx₁_pos, deriv_realPart_logScalarBarrier (hx₁_pos 0)]
    simp [tr, zSeq, x₁]
  have hc_zero : c x₁ = 0 := by ext i; fin_cases i; simp [c, x₁]
  have hstep_seq : IsRIPMStepSeq f c b p tr := by
    refine ⟨rfl, rfl, hyHat, hstep_sub, hz_eq, rfl, fun k ↦ ?_, rfl, fun k ↦ ?_⟩
    · simp [tr, hc_zero]
    · have hvmin : ∀ j, vecMin x₁ (-zSeq j) = WithLp.toLp 2 (fun _ ↦ muSeq j) :=
        fun j ↦ by ext i; fin_cases i; simp [vecMin_apply, x₁, zSeq, min_eq_right (hmu_le_one j)]
      have hstep2 : ∀ j, muSeq (j + 2) = (1 / 2 : ℝ) * muSeq (j + 1) :=
        fun j ↦ by simp [muSeq, pow_succ']; ring
      have hnot : ¬ muSeq (k + 1) ≤ max 0 ((1 / 4 : ℝ) * muSeq k) := by
        cases k with | zero => simp [muSeq]; norm_num | succ k =>
          rw [hstep2 k]; intro hle
          rcases le_max_iff.1 hle with h | h <;> linarith [hmu_pos (k + 1)]
      simp only [tr, hvmin, norm_toLp1, abs_of_pos (hmu_pos _), p, hnot, ↓reduceIte, mem_Ioc,
        hstep2 k]
      exact ⟨mul_pos (by norm_num) (hmu_pos (k + 1)), le_rfl⟩
  have hnot_kkt : ∀ k, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k) := fun k hkkt ↦ by
    have hmin : min (1 : ℝ) (muSeq k) ≤ 0 := by simpa [tr, x₁, zSeq, p] using hkkt.2.2.2.2 0
    rw [min_eq_right (hmu_le_one k)] at hmin; linarith [hmu_pos k]
  have hbdd_seq : ∀ s : ℕ → ℝ, (∀ k, |s k| ≤ 1) →
      Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ s k)) :=
    fun s hs ↦ Metric.isBounded_closedBall.subset (by
      rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, norm_toLp1]; exact hs k)
  exact ⟨f, c, b, p, tr, hf_diff, hc_diff, hb_bar, fun _ ↦ convexOn_realPart_logScalarBarrier,
    hp_adm, rfl, isSubproblemWellPosed_log1D p, ⟨hstep_seq, hnot_kkt⟩,
    ⟨fun i ↦ (hx₁_pos i).le, hc_zero⟩, tendsto_const_nhds,
    hbdd_seq (fun j ↦ muSeq j - 1)
      (fun j ↦ abs_le.2 ⟨by linarith [hmu_pos j], by linarith [hmu_le_one j]⟩),
    hbdd_seq (fun j ↦ -muSeq j)
      (fun j ↦ abs_le.2 ⟨by linarith [hmu_le_one j], by linarith [hmu_pos j]⟩)⟩

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private lemma norm_vec2_eq (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [vec2, Real.norm_eq_abs, sq_abs]
private lemma norm_vec2_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : ‖vec2 a b‖ ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  rw [norm_vec2_eq, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs a, sq_abs b, sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2,
    sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]

private noncomputable def wFin2F (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 + (1 / 2 : ℝ) * (x.ofLp 1) ^ 2
private noncomputable def wFin2C (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp 0 - 1)
private noncomputable def wFin2Mu : ℕ → ℝ | 0 => 1 | k + 1 => (1 / 4 : ℝ) ^ k
private noncomputable def wFin2S : ℕ → ℝ | 0 => 1 | k + 1 => (1 / 2 : ℝ) ^ k
private noncomputable def wFin2Tr : RIPMTrace 2 1 where
  x k := vec2 1 (wFin2S k)
  y k := WithLp.toLp 2 (fun _ ↦ wFin2Mu k - 1)
  z k := vec2 (-wFin2Mu k) (-wFin2S k)
  yHat k := WithLp.toLp 2 (fun _ ↦ wFin2Mu k - 1)
  lam k := WithLp.toLp 2 (fun _ ↦ wFin2Mu k - 1)
  rho _ := 1
  mu := wFin2Mu

private lemma wFin2S_pos : ∀ k, 0 < wFin2S k | 0 => zero_lt_one | k + 1 => pow_pos (by norm_num) k
private lemma wFin2S_le : ∀ k, wFin2S k ≤ 1
  | 0 => le_rfl | k + 1 => pow_le_one₀ (by norm_num) (by norm_num)
private lemma wFin2S_sq : ∀ k, wFin2S k ^ 2 = wFin2Mu k
  | 0 => by norm_num [wFin2S, wFin2Mu]
  | k + 1 => by simp only [wFin2S, wFin2Mu]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
private lemma wFin2Mu_pos (k : ℕ) : 0 < wFin2Mu k := by
  rw [← wFin2S_sq k]; exact sq_pos_of_pos (wFin2S_pos k)
private lemma wFin2Mu_le_s (k : ℕ) : wFin2Mu k ≤ wFin2S k := by
  rw [← wFin2S_sq k, sq]; exact mul_le_of_le_one_left (wFin2S_pos k).le (wFin2S_le k)
private lemma wFin2Mu_le (k : ℕ) : wFin2Mu k ≤ 1 := (wFin2Mu_le_s k).trans (wFin2S_le k)

private lemma wFin2_cd_f : ContDiff ℝ 1 wFin2F :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
private lemma wFin2_cd_c : ContDiff ℝ 1 wFin2C := by
  have heq : wFin2C = (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap ∘
      (fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ x.ofLp 0 - 1) := by ext x i; rfl
  rw [heq]
  exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const)

private lemma wFin2_c0 (k : ℕ) : wFin2C (wFin2Tr.x k) = 0 := by
  ext i; fin_cases i; simp [wFin2C, wFin2Tr, vec2]

private lemma wFin2_x_pos (k : ℕ) : ∀ l : Fin 2, 0 < (wFin2Tr.x k).ofLp l := fun l ↦ by
  fin_cases l <;> [simp [wFin2Tr, vec2]; exact wFin2S_pos k]

private lemma wFin2_grad0 (k : ℕ) :
    ∇ wFin2F (wFin2Tr.x k) + (fderiv ℝ wFin2C (wFin2Tr.x k)).adjoint (wFin2Tr.y k) +
      wFin2Tr.mu k • barrierGrad (fun _ ↦ logScalarBarrier) (wFin2Tr.x k) = 0 := by
  set xk := wFin2Tr.x k
  have hgf : ∇ wFin2F xk = vec2 1 (wFin2S k) := by
    have hf1 : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x.ofLp 1) ^ 2)
        (wFin2S k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) xk := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord 1 xk)).pow 2).const_mul
        (1 / 2 : ℝ) using 1
      ext v; simp [xk, wFin2Tr, vec2, EuclideanSpace.inner_single_left]; ring
    have hsum : HasGradientAt wFin2F
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          wFin2S k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) xk := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord 0 xk)).fun_add
        (hasGradientAt_iff_hasFDerivAt.1 hf1)
    rw [hsum.gradient]; ext i; fin_cases i <;> simp [vec2]
  have hgc : ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (wFin2C x).ofLp 0) xk =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    (hasGradientAt_iff_hasFDerivAt.2
      ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord 0 xk)).sub_const 1)).gradient
  rw [hgf, adjoint_fderiv_eq_sum_smul_gradient (wFin2_cd_c.differentiable one_ne_zero xk),
    Fin.sum_univ_one, hgc]
  ext i; fin_cases i
  · have hb0 : (barrierGrad (fun _ ↦ logScalarBarrier) xk).ofLp 0 = -1 := by
      rw [barrierGrad_apply (isScalarBarrier_fin 2) (wFin2_x_pos k),
        show xk.ofLp 0 = 1 by simp [xk, wFin2Tr, vec2],
        deriv_realPart_logScalarBarrier zero_lt_one, inv_one]
    simp [wFin2Tr, vec2, hb0]
  · have hb1 : (barrierGrad (fun _ ↦ logScalarBarrier) xk).ofLp 1 = -(wFin2S k)⁻¹ := by
      rw [barrierGrad_apply (isScalarBarrier_fin 2) (wFin2_x_pos k),
        show xk.ofLp 1 = wFin2S k by simp [xk, wFin2Tr, vec2],
        deriv_realPart_logScalarBarrier (wFin2S_pos k)]
    change (vec2 1 (wFin2S k)).ofLp 1 +
        (wFin2Tr.y k).ofLp 0 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 +
        wFin2Tr.mu k * (barrierGrad (fun _ ↦ logScalarBarrier) xk).ofLp 1 = 0
    have hs0 : wFin2S k ≠ 0 := (wFin2S_pos k).ne'
    have hsing : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
    rw [hb1, hsing]; simp only [wFin2Tr, vec2, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
      add_zero]
    rw [← wFin2S_sq k]; field_simp [hs0]; ring

private lemma wFin2_z_eq (k : ℕ) :
    wFin2Tr.z k = wFin2Tr.mu k • barrierGrad (fun _ ↦ logScalarBarrier) (wFin2Tr.x k) := by
  ext i; fin_cases i
  · change (wFin2Tr.z k).ofLp 0 =
        wFin2Tr.mu k * (barrierGrad (fun _ ↦ logScalarBarrier) (wFin2Tr.x k)).ofLp 0
    rw [barrierGrad_apply (isScalarBarrier_fin 2) (wFin2_x_pos k),
      show (wFin2Tr.x k).ofLp 0 = 1 by simp [wFin2Tr, vec2],
      deriv_realPart_logScalarBarrier zero_lt_one, inv_one]; simp [wFin2Tr, vec2]
  · change (wFin2Tr.z k).ofLp 1 =
        wFin2Tr.mu k * (barrierGrad (fun _ ↦ logScalarBarrier) (wFin2Tr.x k)).ofLp 1
    rw [barrierGrad_apply (isScalarBarrier_fin 2) (wFin2_x_pos k),
      show (wFin2Tr.x k).ofLp 1 = wFin2S k by simp [wFin2Tr, vec2],
      deriv_realPart_logScalarBarrier (wFin2S_pos k)]
    have hs0 : wFin2S k ≠ 0 := (wFin2S_pos k).ne'
    simp only [wFin2Tr, vec2, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← wFin2S_sq k]; field_simp [hs0]

private lemma wFin2_subKKT (p : RIPMParams 1) (hp : p.IsAdmissible) (k : ℕ) :
    IsSubproblemEpsKKT wFin2F wFin2C (fun _ ↦ logScalarBarrier) (wFin2Tr.rho k) (wFin2Tr.mu k)
      (wFin2Tr.yHat k) (p.innerTol k) (wFin2Tr.x k) (wFin2Tr.lam k) (wFin2Tr.y k) := by
  refine ⟨(effectiveDom_coordBarrier (isScalarBarrier_fin 2)).superset (wFin2_x_pos k), ?_, ?_⟩
  · rw [gradient_proximalBarrierObj_add_adjoint (wFin2_cd_f.differentiable one_ne_zero _)
      (wFin2_cd_c.differentiable one_ne_zero _) (isScalarBarrier_fin 2) (wFin2_x_pos k),
      wFin2_grad0 k, show wFin2Tr.rho k • (wFin2Tr.lam k - wFin2Tr.y k) = 0 by simp [wFin2Tr],
      show (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 1)))) = 0 from
        rfl, norm_zero]
    exact (RIPMParams.innerTol_pos hp k).le
  · have hc0 : proximalBarrierEqCon wFin2C (wFin2Tr.rho k) (wFin2Tr.yHat k)
        (WithLp.toLp 2 (wFin2Tr.x k, wFin2Tr.lam k)) = 0 := by
      ext i; fin_cases i; simp [proximalBarrierEqCon_apply, wFin2Tr, wFin2C, vec2]
    rw [hc0, norm_zero]; exact (RIPMParams.innerTol_pos hp k).le

private lemma wFin2_yHat_mem (k : ℕ) :
    wFin2Tr.yHat k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [wFin2Tr]; rw [norm_toLp1, abs_le]
  constructor <;> linarith [wFin2Mu_pos k, wFin2Mu_le k]

private lemma wFin2_vecMin (k : ℕ) :
    vecMin (wFin2Tr.x k) (-wFin2Tr.z k) = vec2 (wFin2Mu k) (wFin2S k) := by
  ext i; fin_cases i <;> simp [vecMin_apply, wFin2Tr, vec2, min_eq_right (wFin2Mu_le k)]

private lemma isSubproblemWellPosed_fin2 (p : RIPMParams 1) :
    IsSubproblemWellPosed wFin2F wFin2C (fun _ ↦ logScalarBarrier) p := by
  intro ρ μ yHat hρ0 hρ hμ0 hμ hyHat
  let f1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u.ofLp 0
  let c1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun u ↦ WithLp.toLp 2 (fun _ ↦ u.ofLp 0 - 1)
  obtain ⟨w1, ⟨hw1_dom, hw1_eq⟩, hw1_min⟩ :=
    isSubproblemWellPosed_log1D p ρ μ yHat hρ0 hρ hμ0 hμ hyHat
  have ht1 : 0 < w1.ofLp.1.ofLp 0 :=
    (effectiveDom_coordBarrier (isScalarBarrier_fin 1)).subset hw1_dom 0
  let ψ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - μ * Real.log s
  have hψ : ∀ s > 0, ψ (Real.sqrt μ) ≤ ψ s := fun s hs ↦ by
    have hlog : Real.log s ≤ Real.log (Real.sqrt μ) + (s - Real.sqrt μ) / Real.sqrt μ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hs (Real.sqrt_pos.2 hμ0))
      rw [Real.log_div hs.ne' (Real.sqrt_pos.2 hμ0).ne'] at h1
      have heq : s / Real.sqrt μ - 1 = (s - Real.sqrt μ) / Real.sqrt μ := by
        field_simp [(Real.sqrt_pos.2 hμ0).ne']
      linarith
    have hmul : μ * Real.log s ≤ μ * Real.log (Real.sqrt μ) + Real.sqrt μ * (s - Real.sqrt μ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog hμ0.le
      have h2 : μ * ((s - Real.sqrt μ) / Real.sqrt μ) = Real.sqrt μ * (s - Real.sqrt μ) := by
        calc μ * ((s - Real.sqrt μ) / Real.sqrt μ)
            = (Real.sqrt μ * Real.sqrt μ) * ((s - Real.sqrt μ) / Real.sqrt μ) := by
                rw [Real.mul_self_sqrt hμ0.le]
          _ = Real.sqrt μ * (s - Real.sqrt μ) := by field_simp [(Real.sqrt_pos.2 hμ0).ne']
      linarith
    have hq : (1 / 2 : ℝ) * (Real.sqrt μ) ^ 2 + Real.sqrt μ * (s - Real.sqrt μ) ≤
        (1 / 2 : ℝ) * s ^ 2 := by nlinarith [sq_nonneg (s - Real.sqrt μ)]
    dsimp only [ψ]; linarith
  let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (w1.ofLp.1.ofLp 0) (Real.sqrt μ)
  let w₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (x₀, w1.ofLp.2)
  have hx₀ : ∀ i : Fin 2, 0 < x₀.ofLp i := fun i ↦ by
    fin_cases i <;> [simpa [x₀, vec2] using ht1; simpa [x₀, vec2] using Real.sqrt_pos.2 hμ0]
  have hw₀_eq : proximalBarrierEqCon wFin2C ρ yHat w₀ = 0 := by
    rw [proximalBarrierEqCon_apply]; ext i; fin_cases i
    have h0 : (c1 w1.ofLp.1 + ρ • (yHat - w1.ofLp.2)).ofLp 0 = 0 := by
      rw [← proximalBarrierEqCon_apply, hw1_eq, WithLp.ofLp_zero, Pi.zero_apply]
    simpa [w₀, x₀, vec2, c1, wFin2C] using h0
  have hsplit : ∀ (w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      (∀ i : Fin 2, 0 < w.ofLp.1.ofLp i) →
      proximalBarrierObj wFin2F (fun _ ↦ logScalarBarrier) ρ μ w =
        proximalBarrierObj f1 (fun _ ↦ logScalarBarrier) ρ μ
          (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.ofLp.1.ofLp 0), w.ofLp.2)) +
        ψ (w.ofLp.1.ofLp 1) := fun w hwp ↦ by
    have hb_2 : realPart (coordBarrier (fun _ : Fin 2 ↦ logScalarBarrier)) w.ofLp.1 =
        -Real.log (w.ofLp.1.ofLp 0) + -Real.log (w.ofLp.1.ofLp 1) := by
      rw [realPart_coordBarrier_eq_sum (isScalarBarrier_fin 2) hwp, Fin.sum_univ_two,
        realPart_def, realPart_def, logScalarBarrier_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (hwp 0) h, WithTop.untopD_coe,
        logScalarBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hwp 1) h, WithTop.untopD_coe]
    have hb_1 : realPart (coordBarrier (fun _ : Fin 1 ↦ logScalarBarrier))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.ofLp.1.ofLp 0)) = -Real.log (w.ofLp.1.ofLp 0) := by
      rw [realPart_coordBarrier_eq_sum (isScalarBarrier_fin 1)
          (fun i ↦ by fin_cases i; exact hwp 0), Fin.sum_univ_one, realPart_def,
        logScalarBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hwp 0) h, WithTop.untopD_coe]
    simp only [proximalBarrierObj_apply, hb_2, hb_1, wFin2F, f1, ψ]; ring
  refine ⟨w₀, ⟨(effectiveDom_coordBarrier (isScalarBarrier_fin 2)).superset hx₀, hw₀_eq⟩,
    fun w ⟨hwd, hwe⟩ ↦ ?_⟩
  have hwp : ∀ i : Fin 2, 0 < w.ofLp.1.ofLp i :=
    (effectiveDom_coordBarrier (isScalarBarrier_fin 2)).subset hwd
  let w' : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.ofLp.1.ofLp 0), w.ofLp.2)
  have hw'd : w'.ofLp.1 ∈ effectiveDom (coordBarrier (fun _ : Fin 1 ↦ logScalarBarrier)) :=
    (effectiveDom_coordBarrier (isScalarBarrier_fin 1)).superset
      fun i ↦ by fin_cases i; exact hwp 0
  have hw'e : proximalBarrierEqCon c1 ρ yHat w' = 0 := by
    rw [proximalBarrierEqCon_apply]; ext i; fin_cases i
    simpa [w', c1, wFin2C] using congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) hwe
  have hw₀_w1 : WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ w₀.ofLp.1.ofLp 0), w₀.ofLp.2) =
      w1 := by apply (WithLp.equiv 2 _).injective; ext i <;> [fin_cases i; fin_cases i] <;> rfl
  change proximalBarrierObj wFin2F (fun _ ↦ logScalarBarrier) ρ μ w₀ ≤
    proximalBarrierObj wFin2F (fun _ ↦ logScalarBarrier) ρ μ w
  rw [hsplit w₀ hx₀, hsplit w hwp, hw₀_w1]
  exact add_le_add (hw1_min ⟨hw'd, hw'e⟩) (by simpa [w₀, x₀, vec2] using hψ _ (hwp 1))

private lemma wFin2_mu_not_le (k : ℕ) {tol : ℝ}
    (htol : tol < ‖vecMin (wFin2Tr.x (k + 1)) (-wFin2Tr.z (k + 1))‖) :
    ¬ ‖vecMin (wFin2Tr.x (k + 1)) (-wFin2Tr.z (k + 1))‖ ≤
      max tol ((1 / 8 : ℝ) * ‖vecMin (wFin2Tr.x k) (-wFin2Tr.z k)‖) := by
  have hvmin_ge : wFin2S (k + 1) ≤ ‖vecMin (wFin2Tr.x (k + 1)) (-wFin2Tr.z (k + 1))‖ := by
    rw [wFin2_vecMin, norm_vec2_eq]
    have hle : wFin2S (k + 1) ^ 2 ≤ wFin2Mu (k + 1) ^ 2 + wFin2S (k + 1) ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hle))
  have hnorm_le : ‖vecMin (wFin2Tr.x k) (-wFin2Tr.z k)‖ ≤ 2 * wFin2S k := by
    rw [wFin2_vecMin]
    exact norm_vec2_le ((abs_of_pos (wFin2Mu_pos k)).trans_le (wFin2Mu_le_s k))
      (abs_of_pos (wFin2S_pos k)).le
  have hle_s : (1 / 2 : ℝ) * wFin2S k ≤ wFin2S (k + 1) := by
    cases k with
    | zero => norm_num [wFin2S]
    | succ k =>
      have heq : wFin2S (k + 2) = (1 / 2 : ℝ) * wFin2S (k + 1) := by
        change (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k; rw [pow_succ']
      rw [heq]
  intro hle; rcases le_max_iff.1 hle with h | h
  · exact absurd (htol.trans_le h) (lt_irrefl _)
  · have h1 : wFin2S (k + 1) ≤ (1 / 8 : ℝ) * (2 * wFin2S k) :=
      hvmin_ge.trans (h.trans (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)))
    linarith [wFin2S_pos k]

private lemma wFin2_mu_upd (k : ℕ) {tol : ℝ}
    (htol : tol < ‖vecMin (wFin2Tr.x (k + 1)) (-wFin2Tr.z (k + 1))‖) :
    if ‖vecMin (wFin2Tr.x (k + 1)) (-wFin2Tr.z (k + 1))‖ ≤
        max tol ((1 / 8 : ℝ) * ‖vecMin (wFin2Tr.x k) (-wFin2Tr.z k)‖) then
      wFin2Tr.mu (k + 2) = wFin2Tr.mu (k + 1)
    else wFin2Tr.mu (k + 2) ∈ Set.Ioc 0 ((1 / 4 : ℝ) * wFin2Tr.mu (k + 1)) := by
  have hmu2 : wFin2Tr.mu (k + 2) = (1 / 4 : ℝ) * wFin2Tr.mu (k + 1) := by
    simp only [wFin2Tr, wFin2Mu]; rw [pow_succ']
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (wFin2_mu_not_le k htol), hmu2]
  exact ⟨mul_pos (by norm_num) (wFin2Mu_pos (k + 1)), le_rfl⟩

/-- Non-degenerate 2D joint witness (`n = 2, m = 1`, `tol = 0`): strictly interior iterates
`x^0 = (1, 1)`, `x^{k+1} = (1, (1/2)^k) → x^* = (1, 0) ≠ x^0`, `(A1)`, `(A2)`, `IsAdmissible`,
`IsRIPMGenerated`, bounded duals, `1 ≤ tr.rho k`, and bounded merit function all hold jointly. -/
theorem exists_admissible_ripmTrace_nondegenerate_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (b : Fin 2 → ℝ → WithTop ℝ) (p : RIPMParams 1) (tr : RIPMTrace 2 1)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 c ∧ (∀ i, IsScalarBarrier (b i)) ∧
      (∀ i, ConvexOn ℝ (Set.Ioi 0) (realPart (b i))) ∧ p.IsAdmissible ∧ p.tol = 0 ∧
      IsSubproblemWellPosed f c b p ∧ IsRIPMGenerated f c b p tr ∧ IsNLPFeasible c xStar ∧
      Tendsto tr.x atTop (𝓝 xStar) ∧ tr.x 0 ≠ xStar ∧
      Bornology.IsBounded (Set.range tr.y) ∧ Bornology.IsBounded (Set.range tr.z) ∧
      (∀ k, (1 : ℝ) ≤ tr.rho k) ∧
      (∃ B : ℝ, ∀ k,
        f (tr.x k) + (1 / (2 * tr.rho k)) * ‖c (tr.x k) + tr.rho k • tr.yHat k‖ ^ 2 ≤ B) := by
  let p : RIPMParams 1 :=
    { eps0 := 1, rho0 := 1, mu0 := 1, kappaRho := 1 / 2, kappaMu := 1 / 4, kappaEps := 1 / 2,
      thetaRho := 1 / 2, thetaMu := 1 / 8, safeguardSet := Metric.closedBall 0 2, tol := 0 }
  let xStar : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have hp_adm : p.IsAdmissible := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩, Metric.isBounded_closedBall, le_rfl⟩ <;>
      norm_num [p]
  have hvmin_pos : ∀ k, 0 < ‖vecMin (wFin2Tr.x k) (-wFin2Tr.z k)‖ := fun k ↦ by
    rw [wFin2_vecMin, norm_vec2_eq, Real.sqrt_pos]
    exact add_pos (sq_pos_of_pos (wFin2Mu_pos k)) (sq_pos_of_pos (wFin2S_pos k))
  have hstep_seq : IsRIPMStepSeq wFin2F wFin2C (fun _ ↦ logScalarBarrier) p wFin2Tr := by
    refine ⟨rfl, rfl, wFin2_yHat_mem, wFin2_subKKT p hp_adm, wFin2_z_eq, rfl, fun k ↦ ?_, rfl,
      fun k ↦ ?_⟩
    · rw [wFin2_c0, wFin2_c0, norm_zero, ite_eq_left_iff.mpr fun h ↦ absurd
        (le_max_of_le_left (show p.tol ≤ (0 : ℝ) by norm_num [p])) h]; rfl
    · dsimp only [p]; exact wFin2_mu_upd k (hvmin_pos (k + 1))
  have hnot_kkt : ∀ k, ¬ IsEpsKKTTriple wFin2F wFin2C p.tol
      (wFin2Tr.x k) (wFin2Tr.y k) (wFin2Tr.z k) := fun k hkkt ↦ by
    have hmin : min (wFin2S k) (wFin2S k) ≤ 0 := by
      simpa [wFin2Tr, vec2, p] using hkkt.2.2.2.2 1
    rw [min_self] at hmin; linarith [wFin2S_pos k]
  have htend : Tendsto wFin2Tr.x atTop (𝓝 xStar) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hcont : Continuous (fun s : ℝ ↦ vec2 1 s) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    have hpows : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (hcont.continuousAt.tendsto.comp hpows).congr (fun k ↦ rfl)
  have hne : wFin2Tr.x 0 ≠ xStar := fun h ↦ by
    have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h
    simp [wFin2Tr, wFin2S, vec2, xStar] at h1
  have hbdd_y : Bornology.IsBounded (Set.range wFin2Tr.y) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset
      (by rintro _ ⟨k, rfl⟩; exact wFin2_yHat_mem k)
  have hbdd_z : Bornology.IsBounded (Set.range wFin2Tr.z) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset (by
      rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      have hz : ‖wFin2Tr.z k‖ ≤ 2 * (1 : ℝ) := norm_vec2_le
        ((abs_neg _).trans_le ((abs_of_pos (wFin2Mu_pos k)).trans_le (wFin2Mu_le k)))
        ((abs_neg _).trans_le ((abs_of_pos (wFin2S_pos k)).trans_le (wFin2S_le k)))
      linarith)
  have hmerit : ∃ B : ℝ, ∀ k, wFin2F (wFin2Tr.x k) + (1 / (2 * wFin2Tr.rho k)) *
      ‖wFin2C (wFin2Tr.x k) + wFin2Tr.rho k • wFin2Tr.yHat k‖ ^ 2 ≤ B := by
    refine ⟨7 / 2, fun k ↦ ?_⟩
    have hf_le : wFin2F (wFin2Tr.x k) ≤ 3 / 2 := by
      have hs1 : wFin2S k ^ 2 ≤ 1 := by nlinarith [wFin2S_pos k, wFin2S_le k]
      simp only [wFin2F, wFin2Tr, vec2, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hy_sq : ‖wFin2Tr.yHat k‖ ^ 2 ≤ 4 := by
      have hy : ‖wFin2Tr.yHat k‖ ≤ 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using wFin2_yHat_mem k
      nlinarith [norm_nonneg (wFin2Tr.yHat k)]
    have hrho1 : wFin2Tr.rho k = 1 := rfl
    rw [wFin2_c0 k, zero_add, hrho1, one_smul]; linarith
  exact ⟨wFin2F, wFin2C, fun _ ↦ logScalarBarrier, p, wFin2Tr, xStar, wFin2_cd_f, wFin2_cd_c,
    fun _ ↦ isScalarBarrier_logScalarBarrier, fun _ ↦ convexOn_realPart_logScalarBarrier,
    hp_adm, rfl, isSubproblemWellPosed_fin2 p, ⟨hstep_seq, hnot_kkt⟩,
    ⟨fun i ↦ by fin_cases i <;> simp [xStar, vec2],
      by ext i; fin_cases i; simp [wFin2C, xStar, vec2]⟩,
    htend, hne, hbdd_y, hbdd_z, fun _ ↦ le_rfl, hmerit⟩

/-- Non-degenerate 2D finite-termination witness (`n = 2, m = 1`, `tol = 1/4`): the 2D central-path
trajectory terminates finitely (`IsRIPMFiniteTermination`) at some outer iteration `K`. -/
theorem exists_admissible_ripmFiniteTermination_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (b : Fin 2 → ℝ → WithTop ℝ) (p : RIPMParams 1) (tr : RIPMTrace 2 1),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 c ∧ (∀ i, IsScalarBarrier (b i)) ∧
      (∀ i, ConvexOn ℝ (Set.Ioi 0) (realPart (b i))) ∧ p.IsAdmissible ∧ 0 < p.tol ∧
      IsSubproblemWellPosed f c b p ∧ ∃ K, IsRIPMFiniteTermination f c b p K tr := by
  let p : RIPMParams 1 :=
    { eps0 := 1, rho0 := 1, mu0 := 1, kappaRho := 1 / 2, kappaMu := 1 / 4, kappaEps := 1 / 2,
      thetaRho := 1 / 2, thetaMu := 1 / 8, safeguardSet := Metric.closedBall 0 2, tol := 1 / 4 }
  have hp_adm : p.IsAdmissible := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩, Metric.isBounded_closedBall, ?_⟩ <;>
      norm_num [p]
  have hkkt3 : IsEpsKKTTriple wFin2F wFin2C p.tol (wFin2Tr.x 3) (wFin2Tr.y 3) (wFin2Tr.z 3) := by
    have hstat : ∇ wFin2F (wFin2Tr.x 3) + (fderiv ℝ wFin2C (wFin2Tr.x 3)).adjoint (wFin2Tr.y 3) +
        wFin2Tr.z 3 = 0 := by rw [wFin2_z_eq 3]; exact wFin2_grad0 3
    refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hstat, norm_zero]; norm_num [p]
    · rw [wFin2_c0 3, norm_zero]; norm_num [p]
    · fin_cases i <;> simp [wFin2Tr, wFin2S, vec2, p] <;> norm_num
    · fin_cases i <;> simp [wFin2Tr, wFin2Mu, wFin2S, vec2, p] <;> norm_num
    · fin_cases i <;> [simp [wFin2Tr, wFin2Mu, vec2, p]; simp [wFin2Tr, wFin2S, vec2, p]] <;>
        norm_num
  have hfin3 : IsRIPMFiniteTermination wFin2F wFin2C (fun _ ↦ logScalarBarrier) p 3 wFin2Tr := by
    refine ⟨rfl, rfl, fun k _ ↦ wFin2_yHat_mem k, fun k _ ↦ wFin2_subKKT p hp_adm k,
      fun k _ ↦ wFin2_z_eq k, fun _ ↦ ⟨rfl, rfl⟩, fun k hk ↦ ?_, fun k hk ↦ ?_, hkkt3⟩
    · have hk0 : k = 0 ∨ k = 1 := by omega
      refine ⟨by rw [wFin2_c0, wFin2_c0, norm_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd (le_max_of_le_left (by norm_num [p])) h]; rfl, ?_⟩
      rcases hk0 with rfl | rfl
      · dsimp only [p]; refine wFin2_mu_upd 0 ?_
        rw [wFin2_vecMin 1, norm_vec2_eq, Real.lt_sqrt (by norm_num)]
        simp [wFin2Mu, wFin2S]; norm_num
      · dsimp only [p]; refine wFin2_mu_upd 1 ?_
        rw [wFin2_vecMin 2, norm_vec2_eq, Real.lt_sqrt (by norm_num)]; simp [wFin2Mu, wFin2S]
    · intro hkkt
      have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk012 with rfl | rfl | rfl
      · have hmin := hkkt.2.2.2.2 1; simp [wFin2Tr, wFin2S, vec2, p] at hmin; norm_num at hmin
      · have hmin := hkkt.2.2.2.2 0; simp [wFin2Tr, wFin2Mu, vec2, p] at hmin; norm_num at hmin
      · have hmin := hkkt.2.2.2.2 1; simp [wFin2Tr, wFin2S, vec2, p] at hmin; norm_num at hmin
  exact ⟨wFin2F, wFin2C, fun _ ↦ logScalarBarrier, p, wFin2Tr, wFin2_cd_f, wFin2_cd_c,
    fun _ ↦ isScalarBarrier_logScalarBarrier, fun _ ↦ convexOn_realPart_logScalarBarrier,
    hp_adm, by norm_num [p], isSubproblemWellPosed_fin2 p, 3, hfin3⟩

/-- Non-degenerate 2D joint witness (`n = 2, m = 1`, `tol = 1/4 > 0`) for the hypotheses of
`ripm_finite_termination_of_feasible_limit_point`: `(A1)`, `(A2)`, `IsAdmissible`, `0 < p.tol`,
`IsRIPMStepSeq`, `IsNLPFeasible c xStar`, `Tendsto tr.x atTop (𝓝 xStar)`, and `tr.x 0 ≠ xStar`. -/
theorem exists_admissible_ripmStepSeq_posTol_feasible_limit_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (b : Fin 2 → ℝ → WithTop ℝ) (p : RIPMParams 1) (tr : RIPMTrace 2 1)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 c ∧ (∀ i, IsScalarBarrier (b i)) ∧
      (∀ i, ConvexOn ℝ (Set.Ioi 0) (realPart (b i))) ∧ p.IsAdmissible ∧ 0 < p.tol ∧
      IsSubproblemWellPosed f c b p ∧ IsRIPMStepSeq f c b p tr ∧ IsNLPFeasible c xStar ∧
      Tendsto tr.x atTop (𝓝 xStar) ∧ tr.x 0 ≠ xStar := by
  let p : RIPMParams 1 :=
    { eps0 := 1, rho0 := 1, mu0 := 1, kappaRho := 1 / 2, kappaMu := 1 / 4, kappaEps := 1 / 2,
      thetaRho := 1 / 2, thetaMu := 1 / 8, safeguardSet := Metric.closedBall 0 2, tol := 1 / 4 }
  let tr : RIPMTrace 2 1 :=
    { x k := wFin2Tr.x (min k 4)
      y k := wFin2Tr.y (min k 4)
      z k := wFin2Tr.z (min k 4)
      yHat k := wFin2Tr.yHat (min k 4)
      lam k := wFin2Tr.lam (min k 4)
      rho k := wFin2Tr.rho (min k 4)
      mu k := wFin2Tr.mu (min k 4) }
  let xStar : EuclideanSpace ℝ (Fin 2) := vec2 1 (1 / 8 : ℝ)
  have hp_adm : p.IsAdmissible := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩, Metric.isBounded_closedBall, ?_⟩ <;>
      norm_num [p]
  have hsub : ∀ k, IsSubproblemEpsKKT wFin2F wFin2C (fun _ ↦ logScalarBarrier)
      (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k) (tr.x k) (tr.lam k) (tr.y k) := fun k ↦ by
    refine ⟨(effectiveDom_coordBarrier (isScalarBarrier_fin 2)).superset (wFin2_x_pos (min k 4)),
      ?_, ?_⟩
    · rw [gradient_proximalBarrierObj_add_adjoint (wFin2_cd_f.differentiable one_ne_zero _)
        (wFin2_cd_c.differentiable one_ne_zero _) (isScalarBarrier_fin 2)
        (wFin2_x_pos (min k 4)),
        wFin2_grad0 (min k 4),
        show wFin2Tr.rho (min k 4) • (wFin2Tr.lam (min k 4) - wFin2Tr.y (min k 4)) = 0 by
          simp [wFin2Tr],
        show (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 1)))) =
          0 from
          rfl, norm_zero]
      exact (RIPMParams.innerTol_pos hp_adm k).le
    · have hc0 : proximalBarrierEqCon wFin2C (tr.rho k) (tr.yHat k)
          (WithLp.toLp 2 (tr.x k, tr.lam k)) = 0 := by
        ext i; fin_cases i; simp [proximalBarrierEqCon_apply, tr, wFin2Tr, wFin2C, vec2]
      rw [hc0, norm_zero]; exact (RIPMParams.innerTol_pos hp_adm k).le
  have hstep_seq : IsRIPMStepSeq wFin2F wFin2C (fun _ ↦ logScalarBarrier) p tr := by
    refine ⟨rfl, rfl, fun k ↦ wFin2_yHat_mem (min k 4), hsub,
      fun k ↦ wFin2_z_eq (min k 4), rfl, fun k ↦ ?_, rfl, fun k ↦ ?_⟩
    · rw [show tr.x (k + 1) = wFin2Tr.x (min (k + 1) 4) from rfl,
        show tr.x k = wFin2Tr.x (min k 4) from rfl, wFin2_c0, wFin2_c0, norm_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd (le_max_of_le_left (by norm_num [p])) h]
      rfl
    · by_cases hk3 : k ≤ 2
      · have h0 : min k 4 = k := Nat.min_eq_left (by omega)
        have h1 : min (k + 1) 4 = k + 1 := Nat.min_eq_left (by omega)
        have h2 : min (k + 2) 4 = k + 2 := Nat.min_eq_left (by omega)
        simp only [tr, h0, h1, h2]
        dsimp only [p]
        refine wFin2_mu_upd k ?_
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · rw [wFin2_vecMin 1, norm_vec2_eq, Real.lt_sqrt (by norm_num)]
          simp [wFin2Mu, wFin2S]; norm_num
        · rw [wFin2_vecMin 2, norm_vec2_eq, Real.lt_sqrt (by norm_num)]
          simp [wFin2Mu, wFin2S]
        · rw [wFin2_vecMin 3, norm_vec2_eq, Real.lt_sqrt (by norm_num)]
          simp [wFin2Mu, wFin2S]; norm_num
      · have h1 : min (k + 1) 4 = 4 := Nat.min_eq_right (by omega)
        have h2 : min (k + 2) 4 = 4 := Nat.min_eq_right (by omega)
        have hv4 : ‖vecMin (wFin2Tr.x 4) (-wFin2Tr.z 4)‖ ≤ (1 / 4 : ℝ) := by
          rw [wFin2_vecMin 4, norm_vec2_eq, Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          simp [wFin2Mu, wFin2S]; norm_num
        have hcond : ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
            max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) := by
          refine le_trans ?_ (le_max_left _ _)
          simpa only [tr, h1, p] using hv4
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        simp only [tr, h1, h2]
  have htend : Tendsto tr.x atTop (𝓝 xStar) := by
    have hev : tr.x =ᶠ[atTop] fun _ ↦ xStar := by
      filter_upwards [eventually_ge_atTop 4] with k hk
      simp only [tr, Nat.min_eq_right hk, wFin2Tr, xStar]
      simp [wFin2S]; norm_num
    exact tendsto_const_nhds.congr' hev.symm
  have hne : tr.x 0 ≠ xStar := fun h ↦ by
    have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h
    simp [tr, wFin2Tr, wFin2S, vec2, xStar] at h1
  exact ⟨wFin2F, wFin2C, fun _ ↦ logScalarBarrier, p, tr, xStar, wFin2_cd_f, wFin2_cd_c,
    fun _ ↦ isScalarBarrier_logScalarBarrier, fun _ ↦ convexOn_realPart_logScalarBarrier,
    hp_adm, by norm_num [p], isSubproblemWellPosed_fin2 p, hstep_seq,
    ⟨fun i ↦ by fin_cases i <;> simp [xStar, vec2],
      by ext i; fin_cases i; simp [wFin2C, xStar, vec2]⟩,
    htend, hne⟩

end Papers.arxiv_2210_15825
