module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.ForwardProblem

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples to Three Literal Discrepancies in Theorem 2.1 (Section 2)

This module formalizes three zero-`sorry`, standard-Lean-axioms counterexamples to literal
discrepancies in Theorem 2.1 of `arXiv:2206.11675v1` (`TRv4.tex`, Section 2), together with an
explicit vacuum non-vacuity witness:

1. **Counterexample to unattenuated lower bound `(2.16)`**
   (`not_forwardRTESolution_ge_unattenuated_min`): with $\mu_s = 0$ and a smooth nonnegative
   absorption coefficient $\mu_a$ supported inside $\Omega$, the exact forward RTE solution
   $u = c^{-1} u_0$ is strictly smaller than the unattenuated ballistic minimum
   $m = \min_{\overline{\partial_1 \Omega} \times [-d, d]} u_0$ on the top face $\partial_2 \Omega$
   because $c(\mathbf{x}, 0) > 1$ after crossing the support of $\mu_a$.
2. **Disproof of far-field vanishing `(2.18)` (`not_forwardRTESolution_far_field_zero`,
   `not_forwardRTESolution_far_field_zero_upperSlab`, and `exists_forwardRTESolution_vacuum`)**:
   for every forward RTE solution under Theorem 2.1's hypotheses, rays to points
   $(\mathbf{x}, 0)$ with large horizontal coordinates miss $\Omega$ completely, so
   $u(\mathbf{x}, 0) = u_0(\mathbf{x}, 0) = m_0 > 0 \ne 0$, both in $\overline{D^{n+1}}$ and in
   the upper slab $D_a^{n+1}$.
3. **Disproof of $C^1$ regularity across the source line
   (`not_differentiableWithinAt_forwardRTESolution_source`)**: for every forward RTE solution and
   every $\alpha \in [-d, d]$, moving horizontally along the hyperplane $y = 0$ through
   $\mathbf{x}_\alpha$ yields $u(\mathbf{x}_\alpha + t e_0, \alpha) = |t| \int_0^1
   f_\varepsilon(s t e_0)\,ds$, whose right and left derivatives at $t = 0$ are
   $\pm f_\varepsilon(0) \ne 0$.

## Source correspondence & notes

* `arXiv:2206.11675v1`, Section 2, Theorem 2.1, `(2.16)`, `(2.17)`, `(2.18)`:
  `not_forwardRTESolution_ge_unattenuated_min`, `exists_forwardRTESolution_vacuum`,
  `not_forwardRTESolution_far_field_zero_upperSlab`, `not_forwardRTESolution_far_field_zero`,
  `not_differentiableWithinAt_forwardRTESolution_source`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology Interval RealInnerProductSpace

/-! ### Section 1: Continuity Helpers and Vacuum Non-Vacuity Witness -/

private lemma continuous_rteSourcePoint (n : ℕ) : Continuous (rteSourcePoint n) := by
  have h : rteSourcePoint n = fun α : ℝ ↦ α • EuclideanSpace.single 0 (1 : ℝ) := by
    ext α k
    simp [rteSourcePoint_apply, EuclideanSpace.single, PiLp.single_apply]
  rw [h]
  exact continuous_id.smul continuous_const

private lemma continuous_rteOpticalDepth_joint {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : Continuous aCoeff) :
    Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteOpticalDepth aCoeff q.1 q.2) := by
  have hsrc : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteSourcePoint n q.2) :=
    (continuous_rteSourcePoint n).comp continuous_snd
  have hnorm : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ‖q.1 - rteSourcePoint n q.2‖) :=
    (continuous_fst.sub hsrc).norm
  have hint : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ∫ t in (0 : ℝ)..1, aCoeff (rteRayPoint n q.1 q.2 t)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have hray : Continuous (fun p : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) × ℝ ↦
        rteRayPoint n p.1.1 p.1.2 p.2) := by
      simp only [rteRayPoint_def]
      exact (hsrc.comp continuous_fst).add
        (continuous_snd.smul ((continuous_fst.comp continuous_fst).sub
          (hsrc.comp continuous_fst)))
    exact ha.comp hray
  simp only [rteOpticalDepth_def]
  exact hnorm.mul hint

private lemma continuous_rteIntegratingFactor_joint {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : Continuous aCoeff) :
    Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteIntegratingFactor aCoeff q.1 q.2) := by
  simp only [rteIntegratingFactor_def]
  exact Real.continuous_exp.comp (continuous_rteOpticalDepth_joint ha)

private lemma continuous_rteBallisticRadiance_joint {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteBallisticRadiance n ε q.1 q.2) := by
  have hsrc : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteSourcePoint n q.2) :=
    (continuous_rteSourcePoint n).comp continuous_snd
  have hnorm : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ‖q.1 - rteSourcePoint n q.2‖) :=
    (continuous_fst.sub hsrc).norm
  have hint : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ∫ t in (0 : ℝ)..1, rteSourceMollifier n ε (t • (q.1 - rteSourcePoint n q.2))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact (contDiff_rteSourceMollifier hε).continuous.comp
      (continuous_snd.smul ((continuous_fst.comp continuous_fst).sub (hsrc.comp continuous_fst)))
  simp only [rteBallisticRadiance_def]
  exact hnorm.mul hint

/-- Non-vacuity witness for the forward RTE problem `(2.7)`--`(2.14)`: in vacuum
($\mu_a = \mu_s = 0$, $K = 0$), the ballistic radiance `rteBallisticRadiance n ε` solves
`IsForwardRTESolution n b d ε 0 0 0`. -/
theorem exists_forwardRTESolution_vacuum {n : ℕ} {b d ε : ℝ}
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hε : 0 < ε) :
    IsForwardRTESolution n b d ε 0 0 0 (rteBallisticRadiance n ε) := by
  refine isForwardRTESolution_of_eq_rteIntegralRHS (A := 1) (a := ε) hn hb hε le_rfl
    contDiff_const contDiff_const (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) continuousOn_const
    (continuous_rteBallisticRadiance_joint hε).continuousOn
    (((contDiffOn_rteBallisticRadiance hε).of_le (by norm_cast)).mono fun _ h ↦ h.2)
    fun x _ α _ ↦ ?_
  have hatt : rteAttenuation (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : ℝ))
      (fun _ ↦ 0) = 0 := by
    ext z; simp [rteAttenuation_apply]
  have hop : rteOpticalDepth
      (rteAttenuation (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : ℝ)) (fun _ ↦ 0)) x α =
      0 := by
    simp [rteOpticalDepth_def, hatt]
  rw [rteIntegralRHS_def, rteIntegratingFactor_def, hop]
  simp

/-! ### Section 2: Counterexample to the Unattenuated Lower Bound `(2.16)` -/

/-- **Counterexample to literal `(2.16)` ($u(\mathbf{x}, \alpha) \ge m$ on
$\overline{\Omega} \times [-d, d]$)**: for any valid prism parameters $n \ge 1$, $A > 0$,
$0 < a < b$, $d > 0$, $0 < \varepsilon \le a$ and any continuous scattering kernel $K$, there
exist a smooth nonnegative absorption coefficient $\mu_a \in C^2(\mathbb{R}^{n+1})$ vanishing
outside $\Omega$ and an exact forward RTE solution $u$ for $(\mu_a, 0, K)$ such that
$u(\mathbf{x}, \alpha) < m$ (`rteMinBallisticRadiance`) at a point of
$\overline{\Omega} \times [-d, d]$. -/
theorem not_forwardRTESolution_ge_unattenuated_min {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hε : 0 < ε)
    (hεa : ε ≤ a) {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ∃ (μa : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ),
      ContDiff ℝ (2 : ℕ∞) μa ∧
      (∀ x, 0 ≤ μa x) ∧
      (∀ x ∉ rtePrism n A a b, μa x = 0) ∧
      IsForwardRTESolution n b d ε μa 0 K u ∧
      ∃ x ∈ rteClosedPrism n A a b, ∃ α ∈ Set.Icc (-d) d,
        u x α < rteMinBallisticRadiance n A a d ε := by
  let x_mid : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.lastCases ((a + b) / 2) fun _ : Fin n ↦ (0 : ℝ))
  let r : ℝ := min A ((b - a) / 2) / 2
  have hr_pos : 0 < r := by
    have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
    exact half_pos (lt_min hA hba)
  have hr_lt_A : r < A :=
    (half_lt_self (lt_min hA (half_pos (sub_pos.mpr hab)))).trans_le (min_le_left _ _)
  have hr_lt_ba : r < (b - a) / 2 :=
    (half_lt_self (lt_min hA (half_pos (sub_pos.mpr hab)))).trans_le (min_le_right _ _)
  let μa : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ expNegInvGlue (1 - ‖x - x_mid‖ ^ 2 / r ^ 2)
  have hμa_cd_top : ContDiff ℝ (⊤ : ℕ∞) μa :=
    expNegInvGlue.contDiff.comp
      (contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2)))
  have hμa_cd : ContDiff ℝ (2 : ℕ∞) μa := hμa_cd_top.of_le (by simp)
  have hμa_nonneg : ∀ x, 0 ≤ μa x := fun _ ↦ expNegInvGlue.nonneg _
  have hball_sub : Metric.ball x_mid r ⊆ rtePrism n A a b := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [mem_rtePrism]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi : |x i.castSucc| < r := by
        have hmid : x_mid i.castSucc = 0 := by simp [x_mid]
        calc |x i.castSucc|
            = ‖(x - x_mid) i.castSucc‖ := by simp [hmid, Real.norm_eq_abs]
          _ ≤ ‖x - x_mid‖ := PiLp.norm_apply_le (x - x_mid) i.castSucc
          _ < r := hx
      rw [Set.mem_Ioo]
      constructor <;> linarith [(abs_lt.mp hi).1, (abs_lt.mp hi).2, hr_lt_A]
    · have hlast : |x (Fin.last n) - (a + b) / 2| < r := by
        have hmid : x_mid (Fin.last n) = (a + b) / 2 := by simp [x_mid]
        calc |x (Fin.last n) - (a + b) / 2|
            = ‖(x - x_mid) (Fin.last n)‖ := by simp [hmid, Real.norm_eq_abs]
          _ ≤ ‖x - x_mid‖ := PiLp.norm_apply_le (x - x_mid) (Fin.last n)
          _ < r := hx
      rw [Set.mem_Ioo]
      constructor <;> linarith [(abs_lt.mp hlast).1, (abs_lt.mp hlast).2, hr_lt_ba]
  have hμa0 : ∀ x ∉ rtePrism n A a b, μa x = 0 := by
    intro x hx
    have hge : r ≤ ‖x - x_mid‖ := by
      by_contra hlt
      exact hx (hball_sub (by simpa [Metric.mem_ball, dist_eq_norm] using not_le.mp hlt))
    have hsq : r ^ 2 ≤ ‖x - x_mid‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_nonneg (norm_nonneg _)]; exact hge)
    have hnonpos : 1 - ‖x - x_mid‖ ^ 2 / r ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (pow_pos hr_pos 2)]; exact hsq
    exact expNegInvGlue.zero_of_nonpos hnonpos
  let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
    fun x α ↦ (rteIntegratingFactor (rteAttenuation μa 0) x α)⁻¹ * rteBallisticRadiance n ε x α
  have ha_eq : rteAttenuation μa 0 = μa := by
    ext z; simp [rteAttenuation_apply]
  have ha_cd : ContDiff ℝ (2 : ℕ∞) (rteAttenuation μa 0) := ha_eq.symm ▸ hμa_cd
  have hu_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      (rteSlab n b ×ˢ Set.Icc (-d) d) :=
    (((continuous_rteIntegratingFactor_joint ha_cd.continuous).inv₀
      fun q ↦ (rteIntegratingFactor_pos _ q.1 q.2).ne').mul
      (continuous_rteBallisticRadiance_joint hε)).continuousOn
  have hu_cd : ContDiffOn ℝ (1 : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2} := by
    have hinv : ContDiffOn ℝ (2 : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
          (rteIntegratingFactor (rteAttenuation μa 0) q.1 q.2)⁻¹)
        {q | q.1 ≠ rteSourcePoint n q.2} :=
      (contDiffOn_rteIntegratingFactor ha_cd).inv fun q _ ↦
        (rteIntegratingFactor_pos _ q.1 q.2).ne'
    exact ((hinv.mul (contDiffOn_rteBallisticRadiance hε)).of_le (by norm_cast)).mono
      fun _ h ↦ h.2
  have hu_sol : IsForwardRTESolution n b d ε μa 0 K u := by
    refine isForwardRTESolution_of_eq_rteIntegralRHS hn (ha.trans hab).le hε hεa
      hμa_cd contDiff_const hμa0 (fun _ _ ↦ rfl) hK_cont hu_cont hu_cd fun x _ α _ ↦ ?_
    change u x α = rteIntegralRHS n d ε μa 0 K u x α
    simp [rteIntegralRHS_def, u]
  let x_top : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.lastCases b fun _ : Fin n ↦ (0 : ℝ))
  have hx_top_mem : x_top ∈ rteClosedPrism n A a b := by
    rw [mem_rteClosedPrism]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [x_top, Fin.lastCases_castSucc, Set.mem_Icc]
      exact ⟨by linarith, hA.le⟩
    · simp only [x_top, Fin.lastCases_last, Set.mem_Icc]
      exact ⟨hab.le, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-d) d := ⟨by linarith, hd.le⟩
  have hb_pos : 0 < b := ha.trans hab
  have hop_pos : 0 < rteOpticalDepth (rteAttenuation μa 0) x_top 0 := by
    rw [rteOpticalDepth_def]
    have hne : x_top ≠ rteSourcePoint n 0 :=
      rteSourcePoint_ne_of_last_pos hn (by simpa [x_top] using hb_pos)
    have hnorm_pos : 0 < ‖x_top - rteSourcePoint n 0‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine mul_pos hnorm_pos ?_
    let t₀ : ℝ := (a + b) / (2 * b)
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hray_t₀ : rteRayPoint n x_top 0 t₀ = x_mid := by
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [rteRayPoint_last hn x_top 0 t₀]
        simp only [x_top, x_mid, Fin.lastCases_last, t₀]
        field_simp [hb_pos.ne']
      · simp [rteRayPoint_def, x_top, x_mid]
    have hray_cont : Continuous (fun t : ℝ ↦ rteAttenuation μa 0 (rteRayPoint n x_top 0 t)) := by
      have hray : Continuous (fun t : ℝ ↦ rteRayPoint n x_top 0 t) := by
        simp only [rteRayPoint_def]
        exact continuous_const.add (continuous_id.smul continuous_const)
      exact ha_cd.continuous.comp hray
    have hpos_t₀ : 0 < rteAttenuation μa 0 (rteRayPoint n x_top 0 t₀) := by
      rw [hray_t₀, rteAttenuation_apply, Pi.zero_apply, add_zero]
      have hmid_val : μa x_mid = expNegInvGlue 1 := by simp [μa]
      rw [hmid_val]
      exact expNegInvGlue.pos_of_pos zero_lt_one
    exact intervalIntegral.integral_pos zero_lt_one hray_cont.continuousOn
      (fun t _ ↦ by simpa [rteAttenuation_apply] using hμa_nonneg _)
      ⟨t₀, ht₀_mem, hpos_t₀⟩
  have hc_inv_lt : (rteIntegratingFactor (rteAttenuation μa 0) x_top 0)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by rw [rteIntegratingFactor_def]; exact Real.one_lt_exp_iff.mpr hop_pos)
  have hu0_eq : rteBallisticRadiance n ε x_top 0 = rteBallisticConstant n ε :=
    rteBallisticRadiance_eq_constant_of_last_ge hn hε hεa (by simpa [x_top] using hab.le) 0
  have hmin_eq : rteMinBallisticRadiance n A a d ε = rteBallisticConstant n ε :=
    rteMinBallisticRadiance_eq_constant hn hA.le hd.le hε hεa
  have hlt : u x_top 0 < rteMinBallisticRadiance n A a d ε := by
    rw [hmin_eq]
    dsimp only [u]
    rw [hu0_eq]
    nlinarith [hc_inv_lt, rteBallisticConstant_pos (n := n) hε]
  exact ⟨μa, u, hμa_cd, hμa_nonneg, hμa0, hu_sol, x_top, hx_top_mem, 0, h0_mem, hlt⟩

/-! ### Section 3: Disproof of Far-Field Vanishing `(2.18)` -/

/-- **Disproof of literal `(2.18)` in the upper slab $D_a^{n+1}$**: under the hypotheses of
Theorem 2.1, no forward RTE solution $u$ can vanish identically for $|x_1|, \dots, |x_n| > X$
and $\alpha \in (-d, d)$, even when restricted to the upper slab `rteUpperSlab n a b`. -/
theorem not_forwardRTESolution_far_field_zero_upperSlab {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hε : 0 < ε)
    (hεa : ε ≤ a) {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu : IsForwardRTESolution n b d ε μa μs K u) :
    ¬ ∃ X > A, ∀ x ∈ rteUpperSlab n a b,
      (∀ i : Fin n, X < |x i.castSucc|) → ∀ α ∈ Set.Ioo (-d) d, u x α = 0 := by
  rintro ⟨X, hXA, hzero⟩
  have hb_pos : 0 < b := ha.trans hab
  let M : ℝ := max X (A * b / a) + 1
  have hXM : X < M := by dsimp [M]; linarith [le_max_left X (A * b / a)]
  have hM_gt_ratio : A * b / a < M := by dsimp [M]; linarith [le_max_right X (A * b / a)]
  have hM_pos : 0 < M := by linarith [hA, hXA, hXM]
  let x : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.lastCases b fun _ : Fin n ↦ M)
  have hx_upper : x ∈ rteUpperSlab n a b := by
    simp only [mem_rteUpperSlab, x, Fin.lastCases_last, Set.mem_Ioc]
    exact ⟨hab, le_rfl⟩
  have hx_slab : x ∈ rteSlab n b := by
    simp only [mem_rteSlab, x, Fin.lastCases_last, Set.mem_Icc]
    exact ⟨hb_pos.le, le_rfl⟩
  have hx_far : ∀ i : Fin n, X < |x i.castSucc| := fun i ↦ by
    simp only [x, Fin.lastCases_castSucc, abs_of_pos hM_pos]
    exact hXM
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-d) d := ⟨by linarith, hd⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self h0_Ioo
  have hray_out : ∀ t : ℝ, rteRayPoint n x 0 t ∉ rtePrism n A a b := by
    intro t ht
    have hlast : a < t * b := by
      have h1 := (mem_rtePrism.mp ht).2.1
      rwa [rteRayPoint_last hn x 0 t, (show x (Fin.last n) = b by simp [x])] at h1
    have ht_gt : a / b < t := (div_lt_iff₀ hb_pos).mpr hlast
    have ht_pos : 0 < t := (div_pos ha hb_pos).trans ht_gt
    let i₀ : Fin n := ⟨0, hn⟩
    have hi₀ : rteRayPoint n x 0 t i₀.castSucc < A := ((mem_rtePrism.mp ht).1 i₀).2
    have hcoord : rteRayPoint n x 0 t i₀.castSucc = t * M := by
      simp [rteRayPoint_def, x]
    rw [hcoord] at hi₀
    have hprod : A < t * M := by
      calc A = (a / b) * (A * b / a) := by field_simp [ha.ne', hb_pos.ne']
        _ < t * (A * b / a) := mul_lt_mul_of_pos_right ht_gt (by positivity)
        _ < t * M := mul_lt_mul_of_pos_left hM_gt_ratio ht_pos
    exact lt_irrefl A (hprod.trans hi₀)
  have heq := forwardRTESolution_eq_rteIntegralRHS hn hb_pos.le hε hεa hμa_cd hμs_cd hμa0 hμs0
    hK_cont hu hx_slab h0_Icc
  have hop : rteOpticalDepth (rteAttenuation μa μs) x 0 = 0 := by
    rw [rteOpticalDepth_def]
    have hint : (∫ t in (0 : ℝ)..1, rteAttenuation μa μs (rteRayPoint n x 0 t)) = 0 := by
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
      exact rteAttenuation_eq_zero_of_notMem hμa0 hμs0 (hray_out t)
    rw [hint, mul_zero]
  have hscat : (∫ t in (0 : ℝ)..1,
      rteIntegratingFactor (rteAttenuation μa μs) (rteRayPoint n x 0 t) 0 *
        μs (rteRayPoint n x 0 t) *
        ∫ β in (-d)..d, K (rteRayPoint n x 0 t) 0 β * u (rteRayPoint n x 0 t) β) = 0 := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
    simp [hμs0 _ (hray_out t)]
  have hu_pos : 0 < u x 0 := by
    rw [heq, rteIntegralRHS_def, rteIntegratingFactor_def, hop, Real.exp_zero, inv_one, one_mul,
      hscat, mul_zero, zero_add,
      rteBallisticRadiance_eq_constant_of_last_ge hn hε hεa (by simpa [x] using hab.le) 0]
    exact rteBallisticConstant_pos hε
  exact hu_pos.ne' (hzero x hx_upper hx_far 0 h0_Ioo)

/-- **Disproof of literal `(2.18)` on $\overline{D^{n+1}}$**: under the hypotheses of Theorem 2.1,
no forward RTE solution $u$ satisfies $u(\mathbf{x}, \alpha) = 0$ for
$|x_1|, \dots, |x_n| > X$ and $\alpha \in (-d, d)$ for any $X > A$. -/
theorem not_forwardRTESolution_far_field_zero {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hε : 0 < ε)
    (hεa : ε ≤ a) {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu : IsForwardRTESolution n b d ε μa μs K u) :
    ¬ ∃ X > A, ∀ x ∈ rteSlab n b,
      (∀ i : Fin n, X < |x i.castSucc|) → ∀ α ∈ Set.Ioo (-d) d, u x α = 0 := by
  rintro ⟨X, hXA, hzero⟩
  refine not_forwardRTESolution_far_field_zero_upperSlab hn hA ha hab hd hε hεa
    hμa_cd hμs_cd hμa0 hμs0 hK_cont hu ⟨X, hXA, fun x hx hfar α hα ↦ ?_⟩
  have hx_slab : x ∈ rteSlab n b := by
    rw [mem_rteSlab]
    exact ⟨ha.le.trans (mem_rteUpperSlab.mp hx).1.le, (mem_rteUpperSlab.mp hx).2⟩
  exact hzero x hx_slab hfar α hα

/-! ### Section 4: Disproof of $C^1$ Regularity Across the Source Line -/

/-- **Disproof of literal $C^1(\overline{D^{n+1}} \times [-d, d])$ regularity across the source
line $\mathbf{x} = \mathbf{x}_\alpha$**: under the hypotheses of Theorem 2.1, no forward RTE
solution $u$ is differentiable within $\overline{D^{n+1}} \times [-d, d]$ at any source point
$(\mathbf{x}_\alpha, \alpha)$ with $\alpha \in [-d, d]$. -/
theorem not_differentiableWithinAt_forwardRTESolution_source {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hε : 0 < ε) (hεa : ε ≤ a)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu : IsForwardRTESolution n b d ε μa μs K u)
    {α : ℝ} (hα : α ∈ Set.Icc (-d) d) :
    ¬ DifferentiableWithinAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      (rteSlab n b ×ˢ Set.Icc (-d) d) (rteSourcePoint n α, α) := by
  intro hdiff
  have ha_pos : 0 < a := hε.trans_le hεa
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_last : e₀ (Fin.last n) = 0 := by
    have hne : (Fin.last n : Fin (n + 1)) ≠ 0 := fun h ↦ by
      have hval := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hval; omega
    simp [e₀, EuclideanSpace.single, hne]
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
    fun t ↦ (rteSourcePoint n α + t • e₀, α)
  have hγ_last : ∀ t : ℝ, (γ t).1 (Fin.last n) = 0 := fun t ↦ by
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rteSourcePoint_last_eq_zero hn α, he₀_last, mul_zero, add_zero]
  have hγ_mem : ∀ t : ℝ, γ t ∈ rteSlab n b ×ˢ Set.Icc (-d) d := fun t ↦
    ⟨by rw [mem_rteSlab, hγ_last t]; exact ⟨le_rfl, hb⟩, hα⟩
  have hγ_zero : γ 0 = (rteSourcePoint n α, α) := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    ((differentiableAt_const _).add (differentiableAt_id.smul_const e₀)).prodMk
      (differentiableAt_const α)
  let g : ℝ → ℝ := fun t ↦ u (γ t).1 (γ t).2
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hcomp : DifferentiableWithinAt ℝ g Set.univ 0 :=
      (hγ_zero ▸ hdiff).comp 0 (hγ_diff.differentiableWithinAt (s := Set.univ))
        (fun t _ ↦ hγ_mem t)
    exact differentiableWithinAt_univ.mp hcomp
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, rteSourceMollifier n ε ((s * t) • e₀)
  have hg_eq : ∀ t : ℝ, g t = |t| * I t := fun t ↦ by
    have heq := forwardRTESolution_eq_rteIntegralRHS hn hb hε hεa hμa_cd hμs_cd hμa0 hμs0
      hK_cont hu (hγ_mem t).1 hα
    have ha0 : ∀ z ∉ rtePrism n A a b, rteAttenuation μa μs z = 0 :=
      fun z hz ↦ rteAttenuation_eq_zero_of_notMem hμa0 hμs0 hz
    have hc1 : rteIntegratingFactor (rteAttenuation μa μs) (γ t).1 α = 1 :=
      rteIntegratingFactor_eq_one_of_last_le hn ha0 (by rw [hγ_last t])
        (by rw [hγ_last t]; exact ha_pos.le) α
    have hray_out : ∀ s : ℝ, rteRayPoint n (γ t).1 α s ∉ rtePrism n A a b := fun s hs ↦ by
      have hlast_gt := (mem_rtePrism.mp hs).2.1
      rw [rteRayPoint_last hn (γ t).1 α s, hγ_last t, mul_zero] at hlast_gt
      exact not_lt.mpr ha_pos.le hlast_gt
    have hscat : (∫ s in (0 : ℝ)..1,
        rteIntegratingFactor (rteAttenuation μa μs) (rteRayPoint n (γ t).1 α s) α *
          μs (rteRayPoint n (γ t).1 α s) *
          ∫ β in (-d)..d, K (rteRayPoint n (γ t).1 α s) α β *
            u (rteRayPoint n (γ t).1 α s) β) = 0 := by
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
      simp [hμs0 _ (hray_out s)]
    have hsub : (γ t).1 - rteSourcePoint n α = t • e₀ := by simp [γ]
    change u (γ t).1 α = |t| * I t
    rw [heq, rteIntegralRHS_def, hc1, inv_one, one_mul, hscat, mul_zero, zero_add,
      rteBallisticRadiance_def, hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_smul]
  have hI_cont : Continuous I := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact (contDiff_rteSourceMollifier hε).continuous.comp
      ((continuous_snd.mul continuous_fst).smul continuous_const)
  have hI_zero : I 0 = rteSourceMollifier n ε 0 := by
    simp [I]
  have hI_zero_pos : 0 < I 0 := by
    rw [hI_zero, rteSourceMollifier_pos_iff hε]
    simpa using hε
  have hg_zero : g 0 = 0 := by rw [hg_eq 0, abs_zero, zero_mul]
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hg_diff.hasDerivAt)
    simpa only [zero_add, hg_zero, sub_zero, smul_eq_mul] using h
  have hright_lim : deriv g 0 = I 0 := by
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[Set.Ioi 0] 0) (𝓝 (deriv g 0)) :=
      hslope.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
    have h2 : Tendsto I (𝓝[Set.Ioi 0] 0) (𝓝 (I 0)) :=
      hI_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2' : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[Set.Ioi 0] 0) (𝓝 (I 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      rw [hg_eq t, abs_of_pos ht_pos, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    exact tendsto_nhds_unique h1 h2'
  have hleft_lim : deriv g 0 = -I 0 := by
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[Set.Iio 0] 0) (𝓝 (deriv g 0)) :=
      hslope.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_lt ht)
    have h2 : Tendsto (fun t : ℝ ↦ -I t) (𝓝[Set.Iio 0] 0) (𝓝 (-I 0)) :=
      hI_cont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2' : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[Set.Iio 0] 0) (𝓝 (-I 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_neg : t < 0 := ht
      have ht_ne : t ≠ 0 := ht_neg.ne
      rw [hg_eq t, abs_of_neg ht_neg]
      field_simp
    exact tendsto_nhds_unique h1 h2'
  linarith

end Papers.arxiv_2206_11675
