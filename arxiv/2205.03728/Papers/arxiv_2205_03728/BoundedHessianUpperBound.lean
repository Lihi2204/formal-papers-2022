module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2205_03728.BayesianPredictor

/-!
# Bounded-Hessian Parametric Upper Bound (`arXiv:2205.03728v1`, Section 3 & Appendix D)

Formalizes the uniformly bounded log-Hessian condition on $\mathbb{R}^d$, the second-order
Taylor lower bound along rays, the half-ball reflection volume bound, and the
$\frac{d}{2} \log(2 C R^2 T / d + 2) + d / 2 + \log 2$ sequential minimax regret upper bound via
Algorithm 1 on the enlarged parameter domain $\mathcal{W}^*$ (Theorem 4 `\label{th4}`) from
Section 3 and Appendix D of Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Uniformly bounded log-Hessian & Taylor ray lower bound**:
  `Papers.«arxiv-2205.03728».HasUniformlyBoundedLogHessian`,
  `Papers.«arxiv-2205.03728».deriv_ray_eq_fderiv`,
  `Papers.«arxiv-2205.03728».ray_logLikelihood_taylor_lower`.
- **Half-ball volume lower bound**:
  `Papers.«arxiv-2205.03728».halfClosedBall_volume_ge`.
- **Bounded-Hessian sequential regret upper bounds (Theorem 4 `\label{th4}`)**:
  `Papers.«arxiv-2205.03728».th4_boundedHessian_compact_seqRegret_le`,
  `Papers.«arxiv-2205.03728».th4_boundedHessian_ball_seqRegret_le`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - Lines 897–905: `HasUniformlyBoundedLogHessian`.
  - Appendix D lines 1344–1361 (`\label{thm4eq1}`, `\label{thm4eq2}`):
    `deriv_ray_eq_fderiv`, `ray_logLikelihood_taylor_lower`, `halfClosedBall_volume_ge`.
  - `\label{th4}` / `\label{eq-th4}` (lines 908–923 & Appendix D lines 1322–1380):
    `th4_boundedHessian_compact_seqRegret_le`, `th4_boundedHessian_ball_seqRegret_le`.
-/

public section

open MeasureTheory
open scoped BigOperators Pointwise

namespace Papers.arxiv_2205_03728

/-! ### 1. Uniformly Bounded Log-Hessian and Ray Taylor Lower Bound -/

/-- Uniformly bounded Hessian of $\log f(\mathbf{w}, \mathbf{x})^y (1 - f(\mathbf{w},
\mathbf{x}))^{1 - y}$ by $C$ on $\mathbb{R}^d$ (lines 897–905): $f(\mathbf{w}, \mathbf{x}) \in
(0, 1)$, $\mathbf{w} \mapsto f(\mathbf{w}, \mathbf{x})$ is differentiable on $\mathbb{R}^d$, and
for every direction $\mathbf{u}$ with $\|\mathbf{u}\|_2 \le 1$, the 1D slice
$s \mapsto \log(f(\mathbf{w} + s \mathbf{u}, \mathbf{x})^y (1 - f(\mathbf{w} + s \mathbf{u},
\mathbf{x}))^{1 - y})$ is $C^2$ with second derivative bounded in magnitude by $C$. -/
structure HasUniformlyBoundedLogHessian {d : ℕ} {X : Type*}
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (C : ℝ) : Prop where
  mem_Ioo : ∀ w x, f w x ∈ Set.Ioo (0 : ℝ) 1
  differentiable_w : ∀ w x, DifferentiableAt ℝ (fun w' ↦ f w' x) w
  slice_contDiff : ∀ (x : X) (y : Bool) (w u : EuclideanSpace ℝ (Fin d)),
    ‖u‖ ≤ 1 → ContDiff ℝ 2 (fun s : ℝ ↦ Real.log (bernProb (f (w + s • u) x) y))
  slice_second_deriv_bound : ∀ (x : X) (y : Bool) (w u : EuclideanSpace ℝ (Fin d)),
    ‖u‖ ≤ 1 → ∀ s : ℝ,
      |deriv (deriv (fun r : ℝ ↦ Real.log (bernProb (f (w + r • u) x) y))) s| ≤ C

/-- Directional derivative along a ray equals the Fréchet derivative applied to the direction:
$\left.\frac{d}{ds} h(\mathbf{w}^* + s \mathbf{u})\right|_{s=0} = D h(\mathbf{w}^*)(\mathbf{u})$.
-/
theorem deriv_ray_eq_fderiv {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {wStar u : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h wStar) :
    deriv (fun s : ℝ ↦ h (wStar + s • u)) 0 = fderiv ℝ h wStar u := by
  have hRay : HasDerivAt (fun s : ℝ ↦ wStar + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add wStar
  have h0 : wStar + (0 : ℝ) • u = wStar := by simp
  have hh0 : HasFDerivAt h (fderiv ℝ h wStar) (wStar + (0 : ℝ) • u) := by
    rw [h0]
    exact hh.hasFDerivAt
  exact (hh0.comp_hasDerivAt 0 hRay).deriv

/-- Second-order Taylor lower bound along a unit ray for the cumulative log-likelihood
$h(\mathbf{w}) = \sum_{t=1}^T \log \mathrm{bernProb}(f(\mathbf{w}, \mathbf{x}_t), y_t)$
(Equation (`\label{thm4eq1}`), Appendix D lines 1345–1354):
$$h(\mathbf{w}^* + r \mathbf{u}) \ge h(\mathbf{w}^*) +
r \left.\frac{d}{ds} h(\mathbf{w}^* + s \mathbf{u})\right|_{s=0} - \frac{1}{2} C T r^2.$$ -/
theorem ray_logLikelihood_taylor_lower {d T : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {C : ℝ}
    (hf : HasUniformlyBoundedLogHessian f C)
    (x : Fin T → X) (y : Fin T → Bool)
    (wStar u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
      ∑ t : Fin T, Real.log (bernProb (f w (x t)) (y t))
    h wStar + r * deriv (fun s : ℝ ↦ h (wStar + s • u)) 0 - (1 / 2 : ℝ) * C * T * r ^ 2 ≤
      h (wStar + r • u) := by
  intro h
  rcases eq_or_lt_of_le hr with rfl | hrPos
  · simp [h]
  · let g : ℝ → ℝ := fun s ↦ h (wStar + s • u)
    let gTerm : Fin T → ℝ → ℝ := fun t s ↦
      Real.log (bernProb (f (wStar + s • u) (x t)) (y t))
    have hgTermCont : ∀ t : Fin T, ContDiff ℝ 2 (gTerm t) := fun t ↦
      hf.slice_contDiff (x t) (y t) wStar u hu.le
    have hgCont : ContDiff ℝ 2 g := by
      have hgEq : g = fun s ↦ ∑ t : Fin T, gTerm t s := rfl
      rw [hgEq]
      exact ContDiff.sum fun t _ ↦ hgTermCont t
    have hgDiff : Differentiable ℝ g := hgCont.differentiable (by norm_num)
    have hDeriv1 : ∀ s : ℝ, deriv g s = ∑ t : Fin T, deriv (gTerm t) s := by
      intro s
      have hgEq : g = ∑ t : Fin T, gTerm t := by ext r'; simp [g, h, gTerm]
      rw [hgEq]
      refine deriv_sum fun t _ ↦ ?_
      have h1 : ContDiff ℝ (1 + 1) (gTerm t) := hgTermCont t
      exact (contDiff_succ_iff_deriv.mp h1).1 s
    have hDeriv2 : ∀ s : ℝ, deriv (deriv g) s = ∑ t : Fin T, deriv (deriv (gTerm t)) s := by
      intro s
      have hFunEq : deriv g = ∑ t : Fin T, deriv (gTerm t) := by ext r'; simp [hDeriv1 r']
      rw [hFunEq]
      refine deriv_sum fun t _ ↦ ?_
      have h1 : ContDiff ℝ (1 + 1) (gTerm t) := hgTermCont t
      have hCont1 : ContDiff ℝ (0 + 1) (deriv (gTerm t)) := (contDiff_succ_iff_deriv.mp h1).2.2
      exact (contDiff_succ_iff_deriv.mp hCont1).1 s
    obtain ⟨s', _, hRem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := r) (x₀ := 0) (n := 1)
        hrPos.ne hgCont.contDiffOn
    have hTaylor1 :
        taylorWithinEval g 1 (Set.uIcc 0 r) 0 r = g 0 + r * deriv g 0 := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero, Nat.cast_zero,
        Nat.cast_one, zero_add, mul_one, inv_one, one_mul, pow_one, sub_zero, smul_eq_mul,
        iteratedDerivWithin_one]
      have hUnique : UniqueDiffWithinAt ℝ (Set.uIcc 0 r) 0 :=
        uniqueDiffOn_uIcc hrPos.ne 0 (Set.left_mem_uIcc)
      rw [(hgDiff 0).hasDerivAt.hasDerivWithinAt.derivWithin hUnique]
    rw [hTaylor1] at hRem
    have hIter2Eq : iteratedDeriv 2 g s' = deriv (deriv g) s' := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hIter2Eq] at hRem
    have hBound2 : |deriv (deriv g) s'| ≤ C * T := by
      rw [hDeriv2 s']
      calc
        |∑ t : Fin T, deriv (deriv (gTerm t)) s'| ≤
            ∑ t : Fin T, |deriv (deriv (gTerm t)) s'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin T, C :=
          Finset.sum_le_sum fun t _ ↦ hf.slice_second_deriv_bound (x t) (y t) wStar u hu.le s'
        _ = C * T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hLower2 : -(C * T) ≤ deriv (deriv g) s' := (abs_le.mp hBound2).1
    have hFact2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [sub_zero, hFact2] at hRem
    have hRemGe : -(1 / 2 : ℝ) * C * T * r ^ 2 ≤ deriv (deriv g) s' * r ^ 2 / 2 := by
      nlinarith [sq_nonneg r]
    have hG0 : g 0 = h wStar := by simp [g]
    have hGr : g r = h (wStar + r • u) := rfl
    linarith

/-! ### 2. Half-Ball Reflection Volume Lower Bound -/

/-- Half-ball volume lower bound (Appendix D lines 1355–1375): for any continuous linear functional
$L : \mathbb{R}^d \to \mathbb{R}$, center $\mathbf{w}^* \in \mathbb{R}^d$, and radius $r > 0$,
the half-ball $\{ \mathbf{w} \in \mathcal{B}_2^d(\mathbf{w}^*, r) : L(\mathbf{w} - \mathbf{w}^*)
\ge 0 \}$ has Lebesgue measure at least $\frac{1}{2} \mathrm{Vol}(\mathcal{B}_2^d(r))$. -/
theorem halfClosedBall_volume_ge {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ENNReal) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
      volume {w ∈ Metric.closedBall wStar r | 0 ≤ L (w - wStar)} := by
  let HPlus : Set (EuclideanSpace ℝ (Fin d)) :=
    {w ∈ Metric.closedBall wStar r | 0 ≤ L (w - wStar)}
  let HMinus : Set (EuclideanSpace ℝ (Fin d)) :=
    {w ∈ Metric.closedBall wStar r | L (w - wStar) ≤ 0}
  have hHPlusMeas : MeasurableSet HPlus :=
    measurableSet_closedBall.inter (isClosed_le continuous_const
      (L.continuous.comp (continuous_id.sub continuous_const))).measurableSet
  let refl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ (2 : ℝ) • wStar - w
  have hReflPres : MeasurePreserving refl volume volume := by
    have hEq : refl = (fun z ↦ (2 : ℝ) • wStar + z) ∘ Neg.neg := by
      ext w
      dsimp [refl]
      abel
    rw [hEq]
    exact (measurePreserving_add_left volume ((2 : ℝ) • wStar)).comp
      (Measure.measurePreserving_neg volume)
  have hPreimage : refl ⁻¹' HPlus = HMinus := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, HPlus, HMinus, Metric.mem_closedBall,
      dist_eq_norm, refl]
    have hDiff : (2 : ℝ) • wStar - w - wStar = -(w - wStar) := by module
    rw [hDiff, norm_neg, map_neg, Left.nonneg_neg_iff]
  have hEqVol : volume HMinus = volume HPlus := by
    rw [← hPreimage]
    exact hReflPres.measure_preimage hHPlusMeas.nullMeasurableSet
  have hCover : Metric.closedBall wStar r ⊆ HPlus ∪ HMinus := by
    intro w hw
    rcases le_total 0 (L (w - wStar)) with hGe | hLe
    · exact Or.inl ⟨hw, hGe⟩
    · exact Or.inr ⟨hw, hLe⟩
  have hBallEq :
      volume (Metric.closedBall wStar r) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [Measure.addHaar_closedBall volume wStar hr.le,
      Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) hr.le]
  have hSumLe :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
        2 * volume HPlus := by
    calc
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
          volume (Metric.closedBall wStar r) := hBallEq.symm
      _ ≤ volume (HPlus ∪ HMinus) := measure_mono hCover
      _ ≤ volume HPlus + volume HMinus := measure_union_le HPlus HMinus
      _ = 2 * volume HPlus := by rw [hEqVol, two_mul]
  have hHalfMul :
      (1 / 2 : ENNReal) * (2 * volume HPlus) = volume HPlus := by
    rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  calc
    (1 / 2 : ENNReal) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
        (1 / 2 : ENNReal) * (2 * volume HPlus) := by gcongr
    _ = volume HPlus := hHalfMul

/-! ### 3. Bounded-Hessian Sequential Regret Upper Bounds (Theorem 4 `\label{th4}`) -/

private lemma log_bernProb_differentiableAt {d : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {C : ℝ}
    (hf : HasUniformlyBoundedLogHessian f C)
    (x : X) (y : Bool) (w : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun w' ↦ Real.log (bernProb (f w' x) y)) w := by
  have hProbDiff : DifferentiableAt ℝ (fun w' ↦ bernProb (f w' x) y) w := by
    cases y
    · simp only [bernProb_false]
      exact (differentiableAt_const (1 : ℝ)).sub (hf.differentiable_w w x)
    · simp only [bernProb_true]
      exact hf.differentiable_w w x
  exact hProbDiff.log (bernProb_pos (hf.mem_Ioo w x) y).ne'

/-- Theorem 4 (`\label{th4}` / `\label{eq-th4}`, lines 908–923 & Appendix D lines 1322–1380)
for any nonempty compact parameter set $\mathcal{W} \subset \mathbb{R}^d$: if the Hessian of
$\log f$ is uniformly bounded by $C > 0$, then for $r = \sqrt{d / (C T)}$ and
$\mathcal{W}^* = \mathcal{W} + \mathcal{B}_2^d(r)$,
$$r_T^a(\mathcal{H}_f) \le \log \frac{\mathrm{Vol}(\mathcal{W}^*)}{\mathrm{Vol}(\mathcal{B}_2^d(r))}
+ \frac{d}{2} + \log 2.$$ -/
theorem th4_boundedHessian_compact_seqRegret_le {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X : Type*} [Nonempty X]
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : HasUniformlyBoundedLogHessian f C)
    {Wset : Set (EuclideanSpace ℝ (Fin d))}
    (hW_compact : IsCompact Wset) (hW_nonempty : Wset.Nonempty) :
    let r : ℝ := Real.sqrt ((d : ℝ) / (C * T))
    let Wstar : Set (EuclideanSpace ℝ (Fin d)) :=
      Wset + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
    seqRegret T {h | ∃ w ∈ Wset, h = f w} ≤
      Real.log ((volume Wstar).toReal /
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) +
        (d : ℝ) / 2 + Real.log 2 := by
  intro r Wstar
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrPos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hWstarCompact : IsCompact Wstar := hW_compact.add (isCompact_closedBall 0 r)
  have hWstarMeas : MeasurableSet Wstar := hWstarCompact.isClosed.measurableSet
  have hWstarNeTop : volume Wstar ≠ ⊤ := hWstarCompact.measure_lt_top.ne
  obtain ⟨wInit, hwInit⟩ := id hW_nonempty
  have hBallSubWstar : Metric.closedBall wInit r ⊆ Wstar := by
    intro w hw
    have hw0 : w - wInit ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    simpa using Set.add_mem_add hwInit hw0
  have hBallrPos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hGamPos : 0 < Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
      have : 0 < Real.Gamma (d / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    exact ENNReal.mul_pos (ENNReal.pow_ne_zero (ENNReal.ofReal_pos.mpr hrPos).ne' d)
      (ENNReal.ofReal_pos.mpr hGamPos).ne'
  have hBallrNeTop : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ⊤ :=
    (isCompact_closedBall 0 r).measure_lt_top.ne
  have hBallrToRealPos :
      0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal :=
    ENNReal.toReal_pos hBallrPos.ne' hBallrNeTop
  have hWstarPos : 0 < volume Wstar := by
    have hBallInitPos : 0 < volume (Metric.closedBall wInit r) := by
      rw [Measure.addHaar_closedBall volume wInit hrPos.le,
        ← Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) hrPos.le]
      exact hBallrPos
    exact lt_of_lt_of_le hBallInitPos (measure_mono hBallSubWstar)
  have hWstarToRealPos : 0 < (volume Wstar).toReal :=
    ENNReal.toReal_pos hWstarPos.ne' hWstarNeTop
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Wstar
  have : IsFiniteMeasure μ := ⟨by simp [μ, hWstarNeTop.lt_top]⟩
  let g : EuclideanSpace ℝ (Fin d) → SeqFun T X := fun w ↦ ofStaticFun (f w)
  let φ : OnlineStrategy T X Bool ℝ := bayesStrategy g μ
  have hfCont : ∀ x : X, Continuous (fun w ↦ f w x) := fun x ↦
    continuous_iff_continuousAt.mpr fun w ↦ (hf.differentiable_w w x).continuousAt
  have hPrefixCont : ∀ (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool),
      Continuous (fun w ↦ bayesPrefixWeight g t xPref yPrev w) := by
    intro t xPref yPrev
    change Continuous fun w ↦ ∏ s : Fin t.1,
      bernProb (f w (xPref ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_succ t.1)⟩)) (yPrev s)
    have hEach : ∀ s : Fin t.1, Continuous (fun w ↦
        bernProb (f w (xPref ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_succ t.1)⟩)) (yPrev s)) := by
      intro s
      cases yPrev s
      · simp only [bernProb_false]
        exact continuous_const.sub (hfCont _)
      · simp only [bernProb_true]
        exact hfCont _
    fun_prop
  have hPrefixPos : ∀ (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool) (w),
      0 < bayesPrefixWeight g t xPref yPrev w := by
    intro t xPref yPrev w
    exact Finset.prod_pos fun s _ ↦ bernProb_pos (hf.mem_Ioo w _) (yPrev s)
  have hPrefixInt : ∀ (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool),
      Integrable (fun w ↦ bayesPrefixWeight g t xPref yPrev w) μ := fun t xPref yPrev ↦
    (hPrefixCont t xPref yPrev).continuousOn.integrableOn_compact hWstarCompact
  have hProdInt : ∀ (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool),
      Integrable (fun w ↦ g w t xPref * bayesPrefixWeight g t xPref yPrev w) μ := by
    intro t xPref yPrev
    have hCont : Continuous (fun w ↦ g w t xPref * bayesPrefixWeight g t xPref yPrev w) :=
      (hfCont _).mul (hPrefixCont t xPref yPrev)
    exact hCont.continuousOn.integrableOn_compact hWstarCompact
  have hφMemIoo : ∀ (t : Fin T) (xPref : Fin (t.1 + 1) → X) (yPrev : Fin t.1 → Bool),
      φ t xPref yPrev ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t xPref yPrev
    change (∫ w, g w t xPref * bayesPrefixWeight g t xPref yPrev w ∂μ) /
      (∫ w, bayesPrefixWeight g t xPref yPrev w ∂μ) ∈ Set.Ioo (0 : ℝ) 1
    have hDenPos : 0 < ∫ w, bayesPrefixWeight g t xPref yPrev w ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun w ↦ (hPrefixPos t xPref yPrev w).le) (hPrefixInt t xPref yPrev)]
      have hSupp : Function.support (fun w ↦ bayesPrefixWeight g t xPref yPrev w) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun w ↦
          Function.mem_support.mpr (hPrefixPos t xPref yPrev w).ne'
      rw [hSupp]
      simp [μ, hWstarPos]
    have hNumPos : 0 < ∫ w, g w t xPref * bayesPrefixWeight g t xPref yPrev w ∂μ := by
      have hPosFn : ∀ w, 0 < g w t xPref * bayesPrefixWeight g t xPref yPrev w := fun w ↦
        mul_pos (hf.mem_Ioo w _).1 (hPrefixPos t xPref yPrev w)
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun w ↦ (hPosFn w).le) (hProdInt t xPref yPrev)]
      have hSupp :
          Function.support (fun w ↦ g w t xPref * bayesPrefixWeight g t xPref yPrev w) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun w ↦ Function.mem_support.mpr (hPosFn w).ne'
      rw [hSupp]
      simp [μ, hWstarPos]
    have hRemPos :
        0 < ∫ w, (1 - g w t xPref) * bayesPrefixWeight g t xPref yPrev w ∂μ := by
      have hRemCont :
          Continuous (fun w ↦ (1 - g w t xPref) * bayesPrefixWeight g t xPref yPrev w) :=
        (continuous_const.sub (hfCont _)).mul (hPrefixCont t xPref yPrev)
      have hRemInt :
          Integrable (fun w ↦ (1 - g w t xPref) * bayesPrefixWeight g t xPref yPrev w) μ :=
        hRemCont.continuousOn.integrableOn_compact hWstarCompact
      have hRemPosFn : ∀ w, 0 < (1 - g w t xPref) * bayesPrefixWeight g t xPref yPrev w :=
        fun w ↦ mul_pos (sub_pos.mpr (hf.mem_Ioo w _).2) (hPrefixPos t xPref yPrev w)
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun w ↦ (hRemPosFn w).le) hRemInt]
      have hSupp :
          Function.support
            (fun w ↦ (1 - g w t xPref) * bayesPrefixWeight g t xPref yPrev w) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun w ↦ Function.mem_support.mpr (hRemPosFn w).ne'
      rw [hSupp]
      simp [μ, hWstarPos]
    have hSubEq :
        (fun w ↦ (1 - g w t xPref) * bayesPrefixWeight g t xPref yPrev w) =
          fun w ↦ bayesPrefixWeight g t xPref yPrev w -
            g w t xPref * bayesPrefixWeight g t xPref yPrev w := by
      ext w; ring
    rw [hSubEq, integral_sub (hPrefixInt t xPref yPrev) (hProdInt t xPref yPrev)] at hRemPos
    exact ⟨div_pos hNumPos hDenPos, (div_lt_one hDenPos).mpr (sub_pos.mp hRemPos)⟩
  let Hset : Set (X → ℝ) := {h | ∃ w ∈ Wset, h = f w}
  have hHNonempty : Hset.Nonempty := ⟨f wInit, wInit, hwInit, rfl⟩
  have hHBound : ∀ h ∈ Hset, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨w, _, rfl⟩ x
    exact ⟨(hf.mem_Ioo w x).1.le, (hf.mem_Ioo w x).2.le⟩
  refine seqRegret_le_of_strategy hHNonempty hHBound φ hφMemIoo fun x y h hh ↦ ?_
  rcases hh with ⟨w₀, hw₀, rfl⟩
  have hIntWeight : ∀ n ≤ T, Integrable (fun w ↦ bayesWeight g x y n w) μ := by
    intro n _
    have hCont : Continuous (fun w ↦ bayesWeight g x y n w) := by
      change Continuous fun w ↦
        ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < n), bernProb (f w (x s)) (y s)
      have hEach : ∀ s : Fin T, Continuous (fun w ↦ bernProb (f w (x s)) (y s)) := by
        intro s
        cases y s
        · simp only [bernProb_false]
          exact continuous_const.sub (hfCont _)
        · simp only [bernProb_true]
          exact hfCont _
      fun_prop
    exact hCont.continuousOn.integrableOn_compact hWstarCompact
  have hPosWeight : ∀ n ≤ T, 0 < ∫ w, bayesWeight g x y n w ∂μ := by
    intro n hn
    have hWPosFn : ∀ w, 0 < bayesWeight g x y n w := fun w ↦
      Finset.prod_pos fun s _ ↦ bernProb_pos (hf.mem_Ioo w _) (y s)
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun w ↦ (hWPosFn w).le) (hIntWeight n hn)]
    have hSupp : Function.support (fun w ↦ bayesWeight g x y n w) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun w ↦ Function.mem_support.mpr (hWPosFn w).ne'
    rw [hSupp]
    simp [μ, hWstarPos]
  have hPosPred : ∀ t : Fin T, 0 < bernProb (evalOnlineStrategy φ x y t) (y t) := fun t ↦
    bernProb_pos (hφMemIoo t (prefixOf x t) (strictPrefixOf y t)) (y t)
  have hProdWeight : ∀ t : Fin T,
      Integrable (fun w ↦ g w t (prefixOf x t) * bayesWeight g x y t.1 w) μ := by
    intro t
    simpa only [bayesPrefixWeight_eq_bayesWeight] using
      hProdInt t (prefixOf x t) (strictPrefixOf y t)
  have hBayesLe := sum_binaryLogLoss_bayesStrategy_le g μ x y hIntWeight hProdWeight hPosWeight
  let hLog : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    ∑ t : Fin T, Real.log (bernProb (f w (x t)) (y t))
  have hhLogDiff : Differentiable ℝ hLog := fun w ↦ by
    have hEach : ∀ t : Fin T,
        DifferentiableAt ℝ (fun w' ↦ Real.log (bernProb (f w' (x t)) (y t))) w :=
      fun t ↦ log_bernProb_differentiableAt hf (x t) (y t) w
    dsimp [hLog]
    fun_prop
  have hhLogCont : Continuous hLog := hhLogDiff.continuous
  obtain ⟨wStar, hwStarMem, hwStarMax⟩ :=
    hW_compact.exists_isMaxOn hW_nonempty hhLogCont.continuousOn
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ hLog wStar
  let HPlus : Set (EuclideanSpace ℝ (Fin d)) :=
    {w ∈ Metric.closedBall wStar r | 0 ≤ L (w - wStar)}
  have hHPlusSub : HPlus ⊆ Wstar := by
    rintro w ⟨hwBall, _⟩
    have hw0 : w - wStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hwBall
    simpa using Set.add_mem_add hwStarMem hw0
  have hHPlusMeas : MeasurableSet HPlus :=
    measurableSet_closedBall.inter (isClosed_le continuous_const
      (L.continuous.comp (continuous_id.sub continuous_const))).measurableSet
  have hHPlusNeTop : volume HPlus ≠ ⊤ :=
    ((measure_mono hHPlusSub).trans_lt hWstarNeTop.lt_top).ne
  have hExpLog : ∀ w, Real.exp (hLog w) = expertProb (f w) x y := by
    intro w
    rw [expertProb_def, seqProb_def]
    dsimp [hLog]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    exact Real.exp_log (bernProb_pos (hf.mem_Ioo w (x t)) (y t))
  have hHPlusLower : ∀ w ∈ HPlus,
      Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y ≤ expertProb (f w) x y := by
    rintro w ⟨hwBall, hwHalf⟩
    have hw0Le : hLog w₀ ≤ hLog wStar := hwStarMax hw₀
    have hwLower : hLog wStar - (d : ℝ) / 2 ≤ hLog w := by
      by_cases hEq : w = wStar
      · subst hEq
        linarith
      · let s : ℝ := ‖w - wStar‖
        have hsPos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
        have hsLe : s ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm, s] using hwBall
        let u : EuclideanSpace ℝ (Fin d) := s⁻¹ • (w - wStar)
        have huNorm : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hEq)
        have hwRay : wStar + s • u = w := by
          dsimp [u]
          rw [smul_smul, mul_inv_cancel₀ hsPos.ne', one_smul, add_sub_cancel]
        have hDerivRay : 0 ≤ deriv (fun τ : ℝ ↦ hLog (wStar + τ • u)) 0 := by
          rw [deriv_ray_eq_fderiv (hhLogDiff wStar)]
          have hLu : L u = s⁻¹ * L (w - wStar) := by
            dsimp [L, u]
            rw [map_smul, smul_eq_mul]
          dsimp [L] at hLu
          rw [hLu]
          exact mul_nonneg (inv_nonneg.mpr hsPos.le) hwHalf
        have hTaylor := ray_logLikelihood_taylor_lower hf x y wStar u huNorm hsPos.le
        dsimp only at hTaylor
        rw [hwRay] at hTaylor
        have hrSq : r ^ 2 = (d : ℝ) / (C * T) := Real.sq_sqrt (by positivity)
        have hsSq : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hsPos.le hsLe 2
        have hQuad : (1 / 2 : ℝ) * C * T * s ^ 2 ≤ (d : ℝ) / 2 := by
          calc
            (1 / 2 : ℝ) * C * T * s ^ 2 ≤ (1 / 2 : ℝ) * C * T * r ^ 2 :=
              mul_le_mul_of_nonneg_left hsSq (by positivity)
            _ = (1 / 2 : ℝ) * C * T * ((d : ℝ) / (C * T)) := by rw [hrSq]
            _ = (d : ℝ) / 2 := by field_simp [hC.ne', hTPos.ne']
        have hLin : 0 ≤ s * deriv (fun τ : ℝ ↦ hLog (wStar + τ • u)) 0 :=
          mul_nonneg hsPos.le hDerivRay
        linarith
    rw [← hExpLog w₀, ← hExpLog w, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hIntExpert : IntegrableOn (fun w ↦ expertProb (f w) x y) Wstar volume := by
    have hEq : (fun w ↦ expertProb (f w) x y) = fun w ↦ bayesWeight g x y T w := by
      ext w
      rw [bayesWeight_horizon]
      rfl
    rw [hEq]
    exact hIntWeight T le_rfl
  have hIntLower :
      Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y *
          ((1 / 2 : ℝ) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) ≤
        ∫ w, seqFunProb (g w) x y ∂μ := by
    have hEq : (∫ w, seqFunProb (g w) x y ∂μ) = ∫ w in Wstar, expertProb (f w) x y := rfl
    rw [hEq]
    have hVolToReal :
        (1 / 2 : ℝ) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤
          (volume HPlus).toReal := by
      have hVol := halfClosedBall_volume_ge L wStar hrPos
      have hNeTopL : (1 / 2 : ENNReal) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) hBallrNeTop
      have hToReal := (ENNReal.toReal_le_toReal hNeTopL hHPlusNeTop).mpr hVol
      simpa [ENNReal.toReal_mul] using hToReal
    have hSetMono :
        ∫ w in HPlus, expertProb (f w) x y ≤ ∫ w in Wstar, expertProb (f w) x y :=
      setIntegral_mono_set hIntExpert
        (ae_of_all _ fun w ↦ expertProb_nonneg
          (fun x' ↦ ⟨(hf.mem_Ioo w x').1.le, (hf.mem_Ioo w x').2.le⟩) x y)
        (ae_of_all _ fun w hw ↦ hHPlusSub hw)
    have hConstLe :
        Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y * (volume HPlus).toReal ≤
          ∫ w in HPlus, expertProb (f w) x y := by
      have hRaw := setIntegral_ge_of_const_le hHPlusMeas hHPlusNeTop hHPlusLower
        (hIntExpert.mono_set hHPlusSub)
      simpa [Measure.real_def, smul_eq_mul, mul_comm] using hRaw
    have hProb0Pos : 0 < expertProb (f w₀) x y :=
      seqProb_pos (fun t ↦ hf.mem_Ioo w₀ (x t)) y
    have hPrefNonneg : 0 ≤ Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y := by positivity
    calc
      Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y *
          ((1 / 2 : ℝ) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) ≤
        Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y * (volume HPlus).toReal :=
          mul_le_mul_of_nonneg_left hVolToReal hPrefNonneg
      _ ≤ ∫ w in HPlus, expertProb (f w) x y := hConstLe
      _ ≤ ∫ w in Wstar, expertProb (f w) x y := hSetMono
  have hOneInt : (∫ _w, (1 : ℝ) ∂μ) = (volume Wstar).toReal := by
    simp [μ, Measure.real_def]
  let B : ℝ :=
    Real.log ((volume Wstar).toReal /
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) +
      (d : ℝ) / 2 + Real.log 2
  have hProb0Pos : 0 < expertProb (f w₀) x y :=
    seqProb_pos (fun t ↦ hf.mem_Ioo w₀ (x t)) y
  have hRatioGe :
      expertProb (f w₀) x y * Real.exp (-B) ≤
        (∫ w, seqFunProb (g w) x y ∂μ) / (∫ _w, (1 : ℝ) ∂μ) := by
    rw [hOneInt]
    have hExpNegB :
        Real.exp (-B) =
          ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal /
            (volume Wstar).toReal) * Real.exp (-(d : ℝ) / 2) * (1 / 2 : ℝ) := by
      dsimp [B]
      have hNeg :
          -(Real.log ((volume Wstar).toReal /
              (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) +
            (d : ℝ) / 2 + Real.log 2) =
          Real.log ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal /
            (volume Wstar).toReal) + -(d : ℝ) / 2 + -Real.log 2 := by
        rw [Real.log_div hWstarToRealPos.ne' hBallrToRealPos.ne',
          Real.log_div hBallrToRealPos.ne' hWstarToRealPos.ne']
        ring
      rw [hNeg, Real.exp_add, Real.exp_add,
        Real.exp_log (div_pos hBallrToRealPos hWstarToRealPos), Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [hExpNegB, le_div_iff₀ hWstarToRealPos]
    calc
      expertProb (f w₀) x y *
          (((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal /
            (volume Wstar).toReal) * Real.exp (-(d : ℝ) / 2) * (1 / 2 : ℝ)) *
          (volume Wstar).toReal =
        Real.exp (-(d : ℝ) / 2) * expertProb (f w₀) x y *
          ((1 / 2 : ℝ) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) := by
        field_simp [hWstarToRealPos.ne']
      _ ≤ ∫ w, seqFunProb (g w) x y ∂μ := hIntLower
  have hNumPosFinal : 0 < (∫ w, seqFunProb (g w) x y ∂μ) / (∫ _w, (1 : ℝ) ∂μ) :=
    lt_of_lt_of_le (mul_pos hProb0Pos (Real.exp_pos _)) hRatioGe
  have hLogLe :
      -Real.log ((∫ w, seqFunProb (g w) x y ∂μ) / (∫ _w, (1 : ℝ) ∂μ)) ≤
        -Real.log (expertProb (f w₀) x y) + B := by
    have hLog := Real.log_le_log (mul_pos hProb0Pos (Real.exp_pos _)) hRatioGe
    rw [Real.log_mul hProb0Pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
    linarith
  have hLossSum := sum_binaryLogLoss_eq_neg_log_seqProb hPosPred
  have hLossTot : (∑ t : Fin T, binaryLogLoss (evalOnlineStrategy φ x y t) (y t)) ≤
      -Real.log (expertProb (f w₀) x y) + B := hBayesLe.trans hLogLe
  rw [hLossSum] at hLossTot
  have hNegLogLe :
      Real.log (expertProb (f w₀) x y) - B ≤
        Real.log (seqProb (evalOnlineStrategy φ x y) y) := by linarith
  have hSeqPos : 0 < seqProb (evalOnlineStrategy φ x y) y :=
    Finset.prod_pos fun t _ ↦ hPosPred t
  have hExpStep := Real.exp_le_exp.mpr hNegLogLe
  rw [Real.exp_sub, Real.exp_log hProb0Pos, Real.exp_log hSeqPos] at hExpStep
  have hMulLe := (div_le_iff₀ (Real.exp_pos B)).mp hExpStep
  rwa [mul_comm] at hMulLe

/-- Theorem 4 (`\label{th4}`, line 922) specialized to the Euclidean ball
$\mathcal{W} = \mathcal{B}_2^d(R)$:
$$r_T^a(\mathcal{H}_f) \le \frac{d}{2} \log\left(\frac{2 C R^2 T}{d} + 2\right) +
\frac{d}{2} + \log 2.$$ -/
theorem th4_boundedHessian_ball_seqRegret_le {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X : Type*} [Nonempty X]
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hf : HasUniformlyBoundedLogHessian f C) :
    seqRegret T {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, h = f w} ≤
      (d / 2 : ℝ) * Real.log (2 * C * R ^ 2 * T / d + 2) + (d : ℝ) / 2 + Real.log 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let r : ℝ := Real.sqrt ((d : ℝ) / (C * T))
  have hrPos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let Wset : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  let Wstar : Set (EuclideanSpace ℝ (Fin d)) :=
    Wset + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  have hComp := th4_boundedHessian_compact_seqRegret_le hd hT hC hf
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (Metric.nonempty_closedBall.mpr hR.le)
  dsimp only at hComp
  have hSubBall : Wstar ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + r) := by
    rintro w ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    simp only [Wset, Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂ ⊢
    exact (norm_add_le w₁ w₂).trans (add_le_add hw₁ hw₂)
  have hGamPos : 0 < Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    have : 0 < Real.Gamma (d / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hGamNeZero : ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hGamPos).ne'
  have hGamNeTop : ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hBallrVol :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
        ENNReal.ofReal (r ^ d) *
          ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_pow hrPos.le]
  have hBallRrVol :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + r)) =
        ENNReal.ofReal ((R + r) ^ d) *
          ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  have hBallRrNeTop : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + r)) ≠ ⊤ :=
    (isCompact_closedBall 0 (R + r)).measure_lt_top.ne
  have hWstarToRealLe :
      (volume Wstar).toReal ≤
        (R + r) ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
    calc
      (volume Wstar).toReal ≤
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + r))).toReal :=
        (ENNReal.toReal_le_toReal
          ((measure_mono hSubBall).trans_lt hBallRrNeTop.lt_top).ne hBallRrNeTop).mpr
          (measure_mono hSubBall)
      _ = (R + r) ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
        rw [hBallRrVol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal hGamPos.le]
  have hBallrToRealEq :
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
        r ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
    rw [hBallrVol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hGamPos.le]
  have hBallrToRealPos :
      0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
    rw [hBallrToRealEq]
    positivity
  have hWstarPos : 0 < volume Wstar := by
    have hSub0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Wstar := by
      intro w hw
      have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Wset := Metric.mem_closedBall_self hR.le
      simpa using Set.add_mem_add h0 hw
    have hBallrPos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
      rw [hBallrVol]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hGamNeZero
    exact lt_of_lt_of_le hBallrPos (measure_mono hSub0)
  have hWstarToRealPos : 0 < (volume Wstar).toReal :=
    ENNReal.toReal_pos hWstarPos.ne'
      ((measure_mono hSubBall).trans_lt hBallRrNeTop.lt_top).ne
  have hRatioLe :
      (volume Wstar).toReal /
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤
        ((R + r) / r) ^ d := by
    rw [div_pow, div_le_div_iff₀ hBallrToRealPos (by positivity), hBallrToRealEq]
    calc
      (volume Wstar).toReal * r ^ d ≤
          ((R + r) ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1))) * r ^ d :=
        mul_le_mul_of_nonneg_right hWstarToRealLe (by positivity)
      _ = (R + r) ^ d * (r ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1))) := by ring
  have hSqLe : ((R + r) / r) ^ 2 ≤ 2 * C * R ^ 2 * T / d + 2 := by
    have hrSq : r ^ 2 = (d : ℝ) / (C * T) := Real.sq_sqrt (by positivity)
    have hNum : (R + r) ^ 2 ≤ 2 * R ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (R - r)]
    calc
      ((R + r) / r) ^ 2 = (R + r) ^ 2 / r ^ 2 := div_pow _ _ 2
      _ ≤ (2 * R ^ 2 + 2 * r ^ 2) / r ^ 2 :=
        div_le_div_of_nonneg_right hNum (by positivity)
      _ = 2 * R ^ 2 / r ^ 2 + 2 := by field_simp [hrPos.ne']
      _ = 2 * R ^ 2 / ((d : ℝ) / (C * T)) + 2 := by rw [hrSq]
      _ = 2 * C * R ^ 2 * T / d + 2 := by field_simp [hC.ne', hTPos.ne', hdPos.ne']
  have hLogLe :
      Real.log ((volume Wstar).toReal /
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) ≤
        (d / 2 : ℝ) * Real.log (2 * C * R ^ 2 * T / d + 2) := by
    have hLog1 :
        Real.log ((volume Wstar).toReal /
            (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) ≤
          (d : ℝ) * Real.log ((R + r) / r) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (div_pos hWstarToRealPos hBallrToRealPos) hRatioLe
    have hLog2 :
        (d : ℝ) * Real.log ((R + r) / r) =
          (d / 2 : ℝ) * Real.log (((R + r) / r) ^ 2) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hLog3 :
        (d / 2 : ℝ) * Real.log (((R + r) / r) ^ 2) ≤
          (d / 2 : ℝ) * Real.log (2 * C * R ^ 2 * T / d + 2) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hSqLe) (by positivity)
    linarith
  linarith

end Papers.arxiv_2205_03728
