module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.MercerRKHS

/-!
# Localization Functionals, Elementary Mercer Bounds, and Truncation Bias

This module formalizes the localized RKHS function classes (`localizedShiftedBall`,
`localizedGoodSet`), the localization complexity functionals (`reweightedMFun`,
`reweightedMFunNew`), elementary Mercer coordinate and sup-norm bounds
(`mercerCoord_tsum_sq_div_min_le_ten`, `abs_apply_le_sqrt_ten_mul_kernelComplexity`),
and the deterministic truncation-bias bound `termTwoA_le` for truncated importance-reweighted
kernel ridge regression under standard Lean axioms.

## Source correspondence

* `CovariateShift.tex`, Section 3.2 (`eq:M-function`), Section 4.3 (`EqnElementary`,
  `EqnBoundTermTwoA`), Appendix C (`AppProofElementary`), and Appendix D (`eq:M-function-new`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Localized Function Classes and Complexity Functionals -/

/-- Origin-centered localized RKHS intersection ball
$\{h \in \mathcal{H} \mid \|h\|_{L^2(Q)}^2 \le r^2 \text{ and } \|h\|_{\mathcal{H}} \le 3R\}$. -/
def localizedShiftedBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (R r : ℝ) : Set H :=
  {h : H | l2ErrorSq Q h 0 ≤ r ^ 2 ∧ ‖h‖ ≤ 3 * R}

/-- Unfolding formula for `localizedShiftedBall`. -/
theorem localizedShiftedBall_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (R r : ℝ) :
    localizedShiftedBall (H := H) Q R r = {h : H | l2ErrorSq Q h 0 ≤ r ^ 2 ∧ ‖h‖ ≤ 3 * R} := by
  rfl

/-- Membership characterization for `localizedShiftedBall`. -/
@[simp]
theorem mem_localizedShiftedBall_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {R r : ℝ} {h : H} :
    h ∈ localizedShiftedBall Q R r ↔ l2ErrorSq Q h 0 ≤ r ^ 2 ∧ ‖h‖ ≤ 3 * R :=
  Iff.rfl

/-- Localized neighborhood around a target regression function `f_star`:
$\{g \in \mathcal{H} \mid \|g - f^*\|_{L^2(Q)}^2 \le r^2 \text{ and }
\|g - f^*\|_{\mathcal{H}} \le 3R\}$. -/
def localizedGoodSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (f_star : H) (R r : ℝ) : Set H :=
  {g : H | l2ErrorSq Q g f_star ≤ r ^ 2 ∧ ‖g - f_star‖ ≤ 3 * R}

/-- Unfolding formula for `localizedGoodSet`. -/
theorem localizedGoodSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (f_star : H) (R r : ℝ) :
    localizedGoodSet Q f_star R r =
      {g : H | l2ErrorSq Q g f_star ≤ r ^ 2 ∧ ‖g - f_star‖ ≤ 3 * R} := by
  rfl

/-- Explicit norm and error characterization of `localizedGoodSet`. -/
@[simp]
theorem mem_localizedGoodSet_iff_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {f_star : H} {R r : ℝ} {g : H} :
    g ∈ localizedGoodSet Q f_star R r ↔ l2ErrorSq Q g f_star ≤ r ^ 2 ∧ ‖g - f_star‖ ≤ 3 * R :=
  Iff.rfl

/-- Translation equivalence between `localizedGoodSet Q f_star R r` and
`localizedShiftedBall Q R r`. -/
theorem mem_localizedGoodSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {f_star : H} {R r : ℝ} {g : H} :
    g ∈ localizedGoodSet Q f_star R r ↔ g - f_star ∈ localizedShiftedBall Q R r := by
  have hl2 : l2ErrorSq Q g f_star = l2ErrorSq Q (⇑(g - f_star)) 0 := by
    simp [l2ErrorSq_def]
  rw [mem_localizedGoodSet_iff_le, mem_localizedShiftedBall_iff, hl2]

/-- Large-noise localization complexity functional
$\mathcal{M}(\delta) = c_0 \sqrt{\frac{\sigma^2 V^2 \log^3 n}{n} \Psi(\delta, \mu)}$. -/
def reweightedMFun (c₀ : ℝ) (n : ℕ) (V_sq σ : ℝ) (μ : ℕ → ℝ) (R δ : ℝ) : ℝ :=
  c₀ * Real.sqrt ((σ ^ 2 * V_sq * (Real.log n) ^ 3 / n) * RKHS.kernelComplexity μ R δ)

/-- Definitional formula for `reweightedMFun`. -/
theorem reweightedMFun_def (c₀ : ℝ) (n : ℕ) (V_sq σ : ℝ) (μ : ℕ → ℝ) (R δ : ℝ) :
    reweightedMFun c₀ n V_sq σ μ R δ =
      c₀ * Real.sqrt ((σ ^ 2 * V_sq * (Real.log n) ^ 3 / n) * RKHS.kernelComplexity μ R δ) := by
  rfl

/-- All-noise localization complexity functional
$\mathcal{M}^{\mathrm{new}}(\delta) = c_0 \sqrt{\frac{V^2 \log^3 n}{n}}
(\Psi(\delta, \mu) + \sigma \sqrt{\Psi(\delta, \mu)})$. -/
def reweightedMFunNew (c₀ : ℝ) (n : ℕ) (V_sq σ : ℝ) (μ : ℕ → ℝ) (R δ : ℝ) : ℝ :=
  c₀ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
    (RKHS.kernelComplexity μ R δ + σ * Real.sqrt (RKHS.kernelComplexity μ R δ))

/-- Definitional formula for `reweightedMFunNew`. -/
theorem reweightedMFunNew_def (c₀ : ℝ) (n : ℕ) (V_sq σ : ℝ) (μ : ℕ → ℝ) (R δ : ℝ) :
    reweightedMFunNew c₀ n V_sq σ μ R δ =
      c₀ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
        (RKHS.kernelComplexity μ R δ + σ * Real.sqrt (RKHS.kernelComplexity μ R δ)) := by
  rfl

/-- Factored form of `reweightedMFunNew` when `0 < σ` and eigenvalues are nonnegative:
$\mathcal{M}^{\mathrm{new}}(\delta) = c_0 \sqrt{\frac{\sigma^2 V^2 \log^3 n}{n} \Psi(\delta,\mu)}
(\sqrt{\Psi(\delta,\mu)/\sigma^2} + 1)$. -/
theorem reweightedMFunNew_eq_of_sigma_pos (c₀ : ℝ) (n : ℕ) (V_sq : ℝ) {σ : ℝ}
    {μ : ℕ → ℝ} (hμ : ∀ j : ℕ, 0 ≤ μ j) (R δ : ℝ) (hσ : 0 < σ) :
    reweightedMFunNew c₀ n V_sq σ μ R δ =
      c₀ * Real.sqrt ((σ ^ 2 * V_sq * (Real.log n) ^ 3 / n) * RKHS.kernelComplexity μ R δ) *
        (Real.sqrt (RKHS.kernelComplexity μ R δ / σ ^ 2) + 1) := by
  rw [reweightedMFunNew_def]
  set A := V_sq * (Real.log n) ^ 3 / n
  set Ψ := RKHS.kernelComplexity μ R δ
  have hΨ : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hμ R δ
  rcases le_or_gt 0 A with hA | hA
  · have h1 : Real.sqrt ((σ ^ 2 * V_sq * (Real.log n) ^ 3 / n) * Ψ) =
        σ * Real.sqrt A * Real.sqrt Ψ := by
      rw [show σ ^ 2 * V_sq * (Real.log n) ^ 3 / n = σ ^ 2 * A by dsimp [A]; ring,
        Real.sqrt_mul (mul_nonneg (sq_nonneg σ) hA), Real.sqrt_mul (sq_nonneg σ),
        Real.sqrt_sq hσ.le]
    have h2 : Real.sqrt (Ψ / σ ^ 2) = Real.sqrt Ψ / σ := by
      rw [Real.sqrt_div hΨ, Real.sqrt_sq hσ.le]
    have hmul : σ * Real.sqrt Ψ * (Real.sqrt Ψ / σ + 1) = Ψ + σ * Real.sqrt Ψ := by
      calc σ * Real.sqrt Ψ * (Real.sqrt Ψ / σ + 1)
          = Real.sqrt Ψ * Real.sqrt Ψ + σ * Real.sqrt Ψ := by field_simp [hσ.ne']
        _ = Ψ + σ * Real.sqrt Ψ := by rw [Real.mul_self_sqrt hΨ]
    rw [h1, h2, ← hmul]; ring
  · have hprod_le : (σ ^ 2 * V_sq * (Real.log n) ^ 3 / n) * Ψ ≤ 0 := by
      rw [show σ ^ 2 * V_sq * (Real.log n) ^ 3 / n = σ ^ 2 * A by dsimp [A]; ring]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hA.le) hΨ
    rw [Real.sqrt_eq_zero_of_nonpos hA.le, Real.sqrt_eq_zero_of_nonpos hprod_le]; ring

/-! ### 2. Elementary Mercer Bounds and Shared Separability/Measure Helpers -/

/-- Weighted squared Mercer coordinate series bound on `localizedShiftedBall Q R r`:
$\sum_{j=0}^\infty \theta_j^2 / \min\{r^2, \mu_j R^2\} \le 10$. -/
theorem mercerCoord_tsum_sq_div_min_le_ten {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {h : H} (hh : h ∈ localizedShiftedBall Q R r) :
    Summable (fun j : ℕ ↦ (mercerCoord hM h j) ^ 2 / min (r ^ 2) (μ j * R ^ 2)) ∧
      (∑' j : ℕ, (mercerCoord hM h j) ^ 2 / min (r ^ 2) (μ j * R ^ 2)) ≤ 10 := by
  obtain ⟨hl2, hnorm⟩ := mem_localizedShiftedBall_iff.mp hh
  have hθ : RKHS.InMercerEllipsoid μ (3 * R) (mercerCoord hM h) :=
    (hM.inMercerEllipsoid_mercerCoord_iff (by positivity) h).mpr hnorm
  have hl2_seq : (∑' j : ℕ, (mercerCoord hM h j) ^ 2) ≤ r ^ 2 := by
    rwa [hM.l2ErrorSq_zero_eq_l2NormSqSeq h, RKHS.l2NormSqSeq_def] at hl2
  exact RKHS.tsum_sq_div_min_le_of_l2_and_mercer hM.mercer_eigenvalues.nonneg hr hR hθ
    (hM.summable_mercerCoord_sq h) hl2_seq

/-- Pointwise sup-norm bound $|h(x)| \le \sqrt{10 \Psi(r, \mu)}$ for every
`h ∈ localizedShiftedBall Q R r` under `IsEigenfunBounded φ`. -/
theorem abs_apply_le_sqrt_ten_mul_kernelComplexity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (hφ : IsEigenfunBounded φ) {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {h : H} (hh : h ∈ localizedShiftedBall Q R r) (x : X) :
    |h x| ≤ Real.sqrt (10 * RKHS.kernelComplexity μ R r) := by
  obtain ⟨hl2, hnorm⟩ := mem_localizedShiftedBall_iff.mp hh
  have hθ : RKHS.InMercerEllipsoid μ (3 * R) (mercerCoord hM h) :=
    (hM.inMercerEllipsoid_mercerCoord_iff (by positivity) h).mpr hnorm
  have hl2_seq : (∑' j : ℕ, (mercerCoord hM h j) ^ 2) ≤ r ^ 2 := by
    rwa [hM.l2ErrorSq_zero_eq_l2NormSqSeq h, RKHS.l2NormSqSeq_def] at hl2
  rw [hM.apply_eq_tsum h x]
  exact (RKHS.abs_tsum_mul_le_sqrt_ten_mul_kernelComplexity hM.mercer_eigenvalues.nonneg
    hM.mercer_eigenvalues.summable hr hR hθ (hM.summable_mercerCoord_sq h) hl2_seq
    (fun j ↦ (isEigenfunBounded_iff φ).mp hφ j x)).2

section LocalizedBallHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
  {P Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}

omit [CompleteSpace H] in
/-- `0` belongs to `localizedShiftedBall Q R r` whenever `0 ≤ R`. -/
theorem zero_mem_localizedShiftedBall (Q : Measure X) {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    (0 : H) ∈ localizedShiftedBall Q R r := by
  rw [mem_localizedShiftedBall_iff]
  have h0 : l2ErrorSq Q (⇑(0 : H)) 0 = 0 := by simp
  exact ⟨h0.trans_le (sq_nonneg r), by simp only [norm_zero]; positivity⟩

omit [CompleteSpace H] in
/-- `localizedShiftedBall Q R r` is nonempty whenever `0 ≤ R`. -/
theorem nonempty_localizedShiftedBall (Q : Measure X) {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    Nonempty (localizedShiftedBall (H := H) Q R r) :=
  ⟨⟨0, zero_mem_localizedShiftedBall Q hR r⟩⟩

/-- Pointwise squared evaluation bound $(h(x))^2 \le 10 \Psi(r, \mu)$ on
`localizedShiftedBall Q R r`. -/
theorem sq_apply_le_ten_mul_kernelComplexity (hM : MercerRKHS H Q μ φ)
    (hφ : IsEigenfunBounded φ) {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {h : H} (hh : h ∈ localizedShiftedBall Q R r) (x : X) :
    (h x) ^ 2 ≤ 10 * RKHS.kernelComplexity μ R r := by
  have habs := abs_apply_le_sqrt_ten_mul_kernelComplexity hM hφ hr hR hh x
  have hnn : 0 ≤ 10 * RKHS.kernelComplexity μ R r :=
    mul_nonneg (by norm_num) (RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r)
  rw [← sq_abs (h x), ← Real.sq_sqrt hnn]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma abs_of_hasSum_mercerCoord_mul_le (hM : MercerRKHS H Q μ φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {h : H} (hh : h ∈ localizedShiftedBall Q R r)
    {α : ℕ → ℝ} (hα : Summable (fun j : ℕ ↦ min (r ^ 2) (μ j * R ^ 2) * (α j) ^ 2))
    {S : ℝ} (hS : HasSum (fun j : ℕ ↦ mercerCoord hM h j * α j) S) :
    |S| ≤ Real.sqrt (10 * ∑' j : ℕ, min (r ^ 2) (μ j * R ^ 2) * (α j) ^ 2) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hh0 : h = 0 := norm_le_zero_iff.mp (by simpa using (mem_localizedShiftedBall_iff.mp hh).2)
    subst hh0
    have hzero : HasSum (fun j : ℕ ↦ mercerCoord hM (0 : H) j * α j) 0 := by
      simp [mercerCoord_zero]
    rw [hS.unique hzero, abs_zero]
    exact Real.sqrt_nonneg _
  · obtain ⟨ha_sum, ha_le⟩ := mercerCoord_tsum_sq_div_min_le_ten hM hr hR_pos.le hh
    set b : ℕ → ℝ := fun j ↦ min (r ^ 2) (μ j * R ^ 2)
    set a : ℕ → ℝ := fun j ↦ (mercerCoord hM h j) ^ 2 / b j
    have hb_nn : ∀ j, 0 ≤ b j := fun j ↦
      le_min (sq_nonneg r) (mul_nonneg (hM.mercer_eigenvalues.nonneg j) (sq_nonneg R))
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ div_nonneg (sq_nonneg _) (hb_nn j)
    have hfact : ∀ j, |mercerCoord hM h j * α j| =
        Real.sqrt (a j) * Real.sqrt (b j * (α j) ^ 2) := fun j ↦ by
      by_cases hμ0 : μ j = 0
      · simp [a, mercerCoord_apply, hμ0]
      · have hb_pos : 0 < b j := lt_min (sq_pos_of_pos hr)
          (mul_pos (lt_of_le_of_ne (hM.mercer_eigenvalues.nonneg j) (Ne.symm hμ0))
            (sq_pos_of_pos hR_pos))
        rw [← Real.sqrt_mul (ha_nn j),
          show a j * (b j * (α j) ^ 2) = (mercerCoord hM h j * α j) ^ 2 by
            dsimp [a]; field_simp [hb_pos.ne'],
          Real.sqrt_sq_eq_abs]
    have hsq : S ^ 2 ≤ 10 * ∑' j : ℕ, b j * (α j) ^ 2 := by
      refine le_of_tendsto (hS.tendsto_sum_nat.pow 2) (Eventually.of_forall fun N ↦ ?_)
      have h1 : (∑ j ∈ Finset.range N, mercerCoord hM h j * α j) ^ 2 ≤
          (∑ j ∈ Finset.range N, |mercerCoord hM h j * α j|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun j ↦ Real.sqrt (a j)) (fun j ↦ Real.sqrt (b j * (α j) ^ 2))
      rw [Finset.sum_congr rfl fun j _ ↦ (hfact j).symm] at hcs
      have hr1 : ∑ j ∈ Finset.range N, (Real.sqrt (a j)) ^ 2 ≤ 10 := by
        rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (ha_nn j)]
        exact (ha_sum.sum_le_tsum _ fun j _ ↦ ha_nn j).trans ha_le
      have hr2 : ∑ j ∈ Finset.range N, (Real.sqrt (b j * (α j) ^ 2)) ^ 2 ≤
          ∑' j : ℕ, b j * (α j) ^ 2 := by
        rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (hb_nn j) (sq_nonneg _))]
        exact hα.sum_le_tsum _ fun j _ ↦ mul_nonneg (hb_nn j) (sq_nonneg _)
      exact h1.trans (hcs.trans (mul_le_mul hr1 hr2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)))
    exact (Real.le_sqrt (abs_nonneg S)
      (mul_nonneg (by norm_num) (tsum_nonneg fun j ↦ mul_nonneg (hb_nn j) (sq_nonneg _)))).mpr
      (by rwa [sq_abs])

/-- Summability of the weighted quadratic eigenfunction series
`j ↦ min (r ^ 2) (μ j * R ^ 2) * (∑ i, c i * φ j (x i)) ^ 2`. -/
theorem summable_min_mul_sum_eigenfun_sq (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    (R r : ℝ) {n : ℕ} (c : Fin n → ℝ) (x : Fin n → X) :
    Summable (fun j : ℕ ↦ min (r ^ 2) (μ j * R ^ 2) * (∑ i : Fin n, c i * φ j (x i)) ^ 2) := by
  have hb_nn : ∀ j, 0 ≤ min (r ^ 2) (μ j * R ^ 2) := fun j ↦
    le_min (sq_nonneg r) (mul_nonneg (hM.mercer_eigenvalues.nonneg j) (sq_nonneg R))
  have hb_sum := RKHS.summable_min_sq_mul hM.mercer_eigenvalues.nonneg
    hM.mercer_eigenvalues.summable R r
  set C := ∑ i : Fin n, |c i|
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hb_nn j) (sq_nonneg _)) (fun j ↦ ?_)
    (hb_sum.mul_right (C ^ 2))
  refine mul_le_mul_of_nonneg_left ?_ (hb_nn j)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((isEigenfunBounded_iff φ).mp hφ j _)

/-- Weighted empirical linear functional bound on `localizedShiftedBall Q R r` in terms of
weighted Mercer coordinate sums of eigenfunctions. -/
theorem abs_sum_mul_apply_le (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {h : H} (hh : h ∈ localizedShiftedBall Q R r)
    {n : ℕ} (c : Fin n → ℝ) (x : Fin n → X) :
    |∑ i : Fin n, c i * h (x i)| ≤
      Real.sqrt (10 * ∑' j : ℕ,
        min (r ^ 2) (μ j * R ^ 2) * (∑ i : Fin n, c i * φ j (x i)) ^ 2) := by
  have hS : HasSum (fun j : ℕ ↦ mercerCoord hM h j * (∑ i : Fin n, c i * φ j (x i)))
      (∑ i : Fin n, c i * h (x i)) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSum (fun j : ℕ ↦ c i * (mercerCoord hM h j * φ j (x i))) (c i * h (x i)) :=
      fun i _ ↦ (hM.hasSum_mercerCoord_mul_eigenfun h (x i)).mul_left (c i)
    refine (hasSum_sum hterm).congr_fun fun j ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact abs_of_hasSum_mercerCoord_mul_le hM hr hR hh
    (summable_min_mul_sum_eigenfun_sq hM hφ R r c x) hS

/-- Countable dense sequence in `localizedShiftedBall Q R r` derived from separability of `H`. -/
def denseBallSeq (hM : MercerRKHS H Q μ φ) {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    ℕ → localizedShiftedBall (H := H) Q R r := by
  let _ : TopologicalSpace.SeparableSpace H := hM.separableSpace
  let _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let _ : Nonempty (localizedShiftedBall (H := H) Q R r) :=
    nonempty_localizedShiftedBall Q hR r
  exact TopologicalSpace.denseSeq (localizedShiftedBall (H := H) Q R r)

/-- Density of `denseBallSeq hM hR r` in `localizedShiftedBall Q R r`. -/
theorem denseRange_denseBallSeq (hM : MercerRKHS H Q μ φ) {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    DenseRange (denseBallSeq hM hR r) := by
  let _ : TopologicalSpace.SeparableSpace H := hM.separableSpace
  let _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let _ : Nonempty (localizedShiftedBall (H := H) Q R r) :=
    nonempty_localizedShiftedBall Q hR r
  exact TopologicalSpace.denseRange_denseSeq (localizedShiftedBall (H := H) Q R r)

/-- Reduction of a continuous bounded supremum over `localizedShiftedBall Q R r` to the countable
supremum along `denseBallSeq hM hR r`. -/
theorem iSup_eq_iSup_denseBallSeq (hM : MercerRKHS H Q μ φ) {R : ℝ} (hR : 0 ≤ R) (r : ℝ)
    {F : H → ℝ} (hF_cont : Continuous F)
    (hF_bdd : BddAbove (Set.range fun h : localizedShiftedBall (H := H) Q R r ↦ F h.1)) :
    (⨆ h : localizedShiftedBall (H := H) Q R r, F h.1) =
      ⨆ k : ℕ, F (denseBallSeq hM hR r k).1 := by
  let _ : Nonempty (localizedShiftedBall (H := H) Q R r) :=
    nonempty_localizedShiftedBall Q hR r
  set u := denseBallSeq hM hR r
  have hbdd_u : BddAbove (Set.range fun k : ℕ ↦ F (u k).1) :=
    let ⟨B, hB⟩ := hF_bdd; ⟨B, by rintro _ ⟨k, rfl⟩; exact hB ⟨u k, rfl⟩⟩
  refine le_antisymm (ciSup_le fun h ↦ ?_) (ciSup_le fun k ↦ le_ciSup hF_bdd (u k))
  set M := ⨆ k : ℕ, F (u k).1
  have hclosed : IsClosed {z : localizedShiftedBall (H := H) Q R r | F z.1 ≤ M} :=
    isClosed_le (hF_cont.comp continuous_subtype_val) continuous_const
  have hsub : Set.range u ⊆ {z : localizedShiftedBall (H := H) Q R r | F z.1 ≤ M} := by
    rintro _ ⟨k, rfl⟩; exact le_ciSup hbdd_u k
  have huniv : (Set.univ : Set (localizedShiftedBall (H := H) Q R r)) ⊆
      {z : localizedShiftedBall (H := H) Q R r | F z.1 ≤ M} := by
    rw [← (denseRange_denseBallSeq hM hR r).closure_eq]
    exact closure_minimal hsub hclosed
  exact huniv (Set.mem_univ h)

/-- `κ`-boundedness of `H` derived from `MercerRKHS` and `IsEigenfunBounded φ`. -/
theorem isKappaBounded_of_eigenfun (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ) :
    IsKappaBoundedKernel H (Real.sqrt ((∑' j : ℕ, μ j) + 1)) := by
  have hsum_nn : 0 ≤ ∑' j : ℕ, μ j := tsum_nonneg hM.mercer_eigenvalues.nonneg
  refine hM.isKappaBoundedKernel_of_isEigenfunBounded hφ
    (Real.sqrt_pos.mpr (by linarith)) ?_
  rw [Real.sq_sqrt (by linarith)]; linarith

/-- `P`-integrability of `z ↦ truncatedLR ρ τ z * (f z) ^ 2` for `f ∈ H`. -/
theorem integrable_truncatedLR_mul_sq [IsProbabilityMeasure P] (hM : MercerRKHS H Q μ φ)
    (hφ : IsEigenfunBounded φ) {ρ : X → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    {τ : ℝ} (hτ : 0 ≤ τ) (f : H) :
    Integrable (fun z : X ↦ truncatedLR ρ τ z * (f z) ^ 2) P := by
  have hκ := isKappaBounded_of_eigenfun hM hφ
  set κ := Real.sqrt ((∑' j : ℕ, μ j) + 1)
  refine Integrable.of_bound
    (((measurable_truncatedLR hρ_meas τ).mul
      ((hM.measurable_apply f).pow_const 2)).aestronglyMeasurable)
    (τ * (κ * ‖f‖) ^ 2) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (truncatedLR_nonneg (hρ_nn z) hτ) (sq_nonneg _))]
  exact mul_le_mul (truncatedLR_le_level ρ τ z)
    (by rw [← sq_abs (f z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le f z) 2)
    (sq_nonneg _) hτ

/-- Continuity of `f ↦ ∫ z, truncatedLR ρ τ z * (f z) ^ 2 ∂P` on `H`. -/
theorem continuous_integral_truncatedLR_mul_sq [IsProbabilityMeasure P]
    (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ) {ρ : X → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (fun f : H ↦ ∫ z : X, truncatedLR ρ τ z * (f z) ^ 2 ∂P) := by
  have hκ := isKappaBounded_of_eigenfun hM hφ
  set κ := Real.sqrt ((∑' j : ℕ, μ j) + 1)
  have hκ_pos : 0 < κ := hκ.kappa_pos
  rw [Metric.continuous_iff]
  intro f ε hε
  set L := τ * κ ^ 2 * (2 * ‖f‖ + 1) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨min 1 (ε / (2 * L)), lt_min zero_lt_one (by positivity), fun g hgf ↦ ?_⟩
  have hdist_le1 : ‖g - f‖ < 1 := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hgf (min_le_left _ _)
  have hdist_lt : ‖g - f‖ < ε / (2 * L) := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hgf (min_le_right _ _)
  have hnorm_g : ‖g‖ ≤ ‖f‖ + 1 := by
    calc ‖g‖ = ‖(g - f) + f‖ := by rw [sub_add_cancel]
      _ ≤ ‖g - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ 1 + ‖f‖ := by linarith
      _ = ‖f‖ + 1 := add_comm _ _
  have hint_g := integrable_truncatedLR_mul_sq (P := P) hM hφ hρ_meas hρ_nn hτ g
  have hint_f := integrable_truncatedLR_mul_sq (P := P) hM hφ hρ_meas hρ_nn hτ f
  rw [Real.dist_eq, ← integral_sub hint_g hint_f]
  have hpt : ∀ z : X,
      |truncatedLR ρ τ z * (g z) ^ 2 - truncatedLR ρ τ z * (f z) ^ 2| ≤ L * ‖g - f‖ := fun z ↦ by
    have hsub : |g z - f z| ≤ κ * ‖g - f‖ := by simpa using hκ.abs_apply_le (g - f) z
    have hadd : |g z + f z| ≤ κ * (2 * ‖f‖ + 1) := by
      linarith [abs_add_le (g z) (f z), hκ.abs_apply_le g z, hκ.abs_apply_le f z,
        mul_le_mul_of_nonneg_left hnorm_g hκ_pos.le]
    have hdiff : |(g z) ^ 2 - (f z) ^ 2| ≤ κ ^ 2 * (2 * ‖f‖ + 1) * ‖g - f‖ := by
      rw [show (g z) ^ 2 - (f z) ^ 2 = (g z - f z) * (g z + f z) by ring, abs_mul]
      exact (mul_le_mul hsub hadd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [← mul_sub, abs_mul, abs_of_nonneg (truncatedLR_nonneg (hρ_nn z) hτ)]
    exact (mul_le_mul (truncatedLR_le_level ρ τ z) hdiff (abs_nonneg _) hτ).trans
      (by dsimp [L]; nlinarith [norm_nonneg (g - f)])
  have hint_le : |∫ z : X, (truncatedLR ρ τ z * (g z) ^ 2 - truncatedLR ρ τ z * (f z) ^ 2) ∂P| ≤
      L * ‖g - f‖ := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact (integral_mono (hint_g.sub hint_f).abs (integrable_const _) hpt).trans_eq (by simp)
  have hlt : L * ‖g - f‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left hdist_lt hL_pos).trans_eq (by field_simp [hL_pos.ne'])
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X] [RKHS ℝ H X ℝ] in
/-- Elementary lower bound `1 / 2 ≤ Real.log n` for `2 ≤ n`. -/
theorem half_le_log_nat {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have he : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le
    ((Real.log_le_log (Real.exp_pos _) he).trans
      (Real.log_le_log zero_lt_two (by exact_mod_cast hn)))

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X] [RKHS ℝ H X ℝ] in
/-- Exponential-logarithm identity `Real.exp (-(m * Real.log n)) = 1 / n ^ m` for `1 ≤ n`. -/
theorem exp_neg_nat_mul_log {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.exp (-((m : ℝ) * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]

/-- Jensen's inequality for `Real.sqrt` on nonnegative integrable random variables. -/
theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {W : Ω → ℝ} (hW_nn : ∀ ω, 0 ≤ W ω) (hW_int : Integrable W ν)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (W ω)) ν) :
    ∫ ω, Real.sqrt (W ω) ∂ν ≤ Real.sqrt (∫ ω, W ω ∂ν) := by
  set M := ∫ ω, W ω ∂ν
  have hM_nn : 0 ≤ M := integral_nonneg hW_nn
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hae : W =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hW_nn) hW_int).mp hM0.symm
    have hae_sqrt : (fun ω ↦ Real.sqrt (W ω)) =ᵐ[ν] 0 := by
      filter_upwards [hae] with ω hω; change W ω = 0 at hω; simp [hω]
    rw [integral_congr_ae hae_sqrt, ← hM0]; simp
  · have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hpt : ∀ ω, 2 * Real.sqrt M * Real.sqrt (W ω) ≤ M + W ω := fun ω ↦ by
      nlinarith [sq_nonneg (Real.sqrt (W ω) - Real.sqrt M), Real.sq_sqrt (hW_nn ω),
        Real.sq_sqrt hM_pos.le]
    have hint_le : ∫ ω, 2 * Real.sqrt M * Real.sqrt (W ω) ∂ν ≤ M + M :=
      (integral_mono (hsqrt_int.const_mul _) ((integrable_const M).add hW_int) hpt).trans_eq
        (by
          rw [show ((fun _ : Ω ↦ M) + W) = fun ω ↦ M + W ω from rfl,
            integral_add (integrable_const M) hW_int, integral_const, probReal_univ, smul_eq_mul,
            one_mul])
    rw [integral_const_mul] at hint_le
    nlinarith [Real.mul_self_sqrt hM_pos.le]

/-- Measurability and integrability of a countable supremum `ω ↦ ⨆ k, |F k ω|` uniformly
bounded by `C`. -/
theorem measurable_and_integrable_iSup_abs {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {F : ℕ → Ω → ℝ} (hF : ∀ k, Measurable (F k)) {C : ℝ}
    (hbdd : ∀ ω k, |F k ω| ≤ C) :
    Measurable (fun ω ↦ ⨆ k : ℕ, |F k ω|) ∧
      Integrable (fun ω ↦ ⨆ k : ℕ, |F k ω|) ν := by
  have hm : Measurable (fun ω ↦ ⨆ k : ℕ, |F k ω|) :=
    Measurable.iSup fun k ↦ continuous_abs.measurable.comp (hF k)
  refine ⟨hm, Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)⟩
  have hnn : 0 ≤ ⨆ k : ℕ, |F k ω| :=
    (abs_nonneg (F 0 ω)).trans (le_ciSup ⟨C, by rintro _ ⟨k, rfl⟩; exact hbdd ω k⟩ 0)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact ciSup_le (hbdd ω)

end LocalizedBallHelpers

/-! ### 3. Deterministic Truncation Bias (`EqnBoundTermTwoA`) -/

/-- Deterministic truncation-bias supremum
$\sup_{h \in \mathcal{F}^*(r)} |\|h\|_{L^2(Q)}^2 - \mathbb{E}_P[\rho_\tau(X) h(X)^2]|$. -/
def termTwoA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P Q : Measure X) (ρ : X → ℝ) (τ R r : ℝ) : ℝ :=
  ⨆ h : localizedShiftedBall (H := H) Q R r,
    |l2ErrorSq Q h.1 0 - ∫ x, truncatedLR ρ τ x * (h.1 x) ^ 2 ∂P|

/-- Definitional formula for `termTwoA`. -/
theorem termTwoA_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P Q : Measure X) (ρ : X → ℝ) (τ R r : ℝ) :
    termTwoA (H := H) P Q ρ τ R r =
      ⨆ h : localizedShiftedBall (H := H) Q R r,
        |l2ErrorSq Q h.1 0 - ∫ x, truncatedLR ρ τ x * (h.1 x) ^ 2 ∂P| := by
  rfl

/-- Truncation-bias upper bound at $\tau = \sqrt{n V^2}$:
both pointwise on `localizedShiftedBall Q R r` and in supremum, the bias is at most
$20 \sqrt{V^2 / n} \Psi(r, \mu)$. -/
theorem termTwoA_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    (∀ h : localizedShiftedBall (H := H) Q R r,
      |l2ErrorSq Q h.1 0 -
          ∫ x, truncatedLR ρ (Real.sqrt ((n : ℝ) * V_sq)) x * (h.1 x) ^ 2 ∂P| ≤
        20 * Real.sqrt (V_sq / n) * RKHS.kernelComplexity μ R r) ∧
      termTwoA (H := H) P Q ρ (Real.sqrt ((n : ℝ) * V_sq)) R r ≤
        20 * Real.sqrt (V_sq / n) * RKHS.kernelComplexity μ R r := by
  set τ := Real.sqrt ((n : ℝ) * V_sq)
  set Ψ := RKHS.kernelComplexity μ R r
  have hΨ_nn : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (mul_pos hn_pos hV_pos)
  have hpt_bound : ∀ h : localizedShiftedBall (H := H) Q R r,
      |l2ErrorSq Q h.1 0 - ∫ x, truncatedLR ρ τ x * (h.1 x) ^ 2 ∂P| ≤
        20 * Real.sqrt (V_sq / n) * Ψ := fun h ↦ by
    have hint_ρh : Integrable (fun x ↦ ρ x * (h.1 x) ^ 2) P :=
      hLR.hasLR.integrable_iff.mp (hM.integrable_sq_apply h.1)
    have hint_τh : Integrable (fun x ↦ truncatedLR ρ τ x * (h.1 x) ^ 2) P :=
      hint_ρh.mono'
        (((measurable_truncatedLR hLR.hasLR.measurable_lr τ).mul
          ((hM.measurable_apply h.1).pow_const 2)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr x) hτ_pos.le) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (truncatedLR_le_self ρ τ x) (sq_nonneg _))
    have hl2_eq : l2ErrorSq Q h.1 0 = ∫ x, ρ x * (h.1 x) ^ 2 ∂P := by
      simpa using hLR.hasLR.l2ErrorSq_eq h.1 0
    rw [hl2_eq, ← integral_sub hint_ρh hint_τh,
      abs_of_nonneg (integral_nonneg fun x ↦ by
        rw [← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr (truncatedLR_le_self ρ τ x)) (sq_nonneg _))]
    have hpw : ∀ x : X,
        ρ x * (h.1 x) ^ 2 - truncatedLR ρ τ x * (h.1 x) ^ 2 ≤
          (10 * Ψ / τ) * (ρ x) ^ 2 := fun x ↦ by
      rw [← sub_mul]
      have hlr_diff : ρ x - truncatedLR ρ τ x ≤ (ρ x) ^ 2 / τ := by
        rw [truncatedLR_apply]
        split_ifs with hle
        · rw [sub_self]; exact div_nonneg (sq_nonneg _) hτ_pos.le
        · rw [le_div_iff₀ hτ_pos]; nlinarith
      exact (mul_le_mul hlr_diff (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR h.2 x)
        (sq_nonneg _) (div_nonneg (sq_nonneg _) hτ_pos.le)).trans_eq (by ring)
    have hint_le : ∫ x, (ρ x * (h.1 x) ^ 2 - truncatedLR ρ τ x * (h.1 x) ^ 2) ∂P ≤
        (10 * Ψ / τ) * V_sq :=
      (integral_mono (hint_ρh.sub hint_τh) (hLR.integrable_sq.const_mul _) hpw).trans
        ((integral_const_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left hLR.integral_sq_le (by positivity)))
    have hratio : V_sq / τ = Real.sqrt (V_sq / n) := by
      rw [div_eq_iff hτ_pos.ne']
      dsimp [τ]
      rw [← Real.sqrt_mul (div_nonneg hV_pos.le hn_pos.le),
        show (V_sq / (n : ℝ)) * ((n : ℝ) * V_sq) = V_sq ^ 2 by field_simp [hn_pos.ne'],
        Real.sqrt_sq hV_pos.le]
    have halg : (10 * Ψ / τ) * V_sq = 10 * Real.sqrt (V_sq / n) * Ψ := by
      rw [show (10 * Ψ / τ) * V_sq = 10 * (V_sq / τ) * Ψ by ring, hratio]
    exact hint_le.trans (halg.trans_le (by nlinarith [Real.sqrt_nonneg (V_sq / n)]))
  let _ : Nonempty (localizedShiftedBall (H := H) Q R r) :=
    nonempty_localizedShiftedBall Q hR r
  exact ⟨hpt_bound, by rw [termTwoA_def]; exact ciSup_le hpt_bound⟩

end

end Papers.arxiv_2205_02986
