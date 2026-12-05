module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saylé C. Sigarreta, Saylí M. Sigarreta,
   Hugo Cruz-Suárez, "Probabilistic Methods in the Study of Topological Indices on Random Spider
   Trees", arXiv:2204.10840v1, https://arxiv.org/abs/2204.10840v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2204_10840.Defs
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Leaf Distribution, Moments, CLT, and General Topological Index Expectations

Distributional properties of the leaf-count sequence $(L_n)_{n \ge 1}$ in random spider trees
and general topological index expectations and moment generating functions in `arXiv:2204.10840`.

## Main declarations

* `Papers.arxiv_2204_10840.rst_mean_leaves`,
  `Papers.arxiv_2204_10840.rst_variance_leaves`,
  `Papers.arxiv_2204_10840.rst_mgf_leaves`,
  `Papers.arxiv_2204_10840.rst_clt_leaves_cdf`: Proposition 1 (`\label{p1}`) giving the mean,
  variance, moment generating function, and central limit theorem for $L_n$.
* `Papers.arxiv_2204_10840.rst_general_index_mean`,
  `Papers.arxiv_2204_10840.rst_general_index_variance`: Proposition 2 (`\label{p5}`) giving the
  mean and variance of a general degree-based topological index $TI_n$.
* `Papers.arxiv_2204_10840.rst_affine_mgf`: Proposition 3 (`\label{p6}`) giving the moment
  generating function of an affine transformation $a L_n + b$.
* `Papers.arxiv_2204_10840.tendsto_eLpNorm_zero_of_tendstoInMeasure_of_bound`,
  `Papers.arxiv_2204_10840.tendsto_cdf_gaussian_of_affine_perturbation`: general convergence
  bridges used across Sections 3.1–3.3.

## Source correspondence

* Section 2.1 (`\label{subsec2}`), Proposition 1 (`\label{p1}`): mean, variance, MGF, and CLT for
  $L_n$.
* Section 3, Proposition 2 (`\label{p5}`), Proposition 3 (`\label{p6}`): mean and variance of
  $TI_n$ and MGF of $a L_n + b$.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2204_10840

public section

/-! ### Moment and Integrability API for Bounded RST Leaf Processes -/

section LeafMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {L : ℕ → Ω → ℕ}

/-- Real-valued leaf count at stage $n$. -/
noncomputable def leafReal (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (L n ω : ℝ)

omit [MeasurableSpace Ω] in
theorem leafReal_apply (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    leafReal L n ω = (L n ω : ℝ) := by
  unfold leafReal; rfl

/-- Real-valued shifted leaf count $B_{n-1} = L_n - 3 \sim \mathrm{Bin}(n - 1, p)$ for $n \ge 1$. -/
noncomputable def shiftedLeafReal (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  ((L n ω - 3 : ℕ) : ℝ)

omit [MeasurableSpace Ω] in
theorem shiftedLeafReal_apply (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    shiftedLeafReal L n ω = ((L n ω - 3 : ℕ) : ℝ) := by
  unfold shiftedLeafReal; rfl

omit [IsProbabilityMeasure P] in
/-- For $n \ge 1$, `shiftedLeafReal L n` has law `Bin(ℝ, n - 1, p)`. -/
theorem IsRSTLeafProcess.hasLaw_shiftedLeafReal (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (shiftedLeafReal L n)
      ((ProbabilityTheory.binomial (n - 1) p).map (Nat.cast : ℕ → ℝ)) P := by
  have h1 := hL.hasLaw_sub_three n hn
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  exact HasLaw.comp ⟨hm.aemeasurable, rfl⟩ h1

omit [IsProbabilityMeasure P] in
/-- Pointwise relation $L_n(\omega) = 3 + (L_n(\omega) - 3)$ in `ℝ` for $n \ge 1$. -/
theorem IsRSTLeafProcess.leafReal_eq_three_add (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    leafReal L n ω = 3 + shiftedLeafReal L n ω := by
  have h3 : 3 ≤ L n ω := (hL.bounds n hn ω).1
  rw [leafReal_apply, shiftedLeafReal_apply, Nat.cast_sub h3]
  push_cast
  ring

/-- Every polynomial in `leafReal L n` is `MemLp` of every finite order $q \ge 1$ because
$3 \le L_n(\omega) \le n + 2$. -/
theorem IsRSTLeafProcess.memLp_leafReal_pow (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ leafReal L n ω ^ k) q P := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  refine MemLp.of_bound ?_ (((n : ℝ) + 2) ^ k) (ae_of_all _ fun ω ↦ ?_)
  · exact ((hcast.comp (hL.measurable n hn)).pow_const k).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : leafReal L n ω ≤ (n : ℝ) + 2 := by
      have := (hL.bounds n hn ω).2
      rw [leafReal_apply]
      exact_mod_cast this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle k

/-- Every polynomial in `leafReal L n` is Bochner integrable. -/
theorem IsRSTLeafProcess.integrable_leafReal_pow (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun ω ↦ leafReal L n ω ^ k) P :=
  (hL.memLp_leafReal_pow hn k 1).integrable le_rfl

/-- **Proposition 1(1), part 1 (`\label{p1}`)**: For $n \ge 1$ and $0 < p < 1$,
$\mathbb{E}[L_n] = 3 + (n - 1) p$. -/
theorem rst_mean_leaves (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    P[leafReal L n] = 3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by
  have hlaw := hL.hasLaw_shiftedLeafReal hn
  have hmean_bin : P[shiftedLeafReal L n] = (p : ℝ) * ((n - 1 : ℕ) : ℝ) :=
    ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  have hint_shift : Integrable (shiftedLeafReal L n) P :=
    hlaw.integrable (ProbabilityTheory.integrable_map_cast_binomial id)
  have heq : leafReal L n = fun ω ↦ 3 + shiftedLeafReal L n ω :=
    funext (hL.leafReal_eq_three_add hn)
  rw [heq, integral_add (integrable_const 3) hint_shift, integral_const, probReal_univ,
    one_smul, hmean_bin]
  ring

/-- **Proposition 1(1), part 2 (`\label{p1}`)**: For $n \ge 1$ and $0 < p < 1$,
$\mathbb{V}[L_n] = (n - 1)(1 - p)p$. -/
theorem rst_variance_leaves (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Var[leafReal L n; P] = ((n - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) * (p : ℝ) := by
  have hlaw := hL.hasLaw_shiftedLeafReal hn
  have hvar_bin : Var[shiftedLeafReal L n; P] =
      (p : ℝ) * (1 - (p : ℝ)) * ((n - 1 : ℕ) : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_binomial hlaw
  have heq : leafReal L n = fun ω ↦ 3 + shiftedLeafReal L n ω :=
    funext (hL.leafReal_eq_three_add hn)
  rw [heq, variance_const_add hlaw.aemeasurable.aestronglyMeasurable 3, hvar_bin]
  ring

omit [IsProbabilityMeasure P] in
/-- **Proposition 1(2) (`\label{p1}`)**: For $n \ge 1$, $0 < p < 1$, and $t \in \mathbb{R}$,
the moment generating function of $L_n$ is $M_{L_n}(t) = (1 - p + p e^t)^{n - 1} e^{3t}$. -/
theorem rst_mgf_leaves (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    mgf (leafReal L n) P t = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ (n - 1) * Real.exp (3 * t) := by
  have hlaw := hL.hasLaw_shiftedLeafReal hn
  have heq : leafReal L n = fun ω ↦ 3 + shiftedLeafReal L n ω :=
    funext (hL.leafReal_eq_three_add hn)
  rw [heq, mgf_const_add 3, ← mgf_id_map hlaw.aemeasurable, hlaw.map_eq,
    TauCeti.Probability.mgf_id_map_cast_binomial (n - 1) p t, show t * 3 = 3 * t by ring]
  ring

omit [IsProbabilityMeasure P] in
/-- **Proposition 3 (`\label{p6}`)**: If $h(L_n) = a L_n + b$ with $a, b \in \mathbb{R}$, then for
every $t \in \mathbb{R}$ and $n \ge 1$,
$M_{a L_n + b}(t) = (1 - p + p e^{a t})^{n - 1} e^{(3a + b) t}$. -/
theorem rst_affine_mgf (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n)
    (a b t : ℝ) :
    mgf (fun ω ↦ a * leafReal L n ω + b) P t =
      (1 - (p : ℝ) + (p : ℝ) * Real.exp (a * t)) ^ (n - 1) * Real.exp ((3 * a + b) * t) := by
  rw [mgf_add_const b, mgf_const_mul a, rst_mgf_leaves hL hn (a * t)]
  have hexp : Real.exp (3 * (a * t)) * Real.exp (t * b) = Real.exp ((3 * a + b) * t) := by
    rw [← Real.exp_add]
    ring_nf
  calc (1 - (p : ℝ) + (p : ℝ) * Real.exp (a * t)) ^ (n - 1) * Real.exp (3 * (a * t)) *
        Real.exp (t * b)
      = (1 - (p : ℝ) + (p : ℝ) * Real.exp (a * t)) ^ (n - 1) *
          (Real.exp (3 * (a * t)) * Real.exp (t * b)) := by ring
    _ = (1 - (p : ℝ) + (p : ℝ) * Real.exp (a * t)) ^ (n - 1) * Real.exp ((3 * a + b) * t) := by
          rw [hexp]

/-- **Proposition 2(1) (`\label{p5}`)**: For $n \ge 1$, the expected value of a general
degree-based topological index $TI_n = h(L_n)^\alpha + (h(1)^\alpha - h(2)^\alpha) L_n +
h(2)^\alpha (n + 2)$ on a random spider tree is
$\mathbb{E}[TI_n] = \mathbb{E}[h(L_n)^\alpha] + (h(1)^\alpha - h(2)^\alpha)\mathbb{E}[L_n] +
h(2)^\alpha (n + 2)$. -/
theorem rst_general_index_mean (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n)
    (h : ℕ → ℝ) (α : ℝ) :
    P[fun ω ↦ (h (L n ω)) ^ α + ((h 1) ^ α - (h 2) ^ α) * leafReal L n ω +
        (h 2) ^ α * ((n : ℝ) + 2)] =
      P[fun ω ↦ (h (L n ω)) ^ α] + ((h 1) ^ α - (h 2) ^ α) * P[leafReal L n] +
        (h 2) ^ α * ((n : ℝ) + 2) := by
  have hf_meas : Measurable (fun k : ℕ ↦ (h k) ^ α) := Measurable.of_discrete
  have hint_h : Integrable (fun ω ↦ (h (L n ω)) ^ α) P := by
    have hb : ∀ ω : Ω, ‖(h (L n ω)) ^ α‖ ≤
        ∑ k ∈ Finset.Icc 3 (n + 2), ‖(h k) ^ α‖ := fun ω ↦ by
      have hmem : L n ω ∈ Finset.Icc 3 (n + 2) := Finset.mem_Icc.mpr (hL.bounds n hn ω)
      exact Finset.single_le_sum (f := fun k ↦ ‖(h k) ^ α‖) (fun k _ ↦ norm_nonneg _) hmem
    refine Integrable.of_bound ?_ (∑ k ∈ Finset.Icc 3 (n + 2), ‖(h k) ^ α‖) (ae_of_all _ hb)
    exact (hf_meas.comp (hL.measurable n hn)).aestronglyMeasurable
  have hint_L : Integrable (leafReal L n) P := by
    simpa using hL.integrable_leafReal_pow hn 1
  rw [integral_add, integral_add hint_h (hint_L.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  · exact hint_h.add (hint_L.const_mul _)
  · exact integrable_const _

/-- **Proposition 2(2) (`\label{p5}`)**: For $n \ge 1$, the variance of $TI_n$ satisfies
$\mathbb{V}[TI_n] = \mathbb{V}[h(L_n)^\alpha + (h(1)^\alpha - h(2)^\alpha) L_n]$. -/
theorem rst_general_index_variance (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n)
    (h : ℕ → ℝ) (α : ℝ) :
    Var[fun ω ↦ (h (L n ω)) ^ α + ((h 1) ^ α - (h 2) ^ α) * leafReal L n ω +
        (h 2) ^ α * ((n : ℝ) + 2); P] =
      Var[fun ω ↦ (h (L n ω)) ^ α + ((h 1) ^ α - (h 2) ^ α) * leafReal L n ω; P] := by
  have hf_meas : Measurable (fun k : ℕ ↦ (h k) ^ α) := Measurable.of_discrete
  have haes : AEStronglyMeasurable
      (fun ω ↦ (h (L n ω)) ^ α + ((h 1) ^ α - (h 2) ^ α) * leafReal L n ω) P := by
    refine ((hf_meas.comp (hL.measurable n hn)).add ?_).aestronglyMeasurable
    exact measurable_const.mul ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (hL.measurable n hn))
  exact variance_add_const haes _

end LeafMoments

/-! ### Reusable Convergence Bridges ($L^r$, Probability, and Gaussian Limits) -/

section ConvergenceBridges

/-- Dominated $L^r$ convergence ($r > 0$): if $|X_n(\omega) - c| \le M$ everywhere for $n \ge n_0$
and $X_n \xrightarrow{P} c$, then $\|X_n - c\|_{L^r(P)} \to 0$ as $n \to \infty$. -/
theorem tendsto_eLpNorm_zero_of_tendstoInMeasure_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {c M r : ℝ} (hr : 0 < r)
    (hmeas : ∀ n, AEStronglyMeasurable (X n) P)
    (hbound : ∀ᶠ n in atTop, ∀ ω, |X n ω - c| ≤ M)
    (hprob : TendstoInMeasure P X atTop (fun _ ↦ c)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω - c) (ENNReal.ofReal r) P) atTop (𝓝 0) := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  let Y : ℕ → Ω → ℝ := fun n ↦ (hmeas n).mk (X n)
  have hY_meas (n : ℕ) : Measurable (Y n) := (hmeas n).measurable_mk
  have hY_ae (n : ℕ) : X n =ᵐ[P] Y n := (hmeas n).ae_eq_mk
  have hprob_Y : TendstoInMeasure P Y atTop (fun _ ↦ c) :=
    hprob.congr' (Eventually.of_forall hY_ae) EventuallyEq.rfl
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_between hε
  have hδ_real_pos : 0 < δ.toReal :=
    ENNReal.toReal_pos hδ_pos.ne' (ne_top_of_lt hδ_lt)
  let η : ℝ := δ.toReal / 2
  have hη_pos : 0 < η := half_pos hδ_real_pos
  have hprob_η : Tendsto (fun n ↦ P {ω | ENNReal.ofReal η ≤ ‖Y n ω - c‖ₑ}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_eNorm.mp hprob_Y) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη_pos) ENNReal.ofReal_ne_top
  let M_p : ℝ := max M 1
  have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hMp_r_pos : 0 < M_p ^ r := Real.rpow_pos_of_pos hMp_pos r
  let target : ℝ≥0∞ := ENNReal.ofReal ((δ.toReal ^ r - η ^ r) / M_p ^ r)
  have htarget_pos : 0 < target := by
    refine ENNReal.ofReal_pos.mpr (div_pos ?_ hMp_r_pos)
    have hlt : η < δ.toReal := half_lt_self hδ_real_pos
    exact sub_pos.mpr (Real.rpow_lt_rpow hη_pos.le hlt hr)
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hprob_η) target htarget_pos
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hbound
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h_n1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have h_n2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have heLp_congr : eLpNorm (fun ω ↦ X n ω - c) (ENNReal.ofReal r) P =
      eLpNorm (fun ω ↦ Y n ω - c) (ENNReal.ofReal r) P :=
    eLpNorm_congr_ae ((hY_ae n).mono fun ω hω ↦ by simp [hω])
  have heLp_eq : eLpNorm (fun ω ↦ Y n ω - c) (ENNReal.ofReal r) P =
      (∫⁻ ω, ‖Y n ω - c‖ₑ ^ r ∂P) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_ne_top
      ((hY_meas n).sub_const c).aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  rw [heLp_congr, heLp_eq]
  have h_int_le : ∫⁻ ω, ‖Y n ω - c‖ₑ ^ r ∂P ≤ ENNReal.ofReal (δ.toReal ^ r) := by
    let A : Set Ω := {ω | ENNReal.ofReal η ≤ ‖Y n ω - c‖ₑ}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const ((hY_meas n).sub_const c).eNorm
    have hsplit : ∫⁻ ω, ‖Y n ω - c‖ₑ ^ r ∂P =
        (∫⁻ ω in A, ‖Y n ω - c‖ₑ ^ r ∂P) + (∫⁻ ω in Aᶜ, ‖Y n ω - c‖ₑ ^ r ∂P) :=
      (lintegral_add_compl _ hA_meas).symm
    have h_on_A : ∫⁻ ω in A, ‖Y n ω - c‖ₑ ^ r ∂P ≤
        ENNReal.ofReal (M_p ^ r) * P A := by
      calc ∫⁻ ω in A, ‖Y n ω - c‖ₑ ^ r ∂P
          ≤ ∫⁻ _ω in A, ENNReal.ofReal (M_p ^ r) ∂P := by
            refine setLIntegral_mono_ae' hA_meas ((hY_ae n).mono fun ω hω _ ↦ ?_)
            rw [← hω, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (abs_nonneg _) ((hN₂ n h_n2 ω).trans (le_max_left M 1)) hr.le)
        _ = ENNReal.ofReal (M_p ^ r) * P A := by
            rw [setLIntegral_const, mul_comm]
    have h_on_Ac : ∫⁻ ω in Aᶜ, ‖Y n ω - c‖ₑ ^ r ∂P ≤
        ENNReal.ofReal (η ^ r) * P Aᶜ := by
      calc ∫⁻ ω in Aᶜ, ‖Y n ω - c‖ₑ ^ r ∂P
          ≤ ∫⁻ _ω in Aᶜ, ENNReal.ofReal (η ^ r) ∂P := by
            refine setLIntegral_mono' hA_meas.compl fun ω hω ↦ ?_
            simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
            have hle : ‖Y n ω - c‖ₑ ≤ ENNReal.ofReal η := hω.le
            calc ‖Y n ω - c‖ₑ ^ r ≤ (ENNReal.ofReal η) ^ r :=
                  ENNReal.rpow_le_rpow hle hr.le
              _ = ENNReal.ofReal (η ^ r) :=
                  ENNReal.ofReal_rpow_of_nonneg hη_pos.le hr.le
        _ = ENNReal.ofReal (η ^ r) * P Aᶜ := by
            rw [setLIntegral_const, mul_comm]
    have hPA : P A ≤ target := hN₁ n h_n1
    have hPAc : P Aᶜ ≤ 1 := prob_le_one
    calc ∫⁻ ω, ‖Y n ω - c‖ₑ ^ r ∂P
        ≤ ENNReal.ofReal (M_p ^ r) * P A + ENNReal.ofReal (η ^ r) * P Aᶜ := by
          rw [hsplit]; exact add_le_add h_on_A h_on_Ac
      _ ≤ ENNReal.ofReal (M_p ^ r) * target + ENNReal.ofReal (η ^ r) * 1 := by
          gcongr
      _ = ENNReal.ofReal (δ.toReal ^ r) := by
          have hsub_nonneg : 0 ≤ (δ.toReal ^ r - η ^ r) / M_p ^ r := by
            refine div_nonneg (sub_nonneg.mpr ?_) hMp_r_pos.le
            exact Real.rpow_le_rpow hη_pos.le (half_lt_self hδ_real_pos).le hr.le
          rw [mul_one, ← ENNReal.ofReal_mul hMp_r_pos.le,
            ← ENNReal.ofReal_add (mul_nonneg hMp_r_pos.le hsub_nonneg)
              (Real.rpow_nonneg hη_pos.le r)]
          congr 1
          rw [mul_div_cancel₀ _ hMp_r_pos.ne']
          ring
  calc (∫⁻ ω, ‖Y n ω - c‖ₑ ^ r ∂P) ^ (1 / r)
      ≤ (ENNReal.ofReal (δ.toReal ^ r)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow h_int_le (by positivity)
    _ = ENNReal.ofReal ((δ.toReal ^ r) ^ (1 / r)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ_real_pos.le r) (by positivity)
    _ = δ := by
        rw [← Real.rpow_mul hδ_real_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one,
          ENNReal.ofReal_toReal (ne_top_of_lt hδ_lt)]
    _ ≤ ε := hδ_lt.le

/-- **Continuous mapping / Slutsky lemma for CDF convergence to `gaussianReal 0 1`**:
if $W_n$ converges in CDF to `gaussianReal 0 1`, $a_n \to 1$ deterministically, and
$R_n \xrightarrow{P} 0$, then $Z_n = a_n W_n + R_n$ converges in CDF to `gaussianReal 0 1` at
every $x \in \mathbb{R}$. -/
theorem tendsto_cdf_gaussian_of_affine_perturbation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W R : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hW_cdf : ∀ x : ℝ, Tendsto (fun n ↦ P.real {ω | W n ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)))
    (ha : Tendsto a atTop (𝓝 1))
    (hR : TendstoInMeasure P R atTop (fun _ ↦ 0))
    (x : ℝ) :
    Tendsto (fun n ↦ P.real {ω | a n * W n ω + R n ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hleft_cont : ContinuousWithinAt (cdf (gaussianReal 0 1)) (Set.Iic y) y := by
      rw [ContinuousWithinAt, tendsto_order]
      refine ⟨fun a ha_lt ↦ ?_, fun b hb_gt ↦ ?_⟩
      · obtain ⟨b₀, hb₀⟩ := exists_lt y
        obtain ⟨u, hu_mono, hu_lt_y, hu_lim⟩ := exists_seq_strictMono_tendsto' hb₀
        have hu_lt (n : ℕ) : u n < y := (hu_lt_y n).2
        have h_inter : {y} = ⋂ n, Set.Ioc (u n) y := by
          refine Set.Subset.antisymm
            (fun z hz ↦ Set.mem_iInter.mpr fun n ↦
              ⟨by rw [Set.mem_singleton_iff.mp hz]; exact hu_lt n,
                le_of_eq (Set.mem_singleton_iff.mp hz)⟩)
            (fun z hz ↦ ?_)
          have hz' := Set.mem_iInter.mp hz
          have hyz : y ≤ z := le_of_tendsto' hu_lim fun n ↦ (hz' n).1.le
          exact Set.mem_singleton_iff.mpr (le_antisymm (hz' 0).2 hyz)
        have h_meas_tend : Tendsto (fun n ↦ (gaussianReal 0 1) (Set.Ioc (u n) y)) atTop
            (𝓝 ((gaussianReal 0 1) {y})) := by
          rw [h_inter]
          exact tendsto_measure_iInter_atTop
            (fun n ↦ measurableSet_Ioc.nullMeasurableSet)
            (fun m n hmn ↦ Set.Ioc_subset_Ioc_left (hu_mono.monotone hmn))
            ⟨0, measure_ne_top _ _⟩
        have h_atom : (gaussianReal 0 1) {y} = 0 := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
          exact measure_singleton y
        rw [h_atom] at h_meas_tend
        have h_toReal : Tendsto (fun n ↦ cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (u n))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ ((gaussianReal 0 1) (Set.Ioc (u n) y)).toReal)
              atTop (𝓝 0) := by
            rw [← ENNReal.toReal_zero]
            exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_meas_tend
          refine h1.congr fun n ↦ ?_
          have h_ioc : (gaussianReal 0 1) (Set.Ioc (u n) y) =
              ENNReal.ofReal (cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (u n)) := by
            conv_lhs => rw [← measure_cdf (gaussianReal 0 1)]
            exact StieltjesFunction.measure_Ioc _ _ _
          rw [h_ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono (hu_lt n).le))]
        have h_u_tend : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (u n)) atTop
            (𝓝 (cdf (gaussianReal 0 1) y)) := by
          have h2 : Tendsto (fun n ↦ cdf (gaussianReal 0 1) y -
              (cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (u n))) atTop
              (𝓝 (cdf (gaussianReal 0 1) y - 0)) := tendsto_const_nhds.sub h_toReal
          simpa only [sub_sub_cancel, sub_zero] using h2
        obtain ⟨N, hN⟩ := ((tendsto_order.mp h_u_tend).1 a ha_lt).exists
        filter_upwards [Ioc_mem_nhdsLE (hu_lt N)] with z hz
        exact lt_of_lt_of_le hN ((cdf (gaussianReal 0 1)).mono hz.1.le)
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact lt_of_le_of_lt ((cdf (gaussianReal 0 1)).mono hz) hb_gt
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨hleft_cont, (cdf (gaussianReal 0 1)).right_continuous y⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x))
    (ε / 9) (by linarith)
  have hε3 : 0 < ε / 3 := by linarith
  have h1 : ∀ᶠ n in atTop, 1 / 2 ≤ a n ∧
      |(x + δ / 2) / a n - x| < δ ∧ |(x - δ / 2) / a n - x| < δ := by
    have ha_half : ∀ᶠ n in atTop, 1 / 2 < a n :=
      (tendsto_order.mp ha).1 (1 / 2) (by norm_num)
    have ht1 : Tendsto (fun n ↦ (x + δ / 2) / a n) atTop (𝓝 (x + δ / 2)) := by
      convert (tendsto_const_nhds (x := x + δ / 2)).div ha one_ne_zero using 1
      rw [div_one]
    have ht2 : Tendsto (fun n ↦ (x - δ / 2) / a n) atTop (𝓝 (x - δ / 2)) := by
      convert (tendsto_const_nhds (x := x - δ / 2)).div ha one_ne_zero using 1
      rw [div_one]
    have hd1 : ∀ᶠ n in atTop, dist ((x + δ / 2) / a n) (x + δ / 2) < δ / 2 :=
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht1) (δ / 2) (half_pos hδ_pos))
    have hd2 : ∀ᶠ n in atTop, dist ((x - δ / 2) / a n) (x - δ / 2) < δ / 2 :=
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht2) (δ / 2) (half_pos hδ_pos))
    filter_upwards [ha_half, hd1, hd2] with n hna hnd1 hnd2
    rw [Real.dist_eq] at hnd1 hnd2
    refine ⟨hna.le, ?_, ?_⟩
    · calc |(x + δ / 2) / a n - x|
          = |((x + δ / 2) / a n - (x + δ / 2)) + δ / 2| := by ring_nf
        _ ≤ |(x + δ / 2) / a n - (x + δ / 2)| + |δ / 2| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := by rw [abs_of_pos (half_pos hδ_pos)]; linarith
        _ = δ := add_halves δ
    · calc |(x - δ / 2) / a n - x|
          = |((x - δ / 2) / a n - (x - δ / 2)) - δ / 2| := by ring_nf
        _ ≤ |(x - δ / 2) / a n - (x - δ / 2)| + |δ / 2| := abs_sub _ _
        _ < δ / 2 + δ / 2 := by rw [abs_of_pos (half_pos hδ_pos)]; linarith
        _ = δ := add_halves δ
  have hR_prob : Tendsto (fun n ↦ P.real {ω | δ / 2 ≤ |R n ω|}) atTop (𝓝 0) := by
    have h0 := (tendstoInMeasure_iff_norm.mp hR) (δ / 2) (half_pos hδ_pos)
    simp only [sub_zero, Real.norm_eq_abs] at h0
    have h1 : Tendsto (fun n ↦ (P {ω | δ / 2 ≤ |R n ω|}).toReal) atTop (𝓝 0) := by
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    exact h1
  have hR_small : ∀ᶠ n in atTop, P.real {ω | δ / 2 ≤ |R n ω|} < ε / 3 :=
    (tendsto_order.mp hR_prob).2 (ε / 3) hε3
  have hW_up : ∀ᶠ n in atTop,
      |P.real {ω | W n ω ≤ (x + δ / 2) / a n} - cdf (gaussianReal 0 1) ((x + δ / 2) / a n)| <
        ε / 3 := by
    have ht_hi : Tendsto (fun n ↦ (x + δ / 2) / a n) atTop (𝓝 (x + δ / 2)) := by
      convert (tendsto_const_nhds (x := x + δ / 2)).div ha one_ne_zero using 1
      rw [div_one]
    have h_between : ∀ᶠ n in atTop,
        x + δ / 4 < (x + δ / 2) / a n ∧ (x + δ / 2) / a n < x + 3 * δ / 4 := by
      filter_upwards [(tendsto_order.mp ht_hi).1 (x + δ / 4) (by linarith),
        (tendsto_order.mp ht_hi).2 (x + 3 * δ / 4) (by linarith)] with n hlo hhi
      exact ⟨hlo, hhi⟩
    have hc1 := (Metric.tendsto_atTop.mp (hW_cdf (x + δ / 4))) (ε / 9) (by linarith)
    have hc2 := (Metric.tendsto_atTop.mp (hW_cdf (x + 3 * δ / 4))) (ε / 9) (by linarith)
    have hcd1 : |cdf (gaussianReal 0 1) (x + δ / 4) - cdf (gaussianReal 0 1) x| < ε / 9 := by
      refine hδ_cont ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hcd2 : |cdf (gaussianReal 0 1) (x + 3 * δ / 4) - cdf (gaussianReal 0 1) x| < ε / 9 := by
      refine hδ_cont ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    filter_upwards [h1, h_between, eventually_atTop.mpr hc1, eventually_atTop.mpr hc2] with
      n hn1 hb hwc1 hwc2
    rw [Real.dist_eq] at hwc1 hwc2
    have hmono1 : P.real {ω | W n ω ≤ x + δ / 4} ≤ P.real {ω | W n ω ≤ (x + δ / 2) / a n} :=
      measureReal_mono (fun ω (hω : W n ω ≤ x + δ / 4) ↦ le_trans hω hb.1.le)
    have hmono2 : P.real {ω | W n ω ≤ (x + δ / 2) / a n} ≤ P.real {ω | W n ω ≤ x + 3 * δ / 4} :=
      measureReal_mono (fun ω (hω : W n ω ≤ (x + δ / 2) / a n) ↦ le_trans hω hb.2.le)
    have hcdf1 : cdf (gaussianReal 0 1) (x + δ / 4) ≤ cdf (gaussianReal 0 1) ((x + δ / 2) / a n) :=
      (cdf (gaussianReal 0 1)).mono hb.1.le
    have hcdf2 :
        cdf (gaussianReal 0 1) ((x + δ / 2) / a n) ≤ cdf (gaussianReal 0 1) (x + 3 * δ / 4) :=
      (cdf (gaussianReal 0 1)).mono hb.2.le
    rw [abs_lt] at hwc1 hwc2 hcd1 hcd2 ⊢
    constructor <;> linarith
  have hW_lo : ∀ᶠ n in atTop,
      |P.real {ω | W n ω ≤ (x - δ / 2) / a n} - cdf (gaussianReal 0 1) ((x - δ / 2) / a n)| <
        ε / 3 := by
    have ht_lo : Tendsto (fun n ↦ (x - δ / 2) / a n) atTop (𝓝 (x - δ / 2)) := by
      convert (tendsto_const_nhds (x := x - δ / 2)).div ha one_ne_zero using 1
      rw [div_one]
    have h_between : ∀ᶠ n in atTop,
        x - 3 * δ / 4 < (x - δ / 2) / a n ∧ (x - δ / 2) / a n < x - δ / 4 := by
      filter_upwards [(tendsto_order.mp ht_lo).1 (x - 3 * δ / 4) (by linarith),
        (tendsto_order.mp ht_lo).2 (x - δ / 4) (by linarith)] with n hlo hhi
      exact ⟨hlo, hhi⟩
    have hc1 := (Metric.tendsto_atTop.mp (hW_cdf (x - 3 * δ / 4))) (ε / 9) (by linarith)
    have hc2 := (Metric.tendsto_atTop.mp (hW_cdf (x - δ / 4))) (ε / 9) (by linarith)
    have hcd1 : |cdf (gaussianReal 0 1) (x - 3 * δ / 4) - cdf (gaussianReal 0 1) x| < ε / 9 := by
      refine hδ_cont ?_
      rw [Real.dist_eq, show x - 3 * δ / 4 - x = -(3 * δ / 4) by ring,
        abs_of_neg (by linarith)]
      linarith
    have hcd2 : |cdf (gaussianReal 0 1) (x - δ / 4) - cdf (gaussianReal 0 1) x| < ε / 9 := by
      refine hδ_cont ?_
      rw [Real.dist_eq, show x - δ / 4 - x = -(δ / 4) by ring, abs_of_neg (by linarith)]
      linarith
    filter_upwards [h1, h_between, eventually_atTop.mpr hc1, eventually_atTop.mpr hc2] with
      n hn1 hb hwc1 hwc2
    rw [Real.dist_eq] at hwc1 hwc2
    have hmono1 : P.real {ω | W n ω ≤ x - 3 * δ / 4} ≤ P.real {ω | W n ω ≤ (x - δ / 2) / a n} :=
      measureReal_mono (fun ω (hω : W n ω ≤ x - 3 * δ / 4) ↦ le_trans hω hb.1.le)
    have hmono2 : P.real {ω | W n ω ≤ (x - δ / 2) / a n} ≤ P.real {ω | W n ω ≤ x - δ / 4} :=
      measureReal_mono (fun ω (hω : W n ω ≤ (x - δ / 2) / a n) ↦ le_trans hω hb.2.le)
    have hcdf1 :
        cdf (gaussianReal 0 1) (x - 3 * δ / 4) ≤ cdf (gaussianReal 0 1) ((x - δ / 2) / a n) :=
      (cdf (gaussianReal 0 1)).mono hb.1.le
    have hcdf2 : cdf (gaussianReal 0 1) ((x - δ / 2) / a n) ≤ cdf (gaussianReal 0 1) (x - δ / 4) :=
      (cdf (gaussianReal 0 1)).mono hb.2.le
    rw [abs_lt] at hwc1 hwc2 hcd1 hcd2 ⊢
    constructor <;> linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (hR_small.and (hW_up.and hW_lo)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨ha_half, hd_hi, hd_lo⟩, hR_lt, hWu, hWl⟩
  have ha_pos : 0 < a n := by linarith
  have hsub_up : {ω | a n * W n ω + R n ω ≤ x} ⊆
      {ω | W n ω ≤ (x + δ / 2) / a n} ∪ {ω | δ / 2 ≤ |R n ω|} := by
    intro ω hω
    by_cases hRω : δ / 2 ≤ |R n ω|
    · exact Or.inr hRω
    · left
      push Not at hRω
      have hR_neg : -(δ / 2) < R n ω := (abs_lt.mp hRω).1
      rw [Set.mem_ofPred_eq, le_div_iff₀ ha_pos, mul_comm]
      linarith [show a n * W n ω + R n ω ≤ x from hω]
  have hsub_lo : {ω | W n ω ≤ (x - δ / 2) / a n} ⊆
      {ω | a n * W n ω + R n ω ≤ x} ∪ {ω | δ / 2 ≤ |R n ω|} := by
    intro ω hω
    by_cases hRω : δ / 2 ≤ |R n ω|
    · exact Or.inr hRω
    · left
      push Not at hRω
      have hR_pos : R n ω < δ / 2 := (abs_lt.mp hRω).2
      rw [Set.mem_ofPred_eq, le_div_iff₀ ha_pos, mul_comm] at hω
      change a n * W n ω + R n ω ≤ x
      linarith
  have h_upper : P.real {ω | a n * W n ω + R n ω ≤ x} ≤
      P.real {ω | W n ω ≤ (x + δ / 2) / a n} + P.real {ω | δ / 2 ≤ |R n ω|} :=
    (measureReal_mono hsub_up).trans (measureReal_union_le _ _)
  have h_lower : P.real {ω | W n ω ≤ (x - δ / 2) / a n} ≤
      P.real {ω | a n * W n ω + R n ω ≤ x} + P.real {ω | δ / 2 ≤ |R n ω|} :=
    (measureReal_mono hsub_lo).trans (measureReal_union_le _ _)
  have hcd_hi : |cdf (gaussianReal 0 1) ((x + δ / 2) / a n) - cdf (gaussianReal 0 1) x| < ε / 9 :=
    hδ_cont (by rw [Real.dist_eq]; exact hd_hi)
  have hcd_lo : |cdf (gaussianReal 0 1) ((x - δ / 2) / a n) - cdf (gaussianReal 0 1) x| < ε / 9 :=
    hδ_cont (by rw [Real.dist_eq]; exact hd_lo)
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hWu hWl hcd_hi hcd_lo
  constructor <;> linarith

end ConvergenceBridges

/-! ### Central Limit Theorem for $L_n$ (Proposition 1(3), `\label{p1}`) -/

section LeafCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {L : ℕ → Ω → ℕ}

/-- Standardized leaf count $\frac{L_n - 3 - (n - 1) p}{\sqrt{p(1 - p)(n + k)}}$ from
Proposition 1(3) (`\label{p1}`). -/
noncomputable def standardizedLeaves (L : ℕ → Ω → ℕ) (p : unitInterval) (k : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (leafReal L n ω - 3 - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
    Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k))

omit [MeasurableSpace Ω] in
theorem standardizedLeaves_apply (L : ℕ → Ω → ℕ) (p : unitInterval) (k : ℝ) (n : ℕ) (ω : Ω) :
    standardizedLeaves L p k n ω =
      (leafReal L n ω - 3 - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
        Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) := by
  unfold standardizedLeaves; rfl

private lemma tendsto_cdf_iid_bernoulli_sum
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    (hind_nat : iIndepFun (fun j (ω : ℕ → ℕ) ↦ min (ω j) 1) μ)
    (hber_nat : ∀ j : ℕ, HasLaw (fun ω : ℕ → ℕ ↦ min (ω j) 1)
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) μ)
    (x : ℝ) :
    Tendsto (fun m : ℕ ↦
      ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)).real
        {y | (y - (m : ℝ) * (p : ℝ)) / Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let X : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ ((min (ω j) 1 : ℕ) : ℝ)
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hX_meas (j : ℕ) : Measurable (X j) :=
    hcast_meas.comp ((measurable_pi_apply j).min measurable_const)
  have hind : iIndepFun X μ :=
    hind_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ hcast_meas)
  have hX_law (j : ℕ) :
      HasLaw (X j) ((ProbabilityTheory.binomial 1 p).map (Nat.cast : ℕ → ℝ)) μ := by
    rw [ProbabilityTheory.binomial_one_eq_bernoulliMeasure]
    exact HasLaw.comp ⟨hcast_meas.aemeasurable, rfl⟩ (hber_nat j)
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) μ μ :=
    (hX_law j).identDistrib (hX_law 0)
  have hmean0 : μ[X 0] = (p : ℝ) := by
    have hm := ProbabilityTheory.integral_of_hasLaw_binomial (hX_law 0)
    simpa using hm
  have hvar0 : Var[X 0; μ] = (p : ℝ) * (1 - (p : ℝ)) := by
    have hv := TauCeti.Probability.variance_of_hasLaw_binomial (hX_law 0)
    simpa using hv
  have hvar_pos : 0 < Var[X 0; μ] := by
    rw [hvar0]
    exact mul_pos hp0 (sub_pos.mpr hp1)
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact ((hX_meas 0).norm.pow_const 3).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_pow, abs_abs, X]
      have hle : ((min (ω 0) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.min_le_right (ω 0) 1
      have h0 : 0 ≤ ((min (ω 0) 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_of_nonneg h0]
      exact pow_le_one₀ h0 hle
  have hsum_law (m : ℕ) :
      HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range m, X j ω)
        ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)) μ := by
    have hind_fin : iIndepFun (fun j : Fin m ↦ fun ω ↦ min (ω j.1) 1) μ :=
      hind_nat.precomp Fin.val_injective
    have hs := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_fin (fun j ↦ hber_nat j.1)
    rw [Fintype.card_fin] at hs
    have heq : (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range m, X j ω) =
        (Nat.cast : ℕ → ℝ) ∘ (fun ω : ℕ → ℕ ↦ ∑ j : Fin m, min (ω j.1) 1) := by
      ext ω
      simp only [Function.comp_apply, X, Nat.cast_sum]
      exact (Fin.sum_univ_eq_sum_range (fun j ↦ ((min (ω j) 1 : ℕ) : ℝ)) m).symm
    rw [heq]
    exact HasLaw.comp ⟨hcast_meas.aemeasurable, rfl⟩ hs
  have hbe_rate : Tendsto (fun m : ℕ ↦
      27 * (∫ ω, |X 0 ω - μ[X 0]| ^ 3 ∂μ) / ((√Var[X 0; μ]) ^ 3 * √(m : ℝ)))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m : ℕ ↦ √(m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun m : ℕ ↦ (√Var[X 0; μ]) ^ 3 * √(m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (pow_pos (Real.sqrt_pos.mpr hvar_pos) 3) hsqrt
    exact tendsto_const_nhds.div_atTop hden
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbe_rate) ε hε
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar_pos hm1
  have hbnd : BddAbove (Set.range fun y : ℝ ↦
      |μ.real {ω | (√Var[X 0; μ] * √(m : ℝ))⁻¹ *
        ∑ j ∈ Finset.range m, (X j ω - μ[X 0]) ≤ y} - cdf (gaussianReal 0 1) y|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    let S : Set (ℕ → ℕ) :=
      {ω | (√Var[X 0; μ] * √(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, (X j ω - μ[X 0]) ≤ y}
    have h1 : 0 ≤ μ.real S := measureReal_nonneg
    have h2 : μ.real S ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ cdf (gaussianReal 0 1) y := cdf_nonneg _ y
    have h4 : cdf (gaussianReal 0 1) y ≤ 1 := cdf_le_one _ y
    rw [abs_le]
    constructor <;> linarith
  have hpt : |μ.real {ω | (√Var[X 0; μ] * √(m : ℝ))⁻¹ *
      ∑ j ∈ Finset.range m, (X j ω - μ[X 0]) ≤ x} - cdf (gaussianReal 0 1) x| ≤
      27 * (∫ ω, |X 0 ω - μ[X 0]| ^ 3 ∂μ) / ((√Var[X 0; μ]) ^ 3 * √(m : ℝ)) :=
    (le_csSup hbnd ⟨x, rfl⟩).trans hbe
  have hset_eq : {ω | (√Var[X 0; μ] * √(m : ℝ))⁻¹ *
      ∑ j ∈ Finset.range m, (X j ω - μ[X 0]) ≤ x} =
      {ω | ((∑ j ∈ Finset.range m, X j ω) - (m : ℝ) * (p : ℝ)) /
        Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ x} := by
    have hden : √Var[X 0; μ] * √(m : ℝ) =
        Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
      rw [hvar0, ← Real.sqrt_mul (by positivity : 0 ≤ (p : ℝ) * (1 - (p : ℝ)))]
      congr 1
      ring
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hmean0, hden, div_eq_inv_mul]
  have hlaw_eq : μ.real {ω | ((∑ j ∈ Finset.range m, X j ω) - (m : ℝ) * (p : ℝ)) /
      Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ x} =
      ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)).real
        {y | (y - (m : ℝ) * (p : ℝ)) / Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ x} := by
    have hmeas_set : MeasurableSet
        {y : ℝ | (y - (m : ℝ) * (p : ℝ)) /
          Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ x} :=
      measurableSet_le (measurable_id.sub_const _ |>.div_const _) measurable_const
    exact (hsum_law m).measureReal_eq hmeas_set
  rw [Real.dist_eq, ← hlaw_eq, ← hset_eq]
  have hrate_nonneg : 0 ≤ 27 * (∫ ω, |X 0 ω - μ[X 0]| ^ 3 ∂μ) /
      ((√Var[X 0; μ]) ^ 3 * √(m : ℝ)) := by
    refine div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity))
      (by positivity)
  have hrate_lt := hN m hmN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hrate_nonneg] at hrate_lt
  exact lt_of_le_of_lt hpt hrate_lt

/-- Uniform Berry–Esseen CDF convergence to `gaussianReal 0 1` for `Bin(ℝ, m, p)`. -/
theorem tendsto_cdf_standardized_binomial (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : ℝ) :
    Tendsto (fun m : ℕ ↦
      ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)).real
        {y | (y - (m : ℝ) * (p : ℝ)) / Real.sqrt ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have hind_nat : iIndepFun (fun j (ω : ℕ → ℕ) ↦ min (ω j) 1) (rstMeasure p) := by
    rw [rstMeasure_def]
    exact iIndepFun_infinitePi (fun _ ↦ measurable_id.min measurable_const)
  have hber_map : (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p).map (fun k : ℕ ↦ min k 1) =
      ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p := by
    classical
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_from_top : Measurable fun k : ℕ ↦ min k 1) hs]
    simp [ProbabilityTheory.bernoulliMeasure_apply]
  have hber_nat : ∀ j : ℕ, HasLaw (fun ω : ℕ → ℕ ↦ min (ω j) 1)
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) (rstMeasure p) := by
    intro j
    have heval : HasLaw (fun ω : ℕ → ℕ ↦ ω j)
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) (rstMeasure p) := by
      rw [rstMeasure_def]
      exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) j).hasLaw
    have hmin_law : HasLaw (fun k : ℕ ↦ min k 1)
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) :=
      ⟨(measurable_id.min measurable_const).aemeasurable, hber_map⟩
    exact HasLaw.comp hmin_law heval
  exact tendsto_cdf_iid_bernoulli_sum hp0 hp1 (rstMeasure p) hind_nat hber_nat x

/-- **Proposition 1(3) (CDF convergence, `\label{p1}`)**: For $0 < p < 1$ and every
$k \in \mathbb{R}$, $\frac{L_n - 3 - (n - 1)p}{\sqrt{p(1 - p)(n + k)}} \xrightarrow{D} N(0, 1)$
as $n \to \infty$, expressed as pointwise convergence of cumulative distribution functions to
`cdf (gaussianReal 0 1)`. -/
theorem rst_clt_leaves_cdf (hL : IsRSTLeafProcess P p L) (k x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | standardizedLeaves L p k n ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let W : ℕ → Ω → ℝ := fun n ω ↦
    if n ≤ 1 then 0
    else (shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
      Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  let a : ℕ → ℝ := fun n ↦
    if n ≤ 1 then 1
    else Real.sqrt (((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k))
  have hW_cdf (y : ℝ) : Tendsto (fun n ↦ P.real {ω | W n ω ≤ y}) atTop
      (𝓝 (cdf (gaussianReal 0 1) y)) := by
    have hshift : Tendsto (fun n : ℕ ↦
        ((ProbabilityTheory.binomial (n - 1) p).map (Nat.cast : ℕ → ℝ)).real
          {z | (z - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
            Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ y})
        atTop (𝓝 (cdf (gaussianReal 0 1) y)) :=
      (tendsto_cdf_standardized_binomial hL.p_pos hL.p_lt_one y).comp
        (tendsto_sub_atTop_nat 1)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hnot : ¬ n ≤ 1 := by omega
    have hmeas_set : MeasurableSet
        {z : ℝ | (z - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
          Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ y} :=
      measurableSet_le (measurable_id.sub_const _ |>.div_const _) measurable_const
    have hW_eq : {ω | W n ω ≤ y} =
        {ω | (shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
          Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, W]
      split_ifs
      rfl
    rw [hW_eq]
    exact ((hL.hasLaw_shiftedLeafReal hn1).measureReal_eq hmeas_set).symm
  have ha_tendsto : Tendsto a atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k) =
          (1 - 1 / (n : ℝ)) / (1 + k / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hn]
        push_cast
        field_simp [hn0]
      refine Tendsto.congr' (EventuallyEq.symm h1) ?_
      have hnum : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      have hden : Tendsto (fun n : ℕ ↦ 1 + k / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := k)).div_atTop tendsto_natCast_atTop_atTop)
      convert hnum.div hden one_ne_zero using 1
      rw [div_one]
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k)))
        atTop (𝓝 1) := by
      convert Real.continuous_sqrt.continuousAt.tendsto.comp hratio using 1
      · rfl
      · rw [Real.sqrt_one]
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnot : ¬ n ≤ 1 := by omega
    dsimp [a]
    split_ifs
    rfl
  have hR_zero : TendstoInMeasure P (fun _ _ ↦ (0 : ℝ)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have hmain := tendsto_cdf_gaussian_of_affine_perturbation hW_cdf ha_tendsto hR_zero x
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (max 0 (-k)) + 1))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnk_gt : Nat.ceil (max 0 (-k)) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnk_pos : 0 < (n : ℝ) + k := by
    have hceil : max 0 (-k) ≤ (Nat.ceil (max 0 (-k)) : ℝ) := Nat.le_ceil _
    have hn_cast : (Nat.ceil (max 0 (-k)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnk_gt
    linarith [le_max_right (0 : ℝ) (-k)]
  have hnot : ¬ n ≤ 1 := by omega
  have hp_prod : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hL.p_pos (sub_pos.mpr hL.p_lt_one)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, add_zero, standardizedLeaves_apply, W, a]
  split_ifs
  rw [hL.leafReal_eq_three_add (by omega : 1 ≤ n) ω]
  have hnum_eq : 3 + shiftedLeafReal L n ω - 3 - ((n - 1 : ℕ) : ℝ) * (p : ℝ) =
      shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by ring
  rw [hnum_eq]
  have hsqrt_eq : Real.sqrt (((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k)) /
      Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) =
      1 / Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) := by
    have hm_pos : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sqrt_div hm_pos.le,
      show ((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
        ((n - 1 : ℕ) : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) by ring,
      Real.sqrt_mul hm_pos.le,
      Real.sqrt_mul hp_prod.le]
    have hsm : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsp : Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hp_prod).ne'
    have hsnk : Real.sqrt ((n : ℝ) + k) ≠ 0 := (Real.sqrt_pos.mpr hnk_pos).ne'
    field_simp [hsm, hsp, hsnk]
  suffices h_eq : Real.sqrt (((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k)) *
      ((shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
        Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) =
      (shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
        Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) by
    rw [h_eq]
  calc Real.sqrt (((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k)) *
        ((shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
          Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
      = (shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) *
          (Real.sqrt (((n - 1 : ℕ) : ℝ) / ((n : ℝ) + k)) /
            Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by ring
    _ = (shiftedLeafReal L n ω - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
          Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) := by
        rw [hsqrt_eq, mul_one_div]

end LeafCLT

end

end Papers.arxiv_2204_10840
