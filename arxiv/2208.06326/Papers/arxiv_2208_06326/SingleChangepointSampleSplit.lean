module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.BurnInEntrywiseBounds
public import Papers.arxiv_2208_06326.SingleChangepointSmallTime

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sample-Split Single-Changepoint Localization (Theorem 5 and Sharp Support Bound)

Finite-sample and almost-sure localization bounds for `sampleSplitBurnInEstimator` and
`sampleSplitEstimator` (`\label{Thm:LocalisationRate3}`, `cpreg.tex:476-482, 1090-1136`) and the
sharp support-recovery bound used in `\label{Cor:Multiple}` (`cpreg.tex:533-536, 1175-1179`) of
Gao and Wang (`arXiv:2208.06326v2`), proved without `k ≤ p / 2` under repaired strict
`0 < α < min τ (1 - τ)` and `singleChangeDiff (β₁ p) (β₂ p) ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Log-Scale, Sparsity, Borel–Cantelli, and Regime Helpers -/

private theorem one_lt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) : (1 : ℝ) < 2 * Real.log (p : ℝ) :=
  have h1 : (1 : ℝ) < 2 * Real.log (2 : ℝ) := by
    simpa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2 ^ 2)
  h1.trans_le (mul_le_mul_of_nonneg_left
    (Real.log_le_log zero_lt_two (by exact_mod_cast hp2)) zero_le_two)

private theorem sqrt_log_le_sqrt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) :
    √(Real.log (p : ℝ)) ≤ √2 * Real.log (p : ℝ) :=
  have hnn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  by simpa [Real.sqrt_mul zero_le_two, Real.sqrt_sq hnn, show 2 * Real.log (p : ℝ) *
    Real.log (p : ℝ) = 2 * (Real.log (p : ℝ)) ^ 2 by ring] using
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (one_lt_two_mul_log hp2).le hnn)

private theorem norm_restrictVec_le_sqrt_card_mul_linf {p k : ℕ} (S : Finset (Fin p))
    (hSk : S.card ≤ k) (v : EuclideanSpace ℝ (Fin p)) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j : Fin p, |v j| ≤ M) : ‖restrictVec S v‖ ≤ √(k : ℝ) * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_restrictVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc ∑ j ∈ S, (v j) ^ 2 ≤ ∑ _j ∈ S, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
    _ ≤ (k : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

private theorem l0Support_nonempty_of_ne_zero {p : ℕ} {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ≠ 0) : (l0Support θ).Nonempty := by
  by_contra hnot; apply hθ; ext j; by_contra hj
  exact Finset.notMem_empty j (Finset.not_nonempty_iff_eq_empty.mp hnot ▸ mem_l0Support_iff.mpr hj)

private theorem rpow_neg_five_le_neg_four {p : ℕ} (hp2 : 2 ≤ p) :
    (p : ℝ) ^ (-5 : ℝ) ≤ (p : ℝ) ^ (-4 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)

private theorem ae_eventually_not_of_sampleSplit_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ → ℕ} {η c_exp : ℝ}
    (hη1 : η < 1) (hc_exp : 0 < c_exp)
    (hn_le : ∀ᶠ p in atTop, 2 ≤ p ∧ (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ)) {P : ℕ → Ω → Prop}
    (hP : ∀ᶠ p in atTop, μ.real {ω | P p ω} ≤ 20 * Real.exp (-c_exp * (p : ℝ)) +
      6 * (n p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
      80 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 13 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ¬ P p ω := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hn_le.and hP)
  let Bad : ℕ → Set Ω := fun p ↦ if N₀ ≤ p then {ω | P p ω} else ∅
  have hbound (p : ℕ) : μ.real (Bad p) ≤ 20 * Real.exp (-c_exp * (p : ℝ)) +
      (12 / (1 - η)) * ((p : ℝ) * Real.exp (-c_exp * (p : ℝ))) +
      (160 / (1 - η)) * (p : ℝ) ^ (-5 : ℝ) + (26 / (1 - η)) * (p : ℝ) ^ (-3 : ℝ) := by
    by_cases hp : N₀ ≤ p
    · obtain ⟨⟨_, hn_p⟩, htail⟩ := hN₀ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hr (a b : ℝ) (hab : 1 + a = b) : (p : ℝ) * (p : ℝ) ^ a = (p : ℝ) ^ b := by
        rw [← hab, Real.rpow_add hp_pos, Real.rpow_one]
      have hsc (A x : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
          A * (n p : ℝ) * x ≤ (2 * A / (1 - η)) * ((p : ℝ) * x) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_p hA) hx).trans_eq (by ring)
      simp only [Bad, hp, ↓reduceIte]
      have h6 := hsc 6 (Real.exp (-c_exp * (p : ℝ))) (by norm_num) (Real.exp_nonneg _)
      have h80 := (hsc 80 ((p : ℝ) ^ (-6 : ℝ)) (by norm_num) (by positivity)).trans_eq
        (by rw [hr (-6) (-5) (by norm_num)])
      have h13 := (hsc 13 ((p : ℝ) ^ (-4 : ℝ)) (by norm_num) (by positivity)).trans_eq
        (by rw [hr (-4) (-3) (by norm_num)])
      linarith [htail, h6, h80, h13]
    · simp only [Bad, hp, ↓reduceIte, measureReal_empty]; positivity
  have hsum_exp : Summable (fun p : ℕ ↦ Real.exp (-c_exp * (p : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-c_exp)) (Real.exp_lt_one_iff.mpr
      (by linarith))).congr fun p ↦ by rw [← Real.exp_nat_mul, mul_comm (p : ℝ)]
  have hsum_mul : Summable (fun p : ℕ ↦ (p : ℝ) * Real.exp (-c_exp * (p : ℝ))) :=
    .of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ by
      have h := mul_le_mul_of_nonneg_left (show (c_exp / 2) * (p : ℝ) ≤
        Real.exp ((c_exp / 2) * (p : ℝ)) by linarith [Real.add_one_le_exp ((c_exp / 2) * (p : ℝ))])
        (by positivity : 0 ≤ 2 / c_exp)
      rw [show 2 / c_exp * (c_exp / 2 * (p : ℝ)) = (p : ℝ) by field_simp [hc_exp.ne']] at h
      exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq (by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul,
          show (c_exp / 2) * (p : ℝ) + -c_exp * (p : ℝ) = (p : ℝ) * -(c_exp / 2) by ring]))
      ((summable_geometric_of_lt_one (Real.exp_nonneg (-(c_exp / 2)))
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (2 / c_exp))
  have hsum_rpow (r : ℝ) (hr : 1 < r) : Summable (fun p : ℕ ↦ (p : ℝ) ^ (-r)) :=
    (Real.summable_nat_rpow_inv.mpr hr).congr fun p ↦ by
      by_cases hp : p = 0 <;> simp [hp, (by linarith : r ≠ 0), Real.rpow_neg]
  have hsum : Summable (fun p : ℕ ↦ μ.real (Bad p)) := .of_nonneg_of_le
    (fun _ ↦ ENNReal.toReal_nonneg) hbound (((hsum_exp.mul_left 20 |>.add
      (hsum_mul.mul_left _)).add ((hsum_rpow 5 (by norm_num)).mul_left _)).add
      ((hsum_rpow 3 (by norm_num)).mul_left _))
  exact (ae_eventually_notMem ((tsum_measure_ne_top_iff_summable_measureReal Bad).mpr hsum)).mono
    fun ω hω ↦ (hω.and (eventually_ge_atTop N₀)).mono fun p ⟨hpN, hge⟩ hpP ↦
      hpN (by simpa [Bad, hge] using hpP)

private theorem regime_eventually_bounds_two_grid {n z : ℕ → ℕ} {τ η α α₀ : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ))
    (hα₀0 : 0 < α₀) (hα₀_le : α₀ ≤ α) :
    let τ₀ := (α + min τ (1 - τ)) / 2; let η₀ := η / 2
    0 < τ₀ ∧ α < τ₀ ∧ 0 < η₀ ∧ α < 1 / 2 ∧ ∀ᶠ p in atTop,
      2 ≤ p ∧ (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ) ∧ p < n p ∧
      Real.log (p : ℝ) ≤ α * (n p : ℝ) ∧ Real.log (p : ℝ) ≤ α₀ * (n p : ℝ) ∧
      8 / (1 - 2 * α) ≤ (n p : ℝ) ∧ 8 / (1 - 2 * α₀) ≤ (n p : ℝ) ∧
      η₀ ≤ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ) ∧
      τ₀ * (n p : ℝ) ≤ (z p : ℝ) ∧ (z p : ℝ) ≤ (1 - τ₀) * (n p : ℝ) := by
  intro τ₀ η₀; rcases isSingleChangepointRegime_iff.mp hreg with ⟨_, _, hη0, hη1, hreg_ev, hz, hη⟩
  have hmin_le : min τ (1 - τ) ≤ 1 / 2 := by
    rcases le_total τ (1 - τ) with h | h <;>
      linarith [min_le_left τ (1 - τ), min_le_right τ (1 - τ)]
  have hτ₀_lt : τ₀ < min τ (1 - τ) := by dsimp [τ₀]; linarith
  refine ⟨by dsimp [τ₀]; linarith, by dsimp [τ₀]; linarith, by dsimp [η₀]; positivity,
    hα_lt.trans_le hmin_le, ?_⟩
  have hlog_div : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun p ↦ by simp [Real.rpow_one]
  obtain ⟨N₈, hN₈⟩ := exists_nat_ge (8 / (1 - 2 * α))
  filter_upwards [eventually_ge_atTop (max 2 N₈), hreg_ev, (tendsto_order.mp hlog_div).2 α₀ hα₀0,
    (tendsto_order.mp hz).1 τ₀ (hτ₀_lt.trans_le (min_le_left _ _)),
    (tendsto_order.mp hz).2 (1 - τ₀) (by linarith [hτ₀_lt.trans_le (min_le_right _ _)]),
    (tendsto_order.mp hη).1 η₀ (by dsimp [η₀]; linarith),
    (tendsto_order.mp hη).2 ((1 + η) / 2) (by linarith)]
    with p hp hpn hlog hzd1 hzd2 hη_lo hη_hi
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (by have := hpn.1; omega : 0 < n p)
  have hpn_le : (p : ℝ) ≤ (n p : ℝ) := by exact_mod_cast hpn.1.le
  have hlog_an0 : Real.log (p : ℝ) ≤ α₀ * (n p : ℝ) :=
    ((div_lt_iff₀ hp_pos).mp hlog).le.trans (mul_le_mul_of_nonneg_left hpn_le hα₀0.le)
  have hn8 : 8 / (1 - 2 * α) ≤ (n p : ℝ) :=
    hN₈.trans ((by exact_mod_cast (le_max_right 2 N₈).trans hp : (N₈ : ℝ) ≤ p).trans hpn_le)
  have h1 : (n p : ℝ) - (p : ℝ) ≤ ((1 + η) / 2) * (n p : ℝ) := (div_le_iff₀ hn_pos).mp hη_hi.le
  exact ⟨(le_max_left 2 N₈).trans hp,
    (by field_simp [(by linarith : 0 < 1 - η).ne'] :
      (n p : ℝ) = (2 / (1 - η)) * (((1 - η) / 2) * n p)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)),
    hpn.1, hlog_an0.trans (mul_le_mul_of_nonneg_right hα₀_le hn_pos.le), hlog_an0, hn8,
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)).trans hn8, hη_lo.le,
    (le_div_iff₀ hn_pos).mp hzd1.le, (div_le_iff₀ hn_pos).mp hzd2.le⟩

/-! ### 2. Measurability and Independence of the Sample-Split Singular Vector -/

private theorem measurable_matrix_mul_real {Q m l k : Type*} [MeasurableSpace Q] [Fintype l]
    {A : Q → Matrix m l ℝ} {B : Q → Matrix l k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun q ↦ A q * B q) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    simpa [Matrix.mul_apply] using Finset.measurable_sum _ fun s _ ↦
      ((Matrix.measurable_apply (i := i) (j := s)).comp hA).mul
        ((Matrix.measurable_apply (i := s) (j := j)).comp hB)

private def sampleSplitVHatFn (n p z : ℕ) (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (lam α : ℝ)
    (q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  canonicalLeadingLeftSingularVec (softThresholdMatrix lam
    (primedMatrix (canonicalSketch q.1) q.1 (singleRegressionResponse q.1 z β₁ β₂ q.2) α))

private theorem norm_sampleSplitVHatFn {n p z : ℕ} (hp1 : 1 ≤ p)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (lam α : ℝ)
    (q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖sampleSplitVHatFn n p z β₁ β₂ lam α q‖ = 1 :=
  (isLeadingLeftSingularVec_iff.mp
    (isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec hp1 _)).1

private theorem measurable_sampleSplitVHatFn (n p z : ℕ) (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    (lam α : ℝ) : Measurable (sampleSplitVHatFn n p z β₁ β₂ lam α) := by
  let Q := Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)
  let S : Q → Matrix (Fin n) (Fin (n - p)) ℝ := fun q ↦ canonicalSketch q.1
  let Y : Q → EuclideanSpace ℝ (Fin n) := fun q ↦ singleRegressionResponse q.1 z β₁ β₂ q.2
  let W (t : ℕ) : Q → Matrix (Fin (n - p)) (Fin p) ℝ := fun q ↦ sketchedDesign (S q) q.1 t
  let Z : Q → EuclideanSpace ℝ (Fin (n - p)) := fun q ↦ sketchedResponse (S q) (Y q)
  have hsk : Measurable S := (measurable_canonicalSketch n p).comp measurable_fst
  have hY : Measurable Y := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ by
    rw [show (fun q : Q ↦ (Y q) i) = fun q ↦ (∑ j : Fin p,
        q.1 i j * (if i.val < z then β₁ else β₂) j) + q.2 i from funext fun q ↦ by
      simp [Y, singleRegressionResponse_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]]
    exact (Finset.measurable_sum _ fun j _ ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp
      measurable_fst).mul measurable_const).add
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_snd))
  have hW (t : ℕ) : Measurable (W t) := by
    simp_rw [W, sketchedDesign_def]; exact measurable_matrix_mul_real (measurable_matrix_mul_real
      (continuous_id.matrix_transpose.measurable.comp hsk) measurable_const) measurable_fst
  have hZ : Measurable Z := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ by
    rw [show (fun q : Q ↦ (Z q) k) = fun q ↦ ∑ i : Fin n, S q i k * (Y q) i from
      funext fun q ↦ by simp [Z, sketchedResponse_def, Matrix.mulVec, dotProduct]]
    exact Finset.measurable_sum _ fun i _ ↦ ((Matrix.measurable_apply (i := i) (j := k)).comp
      hsk).mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hY))
  refine (measurable_canonicalLeadingLeftSingularVec p).comp
    (Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ ?_)
  simp only [softThresholdMatrix_apply, primedMatrix_apply, primedStat_def]
  refine (Real.continuous_softThreshold (lam := lam)).measurable.comp ?_
  rw [show (fun q : Q ↦ (√((n : ℝ) / ((t.1 : ℝ) * ((n : ℝ) - (t.1 : ℝ)))) •
      (W t.1 q)ᵀ.toEuclideanLin (Z q)) j) = fun q ↦
      √((n : ℝ) / ((t.1 : ℝ) * ((n : ℝ) - (t.1 : ℝ)))) *
        ∑ k : Fin (n - p), W t.1 q k j * Z q k from
    funext fun q ↦ by simp [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    ((Matrix.measurable_apply (i := k) (j := j)).comp (hW t.1)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (n - p) ↦ ℝ) k).measurable.comp hZ))

private theorem sampleSplitVHat_props {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p z : ℕ} (hp1 : 1 ≤ p) (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (lam α : ℝ)
    {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_aux : HasLaw X_aux (stdGaussianMatrix n p) μ)
    (hε_aux : HasLaw ε_aux (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hind_copy : IndepFun (fun ω ↦ (X_aux ω, ε_aux ω)) (fun ω ↦ (X ω, ε ω)) μ) :
    let vHat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
      sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω)
    AEMeasurable vHat μ ∧ (∀ ω, ‖vHat ω‖ = 1) ∧
      IndepFun vHat (fun ω ↦ (X ω, ε ω)) μ ∧ IndepFun vHat X μ :=
  have hm := measurable_sampleSplitVHatFn n p z β₁ β₂ lam α
  ⟨hm.comp_aemeasurable (hX_aux.aemeasurable.prodMk hε_aux.aemeasurable),
    fun _ ↦ norm_sampleSplitVHatFn hp1 _ _ _ _ _,
    hind_copy.comp hm measurable_id, hind_copy.comp hm measurable_fst⟩

/-! ### 3. Deterministic Localization, Support Recovery, and Union Helpers -/

private abbrev ssAuxErr {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n))
    (z : ℕ) (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (t : ℕ) (j : Fin p) : ℝ :=
  |primedStat n (sketchedDesign (canonicalSketch X) X t) (sketchedResponse (canonicalSketch X)
    (singleRegressionResponse X z β₁ β₂ ε)) t j - singleChangeDiff β₁ β₂ j * cusumFactor n p z t|

private abbrev ssGramErr {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (z : ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (t : ℕ) (j : Fin p) : ℝ :=
  √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
    |((((sketchedDesign (canonicalSketch X) X t)ᵀ * sketchedDesign (canonicalSketch X) X z) -
      expectedGramScale n p z t • 1).toEuclideanLin θ) j|

private abbrev ssNoiseErr {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
    |⟪v, (sketchedDesign (canonicalSketch X) X t)ᵀ.toEuclideanLin
      ((canonicalSketch X)ᵀ.toEuclideanLin ε)⟫_ℝ|

private abbrev ssOffGram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (z : ℕ)
    (v u : EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
    |⟪v, ((sketchedDesign (canonicalSketch X) X t)ᵀ *
      sketchedDesign (canonicalSketch X) X z).toEuclideanLin u⟫_ℝ|

private abbrev ssInnerErr {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (z : ℕ) (β₁ β₂ v : EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  |⟪v, primedStat n (sketchedDesign (canonicalSketch X) X t) (sketchedResponse (canonicalSketch X)
    (singleRegressionResponse X z β₁ β₂ ε)) t - cusumFactor n p z t • singleChangeDiff β₁ β₂⟫_ℝ|

private theorem measureReal_le_sum6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E S0 S1 S2 S3 S4 S5 : Set Ω} {b0 b1 b2 b3 b4 b5 : ℝ}
    (hsub : ∀ ω ∈ E, ω ∈ S0 ∨ ω ∈ S1 ∨ ω ∈ S2 ∨ ω ∈ S3 ∨ ω ∈ S4 ∨ ω ∈ S5)
    (h0 : μ.real S0 ≤ b0) (h1 : μ.real S1 ≤ b1) (h2 : μ.real S2 ≤ b2) (h3 : μ.real S3 ≤ b3)
    (h4 : μ.real S4 ≤ b4) (h5 : μ.real S5 ≤ b5) : μ.real E ≤ b0 + b1 + b2 + b3 + b4 + b5 := by
  linarith only [h0, h1, h2, h3, h4, h5, (measureReal_mono (show E ⊆ S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪
    (S4 ∪ S5)))) from hsub) (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl
        ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_union_le _ _)))))))))]

private theorem splitAlpha0_props {α τ₀ η₀ C_off_g : ℝ}
    (hα0 : 0 < α) (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) (hC : 0 < C_off_g) :
    let α₀ := min α (min (τ₀ / 2) (min (η₀ / 4) (min (1 / 4) ((η₀ * τ₀ / (4 * C_off_g)) ^ 2))))
    0 < α₀ ∧ α₀ ≤ α ∧ α₀ < 1 / 2 ∧ α₀ ≤ τ₀ ∧
      α₀ ≤ min (τ₀ / 2) (min (η₀ / 4) (1 / 4)) ∧ α₀ ≤ (η₀ * τ₀ / (4 * C_off_g)) ^ 2 := by
  intro α₀
  have h2 : α₀ ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : α₀ ≤ η₀ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : α₀ ≤ 1 / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨lt_min hα0 (lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num)
    (sq_pos_of_pos (by positivity))))), min_le_left _ _, h4.trans_lt (by norm_num), by linarith,
    le_min h2 (le_min h3 h4), (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))⟩

private theorem lam_ent_props {α C_ent c_lam lam : ℝ} {p : ℕ} {θ : EuclideanSpace ℝ (Fin p)}
    (hc_lam : c_lam = max 1 (C_ent / √(α * (1 - α)))) (hp2 : 2 ≤ p) (hθ1 : ‖θ‖ ≤ 1)
    (hlam : c_lam * Real.log (p : ℝ) ≤ lam) : (1 : ℝ) ≤ 2 * lam ∧ 0 < lam ∧
      (C_ent / √(α * (1 - α))) * max 1 ‖θ‖ * Real.log (p : ℝ) ≤ lam := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have := mul_le_mul_of_nonneg_right (hc_lam ▸ le_max_left 1 (C_ent / √(α * (1 - α)))) hlog.le
  refine ⟨by nlinarith [one_lt_two_mul_log hp2], by nlinarith [one_lt_two_mul_log hp2], ?_⟩
  rw [max_eq_left hθ1, mul_one]
  exact (mul_le_mul_of_nonneg_right (hc_lam ▸ le_max_right 1 _) hlog.le).trans hlam

private theorem mem_burnInGrid_of_alpha_le {n p z : ℕ} {α τ₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ τ₀) (hp2 : 2 ≤ p) (hlog_an : Real.log (p : ℝ) ≤ α * (n : ℝ))
    (hz_lo : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz_hi : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ)) :
    1 ≤ z ∧ z < n ∧ z ∈ burnInGrid n α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    (mul_pos_iff_of_pos_left hα_pos).mp (by linarith [one_lt_two_mul_log hp2])
  have hhalf : (1 / 2 : ℝ) < τ₀ * (n : ℝ) := lt_of_lt_of_le (by linarith [one_lt_two_mul_log hp2])
    (hlog_an.trans (mul_le_mul_of_nonneg_right hα_le hn_pos.le))
  have hz1 : 1 ≤ z := by
    by_contra h0; have hz0 : z = 0 := by omega
    rw [hz0, Nat.cast_zero] at hz_lo; linarith
  have hzn_lt : z < n := (Nat.cast_lt (α := ℝ)).mp (by nlinarith [hz_hi, hhalf])
  exact ⟨hz1, hzn_lt, mem_burnInGrid_of_strict hz1 (by omega)
    ((mul_le_mul_of_nonneg_right hα_le hn_pos.le).trans hz_lo)
    (hz_hi.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le))⟩

private theorem cusumFactor_at_changepoint_ge {n p z : ℕ} {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hη₀ : 0 < η₀) (hz1 : 1 ≤ z) (hzn_lt : z < n) (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ))
    (hz_lo : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz_hi : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ)) :
    4 * η₀ * τ₀ * √(n : ℝ) ≤ cusumFactor n p z z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnp_nn : 0 ≤ (n : ℝ) - (p : ℝ) := (mul_pos hη₀ hn_pos).le.trans ((le_div_iff₀ hn_pos).mp hη)
  have hsq : τ₀ * (n : ℝ) ≤ √((z : ℝ) * ((n : ℝ) - (z : ℝ))) := (sq_le_sq₀ (by positivity)
    (Real.sqrt_nonneg _)).mp (by
      rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg z) (sub_nonneg.mpr (Nat.cast_le.mpr
        hzn_lt.le))), sq]; exact mul_le_mul hz_lo (by linarith) (by positivity) (Nat.cast_nonneg z))
  rw [cusumFactor_at_changepoint hz1 (by omega),
    le_div_iff₀ (mul_pos hn_pos (Real.sqrt_pos.mpr hn_pos))]
  have hid : (4 * η₀ * τ₀ * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) =
      4 * (η₀ * (n : ℝ)) * (τ₀ * (n : ℝ)) := by
    rw [show (4 * η₀ * τ₀ * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) =
      4 * η₀ * τ₀ * (n : ℝ) * (√(n : ℝ) * √(n : ℝ)) by ring, Real.mul_self_sqrt hn_pos.le]; ring
  exact hid.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left ((le_div_iff₀ hn_pos).mp hη)
    (by norm_num)) hsq (by positivity) (mul_nonneg (by norm_num) hnp_nn))

private theorem sinAngle_sampleSplitVHat_le {n p z k : ℕ} {τ₀ η₀ α lam : ℝ} (hα0 : 0 < α)
    (hα_half : α < 1 / 2) (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) (hlam : 0 ≤ lam)
    (hn8 : 8 / (1 - 2 * α) ≤ (n : ℝ)) (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ))
    (hz_lo : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz_hi : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ))
    {X_aux : Matrix (Fin n) (Fin p) ℝ} {ε_aux : EuclideanSpace ℝ (Fin n)}
    {β₁ β₂ : EuclideanSpace ℝ (Fin p)} (hθ : singleChangeDiff β₁ β₂ ≠ 0)
    (hθk : l0Norm (singleChangeDiff β₁ β₂) ≤ k)
    (hQ : ∀ t ∈ burnInGrid n α, ∀ j : Fin p, ssAuxErr X_aux ε_aux z β₁ β₂ t j ≤ lam) :
    sinAngle (sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux, ε_aux)) (singleChangeDiff β₁ β₂) ≤
      (4 / (η₀ * τ₀ * √(1 - 2 * α))) *
        (lam * √(k : ℝ) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)) := by
  have hgap : 0 < 1 - 2 * α := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := (by positivity : (0 : ℝ) < 8 / (1 - 2 * α)).trans_le hn8
  have hθ_pos : 0 < ‖singleChangeDiff β₁ β₂‖ := norm_pos_iff.mpr hθ
  have hgam_ge := sqrt_sum_sq_cusumFactor_ge hα0 hα_half hτ₀ hη₀ hη hz_lo hz_hi hn8
  have hsum_pos : 0 < ∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2 := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [h0, Real.sqrt_zero] at hgam_ge
    linarith [mul_pos (by positivity : 0 < η₀ * τ₀ * √(1 - 2 * α)) hn_pos]
  have hcard : ((burnInGrid n α).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card fun t ht ↦
      Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1).trans (by simp)
  refine (sinAngle_charcoalProjPrime_le_of_bounds (canonicalSketch X_aux) X_aux
    (singleRegressionResponse X_aux z β₁ β₂ ε_aux) hθ hθk hsum_pos hQ).trans ((div_le_div₀
      (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        hcard (Nat.cast_nonneg k))) (by positivity)) (mul_pos hθ_pos
          (mul_pos (by positivity : 0 < η₀ * τ₀ * √(1 - 2 * α)) hn_pos))
      (mul_le_mul_of_nonneg_left hgam_ge hθ_pos.le)).trans_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg k)]
  field_simp [hη₀.ne', hτ₀.ne', (Real.sqrt_pos.mpr hgap).ne', hθ_pos.ne',
    (Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]

private theorem sinAngle_le_half_of_rate {p : ℕ} {v θ : EuclideanSpace ℝ (Fin p)}
    {C_ang r C_rate : ℝ} (hp2 : 2 ≤ p) (hC : 0 ≤ C_ang) (hr_nn : 0 ≤ r)
    (hC_le : 4 * C_ang ≤ C_rate) (hsin : sinAngle v θ ≤ C_ang * r)
    (hcase : C_rate * (r * Real.log (p : ℝ)) < 1) : sinAngle v θ ≤ 1 / 2 := by
  have h1 : C_ang * r ≤ 2 * C_ang * (r * Real.log (p : ℝ)) :=
    (by ring : C_ang * r = C_ang * (r * 1)).trans_le ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (one_lt_two_mul_log hp2).le hr_nn) hC).trans_eq (by ring))
  have h4 := (mul_le_mul_of_nonneg_right hC_le
    (mul_nonneg hr_nn (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))))).trans_lt hcase
  linarith [hsin.trans h1]

private theorem sampleSplit_burnIn_inner_bound_of_gram_noise {n p z k : ℕ} {α' B_g B_n : ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hpos : (Xᵀ * X).PosDef)
    {β₁ β₂ vHat : EuclideanSpace ℝ (Fin p)} {ε : EuclideanSpace ℝ (Fin n)} (hv : ‖vHat‖ = 1)
    (hθk : l0Norm (singleChangeDiff β₁ β₂) ≤ k) (hBg : 0 ≤ B_g)
    (hgram : ∀ t ∈ burnInGrid n α', ∀ j : Fin p, ssGramErr X z (singleChangeDiff β₁ β₂) t j ≤ B_g)
    (hnoise : ∀ t ∈ burnInGrid n α', ssNoiseErr X ε vHat t ≤ B_n) :
    ∀ t ∈ burnInGrid n α', ssInnerErr X ε z β₁ β₂ vHat t ≤
      √(k : ℝ) * B_g + (∑ j ∈ (l0Support (singleChangeDiff β₁ β₂))ᶜ, |vHat j|) * B_g + B_n := by
  intro t ht; obtain ⟨ht1, htn⟩ := (mem_burnInGrid_iff.mp ht).1
  let W := sketchedDesign (canonicalSketch X) X; let θ := singleChangeDiff β₁ β₂
  let S := l0Support θ; let s : ℝ := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hsig : ‖s • restrictVec S ((((W t)ᵀ * W z) -
      expectedGramScale n p z t • 1).toEuclideanLin θ)‖ ≤ √(k : ℝ) * B_g := by
    let u := s • (((W t)ᵀ * W z - expectedGramScale n p z t • 1).toEuclideanLin θ)
    have hsmul : s • restrictVec S
        (((W t)ᵀ * W z - expectedGramScale n p z t • 1).toEuclideanLin θ) = restrictVec S u := by
      ext j; by_cases hj : j ∈ S <;> simp [u, hj]
    exact hsmul ▸ norm_restrictVec_le_sqrt_card_mul_linf S (by simpa [l0Norm_def] using hθk) u
      hBg fun j ↦ by dsimp [u]; rw [abs_mul, abs_of_nonneg hs_nn]; exact hgram t ht j
  have hoff : |s * ⟪restrictVec Sᶜ vHat, restrictVec Sᶜ (((W t)ᵀ * W z).toEuclideanLin θ)⟫_ℝ| ≤
      (∑ j ∈ Sᶜ, |vHat j|) * B_g := by
    have hsum : s * ⟪restrictVec Sᶜ vHat, restrictVec Sᶜ (((W t)ᵀ * W z).toEuclideanLin θ)⟫_ℝ =
        ∑ j ∈ Sᶜ, vHat j * (s * (((W t)ᵀ * W z).toEuclideanLin θ) j) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictVec_apply,
        Finset.mul_sum]
      exact (Finset.sum_subset (Finset.subset_univ Sᶜ) fun j _ hj ↦ by
        simp only [hj, ↓reduceIte, mul_zero]).symm.trans
        (Finset.sum_congr rfl fun j hj ↦ by simp only [hj, ↓reduceIte]; ring)
    rw [hsum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_)
      |>.trans_eq (Finset.sum_mul Sᶜ (fun j ↦ |vHat j|) B_g).symm)
    have hθj : θ j = 0 := by by_contra hne; exact Finset.mem_compl.mp hj (mem_l0Support_iff.mpr hne)
    have heq_j : (((W t)ᵀ * W z).toEuclideanLin θ) j =
        ((((W t)ᵀ * W z) - expectedGramScale n p z t • 1).toEuclideanLin θ) j := by
      change (((W t)ᵀ * W z) *ᵥ θ.ofLp) j =
        ((((W t)ᵀ * W z) - expectedGramScale n p z t • 1) *ᵥ θ.ofLp) j
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hθj]
    rw [abs_mul, abs_mul, abs_of_nonneg hs_nn, heq_j]
    exact mul_le_mul_of_nonneg_left (hgram t ht j) (abs_nonneg _)
  exact (sampleSplit_inner_sub_le_of_bounds hpos ht1 htn hv hsig hoff (by
    rw [abs_mul, abs_of_nonneg hs_nn]; exact hnoise t ht)).2

private theorem sampleSplit_burnIn_E_bound {n p z k : ℕ} {α' C_gram C_ang lam : ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hpos : (Xᵀ * X).PosDef)
    {β₁ β₂ vHat : EuclideanSpace ℝ (Fin p)} {ε : EuclideanSpace ℝ (Fin n)} (hα'0 : 0 < α')
    (hα'_half : α' < 1 / 2) (hp2 : 2 ≤ p) (hpn : p < n) (hk1 : 1 ≤ k)
    (hθ : singleChangeDiff β₁ β₂ ≠ 0) (hθk : l0Norm (singleChangeDiff β₁ β₂) ≤ k)
    (hθ1 : ‖singleChangeDiff β₁ β₂‖ ≤ 1) (h1_le_2lam : (1 : ℝ) ≤ 2 * lam) (hCg : 0 ≤ C_gram)
    (hCang : 0 ≤ C_ang) (hv : ‖vHat‖ = 1) (hsin : sinAngle vHat (singleChangeDiff β₁ β₂) ≤
      C_ang * (lam * √(k : ℝ) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)))
    (hgram : ∀ t ∈ burnInGrid n α', ∀ j : Fin p, ssGramErr X z (singleChangeDiff β₁ β₂) t j ≤
      (C_gram / √(α' * (1 - α'))) * √(Real.log (p : ℝ)) * ‖singleChangeDiff β₁ β₂‖)
    (hnoise : ∀ t ∈ burnInGrid n α',
      ssNoiseErr X ε vHat t ≤ (24 / √(α' * (1 - α'))) * √(Real.log (p : ℝ))) :
    ∀ t ∈ burnInGrid n α', ssInnerErr X ε z β₁ β₂ vHat t ≤
      ((2 * √2 * C_gram + √2 * C_ang * C_gram + 48 * √2) / √(α' * (1 - α'))) *
        (lam * √(k : ℝ) * Real.log (p : ℝ)) := by
  intro t ht; let θ := singleChangeDiff β₁ β₂; have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have : 0 < α' * (1 - α') := mul_pos hα'0 (by linarith)
  have hk_ge1 : (1 : ℝ) ≤ √(k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hlam_nn : 0 ≤ lam := by linarith
  have hsq := sqrt_log_le_sqrt_two_mul_log hp2
  let B_g := (C_gram / √(α' * (1 - α'))) * √(Real.log (p : ℝ)) * ‖θ‖
  let B_n := (24 / √(α' * (1 - α'))) * √(Real.log (p : ℝ))
  have hE_sig : √(k : ℝ) * B_g ≤
      (2 * √2 * C_gram / √(α' * (1 - α'))) * (lam * √(k : ℝ) * Real.log (p : ℝ)) :=
    (by dsimp [B_g]; ring : √(k : ℝ) * B_g = (C_gram / √(α' * (1 - α'))) * √(k : ℝ) *
      (√(Real.log (p : ℝ)) * ‖θ‖ * 1)).trans_le ((by gcongr : _ ≤ (C_gram / √(α' * (1 - α'))) *
        √(k : ℝ) * ((√2 * Real.log (p : ℝ)) * 1 * (2 * lam))).trans_eq (by ring))
  have hsum_le : ∑ j ∈ (l0Support θ)ᶜ, |vHat j| ≤ C_ang * (lam * √(k : ℝ) / ‖θ‖) :=
    (norm_restrictVec_compl_le_sinAngle hv hθ).2.trans
      ((mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hpn.le : (p : ℝ) ≤ (n : ℝ))) hsin
        (by rw [sinAngle_def]; positivity) (Real.sqrt_nonneg _)).trans_eq (by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hθ_pos.ne']; ring))
  have hE_off : (∑ j ∈ (l0Support θ)ᶜ, |vHat j|) * B_g ≤
      (√2 * C_ang * C_gram / √(α' * (1 - α'))) * (lam * √(k : ℝ) * Real.log (p : ℝ)) :=
    ((mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans_eq (by
      dsimp [B_g]; field_simp [hθ_pos.ne'])).trans ((by gcongr :
        (C_ang * C_gram / √(α' * (1 - α'))) * (lam * √(k : ℝ) * √(Real.log (p : ℝ))) ≤
        (C_ang * C_gram / √(α' * (1 - α'))) * (lam * √(k : ℝ) * (√2 * Real.log (p : ℝ)))).trans_eq
      (by ring))
  have hE_noise : B_n ≤ (48 * √2 / √(α' * (1 - α'))) * (lam * √(k : ℝ) * Real.log (p : ℝ)) :=
    (by dsimp [B_n]; ring : B_n = (24 / √(α' * (1 - α'))) *
      (√(Real.log (p : ℝ)) * 1 * 1)).trans_le ((by gcongr : _ ≤ (24 / √(α' * (1 - α'))) *
        ((√2 * Real.log (p : ℝ)) * √(k : ℝ) * (2 * lam))).trans_eq (by ring))
  exact (sampleSplit_burnIn_inner_bound_of_gram_noise hpos hv hθk (by positivity)
    hgram hnoise t ht).trans ((add_le_add (add_le_add hE_sig hE_off) hE_noise).trans_eq (by ring))

private theorem sampleSplit_den_ge {n p z : ℕ} {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀)
    (hn_pos : 0 < (n : ℝ)) (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ))
    (hz_lo : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz_hi : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ))
    {θ : EuclideanSpace ℝ (Fin p)} : η₀ * τ₀ * √(n : ℝ) * ‖θ‖ ≤ (((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
      min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) * √(n : ℝ) * ‖θ‖ :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hη
    (le_min ((le_div_iff₀ hn_pos).mpr hz_lo) ((le_div_iff₀ hn_pos).mpr (by linarith)))
    hτ₀.le (hη₀.le.trans hη)) (Real.sqrt_nonneg _)) (norm_nonneg _)

private theorem sampleSplit_triv_measureReal_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n z : ℕ} {T : ℝ} (hT : 1 ≤ T) (hzn_lt : z < n)
    (est : Ω → ℕ) (hest : ∀ ω, est ω ≤ n - 1) :
    μ.real {ω | T < |(est ω : ℝ) - (z : ℝ)| / (n : ℝ)} = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [show {ω | T < |(est ω : ℝ) - (z : ℝ)| / (n : ℝ)} = ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have h1 : (est ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hest ω).trans (Nat.sub_le n 1)
    have h2 : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hzn_lt.le
    exact ((div_le_one hn_pos).mpr (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (est ω)],
      by linarith [Nat.cast_nonneg (α := ℝ) z]⟩)).trans hT, measureReal_empty]

private theorem exists_abs_ge_norm_div_sqrt_card {p k : ℕ} {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ≠ 0) (hk1 : 1 ≤ k) (hθk : l0Norm θ ≤ k) :
    ∃ j₀ ∈ l0Support θ, ‖θ‖ / √(k : ℝ) ≤ |θ j₀| := by
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    Finset.exists_max_image (l0Support θ) (fun j ↦ |θ j|) (l0Support_nonempty_of_ne_zero hθ)
  refine ⟨j₀, hj₀_mem, (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hk1))).mpr
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), EuclideanSpace.norm_sq_eq]
  have hsum_eq : ∑ j : Fin p, ‖θ j‖ ^ 2 = ∑ j ∈ l0Support θ, (θ j) ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ (l0Support θ)) fun j _ hj ↦ by
      have h0 : θ j = 0 := by by_contra hne'; exact hj (mem_l0Support_iff.mpr hne')
      simp [h0]).symm.trans (Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [hsum_eq]
  calc ∑ j ∈ l0Support θ, (θ j) ^ 2 ≤ ∑ _j ∈ l0Support θ, |θ j₀| ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [← sq_abs (θ j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hj₀_max j hj) 2
    _ ≤ |θ j₀| ^ 2 * (k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa [l0Norm_def] using (Nat.cast_le (α := ℝ)).mpr hθk)
          (sq_nonneg _)

private theorem restrictVec_compl_eq_zero_of_entry_gt {n p z : ℕ} {α lam : ℝ}
    {X_aux : Matrix (Fin n) (Fin p) ℝ} {ε_aux : EuclideanSpace ℝ (Fin n)}
    {β₁ β₂ : EuclideanSpace ℝ (Fin p)} (hp1 : 1 ≤ p) (hlam : 0 < lam)
    (hQ : ∀ t ∈ burnInGrid n α, ∀ j : Fin p, ssAuxErr X_aux ε_aux z β₁ β₂ t j ≤ lam)
    {t₀ : ℕ} (ht₀ : t₀ ∈ burnInGrid n α) {j₀ : Fin p}
    (hgt : 3 * lam ≤ |singleChangeDiff β₁ β₂ j₀ * cusumFactor n p z t₀|) :
    restrictVec (l0Support (singleChangeDiff β₁ β₂))ᶜ
      (sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux, ε_aux)) = 0 := by
  let Q_aux := primedMatrix (canonicalSketch X_aux) X_aux
    (singleRegressionResponse X_aux z β₁ β₂ ε_aux) α
  let θ := singleChangeDiff β₁ β₂
  have hQ' : ∀ j : Fin p, ∀ t : burnInGrid n α, |Q_aux j t - θ j * cusumFactor n p z t.1| ≤ lam :=
    fun j t ↦ by dsimp [Q_aux, θ]; rw [primedMatrix_apply]; exact hQ t.1 t.2 j
  have htri : 2 * lam ≤ |Q_aux j₀ ⟨t₀, ht₀⟩| := by
    have h2 := abs_sub_abs_le_abs_sub (θ j₀ * cusumFactor n p z t₀) (Q_aux j₀ ⟨t₀, ht₀⟩)
    rw [abs_sub_comm] at h2; linarith [hQ' j₀ ⟨t₀, ht₀⟩]
  have hM_ne : softThresholdMatrix lam Q_aux ≠ 0 := fun h0 ↦ by
    have hzero : softThresholdMatrix lam Q_aux j₀ ⟨t₀, ht₀⟩ = 0 := by rw [h0]; rfl
    rw [softThresholdMatrix_apply, Real.softThreshold_eq_zero_iff hlam.le] at hzero; linarith
  have hsub := l0Support_subset_of_isLeadingLeftSingularVec_softThresholdMatrix hQ' hM_ne
    (isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec hp1 _)
  change restrictVec (l0Support θ)ᶜ
    (canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q_aux)) = 0
  ext j; simp only [restrictVec_apply, PiLp.zero_apply]; split_ifs with hj
  · by_contra hne; exact Finset.mem_compl.mp hj (hsub (mem_l0Support_iff.mpr hne))
  · rfl

private theorem abs_inner_cusum_ge_of_sinAngle_half {n p z : ℕ} {τ₀ η₀ E : ℝ} (hτ₀ : 0 < τ₀)
    (hη₀ : 0 < η₀) (hγ : 4 * η₀ * τ₀ * √(n : ℝ) ≤ cusumFactor n p z z)
    {θ vHat u : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0) (hv : ‖vHat‖ = 1)
    (hsin : sinAngle vHat θ ≤ 1 / 2) (hinner : |⟪vHat, u - cusumFactor n p z z • θ⟫_ℝ| ≤ E) :
    2 * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ - E ≤ |⟪vHat, u⟫_ℝ| := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let v₀ : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
  let w := if 0 ≤ ⟪vHat, θ⟫_ℝ then vHat else -vHat
  have hw_unit : ‖w‖ = 1 := by dsimp [w]; split_ifs <;> simp [hv]
  have hw_nn : 0 ≤ ⟪w, θ⟫_ℝ := by
    dsimp [w]; split_ifs with h; exacts [h, by rw [inner_neg_left]; linarith only [h]]
  have hw_sin : sinAngle w θ = sinAngle vHat θ := by
    dsimp [w]; split_ifs
    · rfl
    · rw [sinAngle_def, sinAngle_def, inner_neg_left, norm_neg, neg_div, neg_sq]
  have hw_abs (x : EuclideanSpace ℝ (Fin p)) : |⟪w, x⟫_ℝ| = |⟪vHat, x⟫_ℝ| := by
    dsimp [w]; split_ifs <;> simp [inner_neg_left]
  have hcos_ge : (1 / 2 : ℝ) * ‖θ‖ ≤ ⟪w, θ⟫_ℝ := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
      ((norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg hw_unit hθ hw_nn).trans
        (by rw [hw_sin]; linarith only [hsin] : 2 * sinAngle w θ ≤ 1))
    rw [norm_sub_sq_real, hw_unit, hv₀, real_inner_smul_right] at hsq
    exact (le_div_iff₀ hθ_pos).mp (by
      rw [show ⟪w, θ⟫_ℝ / ‖θ‖ = ‖θ‖⁻¹ * ⟪w, θ⟫_ℝ by ring]; dsimp [v₀] at *; linarith only [hsq])
  have hprod : 2 * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ ≤ cusumFactor n p z z * ⟪w, θ⟫_ℝ :=
    (by ring : 2 * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ =
      (4 * η₀ * τ₀ * √(n : ℝ)) * ((1 / 2 : ℝ) * ‖θ‖)).trans_le (mul_le_mul hγ hcos_ge
        (by positivity) ((by positivity : 0 ≤ 4 * η₀ * τ₀ * √(n : ℝ)).trans hγ))
  have hz_err : |⟪w, u - cusumFactor n p z z • θ⟫_ℝ| ≤ E := by rw [hw_abs]; exact hinner
  rw [inner_sub_right, real_inner_smul_right] at hz_err; rw [← hw_abs]
  linarith only [hprod, (abs_le.mp hz_err).1, le_abs_self ⟪w, u⟫_ℝ]

private theorem sampleSplit_fullGrid_compl_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p z : ℕ} {τ₀ η₀ α α₀ lam C_ent C_gram C_off_g c₁ c₂ c₃ E T : ℝ}
    {β₁ β₂ : EuclideanSpace ℝ (Fin p)} {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) (hα₀0 : 0 < α₀)
    (hα₀_half : α₀ < 1 / 2) (hp2 : 2 ≤ p) (hpn : p < n) (hz1 : 1 ≤ z) (hzn_lt : z < n)
    (hz_grid0 : z ∈ burnInGrid n α₀) (hlog_an0 : Real.log (p : ℝ) ≤ α₀ * (n : ℝ))
    (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ)) (hz_lo : τ₀ * (n : ℝ) ≤ (z : ℝ))
    (hz_hi : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ)) (hC_off_g : 0 < C_off_g)
    (hα₀_sq : α₀ ≤ (η₀ * τ₀ / (4 * C_off_g)) ^ 2) (hθ : singleChangeDiff β₁ β₂ ≠ 0)
    (hlam : (C_ent / √(α * (1 - α))) * max 1 ‖singleChangeDiff β₁ β₂‖ * Real.log (p : ℝ) ≤ lam)
    (hE_nn : 0 ≤ E) (hE_le : E ≤ (1 / 2 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)
    (hE_rate : 2 * E / (η₀ * τ₀ * √(n : ℝ) * ‖singleChangeDiff β₁ β₂‖) ≤ T)
    (hlog_dom : C_off_g * Real.log (p : ℝ) * ‖singleChangeDiff β₁ β₂‖ + 96 * Real.log (p : ℝ) <
      (5 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ) (hind : IndepFun X ε μ)
    (hX_aux : HasLaw X_aux (stdGaussianMatrix n p) μ)
    (hε_aux : HasLaw ε_aux (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hind_copy : IndepFun (fun ω ↦ (X_aux ω, ε_aux ω)) (fun ω ↦ (X ω, ε ω)) μ)
    (hent : μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
      (C_ent / √(α * (1 - α))) * max 1 ‖singleChangeDiff β₁ β₂‖ * Real.log (p : ℝ) <
        ssAuxErr (X_aux ω) (ε_aux ω) z β₁ β₂ t j} ≤ 10 * Real.exp (-c₁ * (p : ℝ)) +
      40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ))
    (hgram : μ.real {ω | ∃ t ∈ burnInGrid n α₀, ∃ j : Fin p,
      (C_gram / √(α₀ * (1 - α₀))) * √(Real.log (p : ℝ)) * ‖singleChangeDiff β₁ β₂‖ <
        ssGramErr (X ω) z (singleChangeDiff β₁ β₂) t j} ≤
      10 * Real.exp (-c₂ * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ))
    (hoff_g : ∀ {vHat : Ω → EuclideanSpace ℝ (Fin p)} {v₀ : EuclideanSpace ℝ (Fin p)},
      AEMeasurable vHat μ → (∀ ω, ‖vHat ω‖ = 1) → ‖v₀‖ = 1 → IndepFun vHat X μ →
      μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1) \ burnInGrid n α₀,
        C_off_g * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) < ssOffGram (X ω) z (vHat ω) v₀ t} ≤
        6 * (n : ℝ) * Real.exp (-c₃ * (p : ℝ)) + 2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ))
    (hGood : ∀ ω, ((X ω)ᵀ * X ω).PosDef →
      (∀ t ∈ burnInGrid n α, ∀ j : Fin p, ssAuxErr (X_aux ω) (ε_aux ω) z β₁ β₂ t j ≤ lam) →
      (∀ t ∈ burnInGrid n α₀, ∀ j : Fin p, ssGramErr (X ω) z (singleChangeDiff β₁ β₂) t j ≤
        (C_gram / √(α₀ * (1 - α₀))) * √(Real.log (p : ℝ)) * ‖singleChangeDiff β₁ β₂‖) →
      (∀ t ∈ burnInGrid n α₀,
        ssNoiseErr (X ω) (ε ω) (sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω)) t ≤
          (24 / √(α₀ * (1 - α₀))) * √(Real.log (p : ℝ))) →
      sinAngle (sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω))
          (singleChangeDiff β₁ β₂) ≤ 1 / 2 ∧
        ∀ t ∈ burnInGrid n α₀, ssInnerErr (X ω) (ε ω) z β₁ β₂
          (sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω)) t ≤ E) :
    μ.real {ω | T < |(sampleSplitEstimator (X ω) (X_aux ω)
        (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
        (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
      (z : ℝ)| / (n : ℝ)} ≤
      20 * Real.exp (-(min c₁ (min c₂ c₃)) * (p : ℝ)) +
        6 * (n : ℝ) * Real.exp (-(min c₁ (min c₂ c₃)) * (p : ℝ)) +
        80 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 11 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  let θ := singleChangeDiff β₁ β₂; let c_exp := min c₁ (min c₂ c₃)
  let vHat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω)
  obtain ⟨hv_aem, hv_unit, hind_vp, hind_vX⟩ :=
    sampleSplitVHat_props (by omega : 1 ≤ p) β₁ β₂ lam α hX_aux hε_aux hind_copy
  let v₀ : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hNull : μ.real {ω | ¬ ((X ω)ᵀ * X ω).PosDef} = 0 := by
    simp [Measure.real, ae_iff.mp (ae_posDef_gram_stdGaussianMatrix hpn.le hX)]
  have hNoise :=
    measureReal_sampleSplit_sketchedNoise_ge_le hp2 hpn hX hε hind hv_aem hv_unit hind_vp
  have hexp (c : ℝ) (hc : c_exp ≤ c) : Real.exp (-c * (p : ℝ)) ≤ Real.exp (-c_exp * (p : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hp_pos.le)
  have hBadOff : μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1) \ burnInGrid n α₀,
      C_off_g * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) < ssOffGram (X ω) z (vHat ω) v₀ t} ≤
      6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) + 2 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
    linarith only [hoff_g hv_aem hv_unit hv₀ hind_vX,
      mul_le_mul_of_nonneg_left (rpow_neg_five_le_neg_four hp2) (by positivity : 0 ≤ 2 * (n : ℝ)),
      mul_le_mul_of_nonneg_left (hexp c₃ ((min_le_right _ _).trans (min_le_right _ _)))
        (by positivity : 0 ≤ 6 * (n : ℝ))]
  have hγ := cusumFactor_at_changepoint_ge hτ₀ hη₀ hz1 hzn_lt hη hz_lo hz_hi
  have hterm1 : C_off_g * √α₀ * √(n : ℝ) * ‖θ‖ ≤ (1 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ := by
    have h1 := Real.sqrt_le_sqrt hα₀_sq; rw [Real.sqrt_sq (by positivity)] at h1
    exact (by ring : C_off_g * √α₀ * √(n : ℝ) * ‖θ‖ = (C_off_g * √α₀) * (√(n : ℝ) * ‖θ‖)).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_off_g.le)
        (by positivity)).trans_eq (by field_simp [hC_off_g.ne']))
  have hsum := measureReal_le_sum6
    (E := {ω | T < |(sampleSplitEstimator (X ω) (X_aux ω)
      (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
      (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) - (z : ℝ)| / (n : ℝ)})
    (fun ω hω ↦ by
      by_cases hpos : ((X ω)ᵀ * X ω).PosDef
      · refine Or.inr ?_; by_contra hnot
        simp only [Set.mem_ofPred_eq, not_or] at hnot; push Not at hnot
        obtain ⟨h1, h2, h3, h4, h5⟩ := hnot
        obtain ⟨hsin_half, hinner⟩ := hGood ω hpos (fun t ht j ↦ (h1 t ht j).trans hlam) h2 h3
        let A := canonicalSketch (X ω); let W := sketchedDesign A (X ω)
        let Y := singleRegressionResponse (X ω) z β₁ β₂ (ε ω)
        have hfz_ge := abs_inner_cusum_ge_of_sinAngle_half hτ₀ hη₀ hγ hθ (hv_unit ω)
          hsin_half (hinner z hz_grid0)
        have hoff : ∀ t ∈ Finset.Icc 1 (n - 1) \ burnInGrid n α₀,
            |⟪vHat ω, primedStat n (W t) (sketchedResponse A Y) t⟫_ℝ| <
              |⟪vHat ω, primedStat n (W z) (sketchedResponse A Y) z⟫_ℝ| := fun t ht ↦ by
          let s : ℝ := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
          have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
          have hid : ⟪vHat ω, primedStat n (W t) (sketchedResponse A Y) t⟫_ℝ =
              ‖θ‖ * (s * ⟪vHat ω, ((W t)ᵀ * W z).toEuclideanLin v₀⟫_ℝ) +
              s * ⟪vHat ω, (W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin (ε ω))⟫_ℝ := by
            rw [primedStat_singleRegressionResponse_eq hpos z β₁ β₂ (ε ω) t, inner_add_right,
              real_inner_smul_right, real_inner_smul_right,
              show singleChangeDiff β₁ β₂ = ‖θ‖ • v₀ from by
                dsimp [v₀]; rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul],
              map_smul, real_inner_smul_right]; ring
          have h1' : |‖θ‖ * (s * ⟪vHat ω, ((W t)ᵀ * W z).toEuclideanLin v₀⟫_ℝ)| ≤
              C_off_g * √α₀ * √(n : ℝ) * ‖θ‖ + C_off_g * Real.log (p : ℝ) * ‖θ‖ := by
            rw [abs_mul, abs_of_pos hθ_pos, abs_mul, abs_of_nonneg hs_nn]
            exact (mul_le_mul_of_nonneg_left (h5 t ht) hθ_pos.le).trans_eq (by ring)
          have h2' : |s * ⟪vHat ω, (W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin (ε ω))⟫_ℝ| ≤
              96 * Real.log (p : ℝ) := by
            rw [abs_mul, abs_of_nonneg hs_nn]; exact h4 t (Finset.mem_sdiff.mp ht).1
          linarith only [hfz_ge, hterm1, hlog_dom, hE_le, h1', h2',
            (hid ▸ abs_add_le _ _ : |⟪vHat ω, primedStat n (W t) (sketchedResponse A Y) t⟫_ℝ| ≤ _)]
        have hpeak := abs_argmaxFinset_sub_le_of_subset_cusum_perturbation
          (fun t ht ↦ Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1) hz_grid0
          Subset.rfl hpn hθ (hv_unit ω) hsin_half hinner hoff
        have hdet : |(sampleSplitEstimator (X ω) (X_aux ω) Y
            (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
            (z : ℝ)| / (n : ℝ) ≤ 2 * E / (η₀ * τ₀ * √(n : ℝ) * ‖θ‖) := by
          rw [sampleSplitEstimator_def]; simp only [hpn, (by omega : 1 < n), and_self, ↓reduceIte]
          exact hpeak.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (sampleSplit_den_ge hτ₀ hη₀ hn_pos hη hz_lo hz_hi))
        exact absurd (show T < _ from hω) (not_lt.mpr (hdet.trans hE_rate))
      · exact Or.inl hpos)
    hNull.le hent hgram
    ((hNoise.1 hα₀0 hα₀_half hlog_an0).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_five_le_neg_four hp2) (by positivity)))
    (hNoise.2.trans (mul_le_mul_of_nonneg_left (rpow_neg_five_le_neg_four hp2) (by positivity)))
    hBadOff
  linarith only [hsum, hexp c₁ (min_le_left _ _),
    hexp c₂ ((min_le_right _ _).trans (min_le_left _ _)), show (0 : ℝ) ≤ 10 from by norm_num]

/-! ### 4. Burn-In Sample-Split Localization Rate (`sampleSplitBurnInEstimator`) -/

/-- Finite-sample localization bound `λ √k log p / (√n ‖θ‖₂)` for `sampleSplitBurnInEstimator`
(`cpreg.tex:476-482, 533, 1090-1136`), requiring no `k ≤ p / 2` hypothesis. -/
theorem exists_measureReal_sampleSplitBurnInEstimator_sub_gt_le {τ₀ η₀ α : ℝ} (hτ₀ : 0 < τ₀)
    (hη₀ : 0 < η₀) (hα0 : 0 < α) (hα_half : α < 1 / 2) (hα_le : α ≤ τ₀) :
    ∃ c_lam > 0, ∃ C_rate > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ} {lam : ℝ},
        2 ≤ p → p < n → Real.log (p : ℝ) ≤ α * (n : ℝ) → 8 / (1 - 2 * α) ≤ (n : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) → τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p)}, singleChangeDiff β₁ β₂ ≠ 0 →
        l0Norm (singleChangeDiff β₁ β₂) ≤ k → ‖singleChangeDiff β₁ β₂‖ ≤ 1 →
        c_lam * Real.log (p : ℝ) ≤ lam →
        ∀ {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)},
          HasLaw X (stdGaussianMatrix n p) μ →
          HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ → IndepFun X ε μ →
          HasLaw X_aux (stdGaussianMatrix n p) μ →
          HasLaw ε_aux (stdGaussian (EuclideanSpace ℝ (Fin n))) μ → IndepFun X_aux ε_aux μ →
          IndepFun (fun ω ↦ (X_aux ω, ε_aux ω)) (fun ω ↦ (X ω, ε ω)) μ →
          μ.real {ω |
            C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)) <
              |(sampleSplitBurnInEstimator (X ω) (X_aux ω)
                  (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
                  (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
                (z : ℝ)| / (n : ℝ)} ≤
            20 * Real.exp (-c_exp * (p : ℝ)) + 80 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
              8 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_ent, _, c_exp₁, hc_exp₁, hent⟩ := exists_burnInGrid_entrywise_error_bound hτ₀ hη₀
  obtain ⟨C_gram, hC_gram, c_exp₂, hc_exp₂, hgram⟩ :=
    exists_burnInGrid_gram_entrywise_error_bound hτ₀ hη₀
  let c_exp := min c_exp₁ c_exp₂
  have : 0 < α * (1 - α) := mul_pos hα0 (by linarith); have : 0 < 1 - 2 * α := by linarith
  let c_lam := max 1 (C_ent / √(α * (1 - α))); let C_ang := 4 / (η₀ * τ₀ * √(1 - 2 * α))
  let C_E := (2 * √2 * C_gram + √2 * C_ang * C_gram + 48 * √2) / √(α * (1 - α))
  let C_rate := max (4 * C_ang) (2 * C_E / (η₀ * τ₀))
  have hC_ang_pos : 0 < C_ang := by dsimp [C_ang]; positivity
  have : 0 < C_E := by dsimp [C_E]; positivity
  refine ⟨c_lam, by positivity, C_rate, by positivity, c_exp, lt_min hc_exp₁ hc_exp₂, ?_⟩
  intro Ω _ μ n p z k lam hp2 hpn hlog_an hn8 hη hz_lo hz_hi β₁ β₂ hθ hθk hθ1 hlam
    X X_aux ε ε_aux hX hε hind hX_aux hε_aux _hind_aux hind_copy
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let θ := singleChangeDiff β₁ β₂; have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hk1 : 1 ≤ k := (Finset.one_le_card.mpr (l0Support_nonempty_of_ne_zero hθ)).trans
    (by simpa [l0Norm_def] using hθk)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨h1_le_2lam, hlam_pos, hlam_ent⟩ := lam_ent_props (c_lam := c_lam) rfl hp2 hθ1 hlam
  obtain ⟨_, hzn_lt, hz_grid⟩ := mem_burnInGrid_of_alpha_le hα0 hα_le hp2 hlog_an hz_lo hz_hi
  have hgrid_ne : (burnInGrid n α).Nonempty := ⟨z, hz_grid⟩
  let vHat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω)
  obtain ⟨hv_aem, hv_unit, hind_vp, _⟩ :=
    sampleSplitVHat_props (by omega : 1 ≤ p) β₁ β₂ lam α hX_aux hε_aux hind_copy
  by_cases htriv : 1 ≤ C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖))
  · rw [sampleSplit_triv_measureReal_eq_zero htriv hzn_lt _ fun ω ↦ by
      rw [sampleSplitBurnInEstimator_def]; simp only [hpn, hgrid_ne, and_self, ↓reduceIte]
      exact (mem_burnInGrid_iff.mp (argmaxFinset_mem_and_ge hgrid_ne _).1).1.2]; positivity
  · have hNull : μ.real {ω | ¬ ((X ω)ᵀ * X ω).PosDef} = 0 := by
      simp [Measure.real, ae_iff.mp (ae_posDef_gram_stdGaussianMatrix hpn.le hX)]
    have hexp (c : ℝ) (hc : c_exp ≤ c) : Real.exp (-c * (p : ℝ)) ≤ Real.exp (-c_exp * (p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hp_pos.le)
    have hBadN := ((measureReal_sampleSplit_sketchedNoise_ge_le hp2 hpn hX hε hind hv_aem hv_unit
      hind_vp).1 hα0 hα_half hlog_an).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_five_le_neg_four hp2) (by positivity))
    have hsum := measureReal_le_sum6 (S4 := ∅) (S5 := ∅) (b4 := 0) (b5 := 0)
      (E := {ω | C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖)) <
        |(sampleSplitBurnInEstimator (X ω) (X_aux ω) (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
            (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
          (z : ℝ)| / (n : ℝ)})
      (fun ω hω ↦ by
        by_cases hpos : ((X ω)ᵀ * X ω).PosDef
        · refine Or.inr ?_; by_contra hnot
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false, not_or] at hnot
          push Not at hnot; obtain ⟨h1, h2, h3⟩ := hnot
          have hsin := sinAngle_sampleSplitVHat_le hα0 hα_half hτ₀ hη₀ hlam_pos.le hn8 hη
            hz_lo hz_hi hθ hθk fun t ht j ↦ (h1 t ht j).trans hlam_ent
          have hpeak := abs_argmaxFinset_sub_le_of_cusum_perturbation hz_grid
            (fun t ht ↦ Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1) hpn hθ (hv_unit ω)
            (sinAngle_le_half_of_rate hp2 hC_ang_pos.le (by positivity) (le_max_left _ _) hsin
              (by rw [div_mul_eq_mul_div]; exact lt_of_not_ge htriv))
            (sampleSplit_burnIn_E_bound hpos hα0 hα_half hp2 hpn hk1 hθ hθk hθ1 h1_le_2lam
              hC_gram.le hC_ang_pos.le (hv_unit ω) hsin h2 h3)
          refine absurd (show C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖)) <
            |(sampleSplitBurnInEstimator (X ω) (X_aux ω)
                (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
                (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
              (z : ℝ)| / (n : ℝ) from hω) (not_lt.mpr ?_)
          rw [sampleSplitBurnInEstimator_def]; simp only [hpn, hgrid_ne, and_self, ↓reduceIte]
          refine hpeak.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
            (sampleSplit_den_ge hτ₀ hη₀ hn_pos hη hz_lo hz_hi)).trans ?_)
          exact (by dsimp [C_E]; ring : 2 * (C_E * (lam * √(k : ℝ) * Real.log (p : ℝ))) /
              (η₀ * τ₀ * √(n : ℝ) * ‖θ‖) = (2 * C_E / (η₀ * τ₀)) *
              (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖))).trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · exact Or.inl hpos)
      hNull.le (hent hα0 hα_half hp2 hpn hlog_an hη hz_lo hz_hi β₁ β₂ hX_aux hε_aux _hind_aux)
      (hgram hα0 hα_half hp2 hpn hη hz_lo hz_hi θ hX) hBadN (by simp) (by simp)
    linarith only [hsum, hexp c_exp₁ (min_le_left _ _), hexp c_exp₂ (min_le_right _ _),
      show 0 ≤ (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) by positivity]

/-- Almost-sure localization rate `λ √k log p / (√n ‖θ‖₂)` for `sampleSplitBurnInEstimator`
(`cpreg.tex:476-482`). -/
theorem thm_localisationRate3_burnIn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n z : ℕ → ℕ} {τ η α : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (ε : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
      ∀ (X_aux : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X_aux p) μ) →
      ∀ (ε_aux : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε_aux p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X_aux p) (ε_aux p) μ) →
        (∀ᶠ p in atTop, IndepFun (fun ω ↦ (X_aux p ω, ε_aux p ω)) (fun ω ↦ (X p ω, ε p ω)) μ) →
      ∀ (k : ℕ → ℕ) (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)) (lam : ℕ → ℝ),
        (∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) ≠ 0) →
        (∀ᶠ p in atTop, ‖singleChangeDiff (β₁ p) (β₂ p)‖ ≤ 1) →
        (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) →
        (∀ᶠ (p : ℕ) in atTop, c * Real.log (p : ℝ) < lam p) →
        ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
          |(sampleSplitBurnInEstimator (X p ω) (X_aux p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω))
              (singleRegressionResponse (X_aux p ω) (z p) (β₁ p) (β₂ p) (ε_aux p ω))
              (lam p) α : ℝ) - (z p : ℝ)| / (n p : ℝ) ≤
            C * (lam p * √(k p : ℝ) * Real.log (p : ℝ) /
              (√(n p : ℝ) * ‖singleChangeDiff (β₁ p) (β₂ p)‖)) := by
  obtain ⟨hτ₀_pos, hα_τ₀, hη₀_pos, hα_half, hev_reg⟩ :=
    regime_eventually_bounds_two_grid hreg hα0 hα_lt hα0 le_rfl
  obtain ⟨c_lam, hc_lam, C_rate, hC_rate, c_exp, hc_exp, hloc⟩ :=
    exists_measureReal_sampleSplitBurnInEstimator_sub_gt_le hτ₀_pos hη₀_pos hα0 hα_half hα_τ₀.le
  refine ⟨c_lam, C_rate, hc_lam, hC_rate, fun X hX ε hε hind X_aux hX_aux ε_aux hε_aux
      hind_aux hind_copy k β₁ β₂ lam hθ hθ1 hθk hlam ↦
    (ae_eventually_not_of_sampleSplit_tail_bound (isSingleChangepointRegime_iff.mp hreg).2.2.2.1
      hc_exp (hev_reg.mono fun _ hr ↦ ⟨hr.1, hr.2.1⟩) (by
        filter_upwards [hev_reg, hθ, hθ1, hθk, hlam, hX, hε, hind, hX_aux, hε_aux, hind_aux,
          hind_copy] with p ⟨hp2, _, hpn, hlog_an, _, hn8, _, hη, hz_lo, hz_hi⟩
          hθp hθ1p hθkp hlamp hXp hεp hindp hXap hεap hindap hcopyp
        linarith only [hloc hp2 hpn hlog_an hn8 hη hz_lo hz_hi hθp hθkp hθ1p hlamp.le
          (isGaussianDesign_iff.mp hXp) hεp hindp (isGaussianDesign_iff.mp hXap) hεap hindap hcopyp,
          show 0 ≤ 6 * (n p : ℝ) * Real.exp (-c_exp * (p : ℝ)) by positivity,
          show 0 ≤ 5 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ) by positivity])).mono
      fun _ hω ↦ hω.mono fun _ ↦ not_lt.mp⟩

/-! ### 5. Full-Grid Sample-Split Theorems (`Thm:LocalisationRate3` and Sharp Support Bound) -/

/-- Finite-sample localization bound `λ √k log p / (√n ‖θ‖₂)` for the full-grid sample-split
estimator `sampleSplitEstimator` (`\label{Thm:LocalisationRate3}`, `cpreg.tex:476-482, 1090-1136`),
requiring no `k ≤ p / 2` hypothesis. -/
theorem exists_measureReal_sampleSplitEstimator_sub_gt_le {τ₀ η₀ α : ℝ} (hτ₀ : 0 < τ₀)
    (hη₀ : 0 < η₀) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    ∃ α₀ > 0, α₀ ≤ α ∧ ∃ c_lam > 0, ∃ C_rate > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ} {lam : ℝ},
        2 ≤ p → p < n → Real.log (p : ℝ) ≤ α₀ * (n : ℝ) → 8 / (1 - 2 * α) ≤ (n : ℝ) →
        8 / (1 - 2 * α₀) ≤ (n : ℝ) → η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p)}, singleChangeDiff β₁ β₂ ≠ 0 →
          l0Norm (singleChangeDiff β₁ β₂) ≤ k → ‖singleChangeDiff β₁ β₂‖ ≤ 1 →
          c_lam * Real.log (p : ℝ) ≤ lam →
          ∀ {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)},
            HasLaw X (stdGaussianMatrix n p) μ →
            HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ → IndepFun X ε μ →
            HasLaw X_aux (stdGaussianMatrix n p) μ →
            HasLaw ε_aux (stdGaussian (EuclideanSpace ℝ (Fin n))) μ → IndepFun X_aux ε_aux μ →
            IndepFun (fun ω ↦ (X_aux ω, ε_aux ω)) (fun ω ↦ (X ω, ε ω)) μ →
            μ.real {ω |
              C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)) <
                |(sampleSplitEstimator (X ω) (X_aux ω)
                    (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
                    (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
                  (z : ℝ)| / (n : ℝ)} ≤
              20 * Real.exp (-c_exp * (p : ℝ)) + 6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
                80 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 13 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_ent, _, c_exp₁, hc_exp₁, hent⟩ := exists_burnInGrid_entrywise_error_bound hτ₀ hη₀
  obtain ⟨C_gram, hC_gram, c_exp₂, hc_exp₂, hgram⟩ :=
    exists_burnInGrid_gram_entrywise_error_bound hτ₀ hη₀
  obtain ⟨C_off_g, hC_off_g, c_exp₃, hc_exp₃, hoff_g⟩ :=
    exists_offBurnInGrid_sampleSplit_gram_bound hτ₀ hη₀
  let α₀ := min α (min (τ₀ / 2) (min (η₀ / 4) (min (1 / 4) ((η₀ * τ₀ / (4 * C_off_g)) ^ 2))))
  obtain ⟨hα₀0, hα₀_le_α, hα₀_half, hα₀_τ₀, hα₀_off, hα₀_sq⟩ :=
    splitAlpha0_props hα0 hτ₀ hη₀ hC_off_g
  have : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have : 0 < α₀ * (1 - α₀) := mul_pos hα₀0 (by linarith); have : 0 < 1 - 2 * α := by linarith
  let c_lam : ℝ := max 1 (C_ent / √(α * (1 - α))); let C_ang : ℝ := 4 / (η₀ * τ₀ * √(1 - 2 * α))
  let C_E : ℝ := (2 * √2 * C_gram + √2 * C_ang * C_gram + 48 * √2) / √(α₀ * (1 - α₀))
  let C_rate : ℝ := max (4 * C_ang) (max (4 * C_E / (η₀ * τ₀)) (8 * (C_off_g + 96) / (η₀ * τ₀)))
  have hC_ang_pos : 0 < C_ang := by dsimp [C_ang]; positivity
  have : 0 < C_E := by dsimp [C_E]; positivity
  refine ⟨α₀, hα₀0, hα₀_le_α, c_lam, by positivity, C_rate, by positivity,
    min c_exp₁ (min c_exp₂ c_exp₃), lt_min hc_exp₁ (lt_min hc_exp₂ hc_exp₃), ?_⟩
  intro Ω _ μ n p z k lam hp2 hpn hlog_an0 hn8 _ hη hz_lo hz_hi β₁ β₂ hθ hθk hθ1 hlam
    X X_aux ε ε_aux hX hε hind hX_aux hε_aux _hind_aux hind_copy
  let θ := singleChangeDiff β₁ β₂; have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hk1 : 1 ≤ k := (Finset.one_le_card.mpr (l0Support_nonempty_of_ne_zero hθ)).trans
    (by simpa [l0Norm_def] using hθk)
  have hk_ge1 : (1 : ℝ) ≤ √(k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_an : Real.log (p : ℝ) ≤ α * (n : ℝ) :=
    hlog_an0.trans (mul_le_mul_of_nonneg_right hα₀_le_α hn_pos.le)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  obtain ⟨h1_le_2lam, hlam_pos, hlam_ent⟩ := lam_ent_props (c_lam := c_lam) rfl hp2 hθ1 hlam
  obtain ⟨hz1, hzn_lt, hz_grid0⟩ := mem_burnInGrid_of_alpha_le hα₀0 hα₀_τ₀ hp2 hlog_an0 hz_lo hz_hi
  by_cases htriv : 1 ≤ C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖))
  · rw [sampleSplit_triv_measureReal_eq_zero htriv hzn_lt _ fun ω ↦ by
      rw [sampleSplitEstimator_def]; simp only [hpn, (by omega : 1 < n), and_self, ↓reduceIte]
      exact (Finset.mem_Icc.mp (argmaxFinset_mem_and_ge ⟨z, Finset.mem_Icc.mpr ⟨hz1, by omega⟩⟩
        _).1).2]; positivity
  · have hcase : C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖)) < 1 :=
      lt_of_not_ge htriv
    let E : ℝ := C_E * (lam * √(k : ℝ) * Real.log (p : ℝ))
    have hC_lt {K : ℝ} (hK : K ≤ C_rate) :
        K * (lam * √(k : ℝ) * Real.log (p : ℝ)) < √(n : ℝ) * ‖θ‖ :=
      (div_lt_one (by positivity)).mp (by
        rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans_lt hcase)
    have hE_lt : E < (1 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ :=
      (by dsimp [E]; field_simp [hη₀.ne', hτ₀.ne'] : E = (η₀ * τ₀ / 4) * ((4 * C_E / (η₀ * τ₀)) *
        (lam * √(k : ℝ) * Real.log (p : ℝ)))).trans_lt ((mul_lt_mul_of_pos_left
          (hC_lt ((le_max_left _ _).trans (le_max_right _ _))) (by positivity)).trans_eq (by ring))
    have hlog_dom : C_off_g * Real.log (p : ℝ) * ‖θ‖ + 96 * Real.log (p : ℝ) <
        (5 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ := by
      have hlog_le : Real.log (p : ℝ) ≤ 2 * (lam * √(k : ℝ) * Real.log (p : ℝ)) :=
        (by ring : Real.log (p : ℝ) = 1 * Real.log (p : ℝ) * 1).trans_le ((by gcongr :
          1 * Real.log (p : ℝ) * 1 ≤ √(k : ℝ) * Real.log (p : ℝ) * (2 * lam)).trans_eq (by ring))
      have h1 := mul_lt_mul_of_pos_left (hC_lt ((le_max_right _ _).trans (le_max_right _ _)))
        (by positivity : 0 < η₀ * τ₀ / 4)
      have hid : (η₀ * τ₀ / 4) * ((8 * (C_off_g + 96) / (η₀ * τ₀)) *
          (lam * √(k : ℝ) * Real.log (p : ℝ))) = 2 * (C_off_g + 96) *
          (lam * √(k : ℝ) * Real.log (p : ℝ)) := by field_simp [hη₀.ne', hτ₀.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hθ1 (by positivity : 0 ≤ C_off_g * Real.log (p : ℝ)),
        mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ C_off_g + 96),
        show 0 < η₀ * τ₀ * √(n : ℝ) * ‖θ‖ by positivity]
    have hE_rate : 2 * E / (η₀ * τ₀ * √(n : ℝ) * ‖θ‖) ≤
        C_rate * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖)) :=
      (by dsimp [E]; ring : 2 * E / (η₀ * τ₀ * √(n : ℝ) * ‖θ‖) = (2 * C_E / (η₀ * τ₀)) *
          (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * ‖θ‖))).trans_le
        (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (by linarith)
          (by positivity)).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))
    refine (sampleSplit_fullGrid_compl_measureReal_le (μ := μ) hτ₀ hη₀ hα₀0 hα₀_half hp2 hpn hz1
      hzn_lt hz_grid0 hlog_an0 hη hz_lo hz_hi hC_off_g hα₀_sq hθ hlam_ent
      (by dsimp [E]; positivity) (by linarith [show 0 ≤ η₀ * τ₀ * √(n : ℝ) * ‖θ‖ by positivity])
      hE_rate hlog_dom hX hε hind hX_aux hε_aux hind_copy
      (hent hα0 hα_half hp2 hpn hlog_an hη hz_lo hz_hi β₁ β₂ hX_aux hε_aux _hind_aux)
      (hgram hα₀0 hα₀_half hp2 hpn hη hz_lo hz_hi θ hX)
      (fun h1 h2 h3 h4 ↦ hoff_g hα₀_off hp2 hpn hη hz_lo hz_hi h1 h2 h3 hX h4)
      fun ω hpos hQ_aux hgram_ω hnoise0_ω ↦ by
        have hsin := sinAngle_sampleSplitVHat_le hα0 hα_half hτ₀ hη₀ hlam_pos.le hn8 hη
          hz_lo hz_hi hθ hθk hQ_aux
        exact ⟨sinAngle_le_half_of_rate hp2 hC_ang_pos.le (by positivity) (le_max_left _ _)
            hsin (by rwa [div_mul_eq_mul_div]),
          sampleSplit_burnIn_E_bound hpos hα₀0 hα₀_half hp2 hpn hk1 hθ hθk hθ1 h1_le_2lam
            hC_gram.le hC_ang_pos.le (norm_sampleSplitVHatFn (by omega : 1 ≤ p) _ _ _ _ _)
            hsin hgram_ω hnoise0_ω⟩).trans (by
      linarith only [show 0 ≤ (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) by positivity])

/-- **Theorem 5 (`\label{Thm:LocalisationRate3}`, `cpreg.tex:476-482`)**: almost-sure localization
rate `λ √k log p / (√n ‖θ‖₂)` for full-grid `sampleSplitEstimator` under repaired strict
`0 < α < min τ (1 - τ)` (without `k ≤ p / 2`). -/
theorem thm_localisationRate3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n z : ℕ → ℕ} {τ η α : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (ε : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
      ∀ (X_aux : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X_aux p) μ) →
      ∀ (ε_aux : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε_aux p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X_aux p) (ε_aux p) μ) →
        (∀ᶠ p in atTop, IndepFun (fun ω ↦ (X_aux p ω, ε_aux p ω)) (fun ω ↦ (X p ω, ε p ω)) μ) →
      ∀ (k : ℕ → ℕ) (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)) (lam : ℕ → ℝ),
        (∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) ≠ 0) →
        (∀ᶠ p in atTop, ‖singleChangeDiff (β₁ p) (β₂ p)‖ ≤ 1) →
        (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) →
        (∀ᶠ (p : ℕ) in atTop, c * Real.log (p : ℝ) < lam p) →
        ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
          |(sampleSplitEstimator (X p ω) (X_aux p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω))
              (singleRegressionResponse (X_aux p ω) (z p) (β₁ p) (β₂ p) (ε_aux p ω))
              (lam p) α : ℝ) - (z p : ℝ)| / (n p : ℝ) ≤
            C * (lam p * √(k p : ℝ) * Real.log (p : ℝ) /
              (√(n p : ℝ) * ‖singleChangeDiff (β₁ p) (β₂ p)‖)) := by
  have hα_half : α < 1 / 2 := by
    rcases le_total τ (1 - τ) with h | h <;> linarith [min_le_left τ (1 - τ),
      min_le_right τ (1 - τ), (isSingleChangepointRegime_iff.mp hreg).1,
      (isSingleChangepointRegime_iff.mp hreg).2.1]
  obtain ⟨α₀, hα₀0, hα₀_le, c_lam, hc_lam, C_rate, hC_rate, c_exp, hc_exp, hloc⟩ :=
    exists_measureReal_sampleSplitEstimator_sub_gt_le (by linarith : 0 < (α + min τ (1 - τ)) / 2)
      (div_pos (isSingleChangepointRegime_iff.mp hreg).2.2.1 zero_lt_two) hα0 hα_half
  obtain ⟨_, _, _, _, hev_reg⟩ := regime_eventually_bounds_two_grid hreg hα0 hα_lt hα₀0 hα₀_le
  refine ⟨c_lam, C_rate, hc_lam, hC_rate, fun X hX ε hε hind X_aux hX_aux ε_aux hε_aux
      hind_aux hind_copy k β₁ β₂ lam hθ hθ1 hθk hlam ↦
    (ae_eventually_not_of_sampleSplit_tail_bound (isSingleChangepointRegime_iff.mp hreg).2.2.2.1
      hc_exp (hev_reg.mono fun _ hr ↦ ⟨hr.1, hr.2.1⟩) (by
        filter_upwards [hev_reg, hθ, hθ1, hθk, hlam, hX, hε, hind, hX_aux, hε_aux, hind_aux,
          hind_copy] with p ⟨hp2, _, hpn, _, hlog_an0, hn8, hn8_0, hη, hz_lo, hz_hi⟩
          hθp hθ1p hθkp hlamp hXp hεp hindp hXap hεap hindap hcopyp
        exact hloc hp2 hpn hlog_an0 hn8 hn8_0 hη hz_lo hz_hi hθp hθkp hθ1p hlamp.le
          (isGaussianDesign_iff.mp hXp) hεp hindp (isGaussianDesign_iff.mp hXap) hεap hindap
          hcopyp)).mono fun _ hω ↦ hω.mono fun _ ↦ not_lt.mp⟩

/-- Sharp finite-sample localization bound `√(k log p / n) + √(log p) / (√n ‖θ‖₂)` for
`sampleSplitEstimator` (`cpreg.tex:533-536, 1175-1179`), eliminating off-support error `E_off = 0`
when the SNR condition `c_sig √k λ / √n ≤ ‖θ‖₂` ensures `supp(v̂) ⊆ supp(θ)`. -/
theorem exists_measureReal_sampleSplitEstimator_sharp_sub_gt_le {τ₀ η₀ α : ℝ} (hτ₀ : 0 < τ₀)
    (hη₀ : 0 < η₀) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    ∃ (α₀ c_lam c_sig C_rate c_exp : ℝ),
      0 < α₀ ∧ α₀ ≤ α ∧ α₀ < 1 / 2 ∧ 0 < c_lam ∧ 0 < c_sig ∧ 0 < C_rate ∧ 0 < c_exp ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ},
        2 ≤ p → p < n → 1 ≤ k → Real.log (p : ℝ) ≤ α₀ * (n : ℝ) →
        8 / (1 - 2 * α) ≤ (n : ℝ) → 8 / (1 - 2 * α₀) ≤ (n : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) → τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        C_rate * Real.log (p : ℝ) ≤ √(n : ℝ) →
        C_rate * √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤ 1 →
        ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p)} {lam : ℝ},
          l0Norm (singleChangeDiff β₁ β₂) ≤ k → ‖singleChangeDiff β₁ β₂‖ ≤ 1 →
          c_lam * Real.log (p : ℝ) ≤ lam →
          c_sig * √(k : ℝ) * lam / √(n : ℝ) ≤ ‖singleChangeDiff β₁ β₂‖ →
          ∀ {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)},
            HasLaw X (stdGaussianMatrix n p) μ →
            HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ → IndepFun X ε μ →
            HasLaw X_aux (stdGaussianMatrix n p) μ →
            HasLaw ε_aux (stdGaussian (EuclideanSpace ℝ (Fin n))) μ → IndepFun X_aux ε_aux μ →
            IndepFun (fun ω ↦ (X_aux ω, ε_aux ω)) (fun ω ↦ (X ω, ε ω)) μ →
            μ.real {ω | C_rate * (√((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
                √(Real.log (p : ℝ)) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)) <
              |(sampleSplitEstimator (X ω) (X_aux ω)
                  (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))
                  (singleRegressionResponse (X_aux ω) z β₁ β₂ (ε_aux ω)) lam α : ℝ) -
                (z : ℝ)| / (n : ℝ)} ≤
              20 * Real.exp (-c_exp * (p : ℝ)) + 6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
                80 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 11 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_ent, _, c_exp₁, hc_exp₁, hent⟩ := exists_burnInGrid_entrywise_error_bound hτ₀ hη₀
  obtain ⟨C_gram, hC_gram, c_exp₂, hc_exp₂, hgram⟩ :=
    exists_burnInGrid_gram_entrywise_error_bound hτ₀ hη₀
  obtain ⟨C_off_g, hC_off_g, c_exp₃, hc_exp₃, hoff_g⟩ :=
    exists_offBurnInGrid_sampleSplit_gram_bound hτ₀ hη₀
  let α₀ := min α (min (τ₀ / 2) (min (η₀ / 4) (min (1 / 4) ((η₀ * τ₀ / (4 * C_off_g)) ^ 2))))
  obtain ⟨hα₀0, hα₀_le_α, hα₀_half, hα₀_τ₀, hα₀_off, hα₀_sq⟩ :=
    splitAlpha0_props hα0 hτ₀ hη₀ hC_off_g
  have : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have : 0 < α₀ * (1 - α₀) := mul_pos hα₀0 (by linarith); have : 0 < 1 - 2 * α := by linarith
  let c_lam : ℝ := max 1 (C_ent / √(α * (1 - α))); have hc_lam : 0 < c_lam := by positivity
  let C_ang : ℝ := 4 / (η₀ * τ₀ * √(1 - 2 * α))
  let C_sg : ℝ := C_gram / √(α₀ * (1 - α₀)); let C_ns : ℝ := 24 / √(α₀ * (1 - α₀))
  let c_sig : ℝ := max (2 * C_ang) (max (3 / (2 * η₀ * τ₀))
    (4 * (√2 * C_ns + 96) / (η₀ * τ₀ * c_lam)))
  let C_rate : ℝ := max (4 * C_sg / (η₀ * τ₀)) (max (2 * C_ns / (η₀ * τ₀))
    (4 * C_off_g / (η₀ * τ₀)))
  have hc_sig : 0 < c_sig := by dsimp [c_sig]; positivity
  have : 0 < C_sg := by dsimp [C_sg]; positivity
  have hC_ns_pos : 0 < C_ns := by dsimp [C_ns]; positivity
  refine ⟨α₀, c_lam, c_sig, C_rate, min c_exp₁ (min c_exp₂ c_exp₃), hα₀0, hα₀_le_α, hα₀_half,
    hc_lam, hc_sig, by positivity, lt_min hc_exp₁ (lt_min hc_exp₂ hc_exp₃), ?_⟩
  intro Ω _ μ n p z k hp2 hpn hk1 hlog_an0 hn8 _ hη hz_lo hz_hi hlog_rn hk_rn
    β₁ β₂ lam hθk hθ1 hlam hsnr X X_aux ε ε_aux hX hε hind hX_aux hε_aux _hind_aux hind_copy
  let θ := singleChangeDiff β₁ β₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlam_pos : 0 < lam := (mul_pos hc_lam hlog_pos).trans_le hlam
  have hθ_pos : 0 < ‖θ‖ := (by positivity : 0 < c_sig * √(k : ℝ) * lam / √(n : ℝ)).trans_le hsnr
  have hθ : θ ≠ 0 := norm_pos_iff.mp hθ_pos
  have hlog_an : Real.log (p : ℝ) ≤ α * (n : ℝ) :=
    hlog_an0.trans (mul_le_mul_of_nonneg_right hα₀_le_α hn_pos.le)
  obtain ⟨_, _, hlam_ent⟩ := lam_ent_props (c_lam := c_lam) rfl hp2 hθ1 hlam
  obtain ⟨hz1, hzn_lt, hz_grid0⟩ := mem_burnInGrid_of_alpha_le hα₀0 hα₀_τ₀ hp2 hlog_an0 hz_lo hz_hi
  obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ :=
    exists_mem_burnInGrid_cusumFactor_ge hα0 hα_half hτ₀ hη₀ hη hz_lo hz_hi hn8
  obtain ⟨j₀, _, hj₀_ge⟩ := exists_abs_ge_norm_div_sqrt_card hθ hk1 hθk
  let E_sig : ℝ := C_sg * √((k : ℝ) * Real.log (p : ℝ)) * ‖θ‖
  let E_noise : ℝ := C_ns * √(Real.log (p : ℝ))
  have hk1_r : (1 : ℝ) ≤ √(k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hE_sig_le : E_sig ≤ (1 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ := by
    have h1 := (mul_le_mul_of_nonneg_right (le_max_left _ _ : 4 * C_sg / (η₀ * τ₀) ≤ C_rate)
      (by positivity : 0 ≤ √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)))).trans hk_rn
    rw [Real.sqrt_div (by positivity)] at h1
    exact (by dsimp [E_sig]; field_simp [hη₀.ne', hτ₀.ne', (Real.sqrt_pos.mpr hn_pos).ne'] :
      E_sig = (η₀ * τ₀ / 4 * √(n : ℝ) * ‖θ‖) * ((4 * C_sg / (η₀ * τ₀)) *
        (√((k : ℝ) * Real.log (p : ℝ)) / √(n : ℝ)))).trans_le
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
  have hlog_snr_le :
      (√2 * C_ns + 96) * Real.log (p : ℝ) ≤ (1 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ := by
    have h1 : (4 * (√2 * C_ns + 96) / (η₀ * τ₀ * c_lam)) * (c_lam * Real.log (p : ℝ)) * 1 ≤
        c_sig * lam * √(k : ℝ) := by
      gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (4 * (√2 * C_ns + 96) / (η₀ * τ₀ * c_lam)) * (c_lam * Real.log (p : ℝ)) * 1 ≤
        √(n : ℝ) * ‖θ‖ :=
      h1.trans (by linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hsnr,
        (by ring : c_sig * lam * √(k : ℝ) = c_sig * √(k : ℝ) * lam)])
    exact (by field_simp [hη₀.ne', hτ₀.ne', hc_lam.ne'] : (√2 * C_ns + 96) * Real.log (p : ℝ) =
      (η₀ * τ₀ / 4) * ((4 * (√2 * C_ns + 96) / (η₀ * τ₀ * c_lam)) *
        (c_lam * Real.log (p : ℝ)) * 1)).trans_le
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hE_noise_le : E_noise ≤ (1 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ :=
    (show E_noise ≤ √2 * C_ns * Real.log (p : ℝ) by
      dsimp [E_noise]; linarith [mul_le_mul_of_nonneg_left (sqrt_log_le_sqrt_two_mul_log hp2)
        hC_ns_pos.le]).trans
      ((mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le).trans hlog_snr_le)
  have hterm2 : C_off_g * Real.log (p : ℝ) * ‖θ‖ ≤ (1 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ :=
    (by field_simp [hη₀.ne', hτ₀.ne'] : C_off_g * Real.log (p : ℝ) * ‖θ‖ = (η₀ * τ₀ / 4 * ‖θ‖) *
      ((4 * C_off_g / (η₀ * τ₀)) * Real.log (p : ℝ))).trans_le ((mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          hlog_pos.le).trans hlog_rn) (by positivity)).trans_eq (by ring))
  have hlog_dom : C_off_g * Real.log (p : ℝ) * ‖θ‖ + 96 * Real.log (p : ℝ) <
      (5 / 4 : ℝ) * η₀ * τ₀ * √(n : ℝ) * ‖θ‖ := by
    linarith [show 0 < √2 * C_ns * Real.log (p : ℝ) by positivity,
      show 0 < η₀ * τ₀ * √(n : ℝ) * ‖θ‖ by positivity]
  have hE_rate : 2 * (E_sig + E_noise) / (η₀ * τ₀ * √(n : ℝ) * ‖θ‖) ≤ C_rate *
      (√((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) + √(Real.log (p : ℝ)) / (√(n : ℝ) * ‖θ‖)) := by
    have h1 : 2 * C_sg / (η₀ * τ₀) ≤ C_rate :=
      (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (le_max_left _ _)
    have h2 : 2 * C_ns / (η₀ * τ₀) ≤ C_rate := (le_max_left _ _).trans (le_max_right _ _)
    exact (by dsimp [E_sig, E_noise]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne',
      hθ_pos.ne', hη₀.ne', hτ₀.ne'] : 2 * (E_sig + E_noise) / (η₀ * τ₀ * √(n : ℝ) * ‖θ‖) =
      (2 * C_sg / (η₀ * τ₀)) * (√((k : ℝ) * Real.log (p : ℝ)) / √(n : ℝ)) +
        (2 * C_ns / (η₀ * τ₀)) * (√(Real.log (p : ℝ)) / (√(n : ℝ) * ‖θ‖))).trans_le
      ((by gcongr : _ ≤ C_rate * (√((k : ℝ) * Real.log (p : ℝ)) / √(n : ℝ)) +
        C_rate * (√(Real.log (p : ℝ)) / (√(n : ℝ) * ‖θ‖))).trans_eq
        (by rw [← Real.sqrt_div (by positivity)]; ring))
  exact sampleSplit_fullGrid_compl_measureReal_le (μ := μ) hτ₀ hη₀ hα₀0 hα₀_half hp2 hpn hz1
    hzn_lt hz_grid0 hlog_an0 hη hz_lo hz_hi hC_off_g hα₀_sq hθ hlam_ent
    (by dsimp [E_sig, E_noise]; positivity) (by linarith) hE_rate hlog_dom
    hX hε hind hX_aux hε_aux hind_copy
    (hent hα0 hα_half hp2 hpn hlog_an hη hz_lo hz_hi β₁ β₂ hX_aux hε_aux _hind_aux)
    (hgram hα₀0 hα₀_half hp2 hpn hη hz_lo hz_hi θ hX)
    (fun h1 h2 h3 h4 ↦ hoff_g hα₀_off hp2 hpn hη hz_lo hz_hi h1 h2 h3 hX h4)
    fun ω hpos hQ_aux hgram_ω hnoise0_ω ↦ by
      let vHat := sampleSplitVHatFn n p z β₁ β₂ lam α (X_aux ω, ε_aux ω)
      have hv_unit : ‖vHat‖ = 1 := norm_sampleSplitVHatFn (by omega : 1 ≤ p) _ _ _ _ _
      have hsin_le := sinAngle_sampleSplitVHat_le hα0 hα_half hτ₀ hη₀ hlam_pos.le hn8 hη
        hz_lo hz_hi hθ hθk hQ_aux
      have hsin_half : sinAngle vHat θ ≤ 1 / 2 := by
        have h2' : 2 * C_ang * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) ≤ 1 := by
          have h1 : 2 * C_ang * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) ≤
              c_sig * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) := by gcongr; exact le_max_left _ _
          exact (h1.trans_eq (by ring)).trans ((div_le_one hθ_pos).mpr hsnr)
        linarith [hsin_le, h2']
      have hgt3 : 3 * lam ≤ |θ j₀ * cusumFactor n p z t₀| := by
        have hk_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
        have hj₀_snr : c_sig * lam / √(n : ℝ) ≤ |θ j₀| :=
          ((by field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne'] :
            c_sig * lam / √(n : ℝ) = (c_sig * √(k : ℝ) * lam / √(n : ℝ)) / √(k : ℝ)).trans_le
            ((div_le_div_of_nonneg_right hsnr hk_pos.le).trans hj₀_ge))
        have h1 : 3 ≤ 2 * η₀ * τ₀ * c_sig :=
          (by field_simp [hη₀.ne', hτ₀.ne'] : 3 = 2 * η₀ * τ₀ * (3 / (2 * η₀ * τ₀))).trans_le
            (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
        have heq : (2 * η₀ * τ₀ * c_sig) * lam =
            (c_sig * lam / √(n : ℝ)) * (2 * η₀ * τ₀ * √(n : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
        rw [abs_mul, abs_of_nonneg ((by positivity : 0 ≤ 2 * η₀ * τ₀ * √(n : ℝ)).trans ht₀_ge)]
        exact (mul_le_mul_of_nonneg_right h1 hlam_pos.le).trans
          (heq ▸ mul_le_mul hj₀_snr ht₀_ge (by positivity) (abs_nonneg _))
      have hcompl0 :=
        restrictVec_compl_eq_zero_of_entry_gt (by omega : 1 ≤ p) hlam_pos hQ_aux ht₀_mem hgt3
      have hsum_zero : ∑ j ∈ (l0Support θ)ᶜ, |vHat j| = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) hcompl0
        rw [restrictVec_apply, PiLp.zero_apply] at h
        simp only [show j ∈ (l0Support (singleChangeDiff β₁ β₂))ᶜ from hj, ↓reduceIte] at h
        change vHat j = 0 at h; simp [h]
      refine ⟨hsin_half, fun t ht ↦ ?_⟩; dsimp [E_sig, E_noise, C_sg, C_ns]
      refine (sampleSplit_burnIn_inner_bound_of_gram_noise hpos hv_unit hθk (by positivity)
        hgram_ω hnoise0_ω t ht).trans_eq ?_
      rw [hsum_zero, zero_mul, add_zero, Real.sqrt_mul (Nat.cast_nonneg k)]; ring

end Papers.arxiv_2208_06326

end
