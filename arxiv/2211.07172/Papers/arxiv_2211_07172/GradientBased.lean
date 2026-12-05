module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v1), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07172.Defs
public import Papers.arxiv_2211_07172.RealCalculus

/-!
# Gradient-Based Distributed Multi-Group Multicast Precoding Design

This module formalizes the gradient-based distributed precoding design (*Distributed GB*) for
cell-free massive MIMO multi-group multicasting and proves its exact equivalence with the
centralized projected-gradient implementation across all iterations.

## Main declarations

- `sumMseGradBs`, `sumMseGradAgg`, `hasRealGrad_weightedSumMse_bs`,
  `hasRealGrad_weightedSumMse_agg`: BS-specific and aggregated real Euclidean gradients of
  `weightedSumMse`.
- `sumMseGradAgg_eq_stackBsVec`, `sumMseGradBs_split_self_cross`: vertical stacking equivalence of
  gradients and self-BS / cross-BS decomposition of the local gradient update.
- `bsPowerScale`, `projBsPowerBall`, `projBsPowerBall_feasible`, `projBsPowerBall_isUniqueMin`,
  `projCentralizedPowerBalls_isUniqueMin`: closed-form Euclidean projection onto per-BS transmit
  power balls and its global optimality and strict uniqueness.
- `distGbUnprojStep`, `distGbStep`, `centGbUnprojStep`, `centGbProj`, `centGbStep`,
  `centGbProj_isUniqueMin`, `centGbStep_isUniqueMin`: distributed and centralized projected-gradient
  operators and their constrained optimization characterization.
- `centGbUnprojStep_eq_agg_distGbUnprojStep`, `distGbStep_eq_centGbStep`,
  `distGbIter_eq_centGbIter`, `distGbStep_perBsPowerFeasible`, `distGbStep_unicast_eq_centGbStep`:
  exact single-step and multi-iteration equivalence, power feasibility, unicast specialization, and
  local sum-MSE descent.

## Source correspondence

Corresponds to Section IV-B (`sec:distr_perf_GB`, equations `eq:BSUd`, `eq:BSgraUp3`,
`eq:BSBfproj`, `eq:gdEqu`, `eq:Cenproj`, Theorem 2 `th:grEqui`, and Remark 3) of
`arXiv:2211.07172v1` (`JournalSC.tex`).

## Formalization Notes

None in Section IV-B (`sec:distr_perf_GB`). At the boundary `∑_g ‖w̃_{b,g}‖² = ρ_BS` in
`eq:BSBfproj` (line 652), `√(ρ_BS / ∑_g ‖w̃_{b,g}‖²)` and `1` yield identical projected vectors
whenever `0 ≤ ρ_BS`.
-/

public section

namespace Papers.arxiv_2211_07172

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

section SumMseGradients

variable {B K G M N : ℕ}

private lemma stackBsVec_sum {κ : Type*} (s : Finset κ)
    (f : κ → Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec (fun b ↦ ∑ i ∈ s, f i b) = ∑ i ∈ s, stackBsVec (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext ⟨m, b⟩; simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ← ih]

private lemma hasRealGrad_stackBsVec_update {F : EuclideanSpace ℂ (Fin M × Fin B) → ℝ}
    {grad : EuclideanSpace ℂ (Fin M × Fin B)} {x₀ : Fin B → EuclideanSpace ℂ (Fin M)}
    (b : Fin B) (hF : HasRealGrad F grad (stackBsVec x₀)) :
    HasRealGrad (fun u ↦ F (stackBsVec (Function.update x₀ b u)))
      (unstackBsVec grad b) (x₀ b) := by
  rw [hasRealGrad_iff, hasFDerivAt_iff_isLittleO_nhds_zero] at hF ⊢
  let e : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M × Fin B) :=
    fun d ↦ stackBsVec (Function.update 0 b d)
  have hadd : ∀ d, stackBsVec (Function.update x₀ b (x₀ b + d)) = stackBsVec x₀ + e d := by
    intro d; ext ⟨m, b'⟩; by_cases hb : b' = b <;> simp [e, hb]
  have hdual : ∀ d, realInnerDual (unstackBsVec grad b) d = realInnerDual grad (e d) := by
    intro d
    conv_rhs => rw [← stackBsVec_unstackBsVec grad]
    simp only [e, realInnerDual_apply, inner_stackBsVec]
    symm
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  have hnorm : ∀ d, ‖e d‖ = ‖d‖ := by
    intro d
    have hsq : ‖e d‖ ^ 2 = ‖d‖ ^ 2 := by
      rw [norm_sq_stackBsVec, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [Asymptotics.isLittleO_iff] at hF ⊢
  intro ε hε
  rcases Metric.eventually_nhds_iff.mp (hF hε) with ⟨δ, hδ, hball⟩
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun d hd ↦ ?_⟩
  have hed : dist (e d) 0 < δ := by simpa [dist_zero_right, hnorm d] using hd
  simpa [hadd d, Function.update_eq_self, hdual d, hnorm d] using hball hed

/-- BS-specific real Euclidean gradient of the weighted sum MSE objective with respect to `w_{b,g}`.
-/
noncomputable def sumMseGradBs (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    EuclideanSpace ℂ (Fin M) :=
  (-2 : ℝ) • (groupEffUplinkChannel H groupOf ω v b g -
    ∑ b' : Fin B, ∑ k : Fin K,
      (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k))

/-- Definitional unfolding of `sumMseGradBs`. -/
theorem sumMseGradBs_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    sumMseGradBs H groupOf ω v w b g = (-2 : ℝ) • (groupEffUplinkChannel H groupOf ω v b g -
      ∑ b' : Fin B, ∑ k : Fin K,
        (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)) := by rfl

/-- Aggregated real Euclidean gradient of the weighted sum MSE objective with respect to `w_g`. -/
noncomputable def sumMseGradAgg (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    EuclideanSpace ℂ (Fin M × Fin B) :=
  (-2 : ℝ) • ((∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k) -
    ∑ k : Fin K,
      (ω k : ℂ) • (⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ • aggEffUplinkChannel H v k))

/-- Definitional unfolding of `sumMseGradAgg`. -/
theorem sumMseGradAgg_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    sumMseGradAgg H groupOf ω v w g =
      (-2 : ℝ) • ((∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k) -
        ∑ k : Fin K, (ω k : ℂ) •
          (⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ • aggEffUplinkChannel H v k)) := by rfl

/-- The aggregated gradient `sumMseGradAgg` equals the vertical concatenation across base stations
of the BS-specific gradients `sumMseGradBs`. -/
theorem sumMseGradAgg_eq_stackBsVec (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    sumMseGradAgg H groupOf ω v w g =
      stackBsVec (fun b ↦ sumMseGradBs H groupOf ω v w b g) := by
  rw [sumMseGradAgg_def]
  have h1 : ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k =
      stackBsVec (fun b ↦ groupEffUplinkChannel H groupOf ω v b g) := by
    simp only [aggEffUplinkChannel_eq_stackBsVec, ← stackBsVec_smul, ← stackBsVec_sum,
      groupEffUplinkChannel_def]
  have hinner : ∀ k : Fin K, ⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ =
      ∑ b' : Fin B, ⟪effUplinkChannel H v b' k, w b' g⟫_ℂ := fun k ↦ by
    rw [aggEffUplinkChannel_eq_stackBsVec, aggPrecoder_def, inner_stackBsVec]
  have h2 : ∑ k : Fin K, (ω k : ℂ) •
        (⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ • aggEffUplinkChannel H v k) =
      stackBsVec (fun b ↦ ∑ b' : Fin B, ∑ k : Fin K,
        (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)) := by
    simp only [hinner]
    simp only [aggEffUplinkChannel_eq_stackBsVec, ← stackBsVec_smul, ← stackBsVec_sum]
    congr 1; funext b; simp only [Finset.sum_smul, Finset.smul_sum]; exact Finset.sum_comm
  rw [h1, h2, ← stackBsVec_sub, ← stackBsVec_real_smul]; rfl

/-- Exact real Euclidean gradient of `weightedSumMse` with respect to the aggregated precoder `w_g`
of multicast group `g`. -/
theorem hasRealGrad_weightedSumMse_agg (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    HasRealGrad
      (fun u ↦ weightedSumMse H groupOf σSq ω (splitPrecoder (Function.update (aggPrecoder w) g u))
        v)
      (sumMseGradAgg H groupOf ω v w g) (aggPrecoder w g) := by
  let W := aggPrecoder w
  have hk : ∀ k : Fin K, HasRealGrad
      (fun u ↦ ω k * mse H groupOf σSq (splitPrecoder (Function.update W g u)) v k)
      ((ω k) • ((2 : ℝ) • (⟪aggEffUplinkChannel H v k, W g⟫_ℂ • aggEffUplinkChannel H v k -
        if groupOf k = g then aggEffUplinkChannel H v k else 0))) (W g) := by
    intro k
    let Hk := aggEffUplinkChannel H v k
    let ak : EuclideanSpace ℂ (Fin M × Fin B) := if groupOf k = g then Hk else 0
    let c1 : ℝ := ∑ g' ∈ Finset.univ.erase g, ‖⟪Hk, W g'⟫_ℂ‖ ^ 2
    let c2 : ℝ := if groupOf k = g then 0 else -2 * Complex.re ⟪Hk, W (groupOf k)⟫_ℂ
    have hq := hasRealGrad_hermitianQuadratic (outerProd_isHermitian Hk) ak
      (c1 + c2 + σSq * ‖v k‖ ^ 2 + 1) (W g)
    rw [outerProd_toEuclideanLin] at hq
    refine (hq.congr fun u ↦ ?_).const_smul (ω k)
    rw [mse_eq_agg_precoder]
    simp only [aggPrecoder_splitPrecoder]
    have hsum : ∑ g' : Fin G, ‖⟪Hk, Function.update W g u g'⟫_ℂ‖ ^ 2 =
        Complex.re ⟪u, (outerProd Hk).toEuclideanLin u⟫_ℂ + c1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g), Function.update_self,
        re_inner_outerProd_toEuclideanLin]
      congr 1
      exact Finset.sum_congr rfl fun g' hg' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hg')]
    have hlin : -2 * Complex.re ⟪Hk, Function.update W g u (groupOf k)⟫_ℂ =
        -2 * Complex.re ⟪ak, u⟫_ℂ + c2 := by
      by_cases hkg : groupOf k = g <;> simp [ak, c2, hkg]
    linarith [hsum, hlin]
  have hsum := hasRealGrad_sum Finset.univ _ _ (W g) fun k _ ↦ hk k
  have hgrad_eq : ∑ k : Fin K, (ω k) • ((2 : ℝ) •
        (⟪aggEffUplinkChannel H v k, W g⟫_ℂ • aggEffUplinkChannel H v k -
          if groupOf k = g then aggEffUplinkChannel H v k else 0)) =
      sumMseGradAgg H groupOf ω v w g := by
    rw [sumMseGradAgg_def, groupMembers_def, Finset.sum_filter]
    ext mb
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply,
      Complex.real_smul, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkg : groupOf k = g <;> simp [hkg] <;> ring
  rw [hgrad_eq] at hsum
  exact hsum.congr fun u ↦ weightedSumMse_def _ _ _ _ _ _

/-- Exact real Euclidean gradient of `weightedSumMse` with respect to the BS-specific precoder
`w_{b,g}` of base station `b` and multicast group `g`. -/
theorem hasRealGrad_weightedSumMse_bs (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    HasRealGrad
      (fun u ↦ weightedSumMse H groupOf σSq ω (Function.update w b (Function.update (w b) g u)) v)
      (sumMseGradBs H groupOf ω v w b g) (w b g) := by
  have hagg := hasRealGrad_weightedSumMse_agg H groupOf σSq ω v w g
  rw [aggPrecoder_def w g] at hagg
  have hbs := hasRealGrad_stackBsVec_update b hagg
  rw [sumMseGradAgg_eq_stackBsVec, unstackBsVec_stackBsVec] at hbs
  refine hbs.congr fun u ↦ ?_
  congr 1; funext b' g'; ext m
  by_cases hg : g' = g <;> by_cases hb : b' = b <;> simp [aggPrecoder_def, hg, hb]

/-- Self-BS and cross-BS decomposition of an unprojected gradient descent step with respect to
`w_{b,g}`, separating cross terms from base stations `b' ≠ b` and the local term at `b`. -/
theorem sumMseGradBs_split_self_cross (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (α : ℝ) (b : Fin B) (g : Fin G) :
    w b g - α • sumMseGradBs H groupOf ω v w b g =
      w b g + (2 * α) • (groupEffUplinkChannel H groupOf ω v b g -
        (∑ b' ∈ Finset.univ.erase b, ∑ k : Fin K,
          (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)) -
        ∑ k : Fin K,
          (ω k : ℂ) • (⟪effUplinkChannel H v b k, w b g⟫_ℂ • effUplinkChannel H v b k)) := by
  rw [sumMseGradBs_def]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun b' ↦ ∑ k : Fin K,
      (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k))
    (Finset.mem_univ b)).symm
  rw [add_comm] at hsplit
  have hscalar : -(α * (-2 : ℝ)) = 2 * α := by ring
  rw [hsplit, sub_add_eq_sub_sub, smul_smul, sub_eq_add_neg, ← neg_smul, hscalar]

end SumMseGradients

section PowerBallProjection

variable {B G M : ℕ}

private lemma norm_add_sq_re {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * Complex.re ⟪x, y⟫_ℂ := by
  have hself : ∀ z : EuclideanSpace ℂ ι, ‖z‖ ^ 2 = Complex.re ⟪z, z⟫_ℂ :=
    fun z ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
  have hsymm : Complex.re ⟪y, x⟫_ℂ = Complex.re ⟪x, y⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [hself (x + y), hself x, hself y]
  simp only [inner_add_left, inner_add_right, Complex.add_re]
  linarith [hsymm]

/-- Per-BS radial scaling factor projecting an unprojected BS precoder family `wTilde` onto the
transmit power ball of radius `√ρBs`. -/
noncomputable def bsPowerScale (ρBs : ℝ) (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) : ℝ :=
  if ∑ g : Fin G, ‖wTilde g‖ ^ 2 ≤ ρBs then 1
  else Real.sqrt (ρBs / ∑ g : Fin G, ‖wTilde g‖ ^ 2)

/-- Definitional unfolding of `bsPowerScale`. -/
theorem bsPowerScale_def (ρBs : ℝ) (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) :
    bsPowerScale ρBs wTilde =
      if ∑ g : Fin G, ‖wTilde g‖ ^ 2 ≤ ρBs then 1
      else Real.sqrt (ρBs / ∑ g : Fin G, ‖wTilde g‖ ^ 2) := by rfl

/-- Nonnegativity of `bsPowerScale`. -/
theorem bsPowerScale_nonneg (ρBs : ℝ) (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) :
    0 ≤ bsPowerScale ρBs wTilde := by
  rw [bsPowerScale_def]; split_ifs; · norm_num
  exact Real.sqrt_nonneg _

/-- For `0 ≤ ρBs`, the power-ball scaling factor never exceeds `1`. -/
theorem bsPowerScale_le_one {ρBs : ℝ} (hρ : 0 ≤ ρBs) (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) :
    bsPowerScale ρBs wTilde ≤ 1 := by
  rw [bsPowerScale_def]
  split_ifs with hle
  · exact le_rfl
  · push Not at hle
    exact Real.sqrt_le_one.mpr ((div_le_one (lt_of_le_of_lt hρ hle)).mpr hle.le)

/-- Euclidean projection of a BS-specific precoder family `wTilde` onto the per-BS transmit power
ball `{w | ∑_g ‖w_g‖² ≤ ρBs}`. -/
noncomputable def projBsPowerBall (ρBs : ℝ) (wTilde : Fin G → EuclideanSpace ℂ (Fin M))
    (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  bsPowerScale ρBs wTilde • wTilde g

/-- Definitional unfolding of `projBsPowerBall`. -/
theorem projBsPowerBall_def (ρBs : ℝ) (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) :
    projBsPowerBall ρBs wTilde = fun g ↦ bsPowerScale ρBs wTilde • wTilde g := by rfl

/-- Groupwise evaluation of `projBsPowerBall`. -/
theorem projBsPowerBall_apply (ρBs : ℝ) (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    projBsPowerBall ρBs wTilde g = bsPowerScale ρBs wTilde • wTilde g := by rfl

private lemma bsPowerScale_of_le {ρBs : ℝ} {wTilde : Fin G → EuclideanSpace ℂ (Fin M)}
    (hle : ∑ g : Fin G, ‖wTilde g‖ ^ 2 ≤ ρBs) : bsPowerScale ρBs wTilde = 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot

private lemma bsPowerScale_of_gt {ρBs : ℝ} {wTilde : Fin G → EuclideanSpace ℂ (Fin M)}
    (hgt : ρBs < ∑ g : Fin G, ‖wTilde g‖ ^ 2) :
    bsPowerScale ρBs wTilde = Real.sqrt (ρBs / ∑ g : Fin G, ‖wTilde g‖ ^ 2) :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hgt (not_lt_of_ge hle)

private lemma sum_norm_sq_projBsPowerBall_of_gt {ρBs : ℝ} (hρ : 0 ≤ ρBs)
    (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) (hgt : ρBs < ∑ g : Fin G, ‖wTilde g‖ ^ 2) :
    bsPowerScale ρBs wTilde ^ 2 * (∑ g : Fin G, ‖wTilde g‖ ^ 2) = ρBs := by
  have hpos : 0 < ∑ g : Fin G, ‖wTilde g‖ ^ 2 := lt_of_le_of_lt hρ hgt
  rw [bsPowerScale_of_gt hgt, Real.sq_sqrt (div_nonneg hρ hpos.le), div_mul_cancel₀ ρBs hpos.ne']

/-- Transmit power feasibility of `projBsPowerBall` whenever `0 ≤ ρBs`. -/
theorem projBsPowerBall_feasible {ρBs : ℝ} (hρ : 0 ≤ ρBs)
    (wTilde : Fin G → EuclideanSpace ℂ (Fin M)) :
    ∑ g : Fin G, ‖projBsPowerBall ρBs wTilde g‖ ^ 2 ≤ ρBs := by
  have hnorm : ∑ g : Fin G, ‖projBsPowerBall ρBs wTilde g‖ ^ 2 =
      bsPowerScale ρBs wTilde ^ 2 * ∑ g : Fin G, ‖wTilde g‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [projBsPowerBall_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm]
  by_cases hle : ∑ g : Fin G, ‖wTilde g‖ ^ 2 ≤ ρBs
  · rw [bsPowerScale_of_le hle]; linarith
  · push Not at hle; rw [sum_norm_sq_projBsPowerBall_of_gt hρ wTilde hle]

/-- `projBsPowerBall ρBs wTilde` is the unique Euclidean minimizer of `∑_g ‖w_g - w̃_g‖²` over the
closed per-BS transmit power ball `{w | ∑_g ‖w_g‖² ≤ ρBs}` for `0 ≤ ρBs`. -/
theorem projBsPowerBall_isUniqueMin {ρBs : ℝ} (hρ : 0 ≤ ρBs)
    (wTilde w : Fin G → EuclideanSpace ℂ (Fin M)) (hw : ∑ g : Fin G, ‖w g‖ ^ 2 ≤ ρBs) :
    (∑ g : Fin G, ‖projBsPowerBall ρBs wTilde g - wTilde g‖ ^ 2 ≤
        ∑ g : Fin G, ‖w g - wTilde g‖ ^ 2) ∧
      (w ≠ projBsPowerBall ρBs wTilde →
        ∑ g : Fin G, ‖projBsPowerBall ρBs wTilde g - wTilde g‖ ^ 2 <
          ∑ g : Fin G, ‖w g - wTilde g‖ ^ 2) := by
  let P := projBsPowerBall ρBs wTilde
  let a := bsPowerScale ρBs wTilde
  let S := ∑ g : Fin G, ‖wTilde g‖ ^ 2
  have hexp : ∑ g : Fin G, ‖w g - wTilde g‖ ^ 2 =
      (∑ g : Fin G, ‖w g - P g‖ ^ 2) + (∑ g : Fin G, ‖P g - wTilde g‖ ^ 2) +
        2 * ∑ g : Fin G, Complex.re ⟪w g - P g, P g - wTilde g⟫_ℂ := by
    have hterm : ∀ g : Fin G, ‖w g - wTilde g‖ ^ 2 =
        ‖w g - P g‖ ^ 2 + ‖P g - wTilde g‖ ^ 2 + 2 * Complex.re ⟪w g - P g, P g - wTilde g⟫_ℂ := by
      intro g
      have hsub : w g - wTilde g = (w g - P g) + (P g - wTilde g) := by abel
      rw [hsub, norm_add_sq_re]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross_nonneg : 0 ≤ ∑ g : Fin G, Complex.re ⟪w g - P g, P g - wTilde g⟫_ℂ := by
    by_cases hle : S ≤ ρBs
    · have ha1 : a = 1 := bsPowerScale_of_le hle
      have hP : ∀ g : Fin G, P g - wTilde g = 0 := fun g ↦ by
        simp [P, projBsPowerBall_apply, a, ha1]
      simp [hP]
    · push Not at hle
      have ha_le : a ≤ 1 := bsPowerScale_le_one hρ wTilde
      have ha_sq : a ^ 2 * S = ρBs := sum_norm_sq_projBsPowerBall_of_gt hρ wTilde hle
      have hcs : ∑ g : Fin G, ‖w g‖ * ‖wTilde g‖ ≤ a * S := by
        rcases eq_or_lt_of_le hρ with rfl | hρ_pos
        · have hw0 : ∀ g : Fin G, ‖w g‖ = 0 := fun g ↦ sq_eq_zero_iff.mp (le_antisymm
            (le_trans (Finset.single_le_sum (fun g' _ ↦ sq_nonneg ‖w g'‖) (Finset.mem_univ g)) hw)
            (sq_nonneg _))
          have ha0 : a = 0 := by change bsPowerScale 0 wTilde = 0; rw [bsPowerScale_of_gt hle]; simp
          simp [hw0, ha0]
        · have ha_pos : 0 < a := by
            change 0 < bsPowerScale ρBs wTilde
            rw [bsPowerScale_of_gt hle]
            exact Real.sqrt_pos.mpr (div_pos hρ_pos (lt_of_le_of_lt hρ hle))
          have hsq_nonneg : 0 ≤ ∑ g : Fin G, (‖w g‖ - a * ‖wTilde g‖) ^ 2 :=
            Finset.sum_nonneg fun g _ ↦ sq_nonneg _
          have h1 : ∀ g : Fin G, (‖w g‖ - a * ‖wTilde g‖) ^ 2 =
              ‖w g‖ ^ 2 - 2 * a * (‖w g‖ * ‖wTilde g‖) + a ^ 2 * ‖wTilde g‖ ^ 2 := fun g ↦ by ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S,
            ha_sq] at hsq_nonneg
          have h2 : 0 ≤ 2 * a * (a * S - ∑ g : Fin G, ‖w g‖ * ‖wTilde g‖) := by
            linarith [hsq_nonneg, hw, ha_sq]
          linarith [nonneg_of_mul_nonneg_right h2 (by positivity : 0 < 2 * a)]
      have hre_le : ∑ g : Fin G, Complex.re ⟪w g, wTilde g⟫_ℂ ≤ a * S := by
        refine le_trans (Finset.sum_le_sum fun g _ ↦ ?_) hcs
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      have hterm : ∀ g : Fin G, Complex.re ⟪w g - P g, P g - wTilde g⟫_ℂ =
          (1 - a) * (a * ‖wTilde g‖ ^ 2 - Complex.re ⟪w g, wTilde g⟫_ℂ) := by
        intro g
        have hPg : P g - wTilde g = (a - 1 : ℝ) • wTilde g := by
          rw [show P g = a • wTilde g from rfl, sub_smul, one_smul]
        have hself : Complex.re ⟪wTilde g, wTilde g⟫_ℂ = ‖wTilde g‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) (wTilde g)
        rw [hPg, inner_sub_left, inner_smul_right_eq_smul, inner_smul_right_eq_smul,
          show P g = a • wTilde g from rfl, inner_smul_left_eq_smul]
        simp only [Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hself]
        ring
      simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      exact mul_nonneg (sub_nonneg.mpr ha_le) (sub_nonneg.mpr hre_le)
  have hdiff_nonneg : 0 ≤ ∑ g : Fin G, ‖w g - P g‖ ^ 2 := Finset.sum_nonneg fun g _ ↦ sq_nonneg _
  refine ⟨by linarith [hexp, hcross_nonneg, hdiff_nonneg], fun hne ↦ ?_⟩
  rcases Function.ne_iff.mp hne with ⟨g₀, hg₀⟩
  have hdiff_pos : 0 < ∑ g : Fin G, ‖w g - P g‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hg₀)))
      (Finset.single_le_sum (fun g _ ↦ sq_nonneg ‖w g - P g‖) (Finset.mem_univ g₀))
  linarith [hexp, hcross_nonneg, hdiff_pos]

/-- Applying `projBsPowerBall` independently at each base station yields a feasible precoder
collection that uniquely minimizes `∑_b ∑_g ‖w_{b,g} - w̃_{b,g}‖²` over all `perBsPowerFeasible`
precoders when `0 ≤ ρBs`. -/
theorem projCentralizedPowerBalls_isUniqueMin {ρBs : ℝ} (hρ : 0 ≤ ρBs)
    (wTilde : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    perBsPowerFeasible ρBs (fun b ↦ projBsPowerBall ρBs (wTilde b)) ∧
      ∀ w : Fin B → Fin G → EuclideanSpace ℂ (Fin M), perBsPowerFeasible ρBs w →
        (∑ b : Fin B, ∑ g : Fin G, ‖projBsPowerBall ρBs (wTilde b) g - wTilde b g‖ ^ 2 ≤
            ∑ b : Fin B, ∑ g : Fin G, ‖w b g - wTilde b g‖ ^ 2) ∧
          (w ≠ (fun b ↦ projBsPowerBall ρBs (wTilde b)) →
            ∑ b : Fin B, ∑ g : Fin G, ‖projBsPowerBall ρBs (wTilde b) g - wTilde b g‖ ^ 2 <
              ∑ b : Fin B, ∑ g : Fin G, ‖w b g - wTilde b g‖ ^ 2) := by
  refine ⟨(perBsPowerFeasible_iff _ _).mpr fun b ↦ projBsPowerBall_feasible hρ (wTilde b), ?_⟩
  intro w hw
  have hw_bs := (perBsPowerFeasible_iff _ _).mp hw
  have hle := fun b ↦ (projBsPowerBall_isUniqueMin hρ (wTilde b) (w b) (hw_bs b)).1
  refine ⟨Finset.sum_le_sum fun b _ ↦ hle b, fun hne ↦ ?_⟩
  rcases Function.ne_iff.mp hne with ⟨b₀, hb₀⟩
  exact Finset.sum_lt_sum (fun b _ ↦ hle b)
    ⟨b₀, Finset.mem_univ b₀, (projBsPowerBall_isUniqueMin hρ (wTilde b₀) (w b₀) (hw_bs b₀)).2 hb₀⟩

end PowerBallProjection

section DistributedVsCentralizedGb

variable {B K G M N : ℕ}

/-- Unprojected BS-specific gradient-based precoder update at base station `b` and group `g`. -/
noncomputable def distGbUnprojStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    EuclideanSpace ℂ (Fin M) :=
  w b g - α • sumMseGradBs H groupOf ω v w b g

/-- Definitional unfolding of `distGbUnprojStep`. -/
theorem distGbUnprojStep_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    distGbUnprojStep H groupOf ω v α w b g = w b g - α • sumMseGradBs H groupOf ω v w b g := by rfl

/-- Distributed gradient-based precoding step (*Distributed GB*), projecting each BS's local
gradient update onto its per-BS transmit power ball. -/
noncomputable def distGbStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    Fin B → Fin G → EuclideanSpace ℂ (Fin M) :=
  fun b ↦ projBsPowerBall ρBs (distGbUnprojStep H groupOf ω v α w b)

/-- Definitional unfolding of `distGbStep`. -/
theorem distGbStep_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    distGbStep H groupOf ω v ρBs α w =
      fun b ↦ projBsPowerBall ρBs (distGbUnprojStep H groupOf ω v α w b) := by rfl

/-- BS-and-group evaluation of `distGbStep`. -/
theorem distGbStep_apply (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    distGbStep H groupOf ω v ρBs α w b g =
      projBsPowerBall ρBs (distGbUnprojStep H groupOf ω v α w b) g := by rfl

/-- Unprojected centralized gradient-based precoder update for multicast group `g`. -/
noncomputable def centGbUnprojStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (α : ℝ)
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (g : Fin G) :
    EuclideanSpace ℂ (Fin M × Fin B) :=
  W g - α • sumMseGradAgg H groupOf ω v (splitPrecoder W) g

/-- Definitional unfolding of `centGbUnprojStep`. -/
theorem centGbUnprojStep_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (α : ℝ)
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (g : Fin G) :
    centGbUnprojStep H groupOf ω v α W g =
      W g - α • sumMseGradAgg H groupOf ω v (splitPrecoder W) g := by rfl

/-- Centralized Euclidean projection of an aggregated precoder family `WTilde` onto the product of
per-BS transmit power balls `{W | ∀ b, ∑_g ‖E_b W_g‖² ≤ ρBs}`. -/
noncomputable def centGbProj (ρBs : ℝ)
    (WTilde : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    Fin G → EuclideanSpace ℂ (Fin M × Fin B) :=
  aggPrecoder fun b ↦ projBsPowerBall ρBs (splitPrecoder WTilde b)

/-- Definitional unfolding of `centGbProj`. -/
theorem centGbProj_def (ρBs : ℝ) (WTilde : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    centGbProj ρBs WTilde =
      aggPrecoder fun b ↦ projBsPowerBall ρBs (splitPrecoder WTilde b) := by rfl

private lemma selectionMatrix_toEuclideanLin_eq_splitPrecoder
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) (g : Fin G) :
    (selectionMatrix B M b).toEuclideanLin (W g) = splitPrecoder W b g := by
  conv_lhs => rw [← aggPrecoder_splitPrecoder W g]
  exact selectionMatrix_toEuclideanLin_aggPrecoder (splitPrecoder W) b g

private lemma sum_norm_sq_agg_sub_eq_sum_splitPrecoder
    (W WTilde : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    ∑ g : Fin G, ‖W g - WTilde g‖ ^ 2 =
      ∑ b : Fin B, ∑ g : Fin G, ‖splitPrecoder W b g - splitPrecoder WTilde b g‖ ^ 2 := by
  have hterm : ∀ g : Fin G, ‖W g - WTilde g‖ ^ 2 =
      ∑ b : Fin B, ‖splitPrecoder W b g - splitPrecoder WTilde b g‖ ^ 2 := by
    intro g
    have hdiff : W g - WTilde g =
        stackBsVec (fun b ↦ splitPrecoder W b g - splitPrecoder WTilde b g) := by
      rw [stackBsVec_sub]; simp [← aggPrecoder_def]
    rw [hdiff, norm_sq_stackBsVec]
  simp only [hterm]; exact Finset.sum_comm

/-- For `0 ≤ ρBs`, `centGbProj ρBs WTilde` satisfies all per-BS transmit power constraints via the
selection matrices `E_b` and uniquely minimizes `∑_g ‖W_g - W̃_g‖²` among all feasible aggregated
precoder families. -/
theorem centGbProj_isUniqueMin {ρBs : ℝ} (hρ : 0 ≤ ρBs)
    (WTilde : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    (∀ b : Fin B,
        ∑ g : Fin G, ‖(selectionMatrix B M b).toEuclideanLin (centGbProj ρBs WTilde g)‖ ^ 2 ≤ ρBs) ∧
      ∀ W : Fin G → EuclideanSpace ℂ (Fin M × Fin B),
        (∀ b : Fin B, ∑ g : Fin G, ‖(selectionMatrix B M b).toEuclideanLin (W g)‖ ^ 2 ≤ ρBs) →
          (∑ g : Fin G, ‖centGbProj ρBs WTilde g - WTilde g‖ ^ 2 ≤
              ∑ g : Fin G, ‖W g - WTilde g‖ ^ 2) ∧
            (W ≠ centGbProj ρBs WTilde →
              ∑ g : Fin G, ‖centGbProj ρBs WTilde g - WTilde g‖ ^ 2 <
                ∑ g : Fin G, ‖W g - WTilde g‖ ^ 2) := by
  have hcent := projCentralizedPowerBalls_isUniqueMin hρ (splitPrecoder WTilde)
  have hfeas : ∀ b : Fin B,
      ∑ g : Fin G,
        ‖(selectionMatrix B M b).toEuclideanLin (centGbProj ρBs WTilde g)‖ ^ 2 ≤ ρBs := by
    intro b
    simp only [centGbProj_def, selectionMatrix_toEuclideanLin_aggPrecoder]
    exact projBsPowerBall_feasible hρ (splitPrecoder WTilde b)
  refine ⟨hfeas, fun W hW ↦ ?_⟩
  have hW_feas : perBsPowerFeasible ρBs (splitPrecoder W) := (perBsPowerFeasible_iff _ _).mpr
    fun b ↦ by simpa [selectionMatrix_toEuclideanLin_eq_splitPrecoder] using hW b
  have hsplit_proj : splitPrecoder (centGbProj ρBs WTilde) =
      fun b ↦ projBsPowerBall ρBs (splitPrecoder WTilde b) := by funext b g; simp [centGbProj_def]
  rw [sum_norm_sq_agg_sub_eq_sum_splitPrecoder (centGbProj ρBs WTilde) WTilde,
    sum_norm_sq_agg_sub_eq_sum_splitPrecoder W WTilde, hsplit_proj]
  have hopt := hcent.2 (splitPrecoder W) hW_feas
  refine ⟨hopt.1, fun hne ↦ hopt.2 fun hsplit_eq ↦ hne ?_⟩
  funext g; rw [← aggPrecoder_splitPrecoder W g, hsplit_eq, ← centGbProj_def]

/-- Centralized projected-gradient precoding step, projecting the centralized unprojected gradient
update onto the per-BS transmit power constraints. -/
noncomputable def centGbStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    Fin G → EuclideanSpace ℂ (Fin M × Fin B) :=
  centGbProj ρBs (centGbUnprojStep H groupOf ω v α W)

/-- Definitional unfolding of `centGbStep`. -/
theorem centGbStep_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    centGbStep H groupOf ω v ρBs α W = centGbProj ρBs (centGbUnprojStep H groupOf ω v α W) := by rfl

/-- For `0 ≤ ρBs`, `centGbStep` is feasible for all per-BS power constraints and uniquely solves
the centralized projected-gradient optimization subproblem. -/
theorem centGbStep_isUniqueMin (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    {ρBs : ℝ} (hρ : 0 ≤ ρBs) (α : ℝ) (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) :
    (∀ b : Fin B, ∑ g : Fin G,
        ‖(selectionMatrix B M b).toEuclideanLin (centGbStep H groupOf ω v ρBs α W g)‖ ^ 2 ≤ ρBs) ∧
      ∀ W' : Fin G → EuclideanSpace ℂ (Fin M × Fin B),
        (∀ b : Fin B, ∑ g : Fin G, ‖(selectionMatrix B M b).toEuclideanLin (W' g)‖ ^ 2 ≤ ρBs) →
          (∑ g : Fin G,
              ‖centGbStep H groupOf ω v ρBs α W g - centGbUnprojStep H groupOf ω v α W g‖ ^ 2 ≤
            ∑ g : Fin G, ‖W' g - centGbUnprojStep H groupOf ω v α W g‖ ^ 2) ∧
          (W' ≠ centGbStep H groupOf ω v ρBs α W →
            ∑ g : Fin G,
                ‖centGbStep H groupOf ω v ρBs α W g - centGbUnprojStep H groupOf ω v α W g‖ ^ 2 <
              ∑ g : Fin G, ‖W' g - centGbUnprojStep H groupOf ω v α W g‖ ^ 2) := by
  rw [centGbStep_def]
  exact centGbProj_isUniqueMin hρ (centGbUnprojStep H groupOf ω v α W)

/-- The centralized unprojected gradient update of `aggPrecoder w` equals the aggregation of the
BS-specific unprojected gradient updates `distGbUnprojStep`. -/
theorem centGbUnprojStep_eq_agg_distGbUnprojStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    centGbUnprojStep H groupOf ω v α (aggPrecoder w) g =
      aggPrecoder (distGbUnprojStep H groupOf ω v α w) g := by
  have hsplit : splitPrecoder (aggPrecoder w) = w :=
    funext fun b ↦ funext (splitPrecoder_aggPrecoder w b)
  rw [centGbUnprojStep_def, hsplit, sumMseGradAgg_eq_stackBsVec, aggPrecoder_def w g,
    ← stackBsVec_real_smul, ← stackBsVec_sub, aggPrecoder_def]
  rfl

/-- Exact single-step equivalence between *Distributed GB* and its centralized projected-gradient
implementation: aggregating the locally projected BS precoder updates produces the exact
centralized projected-gradient iterate. -/
theorem distGbStep_eq_centGbStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    aggPrecoder (distGbStep H groupOf ω v ρBs α w) =
      centGbStep H groupOf ω v ρBs α (aggPrecoder w) := by
  have hunproj : centGbUnprojStep H groupOf ω v α (aggPrecoder w) =
      aggPrecoder (distGbUnprojStep H groupOf ω v α w) :=
    funext (centGbUnprojStep_eq_agg_distGbUnprojStep H groupOf ω v α w)
  have hsplit : ∀ b : Fin B, splitPrecoder (aggPrecoder (distGbUnprojStep H groupOf ω v α w)) b =
      distGbUnprojStep H groupOf ω v α w b := fun b ↦ funext (splitPrecoder_aggPrecoder _ b)
  rw [centGbStep_def, hunproj, centGbProj_def, distGbStep_def]
  simp [hsplit]

/-- Multi-iteration equivalence between *Distributed GB* and its centralized implementation across
every iteration `n`. -/
theorem distGbIter_eq_centGbIter (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (n : ℕ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    aggPrecoder ((distGbStep H groupOf ω v ρBs α)^[n] w) =
      (centGbStep H groupOf ω v ρBs α)^[n] (aggPrecoder w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', distGbStep_eq_centGbStep, ih]

/-- Every *Distributed GB* step satisfies the per-BS transmit power constraint when `0 ≤ ρBs`. -/
theorem distGbStep_perBsPowerFeasible (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    {ρBs : ℝ} (hρ : 0 ≤ ρBs) (α : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    perBsPowerFeasible ρBs (distGbStep H groupOf ω v ρBs α w) := by
  rw [perBsPowerFeasible_iff, distGbStep_def]
  exact fun b ↦ projBsPowerBall_feasible hρ (distGbUnprojStep H groupOf ω v α w b)

/-- Every iterate of *Distributed GB* from a power-feasible initial precoder satisfies the per-BS
transmit power constraint when `0 ≤ ρBs`. -/
theorem distGbIter_perBsPowerFeasible (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    {ρBs : ℝ} (hρ : 0 ≤ ρBs) (α : ℝ) {w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)}
    (hw : perBsPowerFeasible ρBs w) (n : ℕ) :
    perBsPowerFeasible ρBs ((distGbStep H groupOf ω v ρBs α)^[n] w) := by
  induction n with
  | zero => exact hw
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact distGbStep_perBsPowerFeasible H groupOf ω v hρ α _

/-- In the unicast specialization (`G = K` with `groupOf = id`, one UE per group), the
group-specific effective uplink channel simplifies to `(ω k : ℂ) • effUplinkChannel H v b k`. -/
theorem groupEffUplinkChannel_unicast (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (b : Fin B) (k : Fin K) :
    groupEffUplinkChannel H (id : Fin K → Fin K) ω v b k =
      (ω k : ℂ) • effUplinkChannel H v b k := by
  rw [groupEffUplinkChannel_def, Finset.sum_eq_single k]
  · intro k' hk' hne; rw [mem_groupMembers] at hk'; exact absurd hk' hne
  · intro hnotmem; exact absurd ((mem_groupMembers id k k).mpr rfl) hnotmem

/-- Unicast specialization (`G = K`, `groupOf = id`) of the exact equivalence between
*Distributed GB* and its centralized projected-gradient implementation. -/
theorem distGbStep_unicast_eq_centGbStep (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (ρBs α : ℝ)
    (w : Fin B → Fin K → EuclideanSpace ℂ (Fin M)) :
    aggPrecoder (distGbStep H (id : Fin K → Fin K) ω v ρBs α w) =
      centGbStep H (id : Fin K → Fin K) ω v ρBs α (aggPrecoder w) :=
  distGbStep_eq_centGbStep H (id : Fin K → Fin K) ω v ρBs α w

/-- For fixed combiners `v`, every *Distributed GB* iterate achieves the exact same global weighted
sum MSE objective as the corresponding centralized projected-gradient iterate. -/
theorem weightedSumMse_distGbIter_eq_centGbIter (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (ρBs α : ℝ) (n : ℕ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    weightedSumMse H groupOf σSq ω ((distGbStep H groupOf ω v ρBs α)^[n] w) v =
      weightedSumMse H groupOf σSq ω
        (splitPrecoder ((centGbStep H groupOf ω v ρBs α)^[n] (aggPrecoder w))) v := by
  rw [← distGbIter_eq_centGbIter]
  have hsplit : splitPrecoder (aggPrecoder ((distGbStep H groupOf ω v ρBs α)^[n] w)) =
      (distGbStep H groupOf ω v ρBs α)^[n] w :=
    funext fun b ↦ funext (splitPrecoder_aggPrecoder _ b)
  rw [hsplit]

/-- Whenever the BS-specific gradient `sumMseGradBs H groupOf ω v w b g` is nonzero, the local
unprojected GB step `distGbUnprojStep H groupOf ω v α w b g` strictly decreases the global weighted
sum MSE for all sufficiently small positive step sizes `α`. -/
theorem exists_pos_step_weightedSumMse_lt_distGbUnprojStep
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G) (σSq : ℝ)
    (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G)
    (hgrad : sumMseGradBs H groupOf ω v w b g ≠ 0) :
    ∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε,
      weightedSumMse H groupOf σSq ω
          (Function.update w b (Function.update (w b) g
            (distGbUnprojStep H groupOf ω v α w b g))) v <
        weightedSumMse H groupOf σSq ω w v := by
  let grad := sumMseGradBs H groupOf ω v w b g
  have hneg : Complex.re ⟪grad, -grad⟫_ℂ < 0 := by
    have hself : Complex.re ⟪grad, grad⟫_ℂ = ‖grad‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) grad
    have hpos : 0 < ‖grad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
    rw [inner_neg_right, Complex.neg_re, hself]
    linarith
  rcases (hasRealGrad_weightedSumMse_bs H groupOf σSq ω v w b g).exists_strict_decrease hneg with
    ⟨ε, hε, hdec⟩
  refine ⟨ε, hε, fun α hα ↦ ?_⟩
  have hstep := hdec α hα
  have hself_upd : Function.update w b (Function.update (w b) g (w b g)) = w := by
    simp [Function.update_eq_self]
  have hdir : w b g + α • (-grad) = distGbUnprojStep H groupOf ω v α w b g := by
    rw [distGbUnprojStep_def, smul_neg, sub_eq_add_neg]
  rwa [hself_upd, hdir] at hstep

end DistributedVsCentralizedGb

end Papers.arxiv_2211_07172

end
