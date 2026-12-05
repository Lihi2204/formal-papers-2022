module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14142.Bregman
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Admissible Distinguishing Estimators (Lemma D.2)

This module formalizes Lemma D.2 (`lem:non-const_estim`) of *Only Classical Parameterised States
have Optimal Measurements under Least Squares Loss* (`arXiv:2205.14142`) both for general Bregman
divergences on open convex parameter spaces (`exists_admissible_ne_of_nonproportional_open`) and
for least-squares loss on arbitrary convex parameter spaces
(`exists_admissible_ne_of_nonproportional_leastSquares`).

## Main results

* `exists_admissible_ne_of_nonproportional_open` (Lemma D.2, open-convex Bregman loss).
* `exists_admissible_ne_of_nonproportional_leastSquares` (Lemma D.2, arbitrary-convex
  least-squares loss).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Lemma D.2 (`lem:non-const_estim`): Helper lemmas -/

/-- Ball-trapping helper: on an open convex set `Θ` in a finite-dimensional Euclidean space, if a
finite posterior distribution `q` concentrates enough mass on a point `z ∈ Θ`, then the Bregman
objective `x ↦ ∑ j, q j * B_g(x, pts j)` attains a unique global minimum inside `Metric.ball z r`
whose gradient satisfies the dual-mean equation. -/
private theorem existsUnique_min_in_ball_of_concentrated {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hopen : IsOpen Θ)
    {z : E} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall z r ⊆ Θ) :
    ∃ m : ℝ, 0 < m ∧
      ∀ {k : ℕ} (pts : Fin k → E) (q : Fin k → ℝ) (j₀ : Fin k),
        (∀ j, pts j ∈ Θ) → pts j₀ = z → (∀ j, 0 ≤ q j) → (∑ j, q j = 1) →
        (∑ j, q j * bregmanDiv g gradg z (pts j) < q j₀ * m) →
        ∃ xstar ∈ Metric.ball z r,
          (∀ y ∈ Θ, ∑ j, q j * bregmanDiv g gradg xstar (pts j) ≤
            ∑ j, q j * bregmanDiv g gradg y (pts j)) ∧
          (∀ y ∈ Θ, ∑ j, q j * bregmanDiv g gradg y (pts j) ≤
            ∑ j, q j * bregmanDiv g gradg xstar (pts j) → y = xstar) ∧
          gradg xstar = ∑ j, q j • gradg (pts j) := by
  have hsphere_ne : (Metric.sphere z r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  have hsphere_cpt : IsCompact (Metric.sphere z r) := isCompact_sphere z r
  have hz_mem : z ∈ Θ := hball (Metric.mem_closedBall_self hr.le)
  have hcont_g : ContinuousOn g Θ := fun x hx =>
    (hg.hasGradientAt x hx).continuousAt.continuousWithinAt
  have hcont_B : ContinuousOn (fun x => bregmanDiv g gradg x z) (Metric.sphere z r) := by
    have hsub : Metric.sphere z r ⊆ Θ := Metric.sphere_subset_closedBall.trans hball
    unfold bregmanDiv
    refine ((hcont_g.mono hsub).sub continuousOn_const).sub ?_
    exact (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨x₀, hx₀_sp, hx₀_min⟩ := hsphere_cpt.exists_isMinOn hsphere_ne hcont_B
  set m : ℝ := bregmanDiv g gradg x₀ z
  have hm_pos : 0 < m := by
    have hne : x₀ ≠ z := by
      intro h0
      have hd : dist x₀ z = r := Metric.mem_sphere.mp hx₀_sp
      rw [h0, dist_self] at hd
      linarith
    exact bregmanDiv_pos_of_ne hg (hball (Metric.sphere_subset_closedBall hx₀_sp)) hz_mem hne
  refine ⟨m, hm_pos, fun pts q j₀ hpts hj₀ hq_nn hq_sum hconc => ?_⟩
  let f : E → ℝ := fun x => ∑ j, q j * bregmanDiv g gradg x (pts j)
  have hf_cont : ContinuousOn f (Metric.closedBall z r) := by
    have hsum : ∀ s : Finset (Fin _),
        ContinuousOn (fun x => ∑ j ∈ s, q j * bregmanDiv g gradg x (pts j))
          (Metric.closedBall z r) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine (continuousOn_const.mul ?_).add ih
        unfold bregmanDiv
        refine ((hcont_g.mono hball).sub continuousOn_const).sub ?_
        exact (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
    exact hsum Finset.univ
  obtain ⟨xstar, hxstar_cb, hxstar_min⟩ :=
    (isCompact_closedBall z r).exists_isMinOn (Metric.nonempty_closedBall.mpr hr.le) hf_cont
  have hxstar_ball : xstar ∈ Metric.ball z r := by
    have hle_z : f xstar ≤ f z := hxstar_min (Metric.mem_closedBall_self hr.le)
    have hne_sp : xstar ∉ Metric.sphere z r := by
      intro hsp
      have hB_ge : m ≤ bregmanDiv g gradg xstar z := hx₀_min hsp
      have hterm_ge : q j₀ * m ≤ q j₀ * bregmanDiv g gradg xstar (pts j₀) := by
        rw [hj₀]; exact mul_le_mul_of_nonneg_left hB_ge (hq_nn j₀)
      have hsum_ge : q j₀ * bregmanDiv g gradg xstar (pts j₀) ≤ f xstar :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hq_nn j)
          (bregmanDiv_nonneg hg (hball hxstar_cb) (hpts j))) (Finset.mem_univ j₀)
      linarith
    have hle_r : dist xstar z ≤ r := Metric.mem_closedBall.mp hxstar_cb
    have hne_r : dist xstar z ≠ r := fun h => hne_sp (Metric.mem_sphere.mpr h)
    exact Metric.mem_ball.mpr (lt_of_le_of_ne hle_r hne_r)
  have hf_sc : StrictConvexOn ℝ Θ f := by
    refine ⟨hg.convex, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab => ?_⟩
    have hex : ∃ j₁, 0 < q j₁ := by
      by_contra hall; push Not at hall
      have h0 : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hq_nn j)
      linarith
    obtain ⟨j₁, hj₁_pos⟩ := hex
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
    · have hc := (bregmanDiv_strictConvexOn_left hg (pts j)).convexOn.2 hx₁ hx₂ ha.le hb.le hab
      simp only [smul_eq_mul] at hc
      linarith [mul_le_mul_of_nonneg_left hc (hq_nn j)]
    · have hsc := (bregmanDiv_strictConvexOn_left hg (pts j₁)).2 hx₁ hx₂ hne ha hb hab
      simp only [smul_eq_mul] at hsc
      linarith [mul_lt_mul_of_pos_left hsc hj₁_pos]
  have hxstar_glob : ∀ y ∈ Θ, f xstar ≤ f y := by
    intro y hy
    by_cases hyx : y = xstar
    · rw [hyx]
    · have hdist_pos : 0 < dist y xstar := dist_pos.mpr hyx
      have hgap : 0 < r - dist xstar z := sub_pos.mpr (Metric.mem_ball.mp hxstar_ball)
      let t : ℝ := min (1 / 2) ((r - dist xstar z) / (2 * dist y xstar))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgap (by positivity))
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let w : E := (1 - t) • xstar + t • y
      have hw_cb : w ∈ Metric.closedBall z r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : w - z = (xstar - z) + t • (y - xstar) := by
          dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hdiff]
        have htri := norm_add_le (xstar - z) (t • (y - xstar))
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, ← dist_eq_norm] at htri
        have ht_le : t * dist y xstar ≤ (r - dist xstar z) / 2 := by
          have := min_le_right (1 / 2) ((r - dist xstar z) / (2 * dist y xstar))
          have hmul := mul_le_mul_of_nonneg_right this hdist_pos.le
          have : (r - dist xstar z) / (2 * dist y xstar) * dist y xstar =
              (r - dist xstar z) / 2 := by field_simp [hdist_pos.ne']
          linarith
        linarith
      have hmin_w : f xstar ≤ f w := hxstar_min hw_cb
      have hconv := hf_sc.convexOn.2 (hball hxstar_cb) hy (sub_pos.mpr ht_lt1).le ht_pos.le
        (by ring)
      simp only [smul_eq_mul] at hconv
      nlinarith
  have hxstar_uniq : ∀ y ∈ Θ, f y ≤ f xstar → y = xstar := by
    intro y hy hle
    by_contra hne
    let xm := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar
    have hxm : xm ∈ Θ := hg.convex hy (hball hxstar_cb) (by norm_num) (by norm_num) (by norm_num)
    have hlt := hf_sc.2 hy (hball hxstar_cb) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have hg_xm := hxstar_glob xm hxm
    linarith
  have hgrad_eq : gradg xstar = ∑ j, q j • gradg (pts j) := by
    have hloc : IsLocalMin f xstar :=
      Filter.Eventually.mono (hopen.mem_nhds (hball hxstar_cb)) fun y hy => hxstar_glob y hy
    have hfderiv0 : fderiv ℝ f xstar = 0 := hloc.fderiv_eq_zero
    have hf_grad : HasGradientAt f (gradg xstar - ∑ j, q j • gradg (pts j)) xstar := by
      have hdecomp : f = fun x => g x - ⟪∑ j, q j • gradg (pts j), x⟫ +
          ∑ j, q j * (-g (pts j) + ⟪gradg (pts j), pts j⟫) := by
        ext x
        simp only [f, bregmanDiv, inner_sub_right, sum_inner, real_inner_smul_left]
        have h1 : ∑ j, q j * (g x - g (pts j) - (⟪gradg (pts j), x⟫ - ⟪gradg (pts j), pts j⟫)) =
            (∑ j, q j) * g x - ∑ j, q j * ⟪gradg (pts j), x⟫ +
              ∑ j, q j * (-g (pts j) + ⟪gradg (pts j), pts j⟫) := by
          simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hq_sum, one_mul]
      rw [hdecomp]
      have hlin : HasGradientAt (fun x => ⟪∑ j, q j • gradg (pts j), x⟫)
          (∑ j, q j • gradg (pts j)) xstar := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (InnerProductSpace.toDual ℝ E (∑ j, q j • gradg (pts j))).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact ((hg.hasGradientAt xstar (hball hxstar_cb)).hasFDerivAt.sub
        hlin.hasFDerivAt).add_const _
    rw [hf_grad.hasFDerivAt.fderiv] at hfderiv0
    have h0 := congrArg (fun L : E →L[ℝ] ℝ => L (gradg xstar - ∑ j, q j • gradg (pts j))) hfderiv0
    simp only [InnerProductSpace.toDual_apply_apply, zero_apply, inner_self_eq_zero] at h0
    exact sub_eq_zero.mp h0
  exact ⟨xstar, hxstar_ball, hxstar_glob, hxstar_uniq, hgrad_eq⟩

/-- Generic admissibility criterion for a finite-support prior: if `est` is the unique minimizer on
`Θ` of the posterior expected loss `x ↦ ∑ j, (W j * p (pts j) a) * L x (pts j)` for every active
outcome `a` (every outcome with `∃ θ ∈ Θ, 0 < p θ a`), then `est` is admissible. -/
private theorem admissible_of_unique_active_min {E A : Type*} [Fintype A] {k : ℕ}
    {Θ : Set E} {L : E → E → ℝ} {p : E → A → ℝ}
    (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {pts : Fin k → E} (hpts : ∀ j, pts j ∈ Θ)
    {W : Fin k → ℝ} (hW_pos : ∀ j, 0 < W j)
    {est : A → E} (hest_mem : ∀ a, est a ∈ Θ)
    (hmin : ∀ a, (∃ θ ∈ Θ, 0 < p θ a) →
      ∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * L y (pts j))
    (huniq : ∀ a, (∃ θ ∈ Θ, 0 < p θ a) →
      ∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * L y (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) → y = est a) :
    IsAdmissibleEstimator p Θ L est := by
  refine ⟨hest_mem, fun est' hest' hdom => ?_⟩
  have htot : ∑ a : A, ∑ j : Fin k, (W j * p (pts j) a) * L (est' a) (pts j) ≤
      ∑ a : A, ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a j =>
      (W j * p (pts j) a) * L (est a) (pts j))]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := mul_le_mul_of_nonneg_left (hdom.1 (pts j) (hpts j)) (hW_pos j).le
    simpa only [classicalRisk_eq_sum, Finset.mul_sum, mul_assoc] using hj
  have heach_le : ∀ a : A,
      ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * L (est' a) (pts j) := fun a => by
    by_cases ha : ∃ θ ∈ Θ, 0 < p θ a
    · exact hmin a ha (est' a) (hest' a)
    · have hp0 : ∀ j : Fin k, p (pts j) a = 0 := fun j => by
        by_contra hne0
        exact ha ⟨pts j, hpts j, lt_of_le_of_ne (hp_nn (pts j) (hpts j) a) (Ne.symm hne0)⟩
      simp [hp0]
  have heach_eq : ∀ a, (∃ θ ∈ Θ, 0 < p θ a) → est' a = est a := fun a ha => by
    have hdiff_nn : ∀ b : A,
        0 ≤ ∑ j : Fin k, (W j * p (pts j) b) * L (est' b) (pts j) -
          ∑ j : Fin k, (W j * p (pts j) b) * L (est b) (pts j) := fun b =>
      sub_nonneg.mpr (heach_le b)
    have hsum0 : ∑ b : A,
        (∑ j : Fin k, (W j * p (pts j) b) * L (est' b) (pts j) -
          ∑ j : Fin k, (W j * p (pts j) b) * L (est b) (pts j)) = 0 :=
      le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
        (Finset.sum_nonneg fun b _ => hdiff_nn b)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hdiff_nn b).mp hsum0 a
      (Finset.mem_univ a)
    exact huniq a ha (est' a) (hest' a) (by linarith)
  obtain ⟨θ₀, hθ₀, hlt⟩ := hdom.2
  have hsame : classicalRisk p L est' θ₀ = classicalRisk p L est θ₀ := by
    simp only [classicalRisk_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp0 : p θ₀ a = 0
    · simp [hp0]
    · rw [heach_eq a ⟨θ₀, hθ₀, lt_of_le_of_ne (hp_nn θ₀ hθ₀ a) (Ne.symm hp0)⟩]
  linarith

/-- For a geometrically decaying prior weight vector `W` on `pts : Fin k → E`, every outcome `a`
having `∃ j, 0 < p (pts j) a` admits a unique Bregman minimizer inside
`Metric.ball (pts j₀) (rad j₀)` where `j₀` is the least index with `0 < p (pts j₀) a`. -/
private theorem exists_active_opt_of_decay {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ}
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    {p : E → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {pts : Fin k → E} (hpts : ∀ j, pts j ∈ Θ)
    {rad mVec W : Fin k → ℝ} (hW_pos : ∀ j, 0 < W j)
    {m0 MB pmax pmin δ_trap : ℝ}
    (hm0_pos : 0 < m0) (hMB_pos : 0 < MB) (hpmax_pos : 0 < pmax) (hpmin_pos : 0 < pmin)
    (hδ_trap_pos : 0 < δ_trap)
    (hm0_le : ∀ j, m0 ≤ mVec j)
    (hB_le_MB : ∀ i j, bregmanDiv g gradg (pts i) (pts j) ≤ MB)
    (hp_le_pmax : ∀ j a, p (pts j) a ≤ pmax)
    (hpmin_le : ∀ j a, 0 < p (pts j) a → pmin ≤ p (pts j) a)
    (hδ_trap_bound : δ_trap ≤ pmin * m0 / (4 * (k : ℝ) * pmax * MB))
    (hW_tail_le : ∀ j₀ j : Fin k, j₀.1 < j.1 → W j ≤ δ_trap * W j₀)
    (hball_min : ∀ j : Fin k, ∀ (q : Fin k → ℝ), (∀ i, 0 ≤ q i) → (∑ i, q i = 1) →
      (∑ i, q i * bregmanDiv g gradg (pts j) (pts i) < q j * mVec j) →
      ∃ xstar ∈ Metric.ball (pts j) (rad j),
        (∀ y ∈ Θ, ∑ i, q i * bregmanDiv g gradg xstar (pts i) ≤
          ∑ i, q i * bregmanDiv g gradg y (pts i)) ∧
        (∀ y ∈ Θ, ∑ i, q i * bregmanDiv g gradg y (pts i) ≤
          ∑ i, q i * bregmanDiv g gradg xstar (pts i) → y = xstar) ∧
        gradg xstar = ∑ i, q i • gradg (pts i))
    {a : A} (ha_ex : ∃ j : Fin k, 0 < p (pts j) a) :
    ∃ (j₀ : Fin k) (xstar : E),
      0 < p (pts j₀) a ∧
      (∀ j : Fin k, j.1 < j₀.1 → p (pts j) a = 0) ∧
      xstar ∈ Metric.ball (pts j₀) (rad j₀) ∧
      (let Z := ∑ j : Fin k, W j * p (pts j) a
       (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) ≤
         ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j)) ∧
       (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j) ≤
         ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) → y = xstar) ∧
       gradg xstar = ∑ j : Fin k, (W j * p (pts j) a / Z) • gradg (pts j)) := by
  classical
  let S_a : Finset (Fin k) := Finset.univ.filter fun j => 0 < p (pts j) a
  have hSa_ne : S_a.Nonempty := by
    obtain ⟨j, hj⟩ := ha_ex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S_a.exists_min_image (fun j : Fin k => j.1) hSa_ne
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro hk0; subst hk0; exact Fin.elim0 j₀))
  have hpj0 : 0 < p (pts j₀) a := (Finset.mem_filter.mp hj₀_mem).2
  have hlt0 : ∀ j : Fin k, j.1 < j₀.1 → p (pts j) a = 0 := fun j hlt => by
    by_contra hne0
    have hpos : 0 < p (pts j) a := lt_of_le_of_ne (hp_nn (pts j) (hpts j) a) (Ne.symm hne0)
    have hle := hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
    omega
  let Z : ℝ := ∑ j : Fin k, W j * p (pts j) a
  have hZ_pos : 0 < Z := by
    have hterm : 0 < W j₀ * p (pts j₀) a := mul_pos (hW_pos j₀) hpj0
    have hle : W j₀ * p (pts j₀) a ≤ Z :=
      Finset.single_le_sum (f := fun j => W j * p (pts j) a)
        (fun j _ => mul_nonneg (hW_pos j).le (hp_nn (pts j) (hpts j) a)) (Finset.mem_univ j₀)
    linarith
  let q : Fin k → ℝ := fun j => W j * p (pts j) a / Z
  have hq_nn : ∀ j, 0 ≤ q j := fun j =>
    div_nonneg (mul_nonneg (hW_pos j).le (hp_nn (pts j) (hpts j) a)) hZ_pos.le
  have hq_sum : ∑ j, q j = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  have hconc : ∑ j, q j * bregmanDiv g gradg (pts j₀) (pts j) < q j₀ * mVec j₀ := by
    have hnum : ∑ j, (W j * p (pts j) a) * bregmanDiv g gradg (pts j₀) (pts j) <
        (W j₀ * p (pts j₀) a) * mVec j₀ := by
      have hterm_le : ∀ j : Fin k,
          (W j * p (pts j) a) * bregmanDiv g gradg (pts j₀) (pts j) ≤
            δ_trap * W j₀ * pmax * MB := fun j => by
        by_cases hlt : j.1 < j₀.1
        · rw [hlt0 j hlt, mul_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg hδ_trap_pos.le (hW_pos j₀).le) hpmax_pos.le)
            hMB_pos.le
        · by_cases heq : j = j₀
          · subst heq; simp only [bregmanDiv_self, mul_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg hδ_trap_pos.le (hW_pos j).le) hpmax_pos.le)
              hMB_pos.le
          · have hgt : j₀.1 < j.1 := by
              have hne_val : j.1 ≠ j₀.1 := fun h => heq (Fin.ext h)
              omega
            have hWle := hW_tail_le j₀ j hgt
            have hple := hp_le_pmax j a
            have hBle := hB_le_MB j₀ j
            have hBnn := bregmanDiv_nonneg hg (hpts j₀) (hpts j)
            have hpnn := hp_nn (pts j) (hpts j) a
            exact mul_le_mul (mul_le_mul hWle hple hpnn
              (mul_nonneg hδ_trap_pos.le (hW_pos j₀).le)) hBle hBnn
              (mul_nonneg (mul_nonneg hδ_trap_pos.le (hW_pos j₀).le) hpmax_pos.le)
      have hsum_le : ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg (pts j₀) (pts j) ≤
          (k : ℝ) * (δ_trap * W j₀ * pmax * MB) := by
        calc
          ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg (pts j₀) (pts j)
              ≤ ∑ _j : Fin k, (δ_trap * W j₀ * pmax * MB) :=
                Finset.sum_le_sum fun j _ => hterm_le j
          _ = (k : ℝ) * (δ_trap * W j₀ * pmax * MB) := by simp
      have hden_pos : 0 < 4 * (k : ℝ) * pmax * MB :=
        mul_pos (mul_pos (mul_pos (by norm_num) hk_pos) hpmax_pos) hMB_pos
      have hmul : δ_trap * (4 * (k : ℝ) * pmax * MB) ≤ pmin * m0 :=
        (le_div_iff₀ hden_pos).mp hδ_trap_bound
      have hstrict : (k : ℝ) * (δ_trap * W j₀ * pmax * MB) < W j₀ * pmin * m0 := by
        have h1 : 4 * ((k : ℝ) * (δ_trap * W j₀ * pmax * MB)) =
            W j₀ * (δ_trap * (4 * (k : ℝ) * pmax * MB)) := by ring
        have h2 : W j₀ * (δ_trap * (4 * (k : ℝ) * pmax * MB)) ≤ W j₀ * (pmin * m0) :=
          mul_le_mul_of_nonneg_left hmul (hW_pos j₀).le
        have hpos_rhs : 0 < W j₀ * pmin * m0 := mul_pos (mul_pos (hW_pos j₀) hpmin_pos) hm0_pos
        linarith
      have hlb : W j₀ * pmin * m0 ≤ (W j₀ * p (pts j₀) a) * mVec j₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hpmin_le j₀ a hpj0) (hW_pos j₀).le)
          (hm0_le j₀) hm0_pos.le (mul_nonneg (hW_pos j₀).le (hp_nn (pts j₀) (hpts j₀) a))
      linarith
    have hdiv : (∑ j, (W j * p (pts j) a) * bregmanDiv g gradg (pts j₀) (pts j)) / Z <
        ((W j₀ * p (pts j₀) a) * mVec j₀) / Z := div_lt_div_of_pos_right hnum hZ_pos
    simpa only [q, Finset.sum_div, div_mul_eq_mul_div] using hdiv
  obtain ⟨xstar, hxstar_ball, hmin_q, huniq_q, hgrad_q⟩ := hball_min j₀ q hq_nn hq_sum hconc
  refine ⟨j₀, xstar, hpj0, hlt0, hxstar_ball, fun y hy => ?_, fun y hy hle => ?_, hgrad_q⟩
  · have h2 := mul_le_mul_of_nonneg_left (hmin_q y hy) hZ_pos.le
    simp only [q, Finset.mul_sum] at h2
    have hsimp : ∀ (x : E) (j : Fin k),
        Z * (W j * p (pts j) a / Z * bregmanDiv g gradg x (pts j)) =
          (W j * p (pts j) a) * bregmanDiv g gradg x (pts j) := fun x j => by
      field_simp [hZ_pos.ne']
    simpa only [hsimp] using h2
  · apply huniq_q y hy
    have h2 := div_le_div_of_nonneg_right hle hZ_pos.le
    simpa only [q, Finset.sum_div, div_mul_eq_mul_div] using h2

/-- Perturbation bound comparing the full posterior mean of `gradg` against its 2-point truncation
on indices `j = 0, 1` when tail weights satisfy `W j ≤ δ` for `j ≥ 2`. -/
private theorem grad_approx_two_point {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k)
    {Θ : Set E} {gradg : E → E} {p : E → A → ℝ}
    (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {pts : Fin k → E} (hpts : ∀ j, pts j ∈ Θ)
    {W : Fin k → ℝ} (hW_pos : ∀ j, 0 < W j)
    {u₁ u₂ : E} (hu₁ : pts ⟨0, by omega⟩ = u₁) (hu₂ : pts ⟨1, by omega⟩ = u₂)
    {δ_trap δ pmax pmin MG : ℝ}
    (hδ_trap_pos : 0 < δ_trap) (hδ_pos : 0 < δ) (hpmax_pos : 0 < pmax) (hpmin_pos : 0 < pmin)
    (hMG_pos : 0 < MG)
    (hW0 : W ⟨0, by omega⟩ = 1) (hW1 : W ⟨1, by omega⟩ = δ_trap)
    (hW_tail : ∀ j : Fin k, 2 ≤ j.1 → W j ≤ δ)
    (hp_le_pmax : ∀ j a, p (pts j) a ≤ pmax)
    (hG_le_MG : ∀ j, ‖gradg (pts j)‖ ≤ MG)
    {a : A} (hS_ge : pmin ≤ p u₁ a + δ_trap * p u₂ a) :
    let Z := ∑ j : Fin k, W j * p (pts j) a
    let S := p u₁ a + δ_trap * p u₂ a
    ‖(∑ j : Fin k, (W j * p (pts j) a / Z) • gradg (pts j)) -
      ((p u₁ a / S) • gradg u₁ + (δ_trap * p u₂ a / S) • gradg u₂)‖ ≤
        2 * (k : ℝ) * δ * pmax * MG / pmin := by
  intro Z S
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  have hpart : Finset.univ = ({j0, j1} : Finset (Fin k)) ∪
      Finset.univ.filter (fun j : Fin k => 2 ≤ j.1) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : j.1 = 0
    · left; left; exact Fin.ext h0
    · by_cases h1 : j.1 = 1
      · left; right; exact Fin.ext h1
      · right; omega
  have hdisj : Disjoint ({j0, j1} : Finset (Fin k))
      (Finset.univ.filter (fun j : Fin k => 2 ≤ j.1)) := by
    rw [Finset.disjoint_left]
    intro j hj h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases hj with rfl | rfl <;> simp [j0, j1] at h2
  let T : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), W j * p (pts j) a
  have hZ_eq : Z = S + T := by
    dsimp only [Z, S, T]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_pair hj01, hW0, hW1, hu₁, hu₂, one_mul]
  have hS_pos : 0 < S := lt_of_lt_of_le hpmin_pos hS_ge
  have hT_nn : 0 ≤ T :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hW_pos j).le (hp_nn (pts j) (hpts j) a)
  have hST_pos : 0 < S + T := by linarith
  have hT_le : T ≤ (k : ℝ) * (δ * pmax) := by
    calc
      T ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), (δ * pmax) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul (hW_tail j (Finset.mem_filter.mp hj).2) (hp_le_pmax j a)
            (hp_nn (pts j) (hpts j) a) hδ_pos.le
      _ ≤ ∑ _j : Fin k, (δ * pmax) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg hδ_pos.le hpmax_pos.le
      _ = (k : ℝ) * (δ * pmax) := by simp
  have hu1_mem : u₁ ∈ Θ := hu₁ ▸ hpts j0
  have hu2_mem : u₂ ∈ Θ := hu₂ ▸ hpts j1
  have hG1 : ‖gradg u₁‖ ≤ MG := hu₁ ▸ hG_le_MG j0
  have hG2 : ‖gradg u₂‖ ≤ MG := hu₂ ▸ hG_le_MG j1
  have hsplit : (∑ j : Fin k, (W j * p (pts j) a / (S + T)) • gradg (pts j)) -
      ((p u₁ a / S) • gradg u₁ + (δ_trap * p u₂ a / S) • gradg u₂) =
      ((p u₁ a / (S + T) - p u₁ a / S) • gradg u₁ +
        (δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S) • gradg u₂) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
        (W j * p (pts j) a / (S + T)) • gradg (pts j) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_pair hj01, hW0, hW1, hu₁, hu₂, one_mul]
    simp only [sub_smul]
    abel
  rw [hZ_eq, hsplit]
  have hhead : ‖(p u₁ a / (S + T) - p u₁ a / S) • gradg u₁ +
      (δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S) • gradg u₂‖ ≤
        T / (S + T) * MG := by
    have hc1 : |p u₁ a / (S + T) - p u₁ a / S| = p u₁ a * T / (S * (S + T)) := by
      have hsub : p u₁ a / (S + T) - p u₁ a / S = -(p u₁ a * T / (S * (S + T))) := by
        field_simp [hS_pos.ne', hST_pos.ne']; ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (hp_nn u₁ hu1_mem a) hT_nn)
        (mul_nonneg hS_pos.le hST_pos.le))]
    have hc2 : |δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S| =
        δ_trap * p u₂ a * T / (S * (S + T)) := by
      have hsub : δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S =
          -(δ_trap * p u₂ a * T / (S * (S + T))) := by
        field_simp [hS_pos.ne', hST_pos.ne']; ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu2_mem a)) hT_nn)
        (mul_nonneg hS_pos.le hST_pos.le))]
    calc
      ‖(p u₁ a / (S + T) - p u₁ a / S) • gradg u₁ +
          (δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S) • gradg u₂‖
          ≤ ‖(p u₁ a / (S + T) - p u₁ a / S) • gradg u₁‖ +
            ‖(δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S) • gradg u₂‖ :=
              norm_add_le _ _
      _ = (p u₁ a * T / (S * (S + T))) * ‖gradg u₁‖ +
          (δ_trap * p u₂ a * T / (S * (S + T))) * ‖gradg u₂‖ := by
            simp only [norm_smul, Real.norm_eq_abs, hc1, hc2]
      _ ≤ (p u₁ a * T / (S * (S + T))) * MG +
          (δ_trap * p u₂ a * T / (S * (S + T))) * MG := by
            have h1_nn : 0 ≤ p u₁ a * T / (S * (S + T)) :=
              div_nonneg (mul_nonneg (hp_nn u₁ hu1_mem a) hT_nn) (mul_nonneg hS_pos.le hST_pos.le)
            have h2_nn : 0 ≤ δ_trap * p u₂ a * T / (S * (S + T)) :=
              div_nonneg (mul_nonneg (mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu2_mem a)) hT_nn)
                (mul_nonneg hS_pos.le hST_pos.le)
            exact add_le_add (mul_le_mul_of_nonneg_left hG1 h1_nn)
              (mul_le_mul_of_nonneg_left hG2 h2_nn)
      _ = (S * T / (S * (S + T))) * MG := by dsimp only [S]; ring
      _ = T / (S + T) * MG := by field_simp [hS_pos.ne', hST_pos.ne']
  have htail : ‖∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
      (W j * p (pts j) a / (S + T)) • gradg (pts j)‖ ≤ T / (S + T) * MG := by
    calc
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
          (W j * p (pts j) a / (S + T)) • gradg (pts j)‖
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
            ‖(W j * p (pts j) a / (S + T)) • gradg (pts j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
            (W j * p (pts j) a / (S + T)) * ‖gradg (pts j)‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg (mul_nonneg (hW_pos j).le
                  (hp_nn (pts j) (hpts j) a)) hST_pos.le)]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
            (W j * p (pts j) a / (S + T)) * MG :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hG_le_MG j)
                  (div_nonneg (mul_nonneg (hW_pos j).le (hp_nn (pts j) (hpts j) a)) hST_pos.le)
      _ = T / (S + T) * MG := by rw [← Finset.sum_mul, ← Finset.sum_div]
  have hST_ge : pmin ≤ S + T := by linarith
  have hT_div : T / (S + T) ≤ (k : ℝ) * (δ * pmax) / pmin := by
    calc T / (S + T) ≤ ((k : ℝ) * (δ * pmax)) / (S + T) :=
          div_le_div_of_nonneg_right hT_le hST_pos.le
      _ ≤ ((k : ℝ) * (δ * pmax)) / pmin :=
          div_le_div_of_nonneg_left
            (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hδ_pos.le hpmax_pos.le))
            hpmin_pos hST_ge
  calc
    ‖((p u₁ a / (S + T) - p u₁ a / S) • gradg u₁ +
          (δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S) • gradg u₂) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
          (W j * p (pts j) a / (S + T)) • gradg (pts j)‖
        ≤ ‖(p u₁ a / (S + T) - p u₁ a / S) • gradg u₁ +
            (δ_trap * p u₂ a / (S + T) - δ_trap * p u₂ a / S) • gradg u₂‖ +
          ‖∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
            (W j * p (pts j) a / (S + T)) • gradg (pts j)‖ := norm_add_le _ _
    _ ≤ T / (S + T) * MG + T / (S + T) * MG := add_le_add hhead htail
    _ ≤ ((k : ℝ) * (δ * pmax) / pmin) * MG + ((k : ℝ) * (δ * pmax) / pmin) * MG :=
          add_le_add (mul_le_mul_of_nonneg_right hT_div hMG_pos.le)
            (mul_le_mul_of_nonneg_right hT_div hMG_pos.le)
    _ = 2 * (k : ℝ) * δ * pmax * MG / pmin := by ring

/-! ### Main Lemma D.2 theorems (`lem:non-const_estim`) -/

/-- **Lemma D.2 (`lem:non-const_estim`, open convex Bregman case)**: on any open convex domain
`Θ ⊆ E` (`[FiniteDimensional ℝ E]`) with a Bregman divergence loss `B_g`, if
`p(θ₁, a₁) p(θ₂, a₂) ≠ p(θ₂, a₁) p(θ₁, a₂)` for some `θ₁, θ₂ ∈ Θ` and outcomes `a₁, a₂`, then
there exists an admissible `Θ`-valued estimator `est` with `est a₁ ≠ est a₂`. -/
theorem exists_admissible_ne_of_nonproportional_open {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype A]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hopen : IsOpen Θ)
    {p : E → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {a₁ a₂ : A} {θ₁ θ₂ : E} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hdet : p θ₁ a₁ * p θ₂ a₂ ≠ p θ₂ a₁ * p θ₁ a₂) :
    ∃ est : A → E, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ := by
  classical
  have hθ_ne : θ₁ ≠ θ₂ := fun heq => hdet (by rw [heq, mul_comm])
  have : Nontrivial E := ⟨⟨θ₁, θ₂, hθ_ne⟩⟩
  -- WLOG `0 < p θ₁ a₁`
  suffices hmain : ∀ (u₁ u₂ : E), u₁ ∈ Θ → u₂ ∈ Θ → u₁ ≠ u₂ → 0 < p u₁ a₁ →
      p u₁ a₁ * p u₂ a₂ ≠ p u₂ a₁ * p u₁ a₂ →
      ∃ est : A → E, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ by
    by_cases hp11 : 0 < p θ₁ a₁
    · exact hmain θ₁ θ₂ h1 h2 hθ_ne hp11 hdet
    · have hp11_0 : p θ₁ a₁ = 0 := le_antisymm (not_lt.mp hp11) (hp_nn θ₁ h1 a₁)
      have hp21_ne : p θ₂ a₁ ≠ 0 := fun h0 => by simp [hp11_0, h0] at hdet
      have hp21_pos : 0 < p θ₂ a₁ := lt_of_le_of_ne (hp_nn θ₂ h2 a₁) (Ne.symm hp21_ne)
      exact hmain θ₂ θ₁ h2 h1 hθ_ne.symm hp21_pos (fun h => hdet (by linarith))
  intro u₁ u₂ hu₁ hu₂ hu_ne hp11_pos hdet'
  -- Build finite support `pts : Fin k → E` covering `{u₁, u₂}` plus one witness per extra outcome
  let active : Finset A := Finset.univ.filter fun a => ∃ θ ∈ Θ, 0 < p θ a
  let extra : Finset A := active.filter fun a => p u₁ a = 0 ∧ p u₂ a = 0
  let eExtra : Fin extra.card ≃ {a : A // a ∈ extra} := (extra.equivFin).symm
  let k : ℕ := 2 + extra.card
  let extraPt : {a : A // a ∈ extra} → E := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose
  have hextraPt_spec : ∀ a : {a : A // a ∈ extra},
      extraPt a ∈ Θ ∧ 0 < p (extraPt a) a.1 := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose_spec
  let pts : Fin k → E := fun j =>
    if hj0 : j.1 = 0 then u₁
    else if hj1 : j.1 = 1 then u₂
    else extraPt (eExtra ⟨j.1 - 2, by omega⟩)
  have hpts_mem : ∀ j : Fin k, pts j ∈ Θ := fun j => by
    dsimp only [pts]; split_ifs
    · exact hu₁
    · exact hu₂
    · exact (hextraPt_spec _).1
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hpts0 : pts j0 = u₁ := by simp [pts, j0]
  have hpts1 : pts j1 = u₂ := by simp [pts, j1]
  -- Choose radii `rad j > 0` with `closedBall (pts j) (rad j) ⊆ Θ` and `rad j < ‖u₁ - u₂‖ / 2`
  have hr_ex : ∀ j : Fin k, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (pts j) r ⊆ Θ ∧
      r < ‖u₁ - u₂‖ / 2 := fun j => by
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen (pts j) (hpts_mem j)
    have hdu : 0 < ‖u₁ - u₂‖ / 2 := by
      have : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
      linarith
    let r := min (r₀ / 2) (‖u₁ - u₂‖ / 4)
    refine ⟨r, lt_min (by linarith) (by linarith), ?_, (min_le_right _ _).trans_lt (by linarith)⟩
    intro x hx
    exact hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))))
  let rad : Fin k → ℝ := fun j => (hr_ex j).choose
  have hrad_pos : ∀ j, 0 < rad j := fun j => (hr_ex j).choose_spec.1
  have hrad_sub : ∀ j, Metric.closedBall (pts j) (rad j) ⊆ Θ := fun j => (hr_ex j).choose_spec.2.1
  have hrad_lt : ∀ j, rad j < ‖u₁ - u₂‖ / 2 := fun j => (hr_ex j).choose_spec.2.2
  have hm_ex : ∀ j : Fin k, ∃ m : ℝ, 0 < m ∧
      ∀ (q : Fin k → ℝ), (∀ i, 0 ≤ q i) → (∑ i, q i = 1) →
        (∑ i, q i * bregmanDiv g gradg (pts j) (pts i) < q j * m) →
        ∃ xstar ∈ Metric.ball (pts j) (rad j),
          (∀ y ∈ Θ, ∑ i, q i * bregmanDiv g gradg xstar (pts i) ≤
            ∑ i, q i * bregmanDiv g gradg y (pts i)) ∧
          (∀ y ∈ Θ, ∑ i, q i * bregmanDiv g gradg y (pts i) ≤
            ∑ i, q i * bregmanDiv g gradg xstar (pts i) → y = xstar) ∧
          gradg xstar = ∑ i, q i • gradg (pts i) := fun j => by
    obtain ⟨m, hm_pos, hm_prop⟩ :=
      existsUnique_min_in_ball_of_concentrated hg hopen (hrad_pos j) (hrad_sub j)
    exact ⟨m, hm_pos, fun q hq_nn hq_sum hconc => hm_prop pts q j hpts_mem rfl hq_nn hq_sum hconc⟩
  let mVec : Fin k → ℝ := fun j => (hm_ex j).choose
  have hm_pos : ∀ j, 0 < mVec j := fun j => (hm_ex j).choose_spec.1
  -- Opaque positive bounds `m0`, `MB`, `pmax`, `pmin`, `MG`
  have hm0_ex : ∃ m0 : ℝ, 0 < m0 ∧ ∀ j, m0 ≤ mVec j := by
    obtain ⟨jm, _, hjm⟩ := Finset.exists_min_image Finset.univ mVec Finset.univ_nonempty
    exact ⟨mVec jm, hm_pos jm, fun j => hjm j (Finset.mem_univ j)⟩
  obtain ⟨m0, hm0_pos, hm0_le⟩ := hm0_ex
  have hMB_ex : ∃ MB : ℝ, 0 < MB ∧ ∀ i j : Fin k, bregmanDiv g gradg (pts i) (pts j) ≤ MB := by
    refine ⟨(∑ i : Fin k, ∑ j : Fin k, bregmanDiv g gradg (pts i) (pts j)) + 1, ?_, fun i j => ?_⟩
    · have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, bregmanDiv g gradg (pts i) (pts j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          bregmanDiv_nonneg hg (hpts_mem i) (hpts_mem j)
      linarith
    · have h1 : bregmanDiv g gradg (pts i) (pts j) ≤ ∑ j', bregmanDiv g gradg (pts i) (pts j') :=
        Finset.single_le_sum (f := fun j' => bregmanDiv g gradg (pts i) (pts j'))
          (fun j' _ => bregmanDiv_nonneg hg (hpts_mem i) (hpts_mem j')) (Finset.mem_univ j)
      have h2 : ∑ j', bregmanDiv g gradg (pts i) (pts j') ≤
          ∑ i', ∑ j', bregmanDiv g gradg (pts i') (pts j') :=
        Finset.single_le_sum (f := fun i' => ∑ j', bregmanDiv g gradg (pts i') (pts j'))
          (fun i' _ => Finset.sum_nonneg fun j' _ =>
            bregmanDiv_nonneg hg (hpts_mem i') (hpts_mem j')) (Finset.mem_univ i)
      linarith
  obtain ⟨MB, hMB_pos, hB_le_MB⟩ := hMB_ex
  have hpmax_ex : ∃ pmax : ℝ, 0 < pmax ∧ ∀ (j : Fin k) (a : A), p (pts j) a ≤ pmax := by
    refine ⟨(∑ j : Fin k, ∑ a : A, p (pts j) a) + 1, ?_, fun j a => ?_⟩
    · have hnn : 0 ≤ ∑ j : Fin k, ∑ a : A, p (pts j) a :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => hp_nn (pts j) (hpts_mem j) a
      linarith
    · have h1 : p (pts j) a ≤ ∑ a', p (pts j) a' :=
        Finset.single_le_sum (f := fun a' => p (pts j) a')
          (fun a' _ => hp_nn (pts j) (hpts_mem j) a') (Finset.mem_univ a)
      have h2 : ∑ a', p (pts j) a' ≤ ∑ j', ∑ a', p (pts j') a' :=
        Finset.single_le_sum (f := fun j' => ∑ a', p (pts j') a')
          (fun j' _ => Finset.sum_nonneg fun a' _ =>
            hp_nn (pts j') (hpts_mem j') a') (Finset.mem_univ j)
      linarith
  obtain ⟨pmax, hpmax_pos, hp_le_pmax⟩ := hpmax_ex
  have hpmin_ex : ∃ pmin : ℝ, 0 < pmin ∧
      ∀ (j : Fin k) (a : A), 0 < p (pts j) a → pmin ≤ p (pts j) a := by
    let nzPairs : Finset (Fin k × A) := Finset.univ.filter fun ja => 0 < p (pts ja.1) ja.2
    have hnz_ne : nzPairs.Nonempty := ⟨(j0, a₁), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [hpts0] using hp11_pos⟩⟩
    obtain ⟨ja0, hja0_mem, hja0_min⟩ :=
      nzPairs.exists_min_image (fun ja => p (pts ja.1) ja.2) hnz_ne
    exact ⟨p (pts ja0.1) ja0.2, (Finset.mem_filter.mp hja0_mem).2, fun j a hpos =>
      hja0_min (j, a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)⟩
  obtain ⟨pmin, hpmin_pos, hpmin_le⟩ := hpmin_ex
  have hMG_ex : ∃ MG : ℝ, 0 < MG ∧ ∀ j : Fin k, ‖gradg (pts j)‖ ≤ MG := by
    refine ⟨(∑ j : Fin k, ‖gradg (pts j)‖) + 1, ?_, fun j => ?_⟩
    · have hnn : 0 ≤ ∑ j : Fin k, ‖gradg (pts j)‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
      linarith
    · have h1 : ‖gradg (pts j)‖ ≤ ∑ j', ‖gradg (pts j')‖ :=
        Finset.single_le_sum (f := fun j' => ‖gradg (pts j')‖)
          (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
      linarith
  obtain ⟨MG, hMG_pos, hG_le_MG⟩ := hMG_ex
  -- Choose decay parameters `δ_trap` and `δ`
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_trap_ex : ∃ δ_trap : ℝ, 0 < δ_trap ∧ δ_trap ≤ 1 / 2 ∧
      δ_trap ≤ pmin * m0 / (4 * (k : ℝ) * pmax * MB) :=
    ⟨min (1 / 2) (pmin * m0 / (4 * (k : ℝ) * pmax * MB)),
      lt_min (by norm_num) (div_pos (mul_pos hpmin_pos hm0_pos)
        (mul_pos (mul_pos (mul_pos (by norm_num) hk_pos) hpmax_pos) hMB_pos)),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ_trap, hδ_trap_pos, hδ_trap_half, hδ_trap_bound⟩ := hδ_trap_ex
  let gap0 : ℝ :=
    if 0 < p u₁ a₂ then
      (δ_trap * |p u₁ a₁ * p u₂ a₂ - p u₂ a₁ * p u₁ a₂| /
        ((p u₁ a₁ + δ_trap * p u₂ a₁) * (p u₁ a₂ + δ_trap * p u₂ a₂))) *
        ‖gradg u₂ - gradg u₁‖
    else 1
  have hgap0_pos : 0 < gap0 := by
    dsimp only [gap0]
    split_ifs with hp12
    · have hdet_pos : 0 < |p u₁ a₁ * p u₂ a₂ - p u₂ a₁ * p u₁ a₂| :=
        abs_pos.mpr (sub_ne_zero.mpr hdet')
      have hgrad_pos : 0 < ‖gradg u₂ - gradg u₁‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (bregmanGenerator_grad_ne hg hu₂ hu₁ hu_ne.symm))
      have hd1 : 0 < p u₁ a₁ + δ_trap * p u₂ a₁ :=
        add_pos_of_pos_of_nonneg hp11_pos (mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu₂ a₁))
      have hd2 : 0 < p u₁ a₂ + δ_trap * p u₂ a₂ :=
        add_pos_of_pos_of_nonneg hp12 (mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu₂ a₂))
      exact mul_pos (div_pos (mul_pos hδ_trap_pos hdet_pos) (mul_pos hd1 hd2)) hgrad_pos
    · exact zero_lt_one
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_trap ∧ δ ≤ gap0 * pmin / (8 * (k : ℝ) * pmax * MG) :=
    ⟨min δ_trap (gap0 * pmin / (8 * (k : ℝ) * pmax * MG)),
      lt_min hδ_trap_pos (div_pos (mul_pos hgap0_pos hpmin_pos)
        (mul_pos (mul_pos (mul_pos (by norm_num) hk_pos) hpmax_pos) hMG_pos)),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ_pos, hδ_le_trap, hδ_gap⟩ := hδ_ex
  have hδ_lt1 : δ ≤ 1 := by linarith
  -- Weights `W`: `W 0 = 1`, `W 1 = δ_trap`, `W j = δ ^ j` for `j ≥ 2`
  let W : Fin k → ℝ := fun j =>
    if j.1 = 0 then 1 else if j.1 = 1 then δ_trap else δ ^ j.1
  have hW_pos : ∀ j : Fin k, 0 < W j := fun j => by
    dsimp only [W]; split_ifs
    · exact zero_lt_one
    · exact hδ_trap_pos
    · exact pow_pos hδ_pos _
  have hW0 : W j0 = 1 := by simp [W, j0]
  have hW1 : W j1 = δ_trap := by simp [W, j1]
  have hW_tail : ∀ j : Fin k, 2 ≤ j.1 → W j ≤ δ := fun j hj2 => by
    have hne0 : j.1 ≠ 0 := by omega
    have hne1 : j.1 ≠ 1 := by omega
    simp only [W, hne0, hne1, ↓reduceIte]
    calc δ ^ j.1 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_lt1 (by omega)
      _ = δ := pow_one δ
  have hW_tail_le : ∀ (j₀ j : Fin k), j₀.1 < j.1 → W j ≤ δ_trap * W j₀ := fun j₀ j hlt => by
    dsimp only [W]
    by_cases h0 : j₀.1 = 0
    · have hj_ne0 : j.1 ≠ 0 := by omega
      simp only [h0, ↓reduceIte, hj_ne0, mul_one]
      split_ifs with hj1
      · exact le_rfl
      · calc δ ^ j.1 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_lt1 (by omega)
          _ = δ := pow_one δ
          _ ≤ δ_trap := hδ_le_trap
    · by_cases h1' : j₀.1 = 1
      · have hj_ne0 : j.1 ≠ 0 := by omega
        have hj_ne1 : j.1 ≠ 1 := by omega
        simp only [h1', ↓reduceIte, hj_ne0, hj_ne1]
        calc δ ^ j.1 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ_pos.le hδ_lt1 (by omega)
          _ = δ * δ := sq δ
          _ ≤ δ_trap * δ_trap := mul_le_mul hδ_le_trap hδ_le_trap hδ_pos.le hδ_trap_pos.le
      · have hj_ne0 : j.1 ≠ 0 := by omega
        have hj_ne1 : j.1 ≠ 1 := by omega
        simp only [h0, h1', ↓reduceIte, hj_ne0, hj_ne1]
        calc δ ^ j.1 ≤ δ ^ (j₀.1 + 1) := pow_le_pow_of_le_one hδ_pos.le hδ_lt1 (by omega)
          _ = δ * δ ^ j₀.1 := by rw [pow_succ, mul_comm]
          _ ≤ δ_trap * δ ^ j₀.1 := mul_le_mul_of_nonneg_right hδ_le_trap (pow_nonneg hδ_pos.le _)
  -- Every active outcome has a positive-probability point among `pts`
  have hact_ex : ∀ a ∈ active, ∃ j : Fin k, 0 < p (pts j) a := by
    intro a ha
    by_cases hp1 : 0 < p u₁ a
    · exact ⟨j0, by simpa [hpts0] using hp1⟩
    · by_cases hp2 : 0 < p u₂ a
      · exact ⟨j1, by simpa [hpts1] using hp2⟩
      · have hex : a ∈ extra := Finset.mem_filter.mpr ⟨ha,
          le_antisymm (not_lt.mp hp1) (hp_nn u₁ hu₁ a),
          le_antisymm (not_lt.mp hp2) (hp_nn u₂ hu₂ a)⟩
        let idx := eExtra.symm ⟨a, hex⟩
        refine ⟨⟨2 + idx.1, by omega⟩, ?_⟩
        have hpt : pts ⟨2 + idx.1, by omega⟩ = extraPt ⟨a, hex⟩ := by
          simp only [pts]
          have hne0 : 2 + idx.1 ≠ 0 := by omega
          have hne1 : 2 + idx.1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hfin : (⟨2 + idx.1 - 2, by omega⟩ : Fin extra.card) = idx := by ext; simp
          rw [hfin, Equiv.apply_symm_apply]
        rw [hpt]
        exact (hextraPt_spec ⟨a, hex⟩).2
  have hopt_act : ∀ a ∈ active,
      ∃ (j₀ : Fin k) (xstar : E),
        0 < p (pts j₀) a ∧
        (∀ j : Fin k, j.1 < j₀.1 → p (pts j) a = 0) ∧
        xstar ∈ Metric.ball (pts j₀) (rad j₀) ∧
        (let Z := ∑ j : Fin k, W j * p (pts j) a
         (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) ≤
           ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j)) ∧
         (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j) ≤
           ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) → y = xstar) ∧
         gradg xstar = ∑ j : Fin k, (W j * p (pts j) a / Z) • gradg (pts j)) :=
    fun a ha => exists_active_opt_of_decay hg hp_nn hpts_mem hW_pos hm0_pos hMB_pos hpmax_pos
      hpmin_pos hδ_trap_pos hm0_le hB_le_MB hp_le_pmax hpmin_le hδ_trap_bound hW_tail_le
      (fun j => (hm_ex j).choose_spec.2) (hact_ex a ha)
  let est : A → E := fun a =>
    if ha : a ∈ active then (hopt_act a ha).choose_spec.choose else u₁
  have hest_mem : ∀ a, est a ∈ Θ := fun a => by
    dsimp only [est]
    split_ifs with ha
    · exact hrad_sub _ (Metric.ball_subset_closedBall (hopt_act a ha).choose_spec.choose_spec.2.2.1)
    · exact hu₁
  have hadm : IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est :=
    admissible_of_unique_active_min hp_nn hpts_mem hW_pos hest_mem
      (fun a ha y hy => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simpa only [est, ha', ↓reduceDIte] using
          (hopt_act a ha').choose_spec.choose_spec.2.2.2.1 y hy)
      (fun a ha y hy hle => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simp only [est, ha', ↓reduceDIte] at hle ⊢
        exact (hopt_act a ha').choose_spec.choose_spec.2.2.2.2.1 y hy hle)
  -- Show `est a₁ ≠ est a₂`
  have ha₁_act : a₁ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hp11_pos⟩
  have ha₂_act : a₂ ∈ active := by
    by_cases hp12 : 0 < p u₁ a₂
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hp12⟩
    · have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_ne : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, hu₂,
        lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hp22_ne)⟩
  have hne_est : est a₁ ≠ est a₂ := by
    let j₁_idx : Fin k := (hopt_act a₁ ha₁_act).choose
    let j₂_idx : Fin k := (hopt_act a₂ ha₂_act).choose
    let x₁ : E := (hopt_act a₁ ha₁_act).choose_spec.choose
    let x₂ : E := (hopt_act a₂ ha₂_act).choose_spec.choose
    have hsp₁ : 0 < p (pts j₁_idx) a₁ ∧
        (∀ j : Fin k, j.1 < j₁_idx.1 → p (pts j) a₁ = 0) ∧
        x₁ ∈ Metric.ball (pts j₁_idx) (rad j₁_idx) ∧
        (let Z := ∑ j : Fin k, W j * p (pts j) a₁
         (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a₁) * bregmanDiv g gradg x₁ (pts j) ≤
           ∑ j : Fin k, (W j * p (pts j) a₁) * bregmanDiv g gradg y (pts j)) ∧
         (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a₁) * bregmanDiv g gradg y (pts j) ≤
           ∑ j : Fin k, (W j * p (pts j) a₁) * bregmanDiv g gradg x₁ (pts j) → y = x₁) ∧
         gradg x₁ = ∑ j : Fin k, (W j * p (pts j) a₁ / Z) • gradg (pts j)) :=
      (hopt_act a₁ ha₁_act).choose_spec.choose_spec
    have hsp₂ : 0 < p (pts j₂_idx) a₂ ∧
        (∀ j : Fin k, j.1 < j₂_idx.1 → p (pts j) a₂ = 0) ∧
        x₂ ∈ Metric.ball (pts j₂_idx) (rad j₂_idx) ∧
        (let Z := ∑ j : Fin k, W j * p (pts j) a₂
         (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a₂) * bregmanDiv g gradg x₂ (pts j) ≤
           ∑ j : Fin k, (W j * p (pts j) a₂) * bregmanDiv g gradg y (pts j)) ∧
         (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a₂) * bregmanDiv g gradg y (pts j) ≤
           ∑ j : Fin k, (W j * p (pts j) a₂) * bregmanDiv g gradg x₂ (pts j) → y = x₂) ∧
         gradg x₂ = ∑ j : Fin k, (W j * p (pts j) a₂ / Z) • gradg (pts j)) :=
      (hopt_act a₂ ha₂_act).choose_spec.choose_spec
    have hj₁_eq : j₁_idx = j0 := by
      ext; by_contra hne0
      have h0 := hsp₁.2.1 j0 (Nat.pos_of_ne_zero hne0)
      rw [hpts0] at h0; linarith
    have hest₁_eq : est a₁ = x₁ := by simp [est, ha₁_act, x₁]
    have hest₂_eq : est a₂ = x₂ := by simp [est, ha₂_act, x₂]
    by_cases hp12 : 0 < p u₁ a₂
    · -- Case B: both `a₁, a₂` have `firstIdx = j0`; compare `gradg` via `grad_approx_two_point`
      intro heq
      have hgrad_same : gradg (est a₁) = gradg (est a₂) := congrArg gradg heq
      rw [hest₁_eq, hest₂_eq, hsp₁.2.2.2.2.2, hsp₂.2.2.2.2.2] at hgrad_same
      let S₁ := p u₁ a₁ + δ_trap * p u₂ a₁
      let S₂ := p u₁ a₂ + δ_trap * p u₂ a₂
      have hS₁_pos : 0 < S₁ :=
        add_pos_of_pos_of_nonneg hp11_pos (mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu₂ a₁))
      have hS₂_pos : 0 < S₂ :=
        add_pos_of_pos_of_nonneg hp12 (mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu₂ a₂))
      have hS₁_ge : pmin ≤ S₁ := by
        have h1' : pmin ≤ p u₁ a₁ := by
          simpa [hpts0] using hpmin_le j0 a₁ (by simpa [hpts0] using hp11_pos)
        have := mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu₂ a₁); linarith
      have hS₂_ge : pmin ≤ S₂ := by
        have h1' : pmin ≤ p u₁ a₂ := by
          simpa [hpts0] using hpmin_le j0 a₂ (by simpa [hpts0] using hp12)
        have := mul_nonneg hδ_trap_pos.le (hp_nn u₂ hu₂ a₂); linarith
      have ha1 := grad_approx_two_point (by omega) hp_nn hpts_mem hW_pos hpts0 hpts1
        hδ_trap_pos hδ_pos hpmax_pos hpmin_pos hMG_pos hW0 hW1 hW_tail hp_le_pmax hG_le_MG hS₁_ge
      have ha2 := grad_approx_two_point (by omega) hp_nn hpts_mem hW_pos hpts0 hpts1
        hδ_trap_pos hδ_pos hpmax_pos hpmin_pos hMG_pos hW0 hW1 hW_tail hp_le_pmax hG_le_MG hS₂_ge
      let v1 : E := (p u₁ a₁ / S₁) • gradg u₁ + (δ_trap * p u₂ a₁ / S₁) • gradg u₂
      let v2 : E := (p u₁ a₂ / S₂) • gradg u₁ + (δ_trap * p u₂ a₂ / S₂) • gradg u₂
      have hv12 : ‖v1 - v2‖ = gap0 := by
        have hdiff : v1 - v2 =
            (δ_trap * (p u₂ a₁ * p u₁ a₂ - p u₁ a₁ * p u₂ a₂) / (S₁ * S₂)) •
              (gradg u₂ - gradg u₁) := by
          dsimp only [v1, v2]
          have h1c : p u₁ a₁ / S₁ - p u₁ a₂ / S₂ =
              -(δ_trap * (p u₂ a₁ * p u₁ a₂ - p u₁ a₁ * p u₂ a₂) / (S₁ * S₂)) := by
            field_simp [hS₁_pos.ne', hS₂_pos.ne']; dsimp only [S₁, S₂]; ring
          have h2c : δ_trap * p u₂ a₁ / S₁ - δ_trap * p u₂ a₂ / S₂ =
              δ_trap * (p u₂ a₁ * p u₁ a₂ - p u₁ a₁ * p u₂ a₂) / (S₁ * S₂) := by
            field_simp [hS₁_pos.ne', hS₂_pos.ne']; dsimp only [S₁, S₂]; ring
          have hexp : ((p u₁ a₁ / S₁) • gradg u₁ + (δ_trap * p u₂ a₁ / S₁) • gradg u₂) -
              ((p u₁ a₂ / S₂) • gradg u₁ + (δ_trap * p u₂ a₂ / S₂) • gradg u₂) =
              (p u₁ a₁ / S₁ - p u₁ a₂ / S₂) • gradg u₁ +
                (δ_trap * p u₂ a₁ / S₁ - δ_trap * p u₂ a₂ / S₂) • gradg u₂ := by
            simp only [sub_smul]; abel
          rw [hexp, h1c, h2c, neg_smul, smul_sub]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hδ_trap_pos,
          abs_of_pos (mul_pos hS₁_pos hS₂_pos), abs_sub_comm]
        simp [gap0, hp12, S₁, S₂]
      let g1 := ∑ j : Fin k, (W j * p (pts j) a₁ / ∑ i : Fin k, W i * p (pts i) a₁) • gradg (pts j)
      let g2 := ∑ j : Fin k, (W j * p (pts j) a₂ / ∑ i : Fin k, W i * p (pts i) a₂) • gradg (pts j)
      have htri : ‖v1 - v2‖ ≤ ‖g1 - v1‖ + ‖g2 - v2‖ := by
        have : v1 - v2 = (g2 - v2) - (g1 - v1) := by dsimp only [g1, g2]; rw [hgrad_same]; abel
        rw [this]
        calc ‖(g2 - v2) - (g1 - v1)‖ ≤ ‖g2 - v2‖ + ‖g1 - v1‖ := norm_sub_le _ _
          _ = ‖g1 - v1‖ + ‖g2 - v2‖ := add_comm _ _
      have hden_pos : 0 < 8 * (k : ℝ) * pmax * MG :=
        mul_pos (mul_pos (mul_pos (by norm_num) hk_pos) hpmax_pos) hMG_pos
      have hmul : δ * (8 * (k : ℝ) * pmax * MG) ≤ gap0 * pmin := (le_div_iff₀ hden_pos).mp hδ_gap
      have hhalf_gap : 4 * (k : ℝ) * δ * pmax * MG / pmin ≤ gap0 / 2 := by
        rw [div_le_div_iff₀ hpmin_pos zero_lt_two]; linarith
      have ha1' : ‖g1 - v1‖ ≤ 2 * (k : ℝ) * δ * pmax * MG / pmin := ha1
      have ha2' : ‖g2 - v2‖ ≤ 2 * (k : ℝ) * δ * pmax * MG / pmin := ha2
      have hsum4 : 2 * (k : ℝ) * δ * pmax * MG / pmin + 2 * (k : ℝ) * δ * pmax * MG / pmin =
          4 * (k : ℝ) * δ * pmax * MG / pmin := by ring
      rw [hv12] at htri
      linarith
    · -- Case A: `p u₁ a₂ = 0`, so `j₂_idx = j1`; disjoint balls around `u₁` and `u₂`
      have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_pos : 0 < p u₂ a₂ := by
        have hne0 : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
        exact lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hne0)
      have hj₂_eq : j₂_idx = j1 := by
        ext
        have hne0 : j₂_idx.1 ≠ 0 := fun h0 => by
          have heq0 : j₂_idx = j0 := Fin.ext h0
          have hp := hsp₂.1; rw [heq0, hpts0] at hp; linarith
        by_contra hne1
        have hlt : j1.1 < j₂_idx.1 := by simp only [j1] at hne1 ⊢; omega
        have h0 := hsp₂.2.1 j1 hlt; rw [hpts1] at h0; linarith
      intro heq
      have hb₁ : est a₁ ∈ Metric.ball u₁ (rad j0) := by
        rw [hest₁_eq]; have hb := hsp₁.2.2.1; rw [hj₁_eq, hpts0] at hb; exact hb
      have hb₂ : est a₂ ∈ Metric.ball u₂ (rad j1) := by
        rw [hest₂_eq]; have hb := hsp₂.2.2.1; rw [hj₂_eq, hpts1] at hb; exact hb
      rw [← heq] at hb₂
      have hd1 : dist (est a₁) u₁ < ‖u₁ - u₂‖ / 2 := (Metric.mem_ball.mp hb₁).trans (hrad_lt j0)
      have hd2 : dist (est a₁) u₂ < ‖u₁ - u₂‖ / 2 := (Metric.mem_ball.mp hb₂).trans (hrad_lt j1)
      have htri : dist u₁ u₂ ≤ dist u₁ (est a₁) + dist (est a₁) u₂ := dist_triangle _ _ _
      rw [dist_comm u₁ (est a₁), dist_eq_norm] at htri
      linarith
  exact ⟨est, hadm, hne_est⟩

/-- **Lemma D.2 (`lem:non-const_estim`, arbitrary convex least-squares case)**: on any convex
domain `Θ ⊆ E` under least-squares loss, if `p(θ₁, a₁) p(θ₂, a₂) ≠ p(θ₂, a₁) p(θ₁, a₂)` for some
`θ₁, θ₂ ∈ Θ`, then there exists an admissible `Θ`-valued estimator `est` with `est a₁ ≠ est a₂`. -/
theorem exists_admissible_ne_of_nonproportional_leastSquares {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype A]
    {Θ : Set E} (hΘ : Convex ℝ Θ)
    {p : E → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {a₁ a₂ : A} {θ₁ θ₂ : E} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hdet : p θ₁ a₁ * p θ₂ a₂ ≠ p θ₂ a₁ * p θ₁ a₂) :
    ∃ est : A → E, IsAdmissibleEstimator p Θ leastSquaresLoss est ∧ est a₁ ≠ est a₂ := by
  classical
  have hθ_ne : θ₁ ≠ θ₂ := fun heq => hdet (by rw [heq, mul_comm])
  let active : Finset A := Finset.univ.filter fun a => ∃ θ ∈ Θ, 0 < p θ a
  let extra : Finset A := active.filter fun a => p θ₁ a = 0 ∧ p θ₂ a = 0
  let eExtra : Fin extra.card ≃ {a : A // a ∈ extra} := (extra.equivFin).symm
  let k : ℕ := 2 + extra.card
  let extraPt : {a : A // a ∈ extra} → E := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose
  have hextraPt_spec : ∀ a : {a : A // a ∈ extra},
      extraPt a ∈ Θ ∧ 0 < p (extraPt a) a.1 := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose_spec
  let pts : Fin k → E := fun j =>
    if hj0 : j.1 = 0 then θ₁
    else if hj1 : j.1 = 1 then θ₂
    else extraPt (eExtra ⟨j.1 - 2, by omega⟩)
  have hpts_mem : ∀ j : Fin k, pts j ∈ Θ := fun j => by
    dsimp only [pts]; split_ifs
    · exact h1
    · exact h2
    · exact (hextraPt_spec _).1
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hpts0 : pts j0 = θ₁ := by simp [pts, j0]
  have hpts1 : pts j1 = θ₂ := by simp [pts, j1]
  have hp1_pos : 0 < p θ₁ a₁ + p θ₂ a₁ := by
    have hne : p θ₁ a₁ + p θ₂ a₁ ≠ 0 := by
      intro h0
      have h10 : p θ₁ a₁ = 0 := by linarith [hp_nn θ₁ h1 a₁, hp_nn θ₂ h2 a₁]
      have h20 : p θ₂ a₁ = 0 := by linarith [hp_nn θ₁ h1 a₁, hp_nn θ₂ h2 a₁]
      simp [h10, h20] at hdet
    exact lt_of_le_of_ne (add_nonneg (hp_nn θ₁ h1 a₁) (hp_nn θ₂ h2 a₁)) (Ne.symm hne)
  have hp2_pos : 0 < p θ₁ a₂ + p θ₂ a₂ := by
    have hne : p θ₁ a₂ + p θ₂ a₂ ≠ 0 := by
      intro h0
      have h10 : p θ₁ a₂ = 0 := by linarith [hp_nn θ₁ h1 a₂, hp_nn θ₂ h2 a₂]
      have h20 : p θ₂ a₂ = 0 := by linarith [hp_nn θ₁ h1 a₂, hp_nn θ₂ h2 a₂]
      simp [h10, h20] at hdet
    exact lt_of_le_of_ne (add_nonneg (hp_nn θ₁ h1 a₂) (hp_nn θ₂ h2 a₂)) (Ne.symm hne)
  let mu (ε : ℝ) (a : A) : E :=
    let W : Fin k → ℝ := fun j => if j.1 < 2 then 1 else ε
    let Z : ℝ := ∑ j : Fin k, W j * p (pts j) a
    ∑ j : Fin k, (W j * p (pts j) a / Z) • pts j
  have hmu0_ne : mu 0 a₁ ≠ mu 0 a₂ := by
    have heval (a : A) (hpos : 0 < p θ₁ a + p θ₂ a) :
        mu 0 a = (p θ₁ a / (p θ₁ a + p θ₂ a)) • θ₁ + (p θ₂ a / (p θ₁ a + p θ₂ a)) • θ₂ := by
      dsimp only [mu]
      have hpart : Finset.univ = ({j0, j1} : Finset (Fin k)) ∪
          Finset.univ.filter (fun j : Fin k => 2 ≤ j.1) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : j.1 = 0
        · left; left; exact Fin.ext h0
        · by_cases h1' : j.1 = 1
          · left; right; exact Fin.ext h1'
          · right; omega
      have hdisj : Disjoint ({j0, j1} : Finset (Fin k))
          (Finset.univ.filter (fun j : Fin k => 2 ≤ j.1)) := by
        rw [Finset.disjoint_left]
        intro j hj h2'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2'
        rcases hj with rfl | rfl <;> simp [j0, j1] at h2'
      have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      have hZ : ∑ j : Fin k, (if j.1 < 2 then (1 : ℝ) else 0) * p (pts j) a = p θ₁ a + p θ₂ a := by
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj, Finset.sum_pair hj01]
        have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
            (if j.1 < 2 then (1 : ℝ) else 0) * p (pts j) a = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
            simp [show ¬ j.1 < 2 by omega]
        rw [htail, add_zero, hpts0, hpts1]
        simp [j0, j1]
      rw [hZ]
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_pair hj01]
      have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
          ((if j.1 < 2 then (1 : ℝ) else 0) * p (pts j) a / (p θ₁ a + p θ₂ a)) • pts j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
          simp [show ¬ j.1 < 2 by omega]
      rw [htail, add_zero, hpts0, hpts1]
      simp [j0, j1]
    rw [heval a₁ hp1_pos, heval a₂ hp2_pos]
    intro heq
    have hdiff : (p θ₁ a₁ / (p θ₁ a₁ + p θ₂ a₁) - p θ₁ a₂ / (p θ₁ a₂ + p θ₂ a₂)) •
        (θ₁ - θ₂) = 0 := by
      have hc : p θ₂ a₁ / (p θ₁ a₁ + p θ₂ a₁) - p θ₂ a₂ / (p θ₁ a₂ + p θ₂ a₂) =
          -(p θ₁ a₁ / (p θ₁ a₁ + p θ₂ a₁) - p θ₁ a₂ / (p θ₁ a₂ + p θ₂ a₂)) := by
        field_simp [hp1_pos.ne', hp2_pos.ne']; ring
      have h0 : ((p θ₁ a₁ / (p θ₁ a₁ + p θ₂ a₁)) • θ₁ + (p θ₂ a₁ / (p θ₁ a₁ + p θ₂ a₁)) • θ₂) -
          ((p θ₁ a₂ / (p θ₁ a₂ + p θ₂ a₂)) • θ₁ + (p θ₂ a₂ / (p θ₁ a₂ + p θ₂ a₂)) • θ₂) = 0 :=
        sub_eq_zero.mpr heq
      have h1' : (p θ₁ a₁ / (p θ₁ a₁ + p θ₂ a₁) - p θ₁ a₂ / (p θ₁ a₂ + p θ₂ a₂)) • θ₁ +
          (p θ₂ a₁ / (p θ₁ a₁ + p θ₂ a₁) - p θ₂ a₂ / (p θ₁ a₂ + p θ₂ a₂)) • θ₂ = 0 := by
        simpa only [sub_smul] using (by rw [← h0]; abel : _ = _)
      rw [hc, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1'
      exact h1'
    have hcoeff0 : p θ₁ a₁ / (p θ₁ a₁ + p θ₂ a₁) - p θ₁ a₂ / (p θ₁ a₂ + p θ₂ a₂) = 0 :=
      (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hθ_ne)
    apply hdet
    field_simp [hp1_pos.ne', hp2_pos.ne'] at hcoeff0
    linarith
  have hcont_mu (a : A) (hpos : 0 < p θ₁ a + p θ₂ a) : ContinuousAt (fun ε => mu ε a) 0 := by
    dsimp only [mu]
    have hZ_cont : ContinuousAt (fun ε => ∑ j : Fin k, (if j.1 < 2 then (1 : ℝ) else ε) *
        p (pts j) a) 0 := by
      have hsum : ∀ s : Finset (Fin k),
          ContinuousAt (fun ε => ∑ j ∈ s, (if j.1 < 2 then (1 : ℝ) else ε) * p (pts j) a) 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          refine ContinuousAt.add ?_ ih
          by_cases hlt : j.1 < 2
          · simp only [hlt, ↓reduceIte, one_mul]; exact continuousAt_const
          · simp only [hlt, ↓reduceIte]; exact continuousAt_id.mul continuousAt_const
      exact hsum Finset.univ
    have hZ0 : (∑ j : Fin k, (if j.1 < 2 then (1 : ℝ) else (0 : ℝ)) * p (pts j) a) ≠ 0 := by
      have hle : p θ₁ a + p θ₂ a ≤
          ∑ j : Fin k, (if j.1 < 2 then (1 : ℝ) else (0 : ℝ)) * p (pts j) a := by
        have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {j0, j1}) (t := Finset.univ)
          (f := fun j : Fin k => (if j.1 < 2 then (1 : ℝ) else (0 : ℝ)) * p (pts j) a)
          (Finset.subset_univ _) (fun j _ _ => by split_ifs <;> simp [hp_nn (pts j) (hpts_mem j) a])
        rw [Finset.sum_pair hj01, hpts0, hpts1] at hsub
        simpa [j0, j1] using hsub
      linarith
    have hsum_mu : ∀ s : Finset (Fin k),
        ContinuousAt (fun ε => ∑ j ∈ s,
          ((if j.1 < 2 then (1 : ℝ) else ε) * p (pts j) a /
            ∑ i : Fin k, (if i.1 < 2 then (1 : ℝ) else ε) * p (pts i) a) • pts j) 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        refine ContinuousAt.add (ContinuousAt.smul (ContinuousAt.div ?_ hZ_cont hZ0)
          continuousAt_const) ih
        by_cases hlt : j.1 < 2
        · simp only [hlt, ↓reduceIte, one_mul]; exact continuousAt_const
        · simp only [hlt, ↓reduceIte]; exact continuousAt_id.mul continuousAt_const
    exact hsum_mu Finset.univ
  have hdiff_cont : ContinuousAt (fun ε => ‖mu ε a₁ - mu ε a₂‖) 0 :=
    ((hcont_mu a₁ hp1_pos).sub (hcont_mu a₂ hp2_pos)).norm
  have hpos0 : 0 < ‖mu 0 a₁ - mu 0 a₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hmu0_ne)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ‖mu ε a₁ - mu ε a₂‖ :=
    hdiff_cont.eventually (Ioi_mem_nhds hpos0)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hne_ε : mu ε a₁ ≠ mu ε a₂ := by
    have hlt : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith
    exact sub_ne_zero.mp (norm_pos_iff.mp (hr hlt))
  let W : Fin k → ℝ := fun j => if j.1 < 2 then 1 else ε
  have hW_pos : ∀ j : Fin k, 0 < W j := fun j => by dsimp only [W]; split_ifs <;> positivity
  have hZ_act : ∀ a ∈ active, 0 < ∑ j : Fin k, W j * p (pts j) a := by
    intro a ha
    have hex : ∃ j : Fin k, 0 < p (pts j) a := by
      by_cases hp1 : 0 < p θ₁ a
      · exact ⟨j0, by simpa [hpts0] using hp1⟩
      · by_cases hp2 : 0 < p θ₂ a
        · exact ⟨j1, by simpa [hpts1] using hp2⟩
        · have hex' : a ∈ extra := Finset.mem_filter.mpr ⟨ha,
            le_antisymm (not_lt.mp hp1) (hp_nn θ₁ h1 a),
            le_antisymm (not_lt.mp hp2) (hp_nn θ₂ h2 a)⟩
          let idx := eExtra.symm ⟨a, hex'⟩
          refine ⟨⟨2 + idx.1, by omega⟩, ?_⟩
          have hpt : pts ⟨2 + idx.1, by omega⟩ = extraPt ⟨a, hex'⟩ := by
            simp only [pts]
            have hne0 : 2 + idx.1 ≠ 0 := by omega
            have hne1 : 2 + idx.1 ≠ 1 := by omega
            simp only [hne0, hne1, ↓reduceDIte]
            have hfin : (⟨2 + idx.1 - 2, by omega⟩ : Fin extra.card) = idx := by ext; simp
            rw [hfin, Equiv.apply_symm_apply]
          rw [hpt]
          exact (hextraPt_spec ⟨a, hex'⟩).2
    obtain ⟨j, hj⟩ := hex
    have h1' : 0 < W j * p (pts j) a := mul_pos (hW_pos j) hj
    have hle : W j * p (pts j) a ≤ ∑ j', W j' * p (pts j') a :=
      Finset.single_le_sum (f := fun j' => W j' * p (pts j') a)
        (fun j' _ => mul_nonneg (hW_pos j').le (hp_nn (pts j') (hpts_mem j') a)) (Finset.mem_univ j)
    linarith
  let est : A → E := fun a => if a ∈ active then mu ε a else θ₁
  have hest_mem : ∀ a, est a ∈ Θ := fun a => by
    dsimp only [est]
    split_ifs with ha
    · have hZ := hZ_act a ha
      refine hΘ.sum_mem (fun j _ => div_nonneg (mul_nonneg (hW_pos j).le
        (hp_nn (pts j) (hpts_mem j) a)) hZ.le) ?_ (fun j _ => hpts_mem j)
      rw [← Finset.sum_div, div_self hZ.ne']
    · exact h1
  have hpyth : ∀ (a : A), a ∈ active → ∀ y : E,
      ∑ j : Fin k, (W j * p (pts j) a) * leastSquaresLoss y (pts j) =
        (∑ j : Fin k, (W j * p (pts j) a) * leastSquaresLoss (mu ε a) (pts j)) +
          (∑ j : Fin k, W j * p (pts j) a) * leastSquaresLoss y (mu ε a) := by
    intro a ha y
    let Z := ∑ j : Fin k, W j * p (pts j) a
    have hZ_pos : 0 < Z := hZ_act a ha
    have hcross : ∑ j : Fin k, (W j * p (pts j) a) * ⟪y - mu ε a, mu ε a - pts j⟫ = 0 := by
      have : ∑ j : Fin k, (W j * p (pts j) a) * ⟪y - mu ε a, mu ε a - pts j⟫ =
          ⟪y - mu ε a, ∑ j : Fin k, (W j * p (pts j) a) • (mu ε a - pts j)⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).symm
      rw [this]
      have h0 : ∑ j : Fin k, (W j * p (pts j) a) • (mu ε a - pts j) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hmu_eq : Z • mu ε a = ∑ j : Fin k, (W j * p (pts j) a) • pts j := by
          dsimp only [mu]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hZ_pos.ne']
        change Z • mu ε a - ∑ j : Fin k, (W j * p (pts j) a) • pts j = 0
        rw [hmu_eq, sub_self]
      rw [h0, inner_zero_right]
    have hterm : ∀ j : Fin k, leastSquaresLoss y (pts j) =
        leastSquaresLoss (mu ε a) (pts j) + leastSquaresLoss y (mu ε a) +
          2 * ⟪y - mu ε a, mu ε a - pts j⟫ := fun j => by
      simp only [leastSquaresLoss_eq_norm_sq]
      have : y - pts j = (y - mu ε a) + (mu ε a - pts j) := by abel
      rw [this, norm_add_sq_real]; ring
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have h2 : ∑ j : Fin k, W j * p (pts j) a * (2 * ⟪y - mu ε a, mu ε a - pts j⟫) = 0 := by
      have : ∑ j : Fin k, W j * p (pts j) a * (2 * ⟪y - mu ε a, mu ε a - pts j⟫) =
          2 * ∑ j : Fin k, (W j * p (pts j) a) * ⟪y - mu ε a, mu ε a - pts j⟫ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hcross, mul_zero]
    rw [h2, add_zero, ← Finset.sum_mul]
  have hadm : IsAdmissibleEstimator p Θ leastSquaresLoss est :=
    admissible_of_unique_active_min hp_nn hpts_mem hW_pos hest_mem
      (fun a ha y _ => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simp only [est, ha', ↓reduceIte]
        rw [hpyth a ha' y]
        have := mul_nonneg (hZ_act a ha').le (leastSquaresLoss_nonneg y (mu ε a))
        linarith)
      (fun a ha y _ hle => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simp only [est, ha', ↓reduceIte] at hle ⊢
        rw [hpyth a ha' y] at hle
        have hnn := mul_nonneg (hZ_act a ha').le (leastSquaresLoss_nonneg y (mu ε a))
        have h0 : (∑ j : Fin k, W j * p (pts j) a) * leastSquaresLoss y (mu ε a) = 0 := by linarith
        exact (leastSquaresLoss_eq_zero_iff _ _).mp
          ((mul_eq_zero.mp h0).resolve_left (hZ_act a ha').ne'))
  have ha₁_act : a₁ ∈ active := by
    by_cases h0 : 0 < p θ₁ a₁
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ₁, h1, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ₂, h2, by linarith [hp_nn θ₁ h1 a₁]⟩
  have ha₂_act : a₂ ∈ active := by
    by_cases h0 : 0 < p θ₁ a₂
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ₁, h1, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ₂, h2, by linarith [hp_nn θ₁ h1 a₂]⟩
  exact ⟨est, hadm, by simpa [est, ha₁_act, ha₂_act] using hne_ε⟩

end Papers.arxiv_2205_14142
