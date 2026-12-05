module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.LocalMeasureConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Korovkin Theorems for Convergence in Measure

Formalization of Theorem `\label{thm-measure}` and its locally compact and non-necessity remarks
(Section 4, lines 664–764) of Sorin G. Gal and Constantin P. Niculescu, *Korovkin type theorems for
weakly nonlinear and monotone operators* (`arXiv:2206.14102v1`).

## Main declarations

- `exists_quad_bound_compact`: uniform quadratic modulus estimate `|f y - f x| ≤ α + δ ‖y - x‖^2`
  on compact subsets `K ⊆ X` for bounded continuous `f : X → ℝ`.
- `tendstoInMeasure_of_isSublinear_of_monotone`,
  `tendstoInMeasure_of_isWeaklyNonlinear_of_monotone`: global convergence in measure on `C(X, ℝ)`
  for compact `X ⊆ EuclideanSpace ℝ (Fin N)` (Theorem `\label{thm-measure}`).
- `tendstoCompactInMeasure_of_isSublinear_of_monotone`,
  `tendstoCompactInMeasure_of_isWeaklyNonlinear_of_monotone`: locally compact extension with
  convergence in measure on every compact subset `K ⊆ X`.
- `quadPerturbContinuousOp`, `quadPerturbContinuousOp_apply`,
  `tendstoInMeasure_quadPerturbContinuousOp`,
  `not_isSublinearOperator_quadPerturbContinuousOp`,
  `not_monotone_quadPerturbContinuousOp`,
  `not_isTranslatable_quadPerturbContinuousOp`: non-necessity counterexample
  `S_n(f) = f + f^2 / n` on `C([0, 1], ℝ)`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 4 (lines 664–764):
  Theorem `\label{thm-measure}` and its locally compact and non-necessity remarks.

## Formalization Notes

- In the proof of Theorem `\label{thm-measure}` (lines 709–710), the step choosing a rank `N` with
  `‖f‖_∞ |T_n(1) - 1| ≤ α` uniformly for `n ≥ N` is not justified from convergence of `T_n(1)` in
  measure alone; Theorem `\label{thm-measure}` itself holds and is proved here by bounding the
  measure of `{x | ‖f‖_∞ |T_n(1)(x) - 1| ≥ α}` directly.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_14102

/-! ### 1. Algebraic Operations in Measure and Quadratic Modulus Bounds -/

section MeasureKorovkin

private lemma tendstoInMeasure_add_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : ℕ → α → ℝ} {g₁ g₂ : α → ℝ}
    (h₁ : TendstoInMeasure μ f₁ atTop g₁) (h₂ : TendstoInMeasure μ f₂ atTop g₂) :
    TendstoInMeasure μ (fun n x ↦ f₁ n x + f₂ n x) atTop (fun x ↦ g₁ x + g₂ x) := by
  rw [tendstoInMeasure_real_iff] at h₁ h₂ ⊢
  intro ε hε
  have hsum : Tendsto (fun n ↦
      μ {x | ε / 2 ≤ |f₁ n x - g₁ x|} + μ {x | ε / 2 ≤ |f₂ n x - g₂ x|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub : {x | ε ≤ |f₁ n x + f₂ n x - (g₁ x + g₂ x)|} ⊆
      {x | ε / 2 ≤ |f₁ n x - g₁ x|} ∪ {x | ε / 2 ≤ |f₂ n x - g₂ x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra hnot
    push Not at hnot
    have htri : |f₁ n x + f₂ n x - (g₁ x + g₂ x)| ≤ |f₁ n x - g₁ x| + |f₂ n x - g₂ x| := by
      rw [show f₁ n x + f₂ n x - (g₁ x + g₂ x) = (f₁ n x - g₁ x) + (f₂ n x - g₂ x) by ring]
      exact abs_add_le _ _
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_sub_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : ℕ → α → ℝ} {g₁ g₂ : α → ℝ}
    (h₁ : TendstoInMeasure μ f₁ atTop g₁) (h₂ : TendstoInMeasure μ f₂ atTop g₂) :
    TendstoInMeasure μ (fun n x ↦ f₁ n x - f₂ n x) atTop (fun x ↦ g₁ x - g₂ x) := by
  have hneg : TendstoInMeasure μ (fun n x ↦ -f₂ n x) atTop (fun x ↦ -g₂ x) := by
    rw [tendstoInMeasure_real_iff] at h₂ ⊢
    intro ε hε
    have heq : ∀ n : ℕ, {x | ε ≤ |-f₂ n x - -g₂ x|} = {x | ε ≤ |f₂ n x - g₂ x|} := fun n ↦ by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [show -f₂ n x - -g₂ x = -(f₂ n x - g₂ x) by ring, abs_neg]
    simpa only [heq] using h₂ ε hε
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add_real h₁ hneg

private lemma tendstoInMeasure_mul_bounded_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {b : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |b x| ≤ B)
    (hf : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun n x ↦ b x * f n x) atTop (fun x ↦ b x * g x) := by
  rw [tendstoInMeasure_real_iff] at hf ⊢
  intro ε hε
  by_cases hB0 : B = 0
  · have hb0 : ∀ x, b x = 0 := fun x ↦ abs_nonpos_iff.mp (hB0 ▸ hb x)
    have hemp : ∀ n, {x | ε ≤ |b x * f n x - b x * g x|} = ∅ := fun n ↦ by
      ext x; simp [hb0 x, not_le.mpr hε]
    simp [hemp]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hf (ε / B) (div_pos hε hBpos)) (fun _ ↦ bot_le) fun n ↦ measure_mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← mul_sub, abs_mul] at hx
    rw [div_le_iff₀ hBpos]
    calc
      ε ≤ |b x| * |f n x - g x| := hx
      _ ≤ B * |f n x - g x| := mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
      _ = |f n x - g x| * B := mul_comm _ _

private lemma tendstoInMeasure_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → ℕ → α → ℝ} {g : ι → α → ℝ}
    (h : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (g i)) :
    TendstoInMeasure μ (fun n x ↦ ∑ i ∈ s, f i n x) atTop (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_real_iff]
    intro ε hε
    have hemp : {x : α | ε ≤ |(0 : ℝ) - 0|} = ∅ := by ext _; simp [not_le.mpr hε]
    simp only [Finset.sum_empty]
    rw [hemp, measure_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using tendstoInMeasure_add_real
      (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Uniform quadratic modulus estimate `|f y - f x| ≤ α + δ ‖y - x‖^2` on a compact set
`K ⊆ X ⊆ EuclideanSpace ℝ (Fin N)` for any bounded continuous function `f : X → ℝ`. -/
theorem exists_quad_bound_compact
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hfcont : Continuous f) {B : ℝ} (hB : ∀ x : X, |f x| ≤ B)
    {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : X, |f y - f x| ≤ α + δ * ‖y.1 - x.1‖ ^ 2 := by
  have hB0 : ∀ y : X, |f y| ≤ max B 0 := fun y ↦ (hB y).trans (le_max_left B 0)
  have huc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ y : X, dist y x < r → |f y - f x| < α / 2 :=
    fun x _ ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hfcont.continuousAt (α / 2) (half_pos hα)
      exact ⟨r, hr, fun y hy ↦ by simpa only [Real.dist_eq] using hball hy⟩
  choose r hr_pos hr_bound using huc
  have hcover : K ⊆ ⋃ x : {z : X // z ∈ K}, Metric.ball x.1 (r x.1 x.2 / 2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : {z : X // z ∈ K} ↦ Metric.ball x.1 (r x.1 x.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hcover
  by_cases ht_emp : t.Nonempty
  · set ρ : ℝ := t.inf' ht_emp (fun z ↦ r z.1 z.2 / 2)
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff ht_emp).mpr fun z _ ↦ half_pos (hr_pos z.1 z.2)
    refine ⟨max (2 * max B 0 / ρ ^ 2) 1, by positivity, fun x hx y ↦ ?_⟩
    by_cases hdist : dist y x < ρ
    · obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht hx)
      have hρ_le : ρ ≤ r z.1 z.2 / 2 := Finset.inf'_le (fun w ↦ r w.1 w.2 / 2) hzt
      have hyz : dist y z.1 < r z.1 z.2 := by
        calc
          dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle _ _ _
          _ < ρ + r z.1 z.2 / 2 := add_lt_add hdist (Metric.mem_ball.mp hxz)
          _ ≤ r z.1 z.2 / 2 + r z.1 z.2 / 2 := add_le_add_left hρ_le _
          _ = r z.1 z.2 := add_halves _
      have hxz' : dist x z.1 < r z.1 z.2 :=
        (Metric.mem_ball.mp hxz).trans (half_lt_self (hr_pos z.1 z.2))
      have htri : |f y - f x| ≤ |f y - f z.1| + |f z.1 - f x| := abs_sub_le _ _ _
      have hsym : |f z.1 - f x| = |f x - f z.1| := abs_sub_comm _ _
      have hnonneg : 0 ≤ max (2 * max B 0 / ρ ^ 2) 1 * ‖y.1 - x.1‖ ^ 2 := by positivity
      linarith [hr_bound z.1 z.2 y hyz, hr_bound z.1 z.2 x hxz']
    · have hge : ρ ≤ ‖y.1 - x.1‖ := by rw [← dist_eq_norm]; exact not_lt.mp hdist
      have hsq : 1 ≤ ‖y.1 - x.1‖ ^ 2 / ρ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hρ_pos)]; nlinarith [hρ_pos]
      have habs : |f y - f x| ≤ 2 * max B 0 :=
        (abs_sub _ _).trans ((add_le_add (hB0 y) (hB0 x)).trans_eq (two_mul _).symm)
      have hmul : 2 * max B 0 ≤ max (2 * max B 0 / ρ ^ 2) 1 * ‖y.1 - x.1‖ ^ 2 := by
        have hM0 : 0 ≤ max B 0 := le_max_right B 0
        calc
          2 * max B 0 = (2 * max B 0) * 1 := (mul_one _).symm
          _ ≤ (2 * max B 0) * (‖y.1 - x.1‖ ^ 2 / ρ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by linarith)
          _ = (2 * max B 0 / ρ ^ 2) * ‖y.1 - x.1‖ ^ 2 := by ring
          _ ≤ max (2 * max B 0 / ρ ^ 2) 1 * ‖y.1 - x.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      linarith
  · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    exfalso; have hmem := ht hx; simp [Finset.not_nonempty_iff_eq_empty.mp ht_emp] at hmem

private lemma tendstoInMeasure_restrict_compact_of_isSublinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {K : Set X} (hK : IsCompact K)
    {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
      TendstoInMeasure (μ.restrict K) (fun n x ↦ T n h x) atTop h)
    {f : C(X, ℝ)} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f x| ≤ B) :
    TendstoInMeasure (μ.restrict K) (fun n x ↦ T n f x) atTop f := by
  let u1 : C(X, ℝ) := 1
  let upr : Fin N → C(X, ℝ) := fun k ↦ ⟨EuclideanSpace.coordProj X k,
    EuclideanSpace.continuous_coordProj X k⟩
  let unpr : Fin N → C(X, ℝ) := fun k ↦ -upr k
  let usq : C(X, ℝ) := ⟨EuclideanSpace.sumSqNorm X, EuclideanSpace.continuous_sumSqNorm X⟩
  have ht1 : TendstoInMeasure (μ.restrict K) (fun n x ↦ T n u1 x) atTop (fun _ ↦ (1 : ℝ)) :=
    htest u1 (Or.inl rfl)
  have htpr : ∀ k : Fin N, TendstoInMeasure (μ.restrict K) (fun n x ↦ T n (upr k) x) atTop
      (EuclideanSpace.coordProj X k) := fun k ↦ htest (upr k) (Or.inr (Or.inl ⟨k, rfl⟩))
  have htnpr : ∀ k : Fin N, TendstoInMeasure (μ.restrict K) (fun n x ↦ T n (unpr k) x) atTop
      (-EuclideanSpace.coordProj X k) := fun k ↦ htest (unpr k) (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
  have htsq : TendstoInMeasure (μ.restrict K) (fun n x ↦ T n usq x) atTop
      (EuclideanSpace.sumSqNorm X) := htest usq (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨C, hC⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall 0
  set R : ℝ := max C 0
  have hR0 : 0 ≤ R := le_max_right C 0
  have hR : ∀ x ∈ K, ‖x.1‖ ≤ R := fun x hx ↦ by
    have hmem : x.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) C := hC ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left C 0)
  have hcoord_le : ∀ x ∈ K, ∀ k : Fin N, |EuclideanSpace.coordProj X k x| ≤ R := fun x hx k ↦
    (show |x.1.ofLp k| ≤ ‖x.1‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 k).trans (hR x hx)
  obtain ⟨B, hB⟩ := hbdd
  set Bf : ℝ := max B 0
  have hBf0 : 0 ≤ Bf := le_max_right B 0
  have hBf : ∀ x : X, |f x| ≤ Bf := fun x ↦ (hB x).trans (le_max_left B 0)
  let Q : ℕ → X → ℝ := fun n x ↦
    T n usq x + 2 * ∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) * T n (upr k) x +
      (2 * R) * ∑ k : Fin N, T n (unpr k) x + ‖x.1‖ ^ 2 * T n u1 x
  have hQ_lim : TendstoInMeasure (μ.restrict K) Q atTop (fun _ ↦ (0 : ℝ)) := by
    let cpr : Fin N → X → ℝ := fun k ↦
      K.indicator (fun x ↦ 2 * (R - EuclideanSpace.coordProj X k x))
    let csq : X → ℝ := K.indicator (fun x ↦ ‖x.1‖ ^ 2)
    have hcpr_bdd : ∀ k : Fin N, ∀ x : X, |cpr k x| ≤ 4 * R := fun k x ↦ by
      dsimp only [cpr]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : |R - EuclideanSpace.coordProj X k x| ≤ 2 * R :=
          (abs_sub _ _).trans ((add_le_add (abs_of_nonneg hR0).le (hcoord_le x hx k)).trans_eq
            (two_mul R).symm)
        linarith
      · rw [Set.indicator_of_notMem hx, abs_zero]; linarith
    have hcsq_bdd : ∀ x : X, |csq x| ≤ R ^ 2 := fun x ↦ by
      dsimp only [csq]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hR x hx) 2
      · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
    have hterm2 := tendstoInMeasure_sum_real Finset.univ fun k _ ↦
      tendstoInMeasure_mul_bounded_real (by linarith) (hcpr_bdd k) (htpr k)
    have hterm3 := tendstoInMeasure_mul_bounded_real (b := fun _ ↦ 2 * R) (B := 2 * R) (by linarith)
      (fun _ ↦ by rw [abs_of_nonneg (by linarith)])
      (tendstoInMeasure_sum_real Finset.univ fun k _ ↦ htnpr k)
    have hterm4 := tendstoInMeasure_mul_bounded_real (sq_nonneg R) hcsq_bdd ht1
    refine (tendstoInMeasure_add_real (tendstoInMeasure_add_real
      (tendstoInMeasure_add_real htsq hterm2) hterm3) hterm4).congr (fun n ↦ ?_) ?_
    · filter_upwards [self_mem_ae_restrict hK.isClosed.measurableSet] with x hx
      dsimp only [Q, cpr, csq]
      simp only [Set.indicator_of_mem hx, Finset.mul_sum, mul_assoc]
    · filter_upwards [self_mem_ae_restrict hK.isClosed.measurableSet] with x hx
      dsimp only [cpr, csq]
      simp only [Set.indicator_of_mem hx, mul_one]
      have hzero := EuclideanSpace.norm_sub_sq_eq_test_combination x x R
      rw [sub_self, norm_zero, zero_pow two_ne_zero] at hzero
      simpa only [Finset.mul_sum, mul_assoc, Pi.one_apply, mul_one, Pi.neg_apply] using hzero.symm
  rw [tendstoInMeasure_real_iff]
  intro ε hε
  set α : ℝ := ε / 4
  have hα : 0 < α := by positivity
  obtain ⟨δ, hδpos, hquad⟩ := exists_quad_bound_compact hK f.continuous hB hα
  have hpt : ∀ (n : ℕ) (x : X), x ∈ K →
      |T n f x - f x| ≤ α + (α + Bf) * |T n u1 x - 1| + δ * Q n x := fun n x hx ↦ by
    have hfx0 : 0 ≤ f x := hf0 x
    have htri : |T n f x - f x| ≤ |T n f x - T n (f x • u1) x| + |T n (f x • u1) x - f x| :=
      abs_sub_le _ _ _
    have hlip : |T n f x - T n (f x • u1) x| ≤ T n |f - f x • u1| x :=
      (hsub n).abs_sub_le_of_monotone (hmono n) f (f x • u1) x
    have hhom : |T n (f x • u1) x - f x| = f x * |T n u1 x - 1| := by
      rw [(hsub n).map_smul_of_nonneg hfx0 u1, ContinuousMap.smul_apply, smul_eq_mul,
        show f x * T n u1 x - f x = f x * (T n u1 x - 1) by ring, abs_mul, abs_of_nonneg hfx0]
    let gcomb : C(X, ℝ) :=
      usq + (2 : ℝ) • (∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) • upr k) +
        (2 * R) • (∑ k : Fin N, unpr k) + ‖x.1‖ ^ 2 • u1
    have hdom : |f - f x • u1| ≤ α • u1 + δ • gcomb := fun y ↦ by
      change |f y - f x * 1| ≤ (α • u1 + δ • gcomb) y
      rw [mul_one]
      refine (hquad x hx y).trans_eq ?_
      rw [EuclideanSpace.norm_sub_sq_eq_test_combination y x R]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
        Finset.sum_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
        ContinuousMap.neg_apply, Pi.one_apply, gcomb, u1, upr, unpr, usq, ContinuousMap.coe_mk]
    have hTdom : T n |f - f x • u1| x ≤ α * T n u1 x + δ * Q n x := by
      have h1 : T n |f - f x • u1| x ≤ T n (α • u1 + δ • gcomb) x := hmono n hdom x
      have h2 : T n (α • u1 + δ • gcomb) x ≤ α * T n u1 x + δ * T n gcomb x :=
        (hsub n).map_convex_le hα.le hδpos.le u1 gcomb x
      have h3 : T n gcomb x ≤ Q n x := by
        have ha1 := (hsub n).map_add_le
          (usq + (2 : ℝ) • (∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) • upr k) +
            (2 * R) • (∑ k : Fin N, unpr k)) (‖x.1‖ ^ 2 • u1) x
        have ha2 := (hsub n).map_add_le
          (usq + (2 : ℝ) • (∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) • upr k))
          ((2 * R) • (∑ k : Fin N, unpr k)) x
        have ha3 := (hsub n).map_add_le usq
          ((2 : ℝ) • (∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) • upr k)) x
        have hs1 : T n ((2 : ℝ) • (∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) • upr k)) x ≤
            2 * ∑ k : Fin N, (R - EuclideanSpace.coordProj X k x) * T n (upr k) x := by
          rw [(hsub n).map_smul_of_nonneg (by norm_num), ContinuousMap.smul_apply, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left (((hsub n).sum_le Finset.univ _ x).trans_eq ?_)
            (by norm_num)
          change (∑ k : Fin N, T n ((R - EuclideanSpace.coordProj X k x) • upr k)) x = _
          simp only [ContinuousMap.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hRk : 0 ≤ R - EuclideanSpace.coordProj X k x :=
            sub_nonneg.mpr ((le_abs_self _).trans (hcoord_le x hx k))
          rw [(hsub n).map_smul_of_nonneg hRk (upr k), ContinuousMap.smul_apply, smul_eq_mul]
        have hs2 : T n ((2 * R) • (∑ k : Fin N, unpr k)) x ≤
            (2 * R) * ∑ k : Fin N, T n (unpr k) x := by
          rw [(hsub n).map_smul_of_nonneg (by linarith), ContinuousMap.smul_apply, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have hsum_le := (hsub n).sum_le Finset.univ unpr x
          change (T n (∑ k : Fin N, unpr k)) x ≤ (∑ k : Fin N, T n (unpr k)) x at hsum_le
          simpa only [ContinuousMap.coe_sum, Finset.sum_apply] using hsum_le
        have hs3 : T n (‖x.1‖ ^ 2 • u1) x = ‖x.1‖ ^ 2 * T n u1 x := by
          rw [(hsub n).map_smul_of_nonneg (sq_nonneg _), ContinuousMap.smul_apply, smul_eq_mul]
        simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.add_apply] at ha1 ha2 ha3
        dsimp only [Q, gcomb] at ha1 ha2 ha3 ⊢; linarith
      calc
        T n |f - f x • u1| x ≤ α * T n u1 x + δ * T n gcomb x := h1.trans h2
        _ ≤ α * T n u1 x + δ * Q n x :=
          add_le_add_right (mul_le_mul_of_nonneg_left h3 hδpos.le) _
    have hT1_le : T n u1 x ≤ 1 + |T n u1 x - 1| := by linarith [le_abs_self (T n u1 x - 1)]
    have hmul_fx : f x * |T n u1 x - 1| ≤ Bf * |T n u1 x - 1| :=
      mul_le_mul_of_nonneg_right ((le_abs_self (f x)).trans (hBf x)) (abs_nonneg _)
    nlinarith
  have h1_lim := tendstoInMeasure_real_iff.mp ht1 (α / (α + Bf)) (by positivity)
  have hQ_lim' := tendstoInMeasure_real_iff.mp hQ_lim (ε / (2 * δ)) (by positivity)
  have hsum : Tendsto (fun n ↦
      (μ.restrict K) {x | α / (α + Bf) ≤ |T n u1 x - 1|} +
      (μ.restrict K) {x | ε / (2 * δ) ≤ |Q n x - 0|}) atTop (𝓝 0) := by
    simpa only [add_zero] using h1_lim.add hQ_lim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  rw [Measure.restrict_apply' hK.isClosed.measurableSet,
    Measure.restrict_apply' hK.isClosed.measurableSet,
    Measure.restrict_apply' hK.isClosed.measurableSet]
  have hsub_set : {x | ε ≤ |T n f x - f x|} ∩ K ⊆
      ({x | α / (α + Bf) ≤ |T n u1 x - 1|} ∩ K) ∪
      ({x | ε / (2 * δ) ≤ |Q n x - 0|} ∩ K) := by
    rintro x ⟨hxe, hxK⟩
    change ε ≤ |T n f x - f x| at hxe
    by_contra hnot
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, not_or,
      not_and] at hnot
    have h1lt : |T n u1 x - 1| < α / (α + Bf) := not_le.mp fun h ↦ hnot.1 h hxK
    have hQlt : |Q n x| < ε / (2 * δ) := not_le.mp fun h ↦ hnot.2 h hxK
    have h1mul : (α + Bf) * |T n u1 x - 1| < α :=
      (lt_div_iff₀' (by positivity : 0 < α + Bf)).mp h1lt
    have hQmul : δ * Q n x < ε / 2 := by
      have h1 : Q n x < ε / (2 * δ) := (le_abs_self _).trans_lt hQlt
      have h2 : δ * Q n x < δ * (ε / (2 * δ)) := mul_lt_mul_of_pos_left h1 hδpos
      have heq : δ * (ε / (2 * δ)) = ε / 2 := by field_simp [hδpos.ne']
      linarith
    have hbound := hpt n x hxK
    dsimp only [α] at h1mul hbound
    linarith
  exact (measure_mono hsub_set).trans (measure_union_le _ _)

/-! ### 2. Theorem `\label{thm-measure}` and Locally Compact / Non-Necessity Remarks -/

/-- **Theorem `\label{thm-measure}`, Part (i)**: let `X ⊆ EuclideanSpace ℝ (Fin N)` be compact and
`μ` a Borel measure on `X`. If `(T_n)` is a sequence of sublinear and monotone operators on
`C(X, ℝ)` such that `T_n(h) → h` in `μ`-measure for every Euclidean Korovkin test function
`h ∈ {1, ±pr_1, …, ±pr_N, ∑ pr_k^2}`, then `T_n(f) → f` in `μ`-measure for every nonnegative
`f ∈ C(X, ℝ)`. -/
theorem tendstoInMeasure_of_isSublinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
      TendstoInMeasure μ (fun n x ↦ T n h x) atTop h)
    {f : C(X, ℝ)} (hf0 : 0 ≤ f) :
    TendstoInMeasure μ (fun n x ↦ T n f x) atTop f := by
  have hbdd : ∃ B : ℝ, ∀ x : X, |f x| ≤ B :=
    ⟨‖f‖, fun x ↦ by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x⟩
  have hres := tendstoInMeasure_restrict_compact_of_isSublinear_of_monotone
    (μ := μ) (K := Set.univ) isCompact_univ hsub hmono
    (fun h hh ↦ by simpa only [Measure.restrict_univ] using htest h hh) hf0 hbdd
  simpa only [Measure.restrict_univ] using hres

/-- **Theorem `\label{thm-measure}`, Part (ii)**: under the hypotheses of
`tendstoInMeasure_of_isSublinear_of_monotone`, if each `T_n` is weakly nonlinear (sublinear and
translatable along `1`) and monotone, then `T_n(f) → f` in `μ`-measure for every `f ∈ C(X, ℝ)`. -/
theorem tendstoInMeasure_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hwn : ∀ n, IsWeaklyNonlinear (1 : C(X, ℝ)) (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
      TendstoInMeasure μ (fun n x ↦ T n h x) atTop h)
    (f : C(X, ℝ)) :
    TendstoInMeasure μ (fun n x ↦ T n f x) atTop f := by
  set M : ℝ := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  have hf_shift_nonneg : 0 ≤ f + M • (1 : C(X, ℝ)) := fun x ↦ by
    change 0 ≤ f x + M * 1
    have hle : |f x| ≤ M := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
    linarith [neg_abs_le (f x)]
  have hshift := tendstoInMeasure_of_isSublinear_of_monotone
    (fun n ↦ (hwn n).1) hmono htest hf_shift_nonneg
  have hM1 := tendstoInMeasure_mul_bounded_real hM0 (fun _ ↦ by rw [abs_of_nonneg hM0])
    (htest 1 (Or.inl rfl))
  refine (tendstoInMeasure_sub_real hshift hM1).congr (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · have hval := DFunLike.congr_fun ((hwn n).2 f M hM0) x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hval
    linarith
  · change (f x + M * 1) - M * 1 = f x; ring

/-- **Locally compact remark (Section 4, lines 748–757), Part (i)**: on an arbitrary subset
`X ⊆ EuclideanSpace ℝ (Fin N)`, if `(T_n)` are sublinear monotone operators on `C(X, ℝ)` and
`T_n(h) → h` in `μ`-measure on every compact subset `K ⊆ X` for every Euclidean Korovkin test
function `h`, then the same convergence in measure on every compact `K ⊆ X` holds for every
nonnegative bounded continuous function `f ∈ C(X, ℝ)`. -/
theorem tendstoCompactInMeasure_of_isSublinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ K : Set X, IsCompact K →
      ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
        TendstoInMeasure (μ.restrict K) (fun n x ↦ T n h x) atTop h)
    {f : C(X, ℝ)} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f x| ≤ B)
    {K : Set X} (hK : IsCompact K) :
    TendstoInMeasure (μ.restrict K) (fun n x ↦ T n f x) atTop f :=
  tendstoInMeasure_restrict_compact_of_isSublinear_of_monotone hK hsub hmono (htest K hK) hf0 hbdd

/-- **Locally compact remark (Section 4, lines 748–757), Part (ii)**: weakly nonlinear extension
removing `0 ≤ f` for bounded continuous functions `f ∈ C(X, ℝ)`. -/
theorem tendstoCompactInMeasure_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hwn : ∀ n, IsWeaklyNonlinear (1 : C(X, ℝ)) (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ K : Set X, IsCompact K →
      ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
        TendstoInMeasure (μ.restrict K) (fun n x ↦ T n h x) atTop h)
    {f : C(X, ℝ)} (hbdd : ∃ B : ℝ, ∀ x : X, |f x| ≤ B)
    {K : Set X} (hK : IsCompact K) :
    TendstoInMeasure (μ.restrict K) (fun n x ↦ T n f x) atTop f := by
  obtain ⟨B, hB⟩ := hbdd
  set M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  have hf_shift_nonneg : 0 ≤ f + M • (1 : C(X, ℝ)) := fun x ↦ by
    change 0 ≤ f x + M * 1
    linarith [neg_abs_le (f x), (hB x).trans (le_max_left B 0)]
  have hf_shift_bdd : ∃ B' : ℝ, ∀ x : X, |(f + M • (1 : C(X, ℝ))) x| ≤ B' :=
    ⟨2 * M, fun x ↦ by
      change |f x + M * 1| ≤ 2 * M
      exact (abs_add_le _ _).trans ((add_le_add ((hB x).trans (le_max_left B 0))
        (by rw [mul_one, abs_of_nonneg hM0])).trans_eq (two_mul M).symm)⟩
  have hshift := tendstoCompactInMeasure_of_isSublinear_of_monotone
    (fun n ↦ (hwn n).1) hmono htest hf_shift_nonneg hf_shift_bdd hK
  have hM1 := tendstoInMeasure_mul_bounded_real hM0 (fun _ ↦ by rw [abs_of_nonneg hM0])
    (htest K hK 1 (Or.inl rfl))
  refine (tendstoInMeasure_sub_real hshift hM1).congr (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · have hval := DFunLike.congr_fun ((hwn n).2 f M hM0) x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hval
    linarith
  · change (f x + M * 1) - M * 1 = f x; ring

/-! #### Non-necessity Remark on `C([0, 1], ℝ)` -/

/-- The quadratic perturbation operator `S_n(f) = f + f^2 / n` on `C(Set.Icc (0 : ℝ) 1, ℝ)`
(with `S_0(f) = f`), illustrating the non-necessity remark following Theorem `\label{thm-measure}`.
-/
noncomputable def quadPerturbContinuousOp (n : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ f x + (f x) ^ 2 / (n : ℝ), by fun_prop⟩

/-- Definitional unfolding of `quadPerturbContinuousOp`. -/
@[simp, grind =]
theorem quadPerturbContinuousOp_apply (n : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : Set.Icc (0 : ℝ) 1) :
    quadPerturbContinuousOp n f x = f x + (f x) ^ 2 / (n : ℝ) :=
  rfl

/-- `quadPerturbContinuousOp n f` converges in `μ`-measure to `f` for every `f ∈ C([0, 1], ℝ)` and
every measure `μ` on `[0, 1]`. -/
theorem tendstoInMeasure_quadPerturbContinuousOp (μ : Measure (Set.Icc (0 : ℝ) 1))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    TendstoInMeasure μ (fun n x ↦ quadPerturbContinuousOp n f x) atTop f := by
  rw [tendstoInMeasure_real_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ ^ 2 / ε)
  refine tendsto_atTop_of_eventually_const (i₀ := max N 1) fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right N 1) hn; positivity
  have hn_gt : ‖f‖ ^ 2 / ε < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
  have hemp : {x : Set.Icc (0 : ℝ) 1 | ε ≤ |quadPerturbContinuousOp n f x - f x|} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      quadPerturbContinuousOp_apply, add_sub_cancel_left]
    rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have hfx : (f x) ^ 2 ≤ ‖f‖ ^ 2 := by
      have h1 : |f x| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2 : ‖f‖ ^ 2 < ε * (n : ℝ) := (div_lt_iff₀ hε).mp hn_gt |>.trans_eq (mul_comm _ _)
    linarith
  rw [hemp, measure_empty]

/-- For every `n ≥ 1`, `quadPerturbContinuousOp n` fails sublinearity. -/
theorem not_isSublinearOperator_quadPerturbContinuousOp {n : ℕ} (hn : 1 ≤ n) :
    ¬IsSublinearOperator (quadPerturbContinuousOp n) := by
  intro hsub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := DFunLike.congr_fun (hsub.map_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1)
    ⟨0, by simp⟩
  simp only [quadPerturbContinuousOp_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one] at h1
  field_simp [hn_pos.ne'] at h1
  linarith

/-- For every `n ≥ 1`, `quadPerturbContinuousOp n` fails monotonicity. -/
theorem not_monotone_quadPerturbContinuousOp {n : ℕ} (hn : 1 ≤ n) :
    ¬Monotone (quadPerturbContinuousOp n) := by
  intro hmono
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (-(2 * (n : ℝ)))
  have hle : f ≤ 0 := fun _ ↦ by change -(2 * (n : ℝ)) ≤ 0; linarith
  have h0 : quadPerturbContinuousOp n f ⟨0, by simp⟩ ≤
      quadPerturbContinuousOp n 0 ⟨0, by simp⟩ := hmono hle ⟨0, by simp⟩
  simp only [quadPerturbContinuousOp_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply,
    f] at h0
  have hcalc : -(2 * (n : ℝ)) + (-(2 * (n : ℝ))) ^ 2 / (n : ℝ) = 2 * (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  rw [hcalc] at h0; norm_num at h0; linarith

/-- For every `n ≥ 1`, `quadPerturbContinuousOp n` fails translatability along `1`. -/
theorem not_isTranslatable_quadPerturbContinuousOp {n : ℕ} (hn : 1 ≤ n) :
    ¬IsTranslatable (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) (quadPerturbContinuousOp n) := by
  intro htr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := DFunLike.congr_fun (htr 1 1 zero_le_one) ⟨0, by simp⟩
  simp only [quadPerturbContinuousOp_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] at h1
  field_simp [hn_pos.ne'] at h1
  linarith

end MeasureKorovkin

end arxiv_2206_14102

end Papers
