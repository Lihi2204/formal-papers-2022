module

public import Papers.arxiv_2205_15033.Defs

/-!
# First-Order Lower Complexity Bounds for `L`-`QG⁺` Convex Functions

Formalization of the black-box first-order lower complexity bounds from Baptiste Goujaud, Adrien
Taylor, and Aymeric Dieuleveut, *Optimal first-order methods for convex functions with a quadratic
upper bound* (`arXiv:2205.15033`, math.OC, 2022), Section 2.2 and Appendix B.

## Main declarations

* `Papers.arxiv_2205_15033.firstMaxCoord`: smallest coordinate index attaining
  `|x i| = linfNorm x`.
* `Papers.arxiv_2205_15033.adversarialLinfOracle`: adversarial coordinate subgradient oracle for
  `linfNormSq L`.
* `Papers.arxiv_2205_15033.lower_bound_span_assumption`: lower complexity bound under the linear
  span assumption with the adversarial oracle.
* `Papers.arxiv_2205_15033.remark_B1_literal_counterexample`: counterexample showing that the
  literal perturbation `x₀ = (1, 1 - ε/n, ..., 1 - ε)` does not achieve factor `(1 - ε) / (n + 1)`
  with `n = 1`, `L = 2`, `ε = 1/2`.
* `Papers.arxiv_2205_15033.hilbertSubdiff_linfNormSq_apply_eq_zero_of_lt`: any subgradient of
  `linfNormSq L` vanishes on coordinates strictly below `linfNorm x`.
* `Papers.arxiv_2205_15033.lower_bound_span_any_oracle_sq`: oracle-independent lower bound for
  the literal perturbed starting point with the sharp factor `(1 - ε) ^ 2 / (n + 1)`.
* `Papers.arxiv_2205_15033.lower_bound_span_any_oracle`: oracle-independent lower bound achieving
  the target factor `(1 - ε) / (n + 1)` via `ε' = 1 - √(1 - ε)`.
* `Papers.arxiv_2205_15033.firstOrderRun`: deterministic execution of a general black-box
  first-order algorithm.
* `Papers.arxiv_2205_15033.lower_bound_without_span`: lower complexity bound for arbitrary
  deterministic black-box first-order algorithms without the span assumption via a resisting oracle.

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Section `\label{subsec:first_order_lower_bound}` & Appendix `\label{apx:lower_bound_1}`
  (`\label{thm:general_lower_bound}`, `core.tex:223-228`, `appendix.tex:247-259`):
  `firstMaxCoord`, `adversarialLinfOracle`, `adversarialLinfOracle_mem_hilbertSubdiff`,
  `lower_bound_span_assumption`.
* Remark in Appendix `\label{apx:lower_bound_1}` (`appendix.tex:260-265`):
  `remark_B1_literal_counterexample`, `hilbertSubdiff_linfNormSq_apply_eq_zero_of_lt`,
  `lower_bound_span_any_oracle_sq`, `lower_bound_span_any_oracle`.
* Appendix `\label{apx:lower_bound_2}` (`appendix.tex:273-306`):
  `firstOrderRun`, `lower_bound_without_span`.

## Formalization Notes

In the remark following the proof of `\label{thm:general_lower_bound}` (`appendix.tex:260-265`),
the perturbed initialization `x₀ = (1, 1 - ε/n, ..., 1 - ε)` yields `f(x_n) - f_⋆ ≥ (L/2)(1 - ε)^2`,
giving the sharp bound `(L / 2) * ((1 - ε) ^ 2 / (n + 1)) * d(x₀, 𝒳_⋆) ^ 2` rather than factor
`(1 - ε) / (n + 1)` (`remark_B1_literal_counterexample`, `lower_bound_span_any_oracle_sq`). Using
`ε' = 1 - √(1 - ε)` recovers the stated `(1 - ε) / (n + 1)` factor (`lower_bound_span_any_oracle`).
See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2205_15033

/-! ### Adversarial coordinate subgradient oracle for `linfNormSq` -/

section AdversarialOracle

/-- The smallest coordinate index `i : Fin d` attaining `|x i| = linfNorm x`. -/
noncomputable def firstMaxCoord {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) : Fin d := by
  classical
  exact (Finset.univ.filter (fun i : Fin d ↦ |x i| = linfNorm x)).min' <| by
    obtain ⟨i, hi⟩ := exists_abs_apply_eq_linfNorm hd x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- The coordinate `firstMaxCoord hd x` attains `|x i| = linfNorm x`. -/
theorem abs_apply_firstMaxCoord {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    |x (firstMaxCoord hd x)| = linfNorm x := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter (fun i : Fin d ↦ |x i| = linfNorm x)) <| by
    obtain ⟨i, hi⟩ := exists_abs_apply_eq_linfNorm hd x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- `firstMaxCoord hd x` is the least index attaining `|x i| = linfNorm x`. -/
theorem firstMaxCoord_le {d : ℕ} (hd : 0 < d) {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hi : |x i| = linfNorm x) : firstMaxCoord hd x ≤ i := by
  classical
  exact Finset.min'_le (Finset.univ.filter (fun j : Fin d ↦ |x j| = linfNorm x)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Adversarial coordinate subgradient oracle for `linfNormSq L`: returns the canonical
coordinate subgradient supported on `firstMaxCoord hd x`. -/
noncomputable def adversarialLinfOracle {d : ℕ} (hd : 0 < d) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (L * x (firstMaxCoord hd x)) • EuclideanSpace.single (firstMaxCoord hd x) (1 : ℝ)

/-- Definitional unfolding of `adversarialLinfOracle`. -/
theorem adversarialLinfOracle_def {d : ℕ} (hd : 0 < d) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adversarialLinfOracle hd L x =
      (L * x (firstMaxCoord hd x)) • EuclideanSpace.single (firstMaxCoord hd x) (1 : ℝ) := by
  rfl

/-- For `0 ≤ L`, `adversarialLinfOracle hd L` returns a valid subgradient of `linfNormSq L` at
every point `x`. -/
theorem adversarialLinfOracle_mem_hilbertSubdiff {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) :
    adversarialLinfOracle hd L x ∈ Optimization.hilbertSubdiff (linfNormSq L) x :=
  mem_hilbertSubdiff_linfNormSq_single hL (abs_apply_firstMaxCoord hd x)

/-- Every coordinate of `adversarialLinfOracle hd L x` distinct from `firstMaxCoord hd x` is `0`. -/
theorem adversarialLinfOracle_apply_of_ne {d : ℕ} (hd : 0 < d) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {j : Fin d} (hj : j ≠ firstMaxCoord hd x) :
    adversarialLinfOracle hd L x j = 0 := by
  simp [adversarialLinfOracle_def, hj]

end AdversarialOracle

/-! ### Span-assumption lower complexity bound and oracle-independent refinements -/

section SpanLowerBounds

private lemma span_apply_eq_zero {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {j : Fin d}
    (hS : ∀ v ∈ S, v j = 0) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Submodule.span ℝ S) :
    w j = 0 := by
  refine Submodule.span_induction (p := fun u _ ↦ u j = 0) ?_ ?_ ?_ ?_ hw
  · intro v hv
    exact hS v hv
  · simp
  · intro u₁ u₂ _ _ h₁ h₂
    simp [h₁, h₂]
  · intro c u _ hu
    simp [hu]

private lemma norm_ones_eq_sqrt (d : ℕ) :
    ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ = Real.sqrt d := by
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Lower complexity bound under the linear span assumption: on `ℝ^(n+1)` with objective
`f(x) = (L / 2) * ‖x‖_∞ ^ 2`, starting point `x₀ = (1, ..., 1)`, and the adversarial coordinate
subgradient oracle, any iterate sequence staying in `x₀ + span{g(x₀), ..., g(x_{k-1})}` satisfies
`f(x_n) - f(0) ≥ (L / 2) * (1 / (n + 1)) * d(x₀, 𝒳_⋆) ^ 2`. -/
theorem lower_bound_span_assumption (n : ℕ) {L : ℝ} (hL : 0 < L) :
    let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := linfNormSq L
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))
    let g := adversarialLinfOracle (Nat.succ_pos n) L
    (ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded L f ∧ minimizerSet f = {0} ∧
        Metric.infDist x₀ (minimizerSet f) = Real.sqrt (n + 1)) ∧
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin (n + 1)), x 0 = x₀ →
        (∀ k ≤ n, x k - x 0 ∈ Submodule.span ℝ ((fun i ↦ g (x i)) '' Set.Iio k)) →
        (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist x₀ (minimizerSet f)) ^ 2 ≤
          f (x n) - f 0 := by
  intro f x₀ g
  have hmin : minimizerSet f = {0} := minimizerSet_linfNormSq hL
  have hdist : Metric.infDist x₀ (minimizerSet f) = Real.sqrt (n + 1) := by
    rw [hmin, Metric.infDist_singleton, dist_zero_right]
    simpa [Nat.cast_add, Nat.cast_one] using norm_ones_eq_sqrt (n + 1)
  refine ⟨⟨convexOn_linfNormSq hL.le, isQuadUpperBounded_linfNormSq hL, hmin, hdist⟩,
    fun x ↦ adversarialLinfOracle_mem_hilbertSubdiff (Nat.succ_pos n) hL.le x, ?_⟩
  intro x hx0 hspan
  have htail : ∀ k ≤ n, ∀ j : Fin (n + 1), k ≤ j.val → x k j = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn j hkj
      have hcoord : (x k - x 0) j = 0 := by
        refine span_apply_eq_zero ?_ (hspan k hkn)
        rintro v ⟨i, hi, rfl⟩
        have hik : i < k := hi
        have hin : i ≤ n := by omega
        have hm_le : (firstMaxCoord (Nat.succ_pos n) (x i)).val ≤ i := by
          by_contra hlt
          push Not at hlt
          set m := firstMaxCoord (Nat.succ_pos n) (x i)
          have hxm : x i m = 1 := ih i hik hin m (le_of_lt hlt)
          have hlinf : linfNorm (x i) = 1 := by
            rw [← abs_apply_firstMaxCoord (Nat.succ_pos n) (x i), hxm, abs_one]
          let i' : Fin (n + 1) := ⟨i, by omega⟩
          have hxi' : x i i' = 1 := ih i hik hin i' le_rfl
          have hle : m ≤ i' := firstMaxCoord_le (Nat.succ_pos n) (by rw [hxi', abs_one, hlinf])
          exact not_le_of_gt hlt hle
        exact adversarialLinfOracle_apply_of_ne (Nat.succ_pos n) L (x i)
          (fun hjeq ↦ by omega)
      have hsub : x k j - x 0 j = 0 := by simpa [PiLp.sub_apply] using hcoord
      have hx0j : x 0 j = 1 := by simp [hx0, x₀]
      linarith
  have hlast : x n ⟨n, Nat.lt_succ_self n⟩ = 1 := htail n le_rfl ⟨n, Nat.lt_succ_self n⟩ le_rfl
  have hlinf : 1 ≤ linfNorm (x n) := by
    have h1 := abs_apply_le_linfNorm (x n) ⟨n, Nat.lt_succ_self n⟩
    rwa [hlast, abs_one] at h1
  have hsq : 1 ≤ (linfNorm (x n)) ^ 2 := by nlinarith [linfNorm_nonneg (x n)]
  have hdist_sq : (Metric.infDist x₀ (minimizerSet f)) ^ 2 = (n + 1 : ℝ) := by
    rw [hdist, Real.sq_sqrt (by positivity)]
  rw [hdist_sq]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hlhs : (L / 2) * (1 / (n + 1 : ℝ)) * (n + 1 : ℝ) = L / 2 := by field_simp [hn1]
  rw [hlhs]
  change L / 2 ≤ linfNormSq L (x n) - linfNormSq L 0
  rw [linfNormSq_zero, sub_zero, linfNormSq_def]
  nlinarith

/-- Counterexample to the literal perturbed-initialization claim with `n = 1`, `L = 2`, `ε = 1/2`,
`x₀ = (1, 1 - 1/2)`: with valid subgradient `g 0 = (2, 0)` and `x 1 = (0, 1/2)`, we have
`f(x₁) - f(0) = 1/4 < 5/16 = (L / 2) * ((1 - ε) / (n + 1)) * d(x₀, 𝒳_⋆) ^ 2`. -/
theorem remark_B1_literal_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := linfNormSq 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 - 1 / 2]
    ∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 = x₀ ∧
        (∀ i < 1, g i ∈ Optimization.hilbertSubdiff f (x i)) ∧
        (∀ k ≤ 1, x k - x 0 ∈ Submodule.span ℝ (g '' Set.Iio k)) ∧
        f (x 1) - f 0 <
          (2 / 2) * ((1 - 1 / 2) / (1 + 1 : ℝ)) * (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by
  intro f x₀
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  let g₀ : EuclideanSpace ℝ (Fin 2) := (2 * (1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then x₀ else x₁
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ g₀
  refine ⟨x, g, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hlinf0 : linfNorm x₀ = 1 := by
      refine le_antisymm ?_ ?_
      · refine (linfNorm_le_iff zero_le_one).mpr fun j ↦ ?_
        fin_cases j <;> simp [x₀]; norm_num
      · have := abs_apply_le_linfNorm x₀ 0
        simpa [x₀] using this
    have hx00 : x₀ 0 = 1 := by simp [x₀]
    simpa [x, g, g₀, f, hx00] using
      mem_hilbertSubdiff_linfNormSq_single (d := 2) (L := 2) (by norm_num)
        (x := x₀) (i := 0) (by simp [hx00, hlinf0])
  · intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp
    · have hsub : x 1 - x 0 = (-1 / 2 : ℝ) • g 0 := by
        ext j
        fin_cases j <;> simp [x, x₀, x₁, g, g₀]; norm_num
      rw [hsub]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
  · have hmin : minimizerSet f = {0} := minimizerSet_linfNormSq (by norm_num)
    have hdist_sq : (Metric.infDist x₀ (minimizerSet f)) ^ 2 = 5 / 4 := by
      rw [hmin, Metric.infDist_singleton, dist_zero_right, EuclideanSpace.norm_sq_eq]
      simp [x₀, Fin.sum_univ_two]
      norm_num
    have hlinf1 : linfNorm x₁ = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · refine (linfNorm_le_iff (by norm_num)).mpr fun j ↦ ?_
        fin_cases j <;> simp [x₁]
      · have := abs_apply_le_linfNorm x₁ 1
        simpa [x₁] using this
    rw [hdist_sq]
    have hx1 : x 1 = x₁ := by simp [x]
    rw [hx1]
    change linfNormSq 2 x₁ - linfNormSq 2 0 < _
    rw [linfNormSq_zero, sub_zero, linfNormSq_def, hlinf1]
    norm_num

/-- Every subgradient `g ∈ ∂(linfNormSq L)(x)` vanishes at coordinates `j` with
`|x j| < linfNorm x`. -/
theorem hilbertSubdiff_linfNormSq_apply_eq_zero_of_lt {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {x g : EuclideanSpace ℝ (Fin d)} (hg : g ∈ Optimization.hilbertSubdiff (linfNormSq L) x)
    {j : Fin d} (hj : |x j| < linfNorm x) : g j = 0 := by
  have hstep : ∀ s : ℝ, |s| ≤ linfNorm x - |x j| → s * g j ≤ 0 := by
    intro s hs
    let y : EuclideanSpace ℝ (Fin d) := x + s • EuclideanSpace.single j (1 : ℝ)
    have hlinf_y : linfNorm y ≤ linfNorm x := by
      refine (linfNorm_le_iff (linfNorm_nonneg x)).mpr fun i ↦ ?_
      by_cases hij : i = j
      · subst hij
        have hyj : y i = x i + s := by simp [y]
        rw [hyj]
        linarith [abs_add_le (x i) s]
      · have hyi : y i = x i := by simp [y, hij]
        rw [hyi]
        exact abs_apply_le_linfNorm x i
    have hfy : linfNormSq L y ≤ linfNormSq L x := by
      simp only [linfNormSq_def]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (linfNorm_nonneg y) hlinf_y 2) (by linarith)
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg y
    have hinner : ⟪g, y - x⟫ = s * g j := by
      simp only [y, add_sub_cancel_left, inner_smul_right, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, one_mul]
    linarith
  let t : ℝ := (linfNorm x - |x j|) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hpos : t * g j ≤ 0 := hstep t (by rw [abs_of_pos ht_pos]; dsimp only [t]; linarith)
  have hneg : (-t) * g j ≤ 0 :=
    hstep (-t) (by rw [abs_neg, abs_of_pos ht_pos]; dsimp only [t]; linarith)
  have hle : g j ≤ 0 := nonpos_of_mul_nonpos_right hpos ht_pos
  have hge : 0 ≤ g j := nonneg_of_mul_nonneg_right (by linarith) ht_pos
  exact le_antisymm hle hge

/-- Oracle-independent lower bound for the literal perturbed starting point
`x₀ j = 1 - j * ε / n`: for any subgradient oracle `g`, any sequence staying in the span of
previous subgradients satisfies
`f(x_n) - f(0) ≥ (L / 2) * ((1 - ε) ^ 2 / (n + 1)) * d(x₀, 𝒳_⋆) ^ 2`. -/
theorem lower_bound_span_any_oracle_sq {n : ℕ} (hn : 1 ≤ n) {L ε : ℝ} (hL : 0 < L)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := linfNormSq L
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (fun j : Fin (n + 1) ↦ 1 - (j.val : ℝ) * ε / (n : ℝ))
    ∀ x g : ℕ → EuclideanSpace ℝ (Fin (n + 1)),
      x 0 = x₀ →
      (∀ i < n, g i ∈ Optimization.hilbertSubdiff f (x i)) →
      (∀ k ≤ n, x k - x 0 ∈ Submodule.span ℝ (g '' Set.Iio k)) →
      (L / 2) * ((1 - ε) ^ 2 / (n + 1 : ℝ)) * (Metric.infDist x₀ (minimizerSet f)) ^ 2 ≤
        f (x n) - f 0 := by
  intro f x₀ x g hx0 hg hspan
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0_pos : ∀ j : Fin (n + 1), 0 < x₀ j := fun j ↦ by
    have hj_le : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hdiv : (j.val : ℝ) * ε / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_pos]
      nlinarith
    change 0 < 1 - (j.val : ℝ) * ε / (n : ℝ)
    linarith
  have htail : ∀ k ≤ n, ∀ j : Fin (n + 1), k ≤ j.val → x k j = x₀ j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn j hkj
      have hcoord : (x k - x 0) j = 0 := by
        refine span_apply_eq_zero ?_ (hspan k hkn)
        rintro v ⟨i, hi, rfl⟩
        have hik : i < k := hi
        have hin : i < n := by omega
        let i' : Fin (n + 1) := ⟨i, by omega⟩
        have hxi' : x i i' = x₀ i' := ih i hik hin.le i' le_rfl
        have hxij : x i j = x₀ j := ih i hik hin.le j (by omega)
        have hlt_val : x₀ j < x₀ i' := by
          change 1 - (j.val : ℝ) * ε / (n : ℝ) < 1 - (i : ℝ) * ε / (n : ℝ)
          have hij_nat : (i : ℝ) < (j.val : ℝ) := by exact_mod_cast (by omega : i < j.val)
          have hmul : (i : ℝ) * ε < (j.val : ℝ) * ε := mul_lt_mul_of_pos_right hij_nat hε0
          have hdiv : (i : ℝ) * ε / (n : ℝ) < (j.val : ℝ) * ε / (n : ℝ) :=
            div_lt_div_of_pos_right hmul hn_pos
          linarith
        have habs_lt : |x i j| < linfNorm (x i) := by
          calc |x i j| = x₀ j := by rw [hxij, abs_of_pos (hx0_pos j)]
            _ < x₀ i' := hlt_val
            _ = |x i i'| := by rw [hxi', abs_of_pos (hx0_pos i')]
            _ ≤ linfNorm (x i) := abs_apply_le_linfNorm (x i) i'
        exact hilbertSubdiff_linfNormSq_apply_eq_zero_of_lt hL.le (hg i hin) habs_lt
      have hsub : x k j - x 0 j = 0 := by simpa [PiLp.sub_apply] using hcoord
      rw [hx0] at hsub
      linarith
  have hlast : x n ⟨n, Nat.lt_succ_self n⟩ = 1 - ε := by
    rw [htail n le_rfl ⟨n, Nat.lt_succ_self n⟩ le_rfl]
    change 1 - (n : ℝ) * ε / (n : ℝ) = 1 - ε
    have hdiv : (n : ℝ) * ε / (n : ℝ) = ε := mul_div_cancel_left₀ ε hn_pos.ne'
    linarith
  have hlinf : 1 - ε ≤ linfNorm (x n) := by
    have h1 := abs_apply_le_linfNorm (x n) ⟨n, Nat.lt_succ_self n⟩
    rw [hlast, abs_of_pos (by linarith)] at h1
    exact h1
  have hsq : (1 - ε) ^ 2 ≤ (linfNorm (x n)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlinf 2
  have hnorm_le : (Metric.infDist x₀ (minimizerSet f)) ^ 2 ≤ (n + 1 : ℝ) := by
    rw [minimizerSet_linfNormSq hL, Metric.infDist_singleton, dist_zero_right,
      EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin (n + 1), ‖x₀ j‖ ^ 2 ≤ 1 := fun j ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hx0_pos j)]
      have hle1 : x₀ j ≤ 1 := by
        change 1 - (j.val : ℝ) * ε / (n : ℝ) ≤ 1
        have hnn : 0 ≤ (j.val : ℝ) * ε / (n : ℝ) := by positivity
        linarith
      nlinarith [hx0_pos j]
    calc ∑ j : Fin (n + 1), ‖x₀ j‖ ^ 2
        ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n + 1 : ℝ) := by simp
  have hfrac : (Metric.infDist x₀ (minimizerSet f)) ^ 2 / (n + 1 : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr hnorm_le
  have hlhs : (L / 2) * ((1 - ε) ^ 2 / (n + 1 : ℝ)) * (Metric.infDist x₀ (minimizerSet f)) ^ 2 ≤
      (L / 2) * (1 - ε) ^ 2 := by
    have hrew : (L / 2) * ((1 - ε) ^ 2 / (n + 1 : ℝ)) * (Metric.infDist x₀ (minimizerSet f)) ^ 2 =
        (L / 2) * (1 - ε) ^ 2 * ((Metric.infDist x₀ (minimizerSet f)) ^ 2 / (n + 1 : ℝ)) := by
      ring
    rw [hrew]
    have hcoeff : 0 ≤ (L / 2) * (1 - ε) ^ 2 := by positivity
    nlinarith
  have hrhs : (L / 2) * (1 - ε) ^ 2 ≤ f (x n) - f 0 := by
    change (L / 2) * (1 - ε) ^ 2 ≤ linfNormSq L (x n) - linfNormSq L 0
    rw [linfNormSq_zero, sub_zero, linfNormSq_def]
    nlinarith
  exact hlhs.trans hrhs

/-- Oracle-independent lower bound achieving the target factor `(1 - ε) / (n + 1)` for every
`n : ℕ`, `0 < L`, and `0 < ε < 1`, by choosing the perturbed initialization with
`ε' = 1 - √(1 - ε)`. -/
theorem lower_bound_span_any_oracle (n : ℕ) {L ε : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : EuclideanSpace ℝ (Fin (n + 1)),
      0 < Metric.infDist x₀ (minimizerSet (linfNormSq L)) ∧
        ∀ x g : ℕ → EuclideanSpace ℝ (Fin (n + 1)),
          x 0 = x₀ →
          (∀ i < n, g i ∈ Optimization.hilbertSubdiff (linfNormSq L) (x i)) →
          (∀ k ≤ n, x k - x 0 ∈ Submodule.span ℝ (g '' Set.Iio k)) →
          (L / 2) * ((1 - ε) / (n + 1 : ℝ)) *
              (Metric.infDist x₀ (minimizerSet (linfNormSq L))) ^ 2 ≤
            linfNormSq L (x n) - linfNormSq L (0 : EuclideanSpace ℝ (Fin (n + 1))) := by
  by_cases hn : n = 0
  · subst hn
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hdist : Metric.infDist x₀ (minimizerSet (linfNormSq L)) = 1 := by
      rw [minimizerSet_linfNormSq hL, Metric.infDist_singleton, dist_zero_right]
      simpa using norm_ones_eq_sqrt 1
    refine ⟨x₀, by rw [hdist]; exact zero_lt_one, fun x g hx0 _ _ ↦ ?_⟩
    rw [hdist, hx0]
    have hlinf : linfNorm x₀ = 1 := by
      refine le_antisymm ((linfNorm_le_iff zero_le_one).mpr fun j ↦ by simp [x₀]) ?_
      simpa [x₀] using abs_apply_le_linfNorm x₀ 0
    rw [linfNormSq_zero, sub_zero, linfNormSq_def, hlinf]
    norm_num
    nlinarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    set ε' : ℝ := 1 - Real.sqrt (1 - ε)
    have hsqrt_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_lt1 : Real.sqrt (1 - ε) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    have hε'0 : 0 < ε' := by linarith
    have hε'1 : ε' < 1 := by linarith
    have hsq_eq : (1 - ε') ^ 2 = 1 - ε := by
      have : 1 - ε' = Real.sqrt (1 - ε) := by ring
      rw [this, Real.sq_sqrt (by linarith)]
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (fun j : Fin (n + 1) ↦ 1 - (j.val : ℝ) * ε' / (n : ℝ))
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h00 : x₀ ⟨0, Nat.succ_pos n⟩ = 0 := by rw [h0]; rfl
      simp [x₀] at h00
    have hdist_pos : 0 < Metric.infDist x₀ (minimizerSet (linfNormSq L)) := by
      rw [minimizerSet_linfNormSq hL, Metric.infDist_singleton, dist_zero_right]
      exact norm_pos_iff.mpr hx₀_ne
    refine ⟨x₀, hdist_pos, fun x g hx0 hg hspan ↦ ?_⟩
    have hbound := lower_bound_span_any_oracle_sq hn1 hL hε'0 hε'1 x g hx0 hg hspan
    simpa only [hsq_eq] using hbound

end SpanLowerBounds

/-! ### Deterministic black-box lower bound without the span assumption -/

section WithoutSpan

/-- Execution of a deterministic black-box first-order algorithm `step` starting from `x₀`:
iterate `0` is `x₀`, and iterate `k + 1` is chosen from `x₀` and the `k + 1` past query triples
`(x i, f (x i), g (x i))` for `i : Fin (k + 1)`. -/
def firstOrderRun {d : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin d) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 =>
    step k x₀ fun i : Fin (k + 1) ↦
      let xi := firstOrderRun step f g x₀ i.val
      (xi, f xi, g xi)
termination_by k => k
decreasing_by exact i.isLt

/-- At iteration `0`, `firstOrderRun` returns the initial point `x₀`. -/
@[simp]
theorem firstOrderRun_zero {d : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin d) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    firstOrderRun step f g x₀ 0 = x₀ := by
  rw [firstOrderRun]

/-- Recursive step equation for `firstOrderRun`. -/
theorem firstOrderRun_succ {d : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin d) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    firstOrderRun step f g x₀ (k + 1) =
      step k x₀ fun i : Fin (k + 1) ↦
        (firstOrderRun step f g x₀ i.val, f (firstOrderRun step f g x₀ i.val),
          g (firstOrderRun step f g x₀ i.val)) := by
  rw [firstOrderRun]

private lemma mem_hilbertSubdiff_comp_sub {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v x g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ Optimization.hilbertSubdiff f (x - v)) :
    g ∈ Optimization.hilbertSubdiff (fun z ↦ f (z - v)) x := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hg ⊢
  intro y
  have h := hg (y - v)
  have hsub : (y - v) - (x - v) = y - x := by abel
  rwa [hsub] at h

private structure ResistingState (n : ℕ) where
  fixed : Finset (Fin (n + 1))
  signs : Fin (n + 1) → ℝ
  hist : ℕ → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))
  currX : EuclideanSpace ℝ (Fin (n + 1))

private noncomputable def resistingScore {n : ℕ} (S : Finset (Fin (n + 1)))
    (s : Fin (n + 1) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if i ∈ S then |x i - s i| else |x i| + 1

private noncomputable def resistingPickCoord {n : ℕ} (st : ResistingState n) : Fin (n + 1) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (resistingScore st.fixed st.signs st.currX)
    ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩).choose

private lemma resistingPickCoord_max {n : ℕ} (st : ResistingState n) (i : Fin (n + 1)) :
    resistingScore st.fixed st.signs st.currX i ≤
      resistingScore st.fixed st.signs st.currX (resistingPickCoord st) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (resistingScore st.fixed st.signs st.currX)
    ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)

private noncomputable def resistingPickSign {n : ℕ} (st : ResistingState n) : ℝ :=
  let iStar := resistingPickCoord st
  if iStar ∈ st.fixed then st.signs iStar else if 0 ≤ st.currX iStar then -1 else 1

private noncomputable def resistingRepeat {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    (k : ℕ) (st : ResistingState n) (j₀ : ℕ) : ResistingState n :=
  let hist' := Function.update st.hist k (st.currX, (st.hist j₀).2.1, (st.hist j₀).2.2)
  ⟨st.fixed, st.signs, hist', step k 0 fun i : Fin (k + 1) ↦ hist' i.val⟩

private noncomputable def resistingFresh {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    (L : ℝ) (k : ℕ) (st : ResistingState n) : ResistingState n :=
  let iStar := resistingPickCoord st
  let sStar := resistingPickSign st
  let fixed' := insert iStar st.fixed
  let signs' := Function.update st.signs iStar sStar
  let yk := (L / 2) * (st.currX iStar - sStar) ^ 2
  let gk := (L * (st.currX iStar - sStar)) • EuclideanSpace.single iStar (1 : ℝ)
  let hist' := Function.update st.hist k (st.currX, yk, gk)
  ⟨fixed', signs', hist', step k 0 fun i : Fin (k + 1) ↦ hist' i.val⟩

private noncomputable def resistingStep {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    (L : ℝ) (k : ℕ) (st : ResistingState n) : ResistingState n := by
  classical
  exact if h : ∃ j < k, (st.hist j).1 = st.currX then
    resistingRepeat step k st h.choose
  else
    resistingFresh step L k st

private noncomputable def resistingTrace {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    (L : ℝ) : ℕ → ResistingState n
  | 0 => ⟨∅, fun _ ↦ 1, fun _ ↦ (0, 0, 0), 0⟩
  | k + 1 => resistingStep step L k (resistingTrace step L k)

private lemma resistingStep_basic {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    (L : ℝ) (k : ℕ) (st : ResistingState n) :
    let st' := resistingStep step L k st
    st.fixed ⊆ st'.fixed ∧
      st'.fixed.card ≤ st.fixed.card + 1 ∧
      (∀ i ∈ st.fixed, st'.signs i = st.signs i) ∧
      ((∀ i, |st.signs i| = 1) → ∀ i, |st'.signs i| = 1) ∧
      (∀ j < k, st'.hist j = st.hist j) ∧
      (st'.hist k).1 = st.currX ∧
      st'.currX = step k 0 fun i : Fin (k + 1) ↦ st'.hist i.val := by
  classical
  by_cases h : ∃ j < k, (st.hist j).1 = st.currX
  · have hstep : resistingStep step L k st = resistingRepeat step k st h.choose := by
      simp [resistingStep, h]
    rw [hstep]
    refine ⟨Subset.rfl, Nat.le_succ _, fun _ _ ↦ rfl, id, ?_, ?_, rfl⟩
    · intro j hj
      exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
    · simp [resistingRepeat]
  · have hstep : resistingStep step L k st = resistingFresh step L k st := by
      simp [resistingStep, h]
    rw [hstep]
    refine ⟨Finset.subset_insert _ _, Finset.card_insert_le _ _, ?_, ?_, ?_, ?_, rfl⟩
    · intro i hi
      dsimp only [resistingFresh]
      by_cases hij : i = resistingPickCoord st
      · subst hij
        simp [resistingPickSign, hi]
      · exact Function.update_of_ne hij _ _
    · intro hs i
      dsimp only [resistingFresh]
      by_cases hij : i = resistingPickCoord st
      · subst hij
        simp only [Function.update_self, resistingPickSign]
        split_ifs
        · exact hs _
        · norm_num
        · norm_num
      · rw [Function.update_of_ne hij]
        exact hs i
    · intro j hj
      exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
    · simp [resistingFresh]

private lemma resistingFresh_consistent {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (st : ResistingState n)
    (hno : ¬ ∃ j < k, (st.hist j).1 = st.currX)
    (hprev : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i, |v i| = 1) → (∀ i ∈ st.fixed, v i = st.signs i) →
      ∀ j < k, (st.hist j).2.1 = linfNormSq L ((st.hist j).1 - v) ∧
        (st.hist j).2.2 ∈ Optimization.hilbertSubdiff (fun x ↦ linfNormSq L (x - v)) (st.hist j).1)
    (huniq : ∀ j₁ < k, ∀ j₂ < k, (st.hist j₁).1 = (st.hist j₂).1 →
      (st.hist j₁).2.2 = (st.hist j₂).2.2) :
    let st' := resistingFresh step L k st
    (∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i, |v i| = 1) → (∀ i ∈ st'.fixed, v i = st'.signs i) →
      ∀ j < k + 1, (st'.hist j).2.1 = linfNormSq L ((st'.hist j).1 - v) ∧
        (st'.hist j).2.2 ∈
          Optimization.hilbertSubdiff (fun x ↦ linfNormSq L (x - v)) (st'.hist j).1) ∧
    (∀ j₁ < k + 1, ∀ j₂ < k + 1, (st'.hist j₁).1 = (st'.hist j₂).1 →
      (st'.hist j₁).2.2 = (st'.hist j₂).2.2) := by
  let iStar := resistingPickCoord st
  let sStar := resistingPickSign st
  constructor
  · intro v hv_abs hv_fix j hj
    have hv_old : ∀ i ∈ st.fixed, v i = st.signs i := fun i hi ↦ by
      have hmem : i ∈ (resistingFresh step L k st).fixed := Finset.mem_insert_of_mem hi
      have heq := hv_fix i hmem
      dsimp only [resistingFresh] at heq
      by_cases hii : i = resistingPickCoord st
      · subst hii
        simpa [resistingPickSign, hi] using heq
      · simpa [Function.update_of_ne hii] using heq
    by_cases hjk : j < k
    · dsimp only [resistingFresh]
      rw [Function.update_of_ne (Nat.ne_of_lt hjk)]
      exact hprev v hv_abs hv_old j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      dsimp only [resistingFresh]
      rw [Function.update_self]
      have hviStar : v iStar = sStar := by
        have h := hv_fix iStar (Finset.mem_insert_self iStar st.fixed)
        simpa [resistingFresh, iStar, sStar] using h
      have hscore_eq : |st.currX iStar - sStar| =
          resistingScore st.fixed st.signs st.currX iStar := by
        simp only [sStar, resistingPickSign, resistingScore, iStar]
        split_ifs with hmem hnn
        · rfl
        · rw [sub_neg_eq_add, abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
        · push Not at hnn
          rw [abs_of_neg hnn, abs_of_neg (by linarith)]
          ring
      have hlinf : linfNorm (st.currX - v) = |st.currX iStar - sStar| := by
        refine le_antisymm ?_ ?_
        · refine (linfNorm_le_iff (abs_nonneg _)).mpr fun i ↦ ?_
          have hle_score : |(st.currX - v) i| ≤ resistingScore st.fixed st.signs st.currX i := by
            simp only [PiLp.sub_apply, resistingScore]
            split_ifs with him
            · rw [hv_old i him]
            · calc |st.currX i - v i| ≤ |st.currX i| + |v i| := abs_sub _ _
                _ = |st.currX i| + 1 := by rw [hv_abs i]
          exact hle_score.trans ((resistingPickCoord_max st i).trans hscore_eq.symm.le)
        · have h1 := abs_apply_le_linfNorm (st.currX - v) iStar
          simpa [PiLp.sub_apply, hviStar] using h1
      constructor
      · simp only [linfNormSq_def, hlinf, sq_abs, iStar, sStar]
      · have hsubg := mem_hilbertSubdiff_linfNormSq_single hL
          (x := st.currX - v) (i := iStar) (by simp [PiLp.sub_apply, hviStar, hlinf])
        have hg_eq : (L * (st.currX - v) iStar) • EuclideanSpace.single iStar (1 : ℝ) =
            (L * (st.currX iStar - sStar)) • EuclideanSpace.single iStar (1 : ℝ) := by
          simp [PiLp.sub_apply, hviStar]
        rw [hg_eq] at hsubg
        exact mem_hilbertSubdiff_comp_sub hsubg
  · intro j₁ hj₁ j₂ hj₂ heq
    dsimp only [resistingFresh] at heq ⊢
    by_cases h1 : j₁ < k <;> by_cases h2 : j₂ < k
    · rw [Function.update_of_ne (Nat.ne_of_lt h1),
        Function.update_of_ne (Nat.ne_of_lt h2)] at heq ⊢
      exact huniq j₁ h1 j₂ h2 heq
    · have h2e : j₂ = k := by omega
      subst h2e
      rw [Function.update_of_ne (Nat.ne_of_lt h1), Function.update_self] at heq
      exact False.elim (hno ⟨j₁, h1, heq⟩)
    · have h1e : j₁ = k := by omega
      subst h1e
      rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt h2)] at heq
      exact False.elim (hno ⟨j₂, h2, heq.symm⟩)
    · have h1e : j₁ = k := by omega
      have h2e : j₂ = k := by omega
      subst h1e; subst h2e; rfl

private lemma resistingStep_consistent {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (st : ResistingState n)
    (hprev : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i, |v i| = 1) → (∀ i ∈ st.fixed, v i = st.signs i) →
      ∀ j < k, (st.hist j).2.1 = linfNormSq L ((st.hist j).1 - v) ∧
        (st.hist j).2.2 ∈ Optimization.hilbertSubdiff (fun x ↦ linfNormSq L (x - v)) (st.hist j).1)
    (huniq : ∀ j₁ < k, ∀ j₂ < k, (st.hist j₁).1 = (st.hist j₂).1 →
      (st.hist j₁).2.2 = (st.hist j₂).2.2) :
    let st' := resistingStep step L k st
    (∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i, |v i| = 1) → (∀ i ∈ st'.fixed, v i = st'.signs i) →
      ∀ j < k + 1, (st'.hist j).2.1 = linfNormSq L ((st'.hist j).1 - v) ∧
        (st'.hist j).2.2 ∈
          Optimization.hilbertSubdiff (fun x ↦ linfNormSq L (x - v)) (st'.hist j).1) ∧
    (∀ j₁ < k + 1, ∀ j₂ < k + 1, (st'.hist j₁).1 = (st'.hist j₂).1 →
      (st'.hist j₁).2.2 = (st'.hist j₂).2.2) := by
  classical
  by_cases h : ∃ j < k, (st.hist j).1 = st.currX
  · have hstep : resistingStep step L k st = resistingRepeat step k st h.choose := by
      simp [resistingStep, h]
    rw [hstep]
    constructor
    · intro v hv_abs hv_fix j hj
      dsimp only [resistingRepeat] at hv_fix ⊢
      by_cases hjk : j < k
      · rw [Function.update_of_ne (Nat.ne_of_lt hjk)]
        exact hprev v hv_abs hv_fix j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        rw [Function.update_self]
        obtain ⟨hj0_lt, hj0_eq⟩ := h.choose_spec
        have hc := hprev v hv_abs hv_fix h.choose hj0_lt
        rw [hj0_eq] at hc
        exact hc
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only [resistingRepeat] at heq ⊢
      by_cases h1 : j₁ < k <;> by_cases h2 : j₂ < k
      · rw [Function.update_of_ne (Nat.ne_of_lt h1),
          Function.update_of_ne (Nat.ne_of_lt h2)] at heq ⊢
        exact huniq j₁ h1 j₂ h2 heq
      · have h2e : j₂ = k := by omega
        subst h2e
        rw [Function.update_of_ne (Nat.ne_of_lt h1), Function.update_self] at heq ⊢
        obtain ⟨hj0_lt, hj0_eq⟩ := h.choose_spec
        exact huniq j₁ h1 h.choose hj0_lt (heq.trans hj0_eq.symm)
      · have h1e : j₁ = k := by omega
        subst h1e
        rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt h2)] at heq ⊢
        obtain ⟨hj0_lt, hj0_eq⟩ := h.choose_spec
        exact huniq h.choose hj0_lt j₂ h2 (hj0_eq.trans heq)
      · have h1e : j₁ = k := by omega
        have h2e : j₂ = k := by omega
        subst h1e; subst h2e; rfl
  · have hstep : resistingStep step L k st = resistingFresh step L k st := by
      simp [resistingStep, h]
    rw [hstep]
    exact resistingFresh_consistent step hL k st h hprev huniq

private lemma resistingTrace_invariants {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    let st := resistingTrace step L k
    st.fixed.card ≤ k ∧
      (∀ i, |st.signs i| = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, |v i| = 1) → (∀ i ∈ st.fixed, v i = st.signs i) →
        ∀ j < k, (st.hist j).2.1 = linfNormSq L ((st.hist j).1 - v) ∧
          (st.hist j).2.2 ∈
            Optimization.hilbertSubdiff (fun x ↦ linfNormSq L (x - v)) (st.hist j).1) ∧
      (∀ j₁ < k, ∀ j₂ < k, (st.hist j₁).1 = (st.hist j₂).1 →
        (st.hist j₁).2.2 = (st.hist j₂).2.2) := by
  induction k with
  | zero =>
    refine ⟨by simp [resistingTrace], fun _ ↦ by simp [resistingTrace], ?_, ?_⟩
    · intro _ _ _ j hj; omega
    · intro j₁ hj₁; omega
  | succ k ih =>
    obtain ⟨hcard, hsigns, hcons, huniq⟩ := ih
    have hbas := resistingStep_basic step L k (resistingTrace step L k)
    have hstep := resistingStep_consistent step hL k (resistingTrace step L k) hcons huniq
    exact ⟨le_trans hbas.2.1 (Nat.add_le_add_right hcard 1),
      hbas.2.2.2.1 hsigns, hstep.1, hstep.2⟩

private lemma resistingTrace_hist_eq {n : ℕ}
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)))
    (L : ℝ) {j k m : ℕ} (hjk : j < k) (hkm : k ≤ m) :
    (resistingTrace step L m).hist j = (resistingTrace step L k).hist j := by
  induction hkm with
  | refl => rfl
  | @step m' hkm' ih =>
    have hbas := resistingStep_basic step L m' (resistingTrace step L m')
    exact (hbas.2.2.2.2.1 j (lt_of_lt_of_le hjk hkm')).trans ih

/-- Lower complexity bound without the linear span assumption: for any `n : ℕ`, `0 < L`, and any
deterministic black-box first-order algorithm `step` on `ℝ^(n+1)`, there exist a sign vector
`v ∈ {-1, 1}^(n+1)`, the convex `L`-`QG⁺` function `f(x) = (L / 2) * ‖x - v‖_∞ ^ 2` with unique
minimizer `v`, and a valid deterministic subgradient oracle `g` such that running `step` from `0`
satisfies `f(x_n) - f(v) ≥ (L / 2) * (1 / (n + 1)) * d(0, 𝒳_⋆) ^ 2`. -/
theorem lower_bound_without_span (n : ℕ) {L : ℝ} (hL : 0 < L)
    (step : (k : ℕ) → EuclideanSpace ℝ (Fin (n + 1)) →
      (Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ (v : EuclideanSpace ℝ (Fin (n + 1)))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ linfNormSq L (x - v)
      (∀ i, |v i| = 1) ∧
        (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
        ConvexOn ℝ Set.univ f ∧
        IsQuadUpperBounded L f ∧
        minimizerSet f = {v} ∧
        Metric.infDist 0 (minimizerSet f) = Real.sqrt (n + 1) ∧
        (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist 0 (minimizerSet f)) ^ 2 ≤
          f (firstOrderRun step f g 0 n) - f v := by
  classical
  set stn := resistingTrace step L n
  obtain ⟨hcard, hsigns, hcons, huniq⟩ := resistingTrace_invariants step hL.le n
  have hlt_card : stn.fixed.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    simpa [Fintype.card_fin] using Nat.lt_succ_of_le hcard
  have hne_univ : stn.fixed ≠ Finset.univ := fun h ↦ by
    rw [h] at hlt_card
    exact lt_irrefl _ hlt_card
  obtain ⟨jFree, hjFree⟩ : ∃ j : Fin (n + 1), j ∉ stn.fixed := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun i : Fin (n + 1) ↦
      if i ∈ stn.fixed then stn.signs i else if 0 ≤ stn.currX i then -1 else 1)
  have hv_abs : ∀ i, |v i| = 1 := fun i ↦ by
    change |if i ∈ stn.fixed then stn.signs i else if 0 ≤ stn.currX i then -1 else 1| = 1
    split_ifs
    · exact hsigns i
    · norm_num
    · norm_num
  have hv_fix : ∀ i ∈ stn.fixed, v i = stn.signs i := fun i hi ↦ by
    simp [v, hi]
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ linfNormSq L (x - v)
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    if h : ∃ j < n, (stn.hist j).1 = z then
      (stn.hist h.choose).2.2
    else
      adversarialLinfOracle (Nat.succ_pos n) L (z - v)
  have hg_sub : ∀ x, g x ∈ Optimization.hilbertSubdiff f x := fun x ↦ by
    dsimp only [g]
    split_ifs with h
    · obtain ⟨hj_lt, hj_eq⟩ := h.choose_spec
      have hc := (hcons v hv_abs hv_fix h.choose hj_lt).2
      rwa [hj_eq] at hc
    · exact mem_hilbertSubdiff_comp_sub
        (adversarialLinfOracle_mem_hilbertSubdiff (Nat.succ_pos n) hL.le (x - v))
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have haff : (a • x + b • y) - v = a • (x - v) + b • (y - v) := by
      calc (a • x + b • y) - v = a • x + b • y - (a + b) • v := by rw [hab, one_smul]
        _ = a • x + b • y - (a • v + b • v) := by rw [add_smul]
        _ = a • (x - v) + b • (y - v) := by rw [smul_sub, smul_sub]; abel
    simpa [f, haff] using (convexOn_linfNormSq hL.le).2 (mem_univ (x - v)) (mem_univ (y - v))
      ha hb hab
  have hmin : minimizerSet f = {v} := by
    ext x
    simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 : f x ≤ f v := hx v
      have hxv : linfNormSq L (x - v) ≤ 0 := by simpa [f] using h0
      have hsq : (linfNorm (x - v)) ^ 2 ≤ 0 := by
        simp only [linfNormSq_def] at hxv
        exact nonpos_of_mul_nonpos_right hxv (by positivity)
      have hzero : linfNorm (x - v) = 0 := by nlinarith [sq_nonneg (linfNorm (x - v))]
      exact sub_eq_zero.mp (linfNorm_eq_zero_iff.mp hzero)
    · rintro rfl y
      change linfNormSq L (v - v) ≤ linfNormSq L (y - v)
      rw [sub_self, linfNormSq_zero, linfNormSq_def]
      positivity
  have hf_qg : IsQuadUpperBounded L f := by
    rw [isQuadUpperBounded_iff_forall_norm_sq]
    refine ⟨hL.le, ⟨v, by simp [hmin]⟩, fun x xStar hxStar ↦ ?_⟩
    rw [hmin, Set.mem_singleton_iff] at hxStar
    subst hxStar
    change linfNormSq L (x - v) - linfNormSq L (v - v) ≤ (L / 2) * ‖x - v‖ ^ 2
    rw [sub_self, linfNormSq_zero, sub_zero, linfNormSq_def]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (linfNorm_nonneg (x - v)) (linfNorm_le_norm (x - v)) 2) (by positivity)
  have hdist : Metric.infDist 0 (minimizerSet f) = Real.sqrt (n + 1) := by
    rw [hmin, Metric.infDist_singleton, dist_zero_left]
    have hsq : ‖v‖ ^ 2 = (n + 1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin (n + 1), (v i) ^ 2 = 1 := fun i ↦ by
        rw [← sq_abs, hv_abs i, one_pow]
      simp [Real.norm_eq_abs, hterm]
    rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
  have hrun : ∀ k ≤ n, firstOrderRun step f g 0 k = (resistingTrace step L k).currX := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn
      cases k with
      | zero => simp [firstOrderRun_zero, resistingTrace]
      | succ k =>
        rw [firstOrderRun_succ]
        have hstep_eq := (resistingStep_basic step L k (resistingTrace step L k)).2.2.2.2.2.2
        change _ = (resistingStep step L k (resistingTrace step L k)).currX
        rw [hstep_eq]
        congr 1
        funext i
        have hi_lt : i.val < k + 1 := i.isLt
        have hi_le : i.val ≤ n := by omega
        have hi_n : i.val < n := by omega
        have hxi : firstOrderRun step f g 0 i.val = (resistingTrace step L i.val).currX :=
          ih i.val hi_lt hi_le
        have hhist_eq : (resistingTrace step L (k + 1)).hist i.val = stn.hist i.val :=
          (resistingTrace_hist_eq step L hi_lt hkn).symm
        have hhist_i : (stn.hist i.val).1 = (resistingTrace step L i.val).currX := by
          have h1 := resistingTrace_hist_eq step L (Nat.lt_succ_self i.val) hi_n
          have h2 := (resistingStep_basic step L i.val (resistingTrace step L i.val)).2.2.2.2.2.1
          change ((resistingTrace step L (i.val + 1)).hist i.val).1 = _ at h2
          rw [h1, h2]
        have hfx : f (firstOrderRun step f g 0 i.val) = (stn.hist i.val).2.1 := by
          rw [hxi, ← hhist_i]
          exact ((hcons v hv_abs hv_fix i.val hi_n).1).symm
        have hgx : g (firstOrderRun step f g 0 i.val) = (stn.hist i.val).2.2 := by
          rw [hxi, ← hhist_i]
          have hex : ∃ j < n, (stn.hist j).1 = (stn.hist i.val).1 := ⟨i.val, hi_n, rfl⟩
          simp only [g, hex, ↓reduceDIte]
          exact huniq hex.choose hex.choose_spec.1 i.val hi_n hex.choose_spec.2
        change (firstOrderRun step f g 0 i.val, f (firstOrderRun step f g 0 i.val),
            g (firstOrderRun step f g 0 i.val)) = (resistingTrace step L (k + 1)).hist i.val
        rw [hhist_eq, hfx, hgx, hxi, ← hhist_i]
  refine ⟨v, g, hv_abs, hg_sub, hf_conv, hf_qg, hmin, hdist, ?_⟩
  rw [hrun n le_rfl]
  have hfree_abs : 1 ≤ |(stn.currX - v) jFree| := by
    have hvfree : v jFree = if 0 ≤ stn.currX jFree then -1 else 1 := by
      change (if jFree ∈ stn.fixed then stn.signs jFree
        else if 0 ≤ stn.currX jFree then -1 else 1) = _
      simp [hjFree]
    rw [PiLp.sub_apply, hvfree]
    split_ifs with hnn
    · rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
      linarith
    · push Not at hnn
      rw [abs_of_neg (by linarith)]
      linarith
  have hlinf : 1 ≤ linfNorm (stn.currX - v) :=
    hfree_abs.trans (abs_apply_le_linfNorm (stn.currX - v) jFree)
  have hsq : 1 ≤ (linfNorm (stn.currX - v)) ^ 2 := by nlinarith [linfNorm_nonneg (stn.currX - v)]
  have hdist_sq : (Metric.infDist 0 (minimizerSet f)) ^ 2 = (n + 1 : ℝ) := by
    rw [hdist, Real.sq_sqrt (by positivity)]
  rw [hdist_sq]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hlhs : (L / 2) * (1 / (n + 1 : ℝ)) * (n + 1 : ℝ) = L / 2 := by field_simp [hn1]
  rw [hlhs]
  change L / 2 ≤ linfNormSq L (stn.currX - v) - linfNormSq L (v - v)
  rw [sub_self, linfNormSq_zero, sub_zero, linfNormSq_def]
  nlinarith

end WithoutSpan

end Papers.arxiv_2205_15033
