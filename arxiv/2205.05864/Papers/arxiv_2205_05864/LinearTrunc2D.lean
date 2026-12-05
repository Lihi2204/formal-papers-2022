module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.Linear2D
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 2 (Local Truncation Error): 2D Linear Schemes `\eqref{2Deqn4}` and `\eqref{Local_err}`

Formalizes the local truncation error analysis of Section 2 (`arXiv:2205.05864v1`) under standard
Lean axioms: the truncation error expansion `\eqref{2Deqn4}`, fourth-order convergence rate
`O(τ^2 + h_x^4 + h_y^4)` when `r_x = r_y = 1/6` (`\eqref{Local_erra}`), second-order rate
`O(τ^2 + h_x^2 + h_y^2)` for bounded mesh ratios (`\eqref{Local_errd}`), constant-convection
specializations for `\eqref{2Deqn7a}`, and Note 2 (`erratum2_counterexample`, line 229).

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 2 (lines 221--260 and `\eqref{2Deqn4}`,
  `\eqref{Local_err}`), `arXiv:2205.05864v1`.

## Formalization notes

See `Papers/arxiv_2205_05864/README.md` (`## Formalization Notes`, Note 2, line 229).
-/

public section

namespace Papers.arxiv_2205_05864

open Set

/-! ### Local Truncation Error Definitions and Private Helpers -/

/-- Local truncation error of `\eqref{2Deqn1a}` on $U_{ij}^k = u(\mathbf{x}_{ij}, t_k)$. -/
noncomputable def localTruncErr2D (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
    correctedScheme2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n k
      (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij

theorem localTruncErr2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k = fun ij ↦
      δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
        correctedScheme2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n k
          (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij := by rfl

/-- Local truncation error of the constant-convection scheme `\eqref{2Deqn7a}`. -/
noncomputable def constLocalTruncErr2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
    constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k
      (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij

theorem constLocalTruncErr2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    constLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n k = fun ij ↦
      δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
        constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k
          (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij := by rfl

private lemma memSpatial_bound {L₁ R₁ L₂ R₂ : ℝ} {px py : ℕ} {c : (ℝ × ℝ) → ℝ}
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c) (ds : List Coord2D)
    (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py) (ht : ds.count .t = 0) :
    ∃ M ≥ 0, ∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂,
      |wordDeriv2D L₁ R₁ L₂ R₂ 1 ds (fun p _ ↦ c p) xy 0| ≤ M := by
  rw [memSpatialSmooth2D_def] at hc
  obtain ⟨M, hM0, hM⟩ := wordDeriv2D_bound hc ds hx hy (by omega)
  exact ⟨M, hM0, fun xy hxy ↦ hM (xy, 0) (mem_closedCylinder2D_iff.mpr ⟨hxy, by norm_num⟩)⟩

private lemma abs_mul_le_of {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private lemma gridCoord_shift_pair {L R : ℝ} (m : ℕ) (i : ℤ) :
    gridCoord L R m (i - 1) = gridCoord L R m i - gridStep L R m ∧
      gridCoord L R m (i + 1) = gridCoord L R m i + gridStep L R m :=
  ⟨by rw [show (i - 1 : ℤ) = i + (-1 : ℤ) by ring, gridCoord_add_int]; simp; ring,
   by rw [show (i + 1 : ℤ) = i + (1 : ℤ) by ring, gridCoord_add_int]; simp⟩

private lemma sampleGrid2D_1d_bounds {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hu : MemC664 L₁ R₁ L₂ R₂ T u) :
    ∃ M ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
      let U := sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let τ := tauStep T n
      let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; let t := gridTime T n k
      let D := wordDeriv2D L₁ R₁ L₂ R₂ T
      |δtFwd τ U k ij - (D [.t] u xy t + (τ / 2) * D [.t, .t] u xy t)| ≤ M * τ ^ 2 ∧
      |δxSq hx (U k) ij - (D [.x, .x] u xy t + (hx ^ 2 / 12) * D [.x, .x, .x, .x] u xy t)| ≤
        M * hx ^ 4 ∧
      |δySq hy (U k) ij - (D [.y, .y] u xy t + (hy ^ 2 / 12) * D [.y, .y, .y, .y] u xy t)| ≤
        M * hy ^ 4 ∧
      |ΔxCentered hx (U k) ij - (D [.x] u xy t + (hx ^ 2 / 6) * D [.x, .x, .x] u xy t)| ≤
        M * hx ^ 4 ∧
      |ΔyCentered hy (U k) ij - (D [.y] u xy t + (hy ^ 2 / 6) * D [.y, .y, .y] u xy t)| ≤
        M * hy ^ 4 ∧
      |δxSq hx (U k) ij - D [.x, .x] u xy t| ≤ M * hx ^ 2 ∧
      |δySq hy (U k) ij - D [.y, .y] u xy t| ≤ M * hy ^ 2 ∧
      |ΔxCentered hx (U k) ij - D [.x] u xy t| ≤ M * hx ^ 2 ∧
      |ΔyCentered hy (U k) ij - D [.y] u xy t| ≤ M * hy ^ 2 := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  have wb := fun ds hx hy ht ↦ wordDeriv2D_bound hu' ds hx hy ht
  obtain ⟨Mt3, _, hMt3⟩ := wb [.t, .t, .t] (by decide) (by decide) (by decide)
  obtain ⟨Mx6, _, hMx6⟩ := wb [.x, .x, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My6, _, hMy6⟩ := wb [.y, .y, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx5, _, hMx5⟩ := wb [.x, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My5, _, hMy5⟩ := wb [.y, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx4, _, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My4, _, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx3, _, hMx3⟩ := wb [.x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My3, _, hMy3⟩ := wb [.y, .y, .y] (by decide) (by decide) (by decide)
  let M := Mt3 + Mx6 + My6 + Mx5 + My5 + Mx4 + My4 + Mx3 + My3
  refine ⟨M, by positivity, ?_⟩
  rintro m₁ m₂ n hm₁ hm₂ hn k hk ⟨i, j⟩ hij
  have hij' := mem_omega2D_iff.mp hij
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂
  set τ := tauStep T n; set t := gridTime T n k
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hτ : 0 < τ := tauStep_pos hT hn
  obtain ⟨hxm, hx0, hxp⟩ := interior_gridCoord_triple h₁.le hij'.1.1 hij'.1.2
  obtain ⟨hym, hy0, hyp⟩ := interior_gridCoord_triple h₂.le hij'.2.1 hij'.2.2
  have ht0 : t ∈ Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
  have ht1 : t + τ ∈ Icc 0 T := by rw [← gridTime_succ]; exact gridTime_mem_Icc hT.le hn hk
  obtain ⟨hm1, hp1⟩ := gridCoord_shift_pair m₁ i; obtain ⟨hm2, hp2⟩ := gridCoord_shift_pair m₂ j
  have memC : ∀ {s r w : ℝ}, s ∈ Icc L₁ R₁ → r ∈ Icc L₂ R₂ → w ∈ Icc 0 T →
      ((s, r), w) ∈ closedCylinder2D L₁ R₁ L₂ R₂ T :=
    fun hs hr hw ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hs, hr⟩, hw⟩
  have hst := memSmooth2D_contDiffOn_t hT hu' (ds := []) (m := 3)
    (by simp) (by simp) (by simp) hx0 hy0
  have hsx := memSmooth2D_contDiffOn_x h₁ hu' (ds := []) (m := 6)
    (by simp) (by simp) (by simp) hy0 ht0
  have hsy := memSmooth2D_contDiffOn_y h₂ hu' (ds := []) (m := 6)
    (by simp) (by simp) (by simp) hx0 ht0
  have hdt := forwardTimeTaylor_bound hτ ht0 ht1 hst.1 fun s hs ↦ by
    rw [hst.2 3 (by decide) s hs]; exact hMt3 ((x, y), s) (memC hx0 hy0 hs)
  have hdx4 := centeredSecondDiff_order4_bound hhx hxm hx0 hxp hsx.1 fun s hs ↦ by
    rw [hsx.2 6 (by decide) s hs]; exact hMx6 ((s, y), t) (memC hs hy0 ht0)
  have hdy4 := centeredSecondDiff_order4_bound hhy hym hy0 hyp hsy.1 fun s hs ↦ by
    rw [hsy.2 6 (by decide) s hs]; exact hMy6 ((x, s), t) (memC hx0 hs ht0)
  have hdx14 := centeredFirstDiff_order4_bound hhx hxm hx0 hxp (hsx.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsx.2 5 (by decide) s hs]; exact hMx5 ((s, y), t) (memC hs hy0 ht0)
  have hdy14 := centeredFirstDiff_order4_bound hhy hym hy0 hyp (hsy.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsy.2 5 (by decide) s hs]; exact hMy5 ((x, s), t) (memC hx0 hs ht0)
  have hdx2 := centeredSecondDiff_order2_bound hhx hxm hx0 hxp (hsx.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsx.2 4 (by decide) s hs]; exact hMx4 ((s, y), t) (memC hs hy0 ht0)
  have hdy2 := centeredSecondDiff_order2_bound hhy hym hy0 hyp (hsy.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsy.2 4 (by decide) s hs]; exact hMy4 ((x, s), t) (memC hx0 hs ht0)
  have hdx12 := centeredFirstDiff_order2_bound hhx hxm hx0 hxp (hsx.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsx.2 3 (by decide) s hs]; exact hMx3 ((s, y), t) (memC hs hy0 ht0)
  have hdy12 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hsy.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsy.2 3 (by decide) s hs]; exact hMy3 ((x, s), t) (memC hx0 hs ht0)
  rw [hst.2 1 (by decide) t ht0, hst.2 2 (by decide) t ht0] at hdt
  rw [hsx.2 2 (by decide) x hx0, hsx.2 4 (by decide) x hx0] at hdx4
  rw [hsy.2 2 (by decide) y hy0, hsy.2 4 (by decide) y hy0] at hdy4
  rw [hsx.2 1 (by decide) x hx0, hsx.2 3 (by decide) x hx0] at hdx14
  rw [hsy.2 1 (by decide) y hy0, hsy.2 3 (by decide) y hy0] at hdy14
  rw [hsx.2 2 (by decide) x hx0] at hdx2; rw [hsy.2 2 (by decide) y hy0] at hdy2
  rw [hsx.2 1 (by decide) x hx0] at hdx12; rw [hsy.2 1 (by decide) y hy0] at hdy12
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    wordDeriv2D_nil] at hdt hdx4 hdy4 hdx14 hdy14 hdx2 hdy2 hdx12 hdy12
  have hM_nn : ∀ c, c ∈ [Mt3 / 2, Mx6 / 60, My6 / 60, Mx5 / 24, My5 / 24,
      Mx4 / 3, My4 / 3, Mx3 / 2, My3 / 2] → c ≤ M := by
    have p : 0 ≤ Mt3 ∧ 0 ≤ Mx6 ∧ 0 ≤ My6 ∧ 0 ≤ Mx5 ∧ 0 ≤ My5 ∧
        0 ≤ Mx4 ∧ 0 ≤ My4 ∧ 0 ≤ Mx3 ∧ 0 ≤ My3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      exacts [(abs_nonneg _).trans (hMt3 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMx6 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMy6 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMx5 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMy5 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMx4 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMy4 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMx3 _ (memC hx0 hy0 ht0)),
        (abs_nonneg _).trans (hMy3 _ (memC hx0 hy0 ht0))]
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [M] <;> linarith
  dsimp only
  simp only [δtFwd_apply, δxSq_apply, δySq_apply, ΔxCentered_apply, ΔyCentered_apply,
    sampleGrid2D_apply, gridPoint2D_def, gridTime_succ, hm1, hp1, hm2, hp2]
  exact ⟨hdt.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdx4.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdy4.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdx14.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdy14.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdx2.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdy2.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdx12.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity)),
    hdy12.trans (mul_le_mul_of_nonneg_right (hM_nn _ (by simp)) (by positivity))⟩

/-! ### Truncation Error Expansion `\eqref{2Deqn4}`, Orders `\eqref{Local_err}`, and Erratum 2 -/

/-- Local truncation error expansion `\eqref{2Deqn4}` for `\eqref{2Deqn1a}`. -/
theorem localTruncErr2D_expansion {L₁ R₁ L₂ R₂ T a b : ℝ} {c d : (ℝ × ℝ) → ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 c) (hd : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 d)
    (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let τ := tauStep T n
      let rx := stepRatio a τ hx; let ry := stepRatio b τ hy
      let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; let t := gridTime T n k
      |localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij -
        ((a * hx ^ 2 / 2) * (rx - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t +
         (b * hy ^ 2 / 2) * (ry - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t +
         c xy * hx ^ 2 * (rx - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t +
         d xy * hy ^ 2 * (ry - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t)| ≤
        C * (τ ^ 2 + τ * hx ^ 2 + τ * hy ^ 2 + hx ^ 4 + hy ^ 4) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  obtain ⟨M, hM0, h1d⟩ := sampleGrid2D_1d_bounds h₁ h₂ hT hu
  obtain ⟨C1, hC1_0, hC1⟩ := crossDiff2D_δxSq_δySq_bound h₁ h₂ hT hu
  obtain ⟨C2, hC2_0, hC2⟩ := crossDiff2D_δxSq_Δy_bound h₁ h₂ hT hu
  obtain ⟨C3, hC3_0, hC3⟩ := crossDiff2D_δySq_Δx_bound h₁ h₂ hT hu
  obtain ⟨C4, hC4_0, hC4⟩ := crossDiff2D_Δx_Δy_bound h₁ h₂ hT hu
  obtain ⟨Bc, hBc0, hBc⟩ := memSpatial_bound hc [] (by decide) (by decide) rfl
  obtain ⟨Bd, hBd0, hBd⟩ := memSpatial_bound hd [] (by decide) (by decide) rfl
  obtain ⟨Bcx, hBcx0, hBcx⟩ := memSpatial_bound hc [.x] (by decide) (by decide) rfl
  obtain ⟨Bcy, hBcy0, hBcy⟩ := memSpatial_bound hc [.y] (by decide) (by decide) rfl
  obtain ⟨Bdx, hBdx0, hBdx⟩ := memSpatial_bound hd [.x] (by decide) (by decide) rfl
  obtain ⟨Bdy, hBdy0, hBdy⟩ := memSpatial_bound hd [.y] (by decide) (by decide) rfl
  obtain ⟨Bcxx, hBcxx0, hBcxx⟩ := memSpatial_bound hc [.x, .x] (by decide) (by decide) rfl
  obtain ⟨Bcyy, hBcyy0, hBcyy⟩ := memSpatial_bound hc [.y, .y] (by decide) (by decide) rfl
  obtain ⟨Bdxx, hBdxx0, hBdxx⟩ := memSpatial_bound hd [.x, .x] (by decide) (by decide) rfl
  obtain ⟨Bdyy, hBdyy0, hBdyy⟩ := memSpatial_bound hd [.y, .y] (by decide) (by decide) rfl
  let Kxx := |a| * Bcx + Bc ^ 2 / 2; let Kyy := |b| * Bdy + Bd ^ 2 / 2
  let Kx := (|a| * Bcxx + |b| * Bcyy + Bc * Bcx + Bd * Bcy) / 2
  let Ky := (|a| * Bdxx + |b| * Bdyy + Bc * Bdx + Bd * Bdy) / 2
  let Kxy := |a| * Bdx + |b| * Bcy + Bc * Bd
  let C := M + (|a| + |b| + Bc + Bd) * M +
    (Kxx + Kyy + Kx + Ky) * M + Kxy * C4 + |a * b| * C1 + |a| * Bd * C2 + |b| * Bc * C3
  have hpde_cl := satisfiesLinearPDE2D_on_closedCylinder2D h₁ h₂ hT
    (memSmooth2D_mono hu' (by decide) (by decide) (by decide))
    (memSpatial_cont hc) (memSpatial_cont hd) (memSmooth2D_cont_nil hf) hpde
  have hutt := linear2D_second_time_deriv_eq h₁ h₂ hT hu hc hd hf hpde
  refine ⟨C, by positivity, fun m₁ m₂ n hm₁ hm₂ hn k hk ij hij ↦ ?_⟩
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set τ := tauStep T n
  set rx := stepRatio a τ hx; set ry := stepRatio b τ hy
  set xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; set t := gridTime T n k
  set U := sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hτ : 0 < τ := tauStep_pos hT hn
  have hxy_mem : xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂ := by
    have hb := mem_barOmega2D_iff.mp (omega2D_subset_barOmega2D m₁ m₂ hij)
    rw [show xy = (gridCoord L₁ R₁ m₁ ij.1, gridCoord L₂ R₂ m₂ ij.2) from gridPoint2D_def ..]
    exact ⟨gridCoord_mem_Icc h₁.le hb.1.1 hb.1.2, gridCoord_mem_Icc h₂.le hb.2.1 hb.2.2⟩
  have hq_mem : (xy, t) ∈ closedCylinder2D L₁ R₁ L₂ R₂ T :=
    mem_closedCylinder2D_iff.mpr ⟨hxy_mem, gridTime_mem_Icc hT.le hn hk.le⟩
  obtain ⟨e_t, e_xx4, e_yy4, e_x4, e_y4, e_xx2, e_yy2, e_x2, e_y2⟩ :=
    h1d m₁ m₂ n hm₁ hm₂ hn k hk ij hij
  have e_xxyy := hC1 m₁ m₂ n hm₁ hm₂ hn k hk.le ij hij
  have e_xxy := hC2 m₁ m₂ n hm₁ hm₂ hn k hk.le ij hij
  have e_xyy := hC3 m₁ m₂ n hm₁ hm₂ hn k hk.le ij hij
  have e_xy := hC4 m₁ m₂ n hm₁ hm₂ hn k hk.le ij hij
  rw [wordDeriv2D_perm h₁ h₂ hT hu' (ds₁ := [.x, .y, .y]) (ds₂ := [.y, .y, .x])
    (by decide) (by decide) (by decide) (by decide) (xy, t) hq_mem] at e_xyy
  have hrx : (a * hx ^ 2 / 2) * rx = (τ / 2) * a ^ 2 := by
    dsimp only [rx]; rw [stepRatio_def]; field_simp
  have hry : (b * hy ^ 2 / 2) * ry = (τ / 2) * b ^ 2 := by
    dsimp only [ry]; rw [stepRatio_def]; field_simp
  have hrc : c xy * hx ^ 2 * rx = τ * a * c xy := by
    dsimp only [rx]; rw [stepRatio_def]; field_simp
  have hrd : d xy * hy ^ 2 * ry = τ * b * d xy := by
    dsimp only [ry]; rw [stepRatio_def]; field_simp
  set T0 := δtFwd τ U k ij - (wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u xy t +
    (τ / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.t, .t] u xy t)
  set T1 := a * (δxSq hx (U k) ij - (wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t +
    (hx ^ 2 / 12) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t))
  set T2 := b * (δySq hy (U k) ij - (wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t +
    (hy ^ 2 / 12) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t))
  set T3 := c xy * (ΔxCentered hx (U k) ij - (wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t +
    (hx ^ 2 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t))
  set T4 := d xy * (ΔyCentered hy (U k) ij - (wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t +
    (hy ^ 2 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t))
  set T5 := τ * ((2 * a * sderivX L₁ R₁ c xy + c xy ^ 2) / 2) *
    (δxSq hx (U k) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t)
  set T6 := τ * ((2 * b * sderivY L₂ R₂ d xy + d xy ^ 2) / 2) *
    (δySq hy (U k) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t)
  set T7 := τ * ((a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy +
    c xy * sderivX L₁ R₁ c xy + d xy * sderivY L₂ R₂ c xy) / 2) *
    (ΔxCentered hx (U k) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t)
  set T8 := τ * ((a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy +
    c xy * sderivX L₁ R₁ d xy + d xy * sderivY L₂ R₂ d xy) / 2) *
    (ΔyCentered hy (U k) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t)
  set T9 := τ * ((2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy + 2 * c xy * d xy) / 2) *
    (ΔxCentered hx (fun p ↦ ΔyCentered hy (U k) p) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u xy t)
  set T10 := τ * (a * b) *
    (δxSq hx (fun p ↦ δySq hy (U k) p) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u xy t)
  set T11 := τ * a * d xy *
    (δxSq hx (fun p ↦ ΔyCentered hy (U k) p) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u xy t)
  set T12 := τ * b * c xy *
    (δySq hy (fun p ↦ ΔxCentered hx (U k) p) ij - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x] u xy t)
  have hid : localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij -
      ((a * hx ^ 2 / 2) * (rx - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t +
       (b * hy ^ 2 / 2) * (ry - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t +
       c xy * hx ^ 2 * (rx - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t +
       d xy * hy ^ 2 * (ry - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t) =
      T0 - T1 - T2 - T3 - T4 - T5 - T6 - T7 - T8 - T9 - T10 - T11 - T12 := by
    rw [localTruncErr2D_def, correctedScheme2D_def, correctedSource2D_def]
    dsimp only [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12]
    rw [hpde_cl (xy, t) hq_mem, hutt (xy, t) hq_mem, linear2DSecondTimeDerivRHS_def]; dsimp only
    linear_combination -(wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t) * hrx -
      (wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t) * hry -
      (wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t) * hrc -
      (wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t) * hrd
  have hbc : |c xy| ≤ Bc := by simpa only [wordDeriv2D_nil] using hBc xy hxy_mem
  have hbd : |d xy| ≤ Bd := by simpa only [wordDeriv2D_nil] using hBd xy hxy_mem
  have hsx : ∀ {g : (ℝ × ℝ) → ℝ} {B}, (∀ p ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂,
      |wordDeriv2D L₁ R₁ L₂ R₂ 1 [.x] (fun q _ ↦ g q) p 0| ≤ B) → |sderivX L₁ R₁ g xy| ≤ B :=
    fun hg ↦ by
      simpa only [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_def, sderivX_def] using hg xy hxy_mem
  have hsy : ∀ {g : (ℝ × ℝ) → ℝ} {B}, (∀ p ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂,
      |wordDeriv2D L₁ R₁ L₂ R₂ 1 [.y] (fun q _ ↦ g q) p 0| ≤ B) → |sderivY L₂ R₂ g xy| ≤ B :=
    fun hg ↦ by
      simpa only [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_def, sderivY_def] using hg xy hxy_mem
  have hsxx : ∀ {g : (ℝ × ℝ) → ℝ} {B}, (∀ p ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂,
      |wordDeriv2D L₁ R₁ L₂ R₂ 1 [.x, .x] (fun q _ ↦ g q) p 0| ≤ B) →
      |sderivX L₁ R₁ (sderivX L₁ R₁ g) xy| ≤ B := fun hg ↦ by
    simpa only [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_def, sderivX_def] using hg xy hxy_mem
  have hsyy : ∀ {g : (ℝ × ℝ) → ℝ} {B}, (∀ p ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂,
      |wordDeriv2D L₁ R₁ L₂ R₂ 1 [.y, .y] (fun q _ ↦ g q) p 0| ≤ B) →
      |sderivY L₂ R₂ (sderivY L₂ R₂ g) xy| ≤ B := fun hg ↦ by
    simpa only [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_def, sderivY_def] using hg xy hxy_mem
  have hbcx := hsx hBcx; have hbcy := hsy hBcy; have hbdx := hsx hBdx; have hbdy := hsy hBdy
  have hbcxx := hsxx hBcxx; have hbcyy := hsyy hBcyy
  have hbdxx := hsxx hBdxx; have hbdyy := hsyy hBdyy
  have h2a : |(2 : ℝ)| ≤ 2 := by norm_num
  have h2aa : |2 * a| ≤ 2 * |a| := abs_mul_le_of h2a le_rfl
  have h2bb : |2 * b| ≤ 2 * |b| := abs_mul_le_of h2a le_rfl
  have hKxx : |(2 * a * sderivX L₁ R₁ c xy + c xy ^ 2) / 2| ≤ Kxx := by
    have h2 : |c xy ^ 2| ≤ Bc ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hbc 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (abs_mul_le_of h2aa hbcx) h2)) (by norm_num)).trans_eq (by dsimp only [Kxx]; ring)
  have hKyy : |(2 * b * sderivY L₂ R₂ d xy + d xy ^ 2) / 2| ≤ Kyy := by
    have h2 : |d xy ^ 2| ≤ Bd ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (abs_mul_le_of h2bb hbdy) h2)) (by norm_num)).trans_eq (by dsimp only [Kyy]; ring)
  have hKx : |(a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy +
      c xy * sderivX L₁ R₁ c xy + d xy * sderivY L₂ R₂ c xy) / 2| ≤ Kx := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [Kx]
    linarith only [abs_add_le (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy +
        b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy + c xy * sderivX L₁ R₁ c xy)
        (d xy * sderivY L₂ R₂ c xy),
      abs_add_le (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy +
        b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy) (c xy * sderivX L₁ R₁ c xy),
      abs_add_le (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy) (b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy),
      abs_mul_le_of (le_refl |a|) hbcxx, abs_mul_le_of (le_refl |b|) hbcyy,
      abs_mul_le_of hbc hbcx, abs_mul_le_of hbd hbcy]
  have hKy : |(a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy +
      c xy * sderivX L₁ R₁ d xy + d xy * sderivY L₂ R₂ d xy) / 2| ≤ Ky := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [Ky]
    linarith only [abs_add_le (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy +
        b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy + c xy * sderivX L₁ R₁ d xy)
        (d xy * sderivY L₂ R₂ d xy),
      abs_add_le (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy +
        b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy) (c xy * sderivX L₁ R₁ d xy),
      abs_add_le (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy) (b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy),
      abs_mul_le_of (le_refl |a|) hbdxx, abs_mul_le_of (le_refl |b|) hbdyy,
      abs_mul_le_of hbc hbdx, abs_mul_le_of hbd hbdy]
  have hKxy : |(2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy + 2 * c xy * d xy) / 2| ≤
      Kxy := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy)
        (2 * c xy * d xy),
      abs_add_le (2 * a * sderivX L₁ R₁ d xy) (2 * b * sderivY L₂ R₂ c xy),
      abs_mul_le_of h2aa hbdx, abs_mul_le_of h2bb hbcy,
      abs_mul_le_of (abs_mul_le_of h2a hbc) hbd]
  have hτa : |τ| ≤ τ := by rw [abs_of_pos hτ]
  have b1 : |T1| ≤ |a| * (M * hx ^ 4) := abs_mul_le_of le_rfl e_xx4
  have b2 : |T2| ≤ |b| * (M * hy ^ 4) := abs_mul_le_of le_rfl e_yy4
  have b3 : |T3| ≤ Bc * (M * hx ^ 4) := abs_mul_le_of hbc e_x4
  have b4 : |T4| ≤ Bd * (M * hy ^ 4) := abs_mul_le_of hbd e_y4
  have b5 : |T5| ≤ τ * Kxx * (M * hx ^ 2) := abs_mul_le_of (abs_mul_le_of hτa hKxx) e_xx2
  have b6 : |T6| ≤ τ * Kyy * (M * hy ^ 2) := abs_mul_le_of (abs_mul_le_of hτa hKyy) e_yy2
  have b7 : |T7| ≤ τ * Kx * (M * hx ^ 2) := abs_mul_le_of (abs_mul_le_of hτa hKx) e_x2
  have b8 : |T8| ≤ τ * Ky * (M * hy ^ 2) := abs_mul_le_of (abs_mul_le_of hτa hKy) e_y2
  have b9 : |T9| ≤ τ * Kxy * (C4 * (hx ^ 2 + hy ^ 2)) := abs_mul_le_of (abs_mul_le_of hτa hKxy) e_xy
  have b10 : |T10| ≤ τ * |a * b| * (C1 * (hx ^ 2 + hy ^ 2)) :=
    abs_mul_le_of (abs_mul_le_of hτa le_rfl) e_xxyy
  have b11 : |T11| ≤ τ * |a| * Bd * (C2 * (hx ^ 2 + hy ^ 2)) :=
    abs_mul_le_of (abs_mul_le_of (abs_mul_le_of hτa le_rfl) hbd) e_xxy
  have b12 : |T12| ≤ τ * |b| * Bc * (C3 * (hx ^ 2 + hy ^ 2)) :=
    abs_mul_le_of (abs_mul_le_of (abs_mul_le_of hτa le_rfl) hbc) e_xyy
  have hs : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x - y| ≤ A + B := fun hx hy ↦
    (abs_sub _ _).trans (add_le_add hx hy)
  have htri : |T0 - T1 - T2 - T3 - T4 - T5 - T6 - T7 - T8 - T9 - T10 - T11 - T12| ≤
      |T0| + |T1| + |T2| + |T3| + |T4| + |T5| + |T6| + |T7| + |T8| +
      |T9| + |T10| + |T11| + |T12| :=
    hs (hs (hs (hs (hs (hs (hs (hs (hs (hs (hs (hs (le_refl |T0|) (le_refl |T1|)) (le_refl _))
      (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _))
      (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
  let Ax := (Kxx + Kx) * M + Kxy * C4 + |a * b| * C1 + |a| * Bd * C2 + |b| * Bc * C3
  let Ay := (Kyy + Ky) * M + Kxy * C4 + |a * b| * C1 + |a| * Bd * C2 + |b| * Bc * C3
  have hrem : |T0| + |T1| + |T2| + |T3| + |T4| + |T5| + |T6| + |T7| + |T8| +
      |T9| + |T10| + |T11| + |T12| ≤ M * τ ^ 2 + Ax * (τ * hx ^ 2) + Ay * (τ * hy ^ 2) +
      ((|a| + Bc) * M) * hx ^ 4 + ((|b| + Bd) * M) * hy ^ 4 := by
    linarith only [e_t, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
  have hrest0 : 0 ≤ (|a| + |b| + Bc + Bd) * M + (Kxx + Kyy + Kx + Ky) * M +
      Kxy * C4 + |a * b| * C1 + |a| * Bd * C2 + |b| * Bc * C3 := by positivity
  have hrest' : 0 ≤ (Kxx + Kyy + Kx + Ky) * M +
      Kxy * C4 + |a * b| * C1 + |a| * Bd * C2 + |b| * Bc * C3 := by positivity
  have hAx : Ax ≤ C := by
    have hp : 0 ≤ M + (|a| + |b| + Bc + Bd) * M + (Kyy + Ky) * M := by positivity
    dsimp only [C, Ax]; linarith only [hp]
  have hAy : Ay ≤ C := by
    have hp : 0 ≤ M + (|a| + |b| + Bc + Bd) * M + (Kxx + Kx) * M := by positivity
    dsimp only [C, Ay]; linarith only [hp]
  have h_ab : (|a| + Bc) * M ≤ C := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg b, hBd0] : |a| + Bc ≤ |a| + |b| + Bc + Bd) hM0
    dsimp only [C]; linarith only [hm, hM0, hrest']
  have h_bb : (|b| + Bd) * M ≤ C := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg a, hBc0] : |b| + Bd ≤ |a| + |b| + Bc + Bd) hM0
    dsimp only [C]; linarith only [hm, hM0, hrest']
  have hs1 := mul_le_mul_of_nonneg_right
    (by dsimp only [C]; linarith only [hrest0] : M ≤ C) (sq_nonneg τ)
  have hs2 := mul_le_mul_of_nonneg_right hAx (mul_nonneg hτ.le (sq_nonneg hx))
  have hs3 := mul_le_mul_of_nonneg_right hAy (mul_nonneg hτ.le (sq_nonneg hy))
  have hs4 := mul_le_mul_of_nonneg_right h_ab (pow_nonneg hhx.le 4)
  have hs5 := mul_le_mul_of_nonneg_right h_bb (pow_nonneg hhy.le 4)
  dsimp only; rw [hid]; linarith only [htri, hrem, hs1, hs2, hs3, hs4, hs5]

/-- Fourth-order local truncation error `\eqref{Local_erra}` when $r_x = r_y = 1/6$. -/
theorem localTruncErr2D_order4 {L₁ R₁ L₂ R₂ T a b : ℝ} {c d : (ℝ × ℝ) → ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 c) (hd : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 d)
    (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4) := by
  obtain ⟨C, hC0, hexp⟩ := localTruncErr2D_expansion h₁ h₂ hT hu hc hd hf hpde
  refine ⟨2 * C, by linarith, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ ?_⟩
  have h := hexp m₁ m₂ n hm₁ hm₂ hn k hk ij hij; dsimp only at h
  simp only [hrx, hry, sub_self, mul_zero, zero_mul, add_zero, sub_zero] at h
  have h1 : tauStep T n * gridStep L₁ R₁ m₁ ^ 2 ≤ (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4) / 2 :=
    by nlinarith [sq_nonneg (tauStep T n - gridStep L₁ R₁ m₁ ^ 2)]
  have h2 : tauStep T n * gridStep L₂ R₂ m₂ ^ 2 ≤ (tauStep T n ^ 2 + gridStep L₂ R₂ m₂ ^ 4) / 2 :=
    by nlinarith [sq_nonneg (tauStep T n - gridStep L₂ R₂ m₂ ^ 2)]
  have h3 : tauStep T n ^ 2 + tauStep T n * gridStep L₁ R₁ m₁ ^ 2 +
      tauStep T n * gridStep L₂ R₂ m₂ ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4 ≤
      2 * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4) := by
    have p1 : 0 ≤ gridStep L₁ R₁ m₁ ^ 4 := by positivity
    have p2 : 0 ≤ gridStep L₂ R₂ m₂ ^ 4 := by positivity
    linarith only [h1, h2, p1, p2]
  exact (h.trans (mul_le_mul_of_nonneg_left h3 hC0)).trans_eq (by ring)

/-- Second-order local truncation error `\eqref{Local_errd}` for $r_x, r_y \le R_{\max}$. -/
theorem localTruncErr2D_order2 {L₁ R₁ L₂ R₂ T a b Rmax : ℝ} {c d : (ℝ × ℝ) → ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (ha : 0 < a) (hb : 0 < b) (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 c) (hd : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 d)
    (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) ≤ Rmax →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) ≤ Rmax →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  obtain ⟨C0, hC0, hexp⟩ := localTruncErr2D_expansion h₁ h₂ hT hu hc hd hf hpde
  have wb := fun ds hx hy ht ↦ wordDeriv2D_bound hu' ds hx hy ht
  obtain ⟨Mx4, _, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My4, _, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx3, _, hMx3⟩ := wb [.x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My3, _, hMy3⟩ := wb [.y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Bc, _, hBc⟩ := memSpatial_bound hc [] (by decide) (by decide) rfl
  obtain ⟨Bd, _, hBd⟩ := memSpatial_bound hd [] (by decide) (by decide) rfl
  let R := max Rmax 0 + 1 / 6; let L := max (R₁ - L₁) (R₂ - L₂)
  let C := C0 * (1 + T + L ^ 2) + R * (a / 2 * Mx4 + b / 2 * My4 + Bc * Mx3 + Bd * My3)
  refine ⟨C, by positivity, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ ?_⟩
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set τ := tauStep T n
  set rx := stepRatio a τ hx; set ry := stepRatio b τ hy
  set xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; set t := gridTime T n k
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hτ : 0 < τ := tauStep_pos hT hn
  have hrx_p : 0 < rx := stepRatio_pos ha hτ hhx; have hry_p : 0 < ry := stepRatio_pos hb hτ hhy
  have hrx_a : |rx - 1 / 6| ≤ R := abs_le.mpr ⟨by dsimp only [R]; linarith [le_max_right Rmax 0],
    by dsimp only [R]; linarith [le_max_left Rmax 0]⟩
  have hry_a : |ry - 1 / 6| ≤ R := abs_le.mpr ⟨by dsimp only [R]; linarith [le_max_right Rmax 0],
    by dsimp only [R]; linarith [le_max_left Rmax 0]⟩
  have hxy_mem : xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂ := by
    have hb := mem_barOmega2D_iff.mp (omega2D_subset_barOmega2D m₁ m₂ hij)
    rw [show xy = (gridCoord L₁ R₁ m₁ ij.1, gridCoord L₂ R₂ m₂ ij.2) from gridPoint2D_def ..]
    exact ⟨gridCoord_mem_Icc h₁.le hb.1.1 hb.1.2, gridCoord_mem_Icc h₂.le hb.2.1 hb.2.2⟩
  have hq_mem : (xy, t) ∈ closedCylinder2D L₁ R₁ L₂ R₂ T :=
    mem_closedCylinder2D_iff.mpr ⟨hxy_mem, gridTime_mem_Icc hT.le hn hk.le⟩
  have h := hexp m₁ m₂ n hm₁ hm₂ hn k hk ij hij; dsimp only at h
  have hbc : |c xy| ≤ Bc := by simpa only [wordDeriv2D_nil] using hBc xy hxy_mem
  have hbd : |d xy| ≤ Bd := by simpa only [wordDeriv2D_nil] using hBd xy hxy_mem
  set A1 := (a * hx ^ 2 / 2) * (rx - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t
  set A2 := (b * hy ^ 2 / 2) * (ry - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t
  set A3 := c xy * hx ^ 2 * (rx - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t
  set A4 := d xy * hy ^ 2 * (ry - 1 / 6) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t
  have h1 : |A1| ≤ (R * (a / 2 * Mx4)) * hx ^ 2 := by
    linarith only [abs_mul_le_of (abs_mul_le_of (le_of_eq (abs_of_pos
      (show 0 < a * hx ^ 2 / 2 by positivity))) hrx_a) (hMx4 (xy, t) hq_mem)]
  have h2 : |A2| ≤ (R * (b / 2 * My4)) * hy ^ 2 := by
    linarith only [abs_mul_le_of (abs_mul_le_of (le_of_eq (abs_of_pos
      (show 0 < b * hy ^ 2 / 2 by positivity))) hry_a) (hMy4 (xy, t) hq_mem)]
  have h3 : |A3| ≤ (R * (Bc * Mx3)) * hx ^ 2 := by
    linarith only [abs_mul_le_of (abs_mul_le_of (abs_mul_le_of hbc
      (le_of_eq (abs_of_pos (sq_pos_of_pos hhx)))) hrx_a) (hMx3 (xy, t) hq_mem)]
  have h4 : |A4| ≤ (R * (Bd * My3)) * hy ^ 2 := by
    linarith only [abs_mul_le_of (abs_mul_le_of (abs_mul_le_of hbd
      (le_of_eq (abs_of_pos (sq_pos_of_pos hhy)))) hry_a) (hMy3 (xy, t) hq_mem)]
  have htri : |localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij| ≤
      |localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij - (A1 + A2 + A3 + A4)| +
      (|A1| + |A2| + |A3| + |A4|) := by
    have ha0 := abs_add_le (localTruncErr2D L₁ R₁ L₂ R₂ T a b c d f u m₁ m₂ n k ij -
      (A1 + A2 + A3 + A4)) (A1 + A2 + A3 + A4)
    rw [sub_add_cancel] at ha0
    linarith only [ha0, abs_add_le (A1 + A2 + A3) A4, abs_add_le (A1 + A2) A3, abs_add_le A1 A2]
  have hτ_le : τ ≤ T := tauStep_le_horizon hT.le hn
  have hhx4 : hx ^ 4 ≤ L ^ 2 * hx ^ 2 := by
    have hs := sq_le_sq' (by linarith [le_max_left (R₁ - L₁) (R₂ - L₂)])
      ((gridStep_le_length h₁.le hm₁).trans (le_max_left _ _))
    exact (by ring : hx ^ 4 = hx ^ 2 * hx ^ 2) ▸ mul_le_mul_of_nonneg_right hs (sq_nonneg hx)
  have hhy4 : hy ^ 4 ≤ L ^ 2 * hy ^ 2 := by
    have hs := sq_le_sq' (by linarith [le_max_right (R₁ - L₁) (R₂ - L₂)])
      ((gridStep_le_length h₂.le hm₂).trans (le_max_right _ _))
    exact (by ring : hy ^ 4 = hy ^ 2 * hy ^ 2) ▸ mul_le_mul_of_nonneg_right hs (sq_nonneg hy)
  have hpoly : τ ^ 2 + τ * hx ^ 2 + τ * hy ^ 2 + hx ^ 4 + hy ^ 4 ≤
      (1 + T + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right hτ_le (sq_nonneg hx),
      mul_le_mul_of_nonneg_right hτ_le (sq_nonneg hy),
      show 0 ≤ (T + L ^ 2) * τ ^ 2 by positivity, sq_nonneg hx, sq_nonneg hy, hhx4, hhy4]
  have hC0p : C0 * (τ ^ 2 + τ * hx ^ 2 + τ * hy ^ 2 + hx ^ 4 + hy ^ 4) ≤
      C0 * (1 + T + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2) :=
    (mul_le_mul_of_nonneg_left hpoly hC0).trans_eq (by ring)
  have hlead_le : R * (a / 2 * Mx4 + Bc * Mx3) * hx ^ 2 + R * (b / 2 * My4 + Bd * My3) * hy ^ 2 ≤
      R * (a / 2 * Mx4 + b / 2 * My4 + Bc * Mx3 + Bd * My3) * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by
    have hR0 : 0 ≤ R := by dsimp only [R]; linarith [le_max_right Rmax 0]
    have hx_nn := mul_nonneg hR0 (by positivity : 0 ≤ a / 2 * Mx4 + Bc * Mx3)
    have hy_nn := mul_nonneg hR0 (by positivity : 0 ≤ b / 2 * My4 + Bd * My3)
    nlinarith [sq_nonneg τ, sq_nonneg hx, sq_nonneg hy]
  have hfin : C0 * (1 + T + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2) +
      R * (a / 2 * Mx4 + b / 2 * My4 + Bc * Mx3 + Bd * My3) * (τ ^ 2 + hx ^ 2 + hy ^ 2) =
      C * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by dsimp only [C]; ring
  linarith only [htri, h, hC0p, h1, h2, h3, h4, hlead_le, hfin]

/-- Fourth-order local truncation error for `\eqref{2Deqn7a}`. -/
theorem constLocalTruncErr2D_order4 {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |constLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4) := by
  obtain ⟨C, hC0, hexp⟩ := localTruncErr2D_order4 h₁ h₂ hT hu
    (memSpatialSmooth2D_const 2 2 c₀ h₁ h₂) (memSpatialSmooth2D_const 2 2 d₀ h₁ h₂)
    hf (satisfiesConstLinearPDE2D_iff.mp hpde)
  exact ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ by
    rw [constLocalTruncErr2D_def]; dsimp only
    rw [← correctedScheme2D_eq_constConv_when_const h₁ h₂ _
      (omega2D_subset_barOmega2D m₁ m₂ hij)]
    exact hexp m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij⟩

/-- Second-order local truncation error for `\eqref{2Deqn7a}`. -/
theorem constLocalTruncErr2D_order2 {L₁ R₁ L₂ R₂ T a b c₀ d₀ Rmax : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (ha : 0 < a) (hb : 0 < b) (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) ≤ Rmax →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) ≤ Rmax →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |constLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  obtain ⟨C, hC0, hexp⟩ := localTruncErr2D_order2 h₁ h₂ hT ha hb hu
    (memSpatialSmooth2D_const 2 2 c₀ h₁ h₂) (memSpatialSmooth2D_const 2 2 d₀ h₁ h₂)
    hf (satisfiesConstLinearPDE2D_iff.mp hpde)
  exact ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ by
    rw [constLocalTruncErr2D_def]; dsimp only
    rw [← correctedScheme2D_eq_constConv_when_const h₁ h₂ _
      (omega2D_subset_barOmega2D m₁ m₂ hij)]
    exact hexp m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij⟩

private lemma dw01 {g : ℝ → ℝ} {v x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hg : HasDerivAt g v x) :
    derivWithin g (Icc 0 1) x = v :=
  hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hx)

/-- Counterexample witnessing Erratum 2 (`Optimal_convergence_rate_high_dimension.tex`, line 229):
on $(0, 1)^2 \times (0, 1]$ with $a = b = 1$, $c = 0$, $d = 1$, $f(x, y, t) = -2y - x^2$, and
exact polynomial solution $u(x, y, t) = x^2 y$, the repaired `\eqref{2Deqn1a}` has zero local
truncation error everywhere, whereas the verbatim line 229 formula gives $2 \tau (1 - \tau)$. -/
theorem erratum2_counterexample :
    let u : (ℝ × ℝ) → ℝ → ℝ := fun xy _ ↦ xy.1 ^ 2 * xy.2
    let c : (ℝ × ℝ) → ℝ := fun _ ↦ 0; let d : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let f : (ℝ × ℝ) → ℝ → ℝ := fun xy _ ↦ -2 * xy.2 - xy.1 ^ 2
    MemC664 0 1 0 1 1 u ∧ SatisfiesLinearPDE2D 0 1 0 1 1 1 1 c d f u ∧
      ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        let hx := gridStep 0 1 m₁; let hy := gridStep 0 1 m₂; let τ := tauStep 1 n
        let U := sampleGrid2D 0 1 0 1 1 m₁ m₂ n u
        let verbatimRHS := correctedScheme2D 0 1 0 1 1 1 1 c d f m₁ m₂ n k (U k) ij +
          τ * (τ - 1) * (1 * d (gridPoint2D 0 1 0 1 m₁ m₂ ij)) *
            δxSq hx (fun p ↦ ΔyCentered hy (U k) p) ij
        localTruncErr2D 0 1 0 1 1 1 1 c d f u m₁ m₂ n k ij = 0 ∧
          δtFwd τ U k ij - verbatimRHS = 2 * τ * (1 - τ) ∧
          (2 ≤ n → δtFwd τ U k ij - verbatimRHS ≠ 0) := by
  intro u c d f
  have hsq : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := fun x ↦
    (hasDerivAt_pow 2 x).congr_deriv (by simp)
  have hu_mem : MemC664 0 1 0 1 1 u := memC664_iff.mpr (memSmooth2D_of_contDiff 6 6 4
    zero_lt_one zero_lt_one zero_lt_one
    (((contDiff_fst.comp contDiff_fst).pow 2).mul (contDiff_snd.comp contDiff_fst)))
  have hux : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y t,
      wordDeriv2D 0 1 0 1 1 [.x] u (x, y) t = 2 * x * y := fun x hx y _ ↦ by
    rw [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply]; exact dw01 hx ((hsq x).mul_const y)
  have huxx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y t,
      wordDeriv2D 0 1 0 1 1 [.x, .x] u (x, y) t = 2 * y := fun x hx y t ↦ by
    rw [wordDeriv2D_cons_x, pderivX_apply, derivWithin_congr (fun s hs ↦ hux s hs y t)
      (hux x hx y t)]
    exact dw01 hx ((((hasDerivAt_id x).const_mul 2).mul_const y).congr_deriv (by ring))
  have huy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x t,
      wordDeriv2D 0 1 0 1 1 [.y] u (x, y) t = x ^ 2 := fun y hy x _ ↦ by
    rw [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply]; dsimp only [u]
    exact dw01 hy (((hasDerivAt_id y).const_mul (x ^ 2)).congr_deriv (by ring))
  have huyy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x t,
      wordDeriv2D 0 1 0 1 1 [.y, .y] u (x, y) t = 0 := fun y hy x t ↦ by
    rw [wordDeriv2D_cons_y, pderivY_apply, derivWithin_congr (fun s hs ↦ huy s hs x t)
      (huy y hy x t)]; exact dw01 hy (hasDerivAt_const y (x ^ 2))
  have hut : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
      wordDeriv2D 0 1 0 1 1 [.t] u (x, y) t = 0 := fun t ht _ _ ↦ by
    rw [wordDeriv2D_cons_t, wordDeriv2D_nil, pderivT_apply]; exact dw01 ht (hasDerivAt_const t _)
  have hpde : SatisfiesLinearPDE2D 0 1 0 1 1 1 1 c d f u := by
    rw [satisfiesLinearPDE2D_def]
    rintro ⟨x, y⟩ hxy t ht; rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rw [hut t ⟨ht.1.le, ht.2⟩ x y, huxx x ⟨hx1.le, hx2.le⟩ y t, huyy y ⟨hy1.le, hy2.le⟩ x t,
      hux x ⟨hx1.le, hx2.le⟩ y t, huy y ⟨hy1.le, hy2.le⟩ x t]; simp only [c, d, f]; ring
  have hfx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y t,
      wordDeriv2D 0 1 0 1 1 [.x] f (x, y) t = -2 * x := fun x hx y _ ↦ by
    rw [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply]; dsimp only [f]
    exact dw01 hx (((hsq x).const_sub (-2 * y)).congr_deriv (by ring))
  have hfxx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y t,
      wordDeriv2D 0 1 0 1 1 [.x, .x] f (x, y) t = -2 := fun x hx y t ↦ by
    rw [wordDeriv2D_cons_x, pderivX_apply, derivWithin_congr (fun s hs ↦ hfx s hs y t)
      (hfx x hx y t)]
    exact dw01 hx (((hasDerivAt_id x).const_mul (-2 : ℝ)).congr_deriv (by ring))
  have hfy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x t,
      wordDeriv2D 0 1 0 1 1 [.y] f (x, y) t = -2 := fun y hy x _ ↦ by
    rw [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply]; dsimp only [f]
    exact dw01 hy ((((hasDerivAt_id y).const_mul (-2 : ℝ)).sub_const (x ^ 2)).congr_deriv (by ring))
  have hfyy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x t,
      wordDeriv2D 0 1 0 1 1 [.y, .y] f (x, y) t = 0 := fun y hy x t ↦ by
    rw [wordDeriv2D_cons_y, pderivY_apply, derivWithin_congr (fun s hs ↦ hfy s hs x t)
      (hfy y hy x t)]; exact dw01 hy (hasDerivAt_const y (-2 : ℝ))
  have hft : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
      wordDeriv2D 0 1 0 1 1 [.t] f (x, y) t = 0 := fun t ht _ _ ↦ by
    rw [wordDeriv2D_cons_t, wordDeriv2D_nil, pderivT_apply]; exact dw01 ht (hasDerivAt_const t _)
  refine ⟨hu_mem, hpde, fun m₁ m₂ n hm₁ hm₂ hn k hk ⟨i, j⟩ hij ↦ ?_⟩
  have hhx := (gridStep_pos zero_lt_one hm₁).ne'; have hhy := (gridStep_pos zero_lt_one hm₂).ne'
  have hτ_pos := tauStep_pos zero_lt_one hn
  obtain ⟨hm1, hp1⟩ := gridCoord_shift_pair (L := 0) (R := 1) m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_shift_pair (L := 0) (R := 1) m₂ j
  have hbar := mem_barOmega2D_iff.mp (omega2D_subset_barOmega2D m₁ m₂ hij)
  have hxI := gridCoord_mem_Icc (L := 0) (R := 1) zero_le_one hbar.1.1 hbar.1.2
  have hyI := gridCoord_mem_Icc (L := 0) (R := 1) zero_le_one hbar.2.1 hbar.2.2
  have htI := gridTime_mem_Icc (T := 1) zero_le_one hn hk.le
  have hcross : δxSq (gridStep 0 1 m₁) (fun p ↦ ΔyCentered (gridStep 0 1 m₂)
      (sampleGrid2D 0 1 0 1 1 m₁ m₂ n u k) p) (i, j) = 2 := by
    simp only [δxSq_apply, ΔyCentered_apply, sampleGrid2D_apply, gridPoint2D_def, u,
      hm1, hp1, hm2, hp2]; field_simp; ring
  have hzero : localTruncErr2D 0 1 0 1 1 1 1 c d f u m₁ m₂ n k (i, j) = 0 := by
    rw [localTruncErr2D_def]; dsimp only
    rw [correctedScheme2D_eq_constConv_when_const zero_lt_one zero_lt_one _
      (omega2D_subset_barOmega2D m₁ m₂ hij), constConvCorrectedScheme2D_def, constConvSource2D_def,
      correctedSource2D_def]
    dsimp only; rw [gridPoint2D_def]
    rw [hfxx _ hxI _ _, hfyy _ hyI _ _, hfx _ hxI _ _, hfy _ hyI _ _, hft _ htI _ _]
    simp only [δtFwd_apply, δxSq_apply, δySq_apply, ΔxCentered_apply, ΔyCentered_apply,
      sampleGrid2D_apply, gridPoint2D_def, u, f, hm1, hp1, hm2, hp2]; field_simp; ring
  have hver : δtFwd (tauStep 1 n) (sampleGrid2D 0 1 0 1 1 m₁ m₂ n u) k (i, j) -
      (correctedScheme2D 0 1 0 1 1 1 1 c d f m₁ m₂ n k
          (sampleGrid2D 0 1 0 1 1 m₁ m₂ n u k) (i, j) +
        tauStep 1 n * (tauStep 1 n - 1) * (1 * d (gridPoint2D 0 1 0 1 m₁ m₂ (i, j))) *
          δxSq (gridStep 0 1 m₁) (fun p ↦ ΔyCentered (gridStep 0 1 m₂)
            (sampleGrid2D 0 1 0 1 1 m₁ m₂ n u k) p) (i, j)) =
      2 * tauStep 1 n * (1 - tauStep 1 n) := by
    have hloc := hzero; rw [localTruncErr2D_def] at hloc; dsimp only at hloc
    rw [hcross]; simp only [d]; linarith
  refine ⟨hzero, hver, fun hn2 ↦ ?_⟩
  rw [hver]; have hτ_lt : tauStep 1 n < 1 := by
    rw [tauStep_def, div_lt_one (Nat.cast_pos.mpr hn)]; exact_mod_cast (by omega : 1 < n)
  nlinarith

end Papers.arxiv_2205_05864
