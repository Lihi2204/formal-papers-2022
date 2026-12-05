module

public import Papers.arxiv_2203_08100.Contraction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Picard Iteration and `C¹` Limit of the First Component (`arXiv:2203.08100`, Section 3)

Construction of the Picard iteration sequence `(u_n, R_n, S_n)` in `X_α × Y_{β, 1} × Y_{β, 2}`,
uniform Cauchy convergence in `L^∞([0, T] × ℝ)`, uniform Lipschitz bounds, and `C¹` regularity of
the limit `u ∈ X_α` (`Proposition \ref{pr-non}`, first half) for Yuusuke Sugiyama,
*Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case*
(`arXiv:2203.08100`, `main.tex` lines 764–788).

## Main declarations

* `Papers.arxiv_2203_08100.continuousOn_intervalIntegral_param`: joint continuity of
  `(t, x) ↦ ∫ s in (0 : ℝ)..t, f (s, x)` on `[0, T] × ℝ`.
* `Papers.arxiv_2203_08100.picardIter`, `Papers.arxiv_2203_08100.picardIter_zero`,
  `Papers.arxiv_2203_08100.picardIter_succ`: recursive Picard iterates `(u_n, R_n, S_n)`.
* `Papers.arxiv_2203_08100.picardIter_in_set`: invariance
  `(u_n, R_n, S_n) ∈ X_α × Y_{β, 1} × Y_{β, 2}` and uniform Lipschitz estimates for all `n : ℕ`.
* `Papers.arxiv_2203_08100.picardIter_limit_u`: uniform convergence `(u_n, R_n, S_n) → (u, R, S)`
  on `[0, T] × ℝ`, uniform Lipschitz bounds, `u = phiU u₀ R S`, and `u ∈ X_α`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 765–788 (`Proposition \ref{pr-non}`): `picardIter`, `picardIter_in_set`,
    `picardIter_limit_u`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Joint Continuity of Parameter-Dependent Interval Integrals -/

section ParamIntegral

/-- Joint continuity of `(t, x) ↦ ∫ s in (0 : ℝ)..t, f (s, x)` on `[0, T] × ℝ` for `f` continuous
on `[0, T] × ℝ`. -/
theorem continuousOn_intervalIntegral_param {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, f (s, p.2)) (Set.Icc 0 T ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  let K : ℝ := |x₀| + 1
  let B : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (-K) K
  have hB_cpct : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_sub : B ⊆ Set.Icc 0 T ×ˢ Set.univ := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hB_ne : B.Nonempty := ⟨(0, x₀), ⟨⟨le_rfl, hT.le⟩, abs_le.mp (by dsimp [K]; linarith)⟩⟩
  obtain ⟨M₀, hM₀⟩ := hB_cpct.exists_bound_of_continuousOn (hf.mono hB_sub)
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bd : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (-K) K, |f (s, x)| ≤ M := fun s hs x hx ↦ by
    have h1 := hM₀ (s, x) ⟨hs, hx⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left _ _).trans (by dsimp [M]; linarith))
  have huc := hB_cpct.uniformContinuousOn_of_continuous (hf.mono hB_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (2 * (T + 1))) (by positivity)
  let δ : ℝ := min (min δ₁ 1) ((ε / 2) / M)
  refine ⟨δ, by positivity, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hdt, hdx⟩ := hdist
  rw [Real.dist_eq] at hdt hdx
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_M : δ ≤ (ε / 2) / M := min_le_right _ _
  have hx_mem : x ∈ Set.Icc (-K) K := abs_le.mp <| by
    have : |x| ≤ |x - x₀| + |x₀| := by simpa using abs_add_le (x - x₀) x₀
    dsimp [K]; linarith
  have hx₀_mem : x₀ ∈ Set.Icc (-K) K := abs_le.mp (by dsimp [K]; linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hcont_slice : ∀ y : ℝ, ContinuousOn (fun s ↦ f (s, y)) (Set.Icc 0 T) := fun y ↦
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hint_x : IntervalIntegrable (fun s ↦ f (s, x)) volume 0 t :=
    ((hcont_slice x).mono (Set.uIcc_subset_Icc h0_mem ht)).intervalIntegrable
  have hint_x₀ : IntervalIntegrable (fun s ↦ f (s, x₀)) volume 0 t :=
    ((hcont_slice x₀).mono (Set.uIcc_subset_Icc h0_mem ht)).intervalIntegrable
  have h1 : |(∫ s in (0 : ℝ)..t, f (s, x)) - (∫ s in (0 : ℝ)..t, f (s, x₀))| ≤ ε / 2 := by
    rw [← intervalIntegral.integral_sub hint_x hint_x₀]
    have hpt : ∀ s ∈ Set.uIoc 0 t, ‖f (s, x) - f (s, x₀)‖ ≤ ε / (2 * (T + 1)) := fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
      have hp_dist : dist (s, x) (s, x₀) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
        exact ⟨hδ₁_pos, hdx.trans_le hδ_le_δ₁⟩
      exact (hδ₁ (s, x) ⟨hs_mem, hx_mem⟩ (s, x₀) ⟨hs_mem, hx₀_mem⟩ hp_dist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
    have hden : 0 < 2 * (T + 1) := by positivity
    calc |∫ s in (0 : ℝ)..t, (f (s, x) - f (s, x₀))|
        ≤ (ε / (2 * (T + 1))) * t := hnorm
      _ ≤ (ε / (2 * (T + 1))) * (T + 1) := by gcongr; linarith [ht.2]
      _ = ε / 2 := by field_simp
  have h2 : |(∫ s in (0 : ℝ)..t, f (s, x₀)) - (∫ s in (0 : ℝ)..t₀, f (s, x₀))| < ε / 2 := by
    have hi_tt0 : IntervalIntegrable (fun s ↦ f (s, x₀)) volume t₀ t :=
      ((hcont_slice x₀).mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    have hi_0t0 : IntervalIntegrable (fun s ↦ f (s, x₀)) volume 0 t₀ :=
      ((hcont_slice x₀).mono (Set.uIcc_subset_Icc h0_mem ht₀)).intervalIntegrable
    have hsplit : (∫ s in (0 : ℝ)..t, f (s, x₀)) - (∫ s in (0 : ℝ)..t₀, f (s, x₀)) =
        ∫ s in t₀..t, f (s, x₀) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_0t0 hi_tt0]; ring
    rw [hsplit]
    have hpt : ∀ s ∈ Set.uIoc t₀ t, ‖f (s, x₀)‖ ≤ M := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hM_bd s (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)) x₀ hx₀_mem
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ s in t₀..t, f (s, x₀)| ≤ M * |t - t₀| := hnorm
      _ < M * δ := mul_lt_mul_of_pos_left hdt hM_pos
      _ ≤ M * ((ε / 2) / M) := mul_le_mul_of_nonneg_left hδ_le_M hM_pos.le
      _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
  rw [Real.dist_eq]
  have htri := abs_add_le
    ((∫ s in (0 : ℝ)..t, f (s, x)) - (∫ s in (0 : ℝ)..t, f (s, x₀)))
    ((∫ s in (0 : ℝ)..t, f (s, x₀)) - (∫ s in (0 : ℝ)..t₀, f (s, x₀)))
  have hsub : (∫ s in (0 : ℝ)..t, f (s, x)) - (∫ s in (0 : ℝ)..t₀, f (s, x₀)) =
      ((∫ s in (0 : ℝ)..t, f (s, x)) - (∫ s in (0 : ℝ)..t, f (s, x₀))) +
      ((∫ s in (0 : ℝ)..t, f (s, x₀)) - (∫ s in (0 : ℝ)..t₀, f (s, x₀))) := by ring
  rw [hsub]; linarith

end ParamIntegral

/-! ### 2. Picard Sequence and `X_α` Limit (`Proposition \ref{pr-non}`, First Half) -/

section PicardSequence

/-- Recursive Picard iteration sequence `(u_n, R_n, S_n)` starting from
`(u₀, R₀, S₀)` (`main.tex` lines 766–770). -/
noncomputable def picardIter (T a : ℝ) (F u₀ R₀ S₀ : ℝ → ℝ) :
    ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  | 0 => (fun p ↦ u₀ p.2, fun p ↦ R₀ p.2, fun p ↦ S₀ p.2)
  | n + 1 =>
    let prev := picardIter T a F u₀ R₀ S₀ n
    let Rnext := phiR T a F R₀ prev.1 prev.2.1 prev.2.2
    let Snext := phiS T a F S₀ prev.1 prev.2.1 prev.2.2
    (phiU u₀ Rnext Snext, Rnext, Snext)

@[simp]
theorem picardIter_zero (T a : ℝ) (F u₀ R₀ S₀ : ℝ → ℝ) :
    picardIter T a F u₀ R₀ S₀ 0 = (fun p ↦ u₀ p.2, fun p ↦ R₀ p.2, fun p ↦ S₀ p.2) := by
  rw [picardIter]

theorem picardIter_succ (T a : ℝ) (F u₀ R₀ S₀ : ℝ → ℝ) (n : ℕ) :
    picardIter T a F u₀ R₀ S₀ (n + 1) =
      let prev := picardIter T a F u₀ R₀ S₀ n
      let Rnext := phiR T a F R₀ prev.1 prev.2.1 prev.2.2
      let Snext := phiS T a F S₀ prev.1 prev.2.1 prev.2.2
      (phiU u₀ Rnext Snext, Rnext, Snext) := by
  rw [picardIter]

/-- Every Picard iterate `(u_n, R_n, S_n)` stays in `X_α × Y_{β, 1} × Y_{β, 2}` and satisfies the
uniform Lipschitz bounds `\eqref{rs-lip}` and `\eqref{m1}` (`main.tex` lines 766–770). -/
theorem picardIter_in_set {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1)) :
    let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T₀ > 0, ∀ T ∈ Set.Ioc 0 T₀, ∀ n : ℕ,
      let it := picardIter T a F u₀ R₀ S₀ n
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ it.1 ∧
      InSetY T a α β A₃ A₄ A₅ R₀ it.2.1 ∧
      InSetY T a α β A₃ A₄ A₅ S₀ it.2.2 ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |it.2.1 (t₁, x₁) - it.2.1 (t₂, x₂)| + |it.2.2 (t₁, x₁) - it.2.2 (t₂, x₂)| ≤
          2 * (A₄ + A₅) * (|t₁ - t₂| + |x₁ - x₂|)) ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |it.1 (t₁, x₁) - it.1 (t₂, x₂)| ≤ (A₃ + A₂ / A₀ ^ a) * (|t₁ - t₂| + |x₁ - x₂|)) := by
  intro A₂ A₅
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hA₅_pos : 0 < A₅ := chosenA5_pos ha hA₀ hA₁ hA₃ hA₄ hCF
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hγ_nn : 0 ≤ gammaExp a α := gammaExp_nonneg hα
  obtain ⟨T₀, hT₀, hphi⟩ := phi_def ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at hphi
  refine ⟨T₀, hT₀, fun T hT n ↦ ?_⟩
  have hT_pos : 0 < T := hT.1
  induction n with
  | zero =>
    rw [picardIter_zero]; dsimp only
    have hB1_le_A2 : B₁ ≤ A₂ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := Real.one_le_rpow one_le_two ha
      dsimp [A₂]; rw [chosenA2_def]
      have hpos_rest : 0 ≤ (4 : ℝ) ^ a * A₃ + (2 : ℝ) ^ a * A₃ +
          2 * (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) + 1 := by positivity
      nlinarith
    have hjb_cancel_β : ∀ x : ℝ, japaneseBracket x ^ (-β) * japaneseBracket x ^ β = 1 := fun x ↦ by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have hjb_cancel_γ : ∀ x : ℝ,
        japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := fun x ↦ by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have hu0_inX : InSetX T a α β A₀ A₁ A₂ A₃ u₀ (fun p : ℝ × ℝ ↦ u₀ p.2) := by
      rw [inSetX_iff]
      refine ⟨(hu₀_cd.comp contDiff_snd).contDiffOn, fun _ ↦ rfl, fun t _ x ↦ ?_,
        fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
      · exact ⟨by linarith [(hu₀_bnd x).1,
          mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg x (-α))], by linarith [(hu₀_bnd x).2]⟩
      · have hsp : spaceDeriv (fun p : ℝ × ℝ ↦ u₀ p.2) (t, x) = deriv u₀ x := by
          rw [spaceDeriv_def]
        rw [hsp]
        calc u₀ x ^ a * |deriv u₀ x|
            = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
                (u₀ x ^ a * |deriv u₀ x|) := by rw [hjb_cancel_β x, one_mul]
          _ = (japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|)) *
                japaneseBracket x ^ (-β) := by ring
          _ ≤ B₁ * japaneseBracket x ^ (-β) :=
                mul_le_mul_of_nonneg_right (hu₀_grad x) (japaneseBracket_rpow_nonneg x (-β))
          _ ≤ A₂ * japaneseBracket x ^ (-β) :=
                mul_le_mul_of_nonneg_right hB1_le_A2 (japaneseBracket_rpow_nonneg x (-β))
      · have htd : timeDeriv T (fun p : ℝ × ℝ ↦ u₀ p.2) (t, x) = 0 := by
          rw [timeDeriv_def]; simp
        rw [htd, abs_zero]
        exact mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg x (-β))
    have hR0_inY : InSetY T a α β A₃ A₄ A₅ R₀ (fun p : ℝ × ℝ ↦ R₀ p.2) := by
      rw [inSetY_iff]
      refine ⟨(hR₀_cd.comp contDiff_snd).contDiffOn, fun _ ↦ rfl, fun t _ x ↦ ?_,
        fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
      · have h1 : japaneseBracket x ^ β * |R₀ x| ≤ A₃ := by
          linarith [hRS₀_bnd x, mul_nonneg (japaneseBracket_rpow_nonneg x β) (abs_nonneg (S₀ x))]
        calc |R₀ x| = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) * |R₀ x| := by
              rw [hjb_cancel_β x, one_mul]
          _ = (japaneseBracket x ^ β * |R₀ x|) * japaneseBracket x ^ (-β) := by ring
          _ ≤ A₃ * japaneseBracket x ^ (-β) :=
                mul_le_mul_of_nonneg_right h1 (japaneseBracket_rpow_nonneg x (-β))
      · have hsp : spaceDeriv (fun p : ℝ × ℝ ↦ R₀ p.2) (t, x) = deriv R₀ x := by
          rw [spaceDeriv_def]
        rw [hsp]
        have h1 : japaneseBracket x ^ gammaExp a α * |deriv R₀ x| ≤ A₄ := by
          linarith [hRS₀_deriv x,
            mul_nonneg (japaneseBracket_rpow_nonneg x (gammaExp a α)) (abs_nonneg (deriv S₀ x))]
        calc |deriv R₀ x|
            = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                |deriv R₀ x| := by rw [hjb_cancel_γ x, one_mul]
          _ = (japaneseBracket x ^ gammaExp a α * |deriv R₀ x|) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) :=
                mul_le_mul_of_nonneg_right h1 (japaneseBracket_rpow_nonneg x (-gammaExp a α))
      · have htd : timeDeriv T (fun p : ℝ × ℝ ↦ R₀ p.2) (t, x) = 0 := by
          rw [timeDeriv_def]; simp
        rw [htd, abs_zero]
        exact mul_nonneg hA₅_pos.le (japaneseBracket_rpow_nonneg x (-gammaExp a α))
    have hS0_inY : InSetY T a α β A₃ A₄ A₅ S₀ (fun p : ℝ × ℝ ↦ S₀ p.2) := by
      rw [inSetY_iff]
      refine ⟨(hS₀_cd.comp contDiff_snd).contDiffOn, fun _ ↦ rfl, fun t _ x ↦ ?_,
        fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
      · have h1 : japaneseBracket x ^ β * |S₀ x| ≤ A₃ := by
          linarith [hRS₀_bnd x, mul_nonneg (japaneseBracket_rpow_nonneg x β) (abs_nonneg (R₀ x))]
        calc |S₀ x| = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) * |S₀ x| := by
              rw [hjb_cancel_β x, one_mul]
          _ = (japaneseBracket x ^ β * |S₀ x|) * japaneseBracket x ^ (-β) := by ring
          _ ≤ A₃ * japaneseBracket x ^ (-β) :=
                mul_le_mul_of_nonneg_right h1 (japaneseBracket_rpow_nonneg x (-β))
      · have hsp : spaceDeriv (fun p : ℝ × ℝ ↦ S₀ p.2) (t, x) = deriv S₀ x := by
          rw [spaceDeriv_def]
        rw [hsp]
        have h1 : japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ := by
          linarith [hRS₀_deriv x,
            mul_nonneg (japaneseBracket_rpow_nonneg x (gammaExp a α)) (abs_nonneg (deriv R₀ x))]
        calc |deriv S₀ x|
            = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                |deriv S₀ x| := by rw [hjb_cancel_γ x, one_mul]
          _ = (japaneseBracket x ^ gammaExp a α * |deriv S₀ x|) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) :=
                mul_le_mul_of_nonneg_right h1 (japaneseBracket_rpow_nonneg x (-gammaExp a α))
      · have htd : timeDeriv T (fun p : ℝ × ℝ ↦ S₀ p.2) (t, x) = 0 := by
          rw [timeDeriv_def]; simp
        rw [htd, abs_zero]
        exact mul_nonneg hA₅_pos.le (japaneseBracket_rpow_nonneg x (-gammaExp a α))
    refine ⟨hu0_inX, hR0_inY, hS0_inY, fun {t₁ t₂} _ _ x₁ x₂ ↦ ?_, fun {t₁ t₂} _ _ x₁ x₂ ↦ ?_⟩
    · have hR_lip : |R₀ x₁ - R₀ x₂| ≤ A₄ * |x₁ - x₂| := by
        simpa only [Real.norm_eq_abs] using
          convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ (hR₀_cd.differentiable one_ne_zero).differentiableAt)
            (fun y _ ↦ by
              rw [Real.norm_eq_abs]
              have hb := ((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp hR0_inY).2.2.2.1 0
                ⟨le_rfl, hT_pos.le⟩ y
              rw [spaceDeriv_def] at hb
              exact hb.trans (mul_le_of_le_one_right hA₄.le
                (japaneseBracket_rpow_neg_le_one y hγ_nn)))
            (mem_univ x₂) (mem_univ x₁)
      have hS_lip : |S₀ x₁ - S₀ x₂| ≤ A₄ * |x₁ - x₂| := by
        simpa only [Real.norm_eq_abs] using
          convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ (hS₀_cd.differentiable one_ne_zero).differentiableAt)
            (fun y _ ↦ by
              rw [Real.norm_eq_abs]
              have hb := ((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp hS0_inY).2.2.2.1 0
                ⟨le_rfl, hT_pos.le⟩ y
              rw [spaceDeriv_def] at hb
              exact hb.trans (mul_le_of_le_one_right hA₄.le
                (japaneseBracket_rpow_neg_le_one y hγ_nn)))
            (mem_univ x₂) (mem_univ x₁)
      nlinarith [abs_nonneg (t₁ - t₂), abs_nonneg (x₁ - x₂)]
    · have hu_lip : |u₀ x₁ - u₀ x₂| ≤ (A₂ / A₀ ^ a) * |x₁ - x₂| := by
        simpa only [Real.norm_eq_abs] using
          convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ (hu₀_cd.differentiable one_ne_zero).differentiableAt)
            (fun y _ ↦ by
              rw [Real.norm_eq_abs]
              have hb := hu0_inX.abs_spaceDeriv_le ha hA₀ ⟨le_rfl, hT_pos.le⟩ y
              rw [spaceDeriv_def] at hb
              have heq : a * α - β = -(β - a * α) := by ring
              rw [heq] at hb
              exact hb.trans (mul_le_of_le_one_right (by positivity)
                (japaneseBracket_rpow_neg_le_one y (sub_nonneg.mpr haαβ))))
            (mem_univ x₂) (mem_univ x₁)
      have hA_nn : 0 ≤ A₃ + A₂ / A₀ ^ a := by positivity
      nlinarith [abs_nonneg (t₁ - t₂), abs_nonneg (x₁ - x₂)]
  | succ n ih =>
    rw [picardIter_succ]
    obtain ⟨hu_ih, hR_ih, hS_ih, _, _⟩ := ih
    exact hphi T hT hu_ih hR_ih hS_ih

end PicardSequence

end Papers.arxiv_2203_08100
