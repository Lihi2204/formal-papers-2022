module

public import Papers.arxiv_2203_08100.LinearMap

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Pointwise Bounds for the Linearized Source Terms (`arXiv:2203.08100`, Section 3)

Explicit constant selection (`A₂`, `A₅`) and weighted `L^∞` bounds for the linearized source
terms `rhsN1L`, `rhsN2L` and their spatial derivatives in the proof of `Proposition \ref{phi-def}`
from Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field
degeneracy: 1D case* (`arXiv:2203.08100`, `main.tex` lines 495–634).

## Main declarations

* `Papers.arxiv_2203_08100.chosenA2`, `Papers.arxiv_2203_08100.chosenA2_def`,
  `Papers.arxiv_2203_08100.chosenA2_pos`: explicit spatial-gradient weight constant `A₂ > 0`.
* `Papers.arxiv_2203_08100.chosenA5`, `Papers.arxiv_2203_08100.chosenA5_def`,
  `Papers.arxiv_2203_08100.chosenA5_pos`: explicit time-derivative weight constant `A₅ > 0`.
* `Papers.arxiv_2203_08100.rhsNL_weighted_bound`: `⟨y⟩^β`-weighted pointwise bounds for
  `rhsN1L` and `rhsN2L`.
* `Papers.arxiv_2203_08100.spaceDeriv_rhsNL_weighted_bound`: `⟨y⟩^γ`-weighted pointwise bounds
  for `spaceDeriv (rhsN1L ...)` and `spaceDeriv (rhsN2L ...)`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 495–505: `rhsNL_weighted_bound`.
  * Lines 532–555: `spaceDeriv_rhsNL_weighted_bound`.
  * Lines 564–572, 583–634: `chosenA5`, `chosenA2`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Constant Selection (`A₂` and `A₅`) -/

section Constants

/-- Explicit spatial-gradient weight constant `A₂ > 0` chosen independently of `A₄`, `A₅`, and `T`
in the proof of `Proposition \ref{phi-def}` (`main.tex` lines 583–634). -/
noncomputable def chosenA2 (a A₀ A₃ B₁ : ℝ) : ℝ :=
  (2 : ℝ) ^ a * B₁ + (4 : ℝ) ^ a * A₃ + (2 : ℝ) ^ a * A₃ +
    2 * (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) + 1

/-- Definitional unfolding of `chosenA2`. -/
theorem chosenA2_def (a A₀ A₃ B₁ : ℝ) :
    chosenA2 a A₀ A₃ B₁ =
      (2 : ℝ) ^ a * B₁ + (4 : ℝ) ^ a * A₃ + (2 : ℝ) ^ a * A₃ +
        2 * (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) + 1 := by rw [chosenA2]

/-- Positivity of `chosenA2` for `0 ≤ a`, `0 < A₀`, `0 < A₃`, `0 ≤ B₁`. -/
theorem chosenA2_pos {a A₀ A₃ B₁ : ℝ} (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₃ : 0 < A₃) (hB₁ : 0 ≤ B₁) :
    0 < chosenA2 a A₀ A₃ B₁ := by
  rw [chosenA2_def]
  have h2 : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
  have h4 : 0 < (4 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  positivity

/-- Explicit time-derivative weight constant `A₅ > 0` chosen independently of `A₂` and `T` in
`\eqref{rst-es}` (`main.tex` lines 564–572). -/
noncomputable def chosenA5 (a A₀ A₁ A₃ A₄ CF : ℝ) : ℝ :=
  A₁ ^ a * A₄ + a * A₃ ^ 2 / A₀ + CF * A₃ + 1

/-- Definitional unfolding of `chosenA5`. -/
theorem chosenA5_def (a A₀ A₁ A₃ A₄ CF : ℝ) :
    chosenA5 a A₀ A₁ A₃ A₄ CF = A₁ ^ a * A₄ + a * A₃ ^ 2 / A₀ + CF * A₃ + 1 := by
  rw [chosenA5]

/-- Positivity of `chosenA5` for `0 ≤ a`, `0 < A₀`, `0 < A₁`, `0 < A₃`, `0 < A₄`, `0 < CF`. -/
theorem chosenA5_pos {a A₀ A₁ A₃ A₄ CF : ℝ} (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hCF : 0 < CF) :
    0 < chosenA5 a A₀ A₁ A₃ A₄ CF := by
  rw [chosenA5_def]
  have h1 : 0 < A₁ ^ a := Real.rpow_pos_of_pos hA₁ a
  positivity

end Constants

/-! ### 2. Weighted Pointwise Bounds on `rhsN1L`, `rhsN2L`, and Their Spatial Derivatives -/

section PointwiseBounds

/-- Weighted `⟨y⟩^β` pointwise bounds for `rhsN1L` and `rhsN2L` (`main.tex` lines 495–505). -/
theorem rhsNL_weighted_bound {T a α β A₀ A₁ A₂ A₃ A₄ A₅ CF : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ} {v Rbar Sbar : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hαβ : α ≤ β) (hA₀ : 0 < A₀) (hA₃ : 0 < A₃) (hCF : 0 < CF)
    (hv : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v)
    (hRbar : InSetY T a α β A₃ A₄ A₅ R₀ Rbar)
    (hSbar : InSetY T a α β A₃ A₄ A₅ S₀ Sbar)
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) :
    japaneseBracket y ^ β * |rhsN1L a F v Rbar Sbar (s, y)| ≤ a * A₃ ^ 2 / A₀ + CF * A₃ ∧
      japaneseBracket y ^ β * |rhsN2L a F v Rbar Sbar (s, y)| ≤ a * A₃ ^ 2 / A₀ + CF * A₃ := by
  rw [inSetX_iff] at hv
  rw [inSetY_iff] at hRbar hSbar
  have hv_pos : 0 < v (s, y) :=
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) (hv.2.2.1 s hs y).1
  have hv_mem : v (s, y) ∈ Set.Ioc 0 A₁ := ⟨hv_pos, (hv.2.2.1 s hs y).2⟩
  have hjb_pos : 0 < japaneseBracket y ^ (-α) := japaneseBracket_rpow_pos y (-α)
  have hinv_v : 1 / v (s, y) ≤ japaneseBracket y ^ α / A₀ := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one (mul_pos hA₀ hjb_pos) (hv.2.2.1 s hs y).1
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg (japaneseBracket_pos y).le]; field_simp [hA₀.ne', (japaneseBracket_pos y).ne']
  have hR_le := hRbar.2.2.1 s hs y
  have hS_le := hSbar.2.2.1 s hs y
  have hjb_neg_nn : 0 ≤ japaneseBracket y ^ (-β) := japaneseBracket_rpow_nonneg y (-β)
  have hjb_α_nn : 0 ≤ japaneseBracket y ^ α := japaneseBracket_rpow_nonneg y α
  have hjb_β_nn : 0 ≤ japaneseBracket y ^ β := japaneseBracket_rpow_nonneg y β
  have hquad1 : |Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)| ≤
      2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
    calc |Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)|
        ≤ |Rbar (s, y) ^ 2| + |Rbar (s, y) * Sbar (s, y)| := abs_sub _ _
      _ = |Rbar (s, y)| ^ 2 + |Rbar (s, y)| * |Sbar (s, y)| := by rw [abs_pow, abs_mul]
      _ ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 +
            (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) hR_le 2)
            (mul_le_mul hR_le hS_le (abs_nonneg _) (mul_nonneg hA₃.le hjb_neg_nn))
      _ = 2 * A₃ ^ 2 * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-β)) := by ring
      _ = 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
          rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
  have hquad2 : |Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)| ≤
      2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
    calc |Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)|
        ≤ |Sbar (s, y) ^ 2| + |Rbar (s, y) * Sbar (s, y)| := abs_sub _ _
      _ = |Sbar (s, y)| ^ 2 + |Rbar (s, y)| * |Sbar (s, y)| := by rw [abs_pow, abs_mul]
      _ ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 +
            (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) hS_le 2)
            (mul_le_mul hR_le hS_le (abs_nonneg _) (mul_nonneg hA₃.le hjb_neg_nn))
      _ = 2 * A₃ ^ 2 * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-β)) := by ring
      _ = 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
          rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
  have hjb_exp1 :
      japaneseBracket y ^ β * (japaneseBracket y ^ α * japaneseBracket y ^ (-2 * β)) ≤ 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y)]
    have heq : β + (α + -2 * β) = -(β - α) := by ring
    rw [heq]
    exact japaneseBracket_rpow_neg_le_one y (sub_nonneg.mpr hαβ)
  have hN_bound {Q : ℝ} (hQ : |Q| ≤ 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) :
      japaneseBracket y ^ β * |a / (2 * v (s, y)) * Q| ≤ a * A₃ ^ 2 / A₀ := by
    rw [abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos (mul_pos two_pos hv_pos)]
    have h1 : a / (2 * v (s, y)) = (a / 2) * (1 / v (s, y)) := by ring
    rw [h1]
    have hinner : (a / 2) * (1 / v (s, y)) * |Q| ≤
        (a / 2) * (japaneseBracket y ^ α / A₀) * (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv_v (div_nonneg ha zero_le_two)) hQ
        (abs_nonneg _) (mul_nonneg (div_nonneg ha zero_le_two) (div_nonneg hjb_α_nn hA₀.le))
    calc japaneseBracket y ^ β * ((a / 2) * (1 / v (s, y)) * |Q|)
        ≤ japaneseBracket y ^ β * ((a / 2) * (japaneseBracket y ^ α / A₀) *
            (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β))) :=
          mul_le_mul_of_nonneg_left hinner hjb_β_nn
      _ = (a * A₃ ^ 2 / A₀) *
            (japaneseBracket y ^ β * (japaneseBracket y ^ α * japaneseBracket y ^ (-2 * β))) := by
          ring
      _ ≤ (a * A₃ ^ 2 / A₀) * 1 :=
          mul_le_mul_of_nonneg_left hjb_exp1 (by positivity)
      _ = a * A₃ ^ 2 / A₀ := by ring
  have hL_bound : japaneseBracket y ^ β * |linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| ≤
      CF * A₃ := by
    rw [linTermL_def, abs_div, abs_mul,
      abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hv_pos a))]
    have hdiff : |Rbar (s, y) - Sbar (s, y)| ≤ 2 * A₃ * japaneseBracket y ^ (-β) :=
      (abs_sub _ _).trans (by linarith)
    have hjb_cancel : japaneseBracket y ^ β * japaneseBracket y ^ (-β) = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), add_neg_cancel, Real.rpow_zero]
    have hnum : |F (v (s, y))| * |Rbar (s, y) - Sbar (s, y)| ≤
        (CF * v (s, y) ^ a) * (2 * A₃ * japaneseBracket y ^ (-β)) :=
      mul_le_mul (hF_bnd _ hv_mem).1 hdiff (abs_nonneg _)
        (mul_nonneg hCF.le (Real.rpow_nonneg hv_pos.le a))
    have hquot : |F (v (s, y))| * |Rbar (s, y) - Sbar (s, y)| / (2 * v (s, y) ^ a) ≤
        (CF * v (s, y) ^ a) * (2 * A₃ * japaneseBracket y ^ (-β)) / (2 * v (s, y) ^ a) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    calc japaneseBracket y ^ β *
            (|F (v (s, y))| * |Rbar (s, y) - Sbar (s, y)| / (2 * v (s, y) ^ a))
        ≤ japaneseBracket y ^ β * ((CF * v (s, y) ^ a) * (2 * A₃ * japaneseBracket y ^ (-β)) /
            (2 * v (s, y) ^ a)) := mul_le_mul_of_nonneg_left hquot hjb_β_nn
      _ = (CF * A₃) * (japaneseBracket y ^ β * japaneseBracket y ^ (-β)) *
            (v (s, y) ^ a / v (s, y) ^ a) := by ring
      _ = CF * A₃ := by
          rw [hjb_cancel, div_self (Real.rpow_pos_of_pos hv_pos a).ne', mul_one, mul_one]
  refine ⟨?_, ?_⟩
  · rw [rhsN1L_def]
    calc japaneseBracket y ^ β *
            |nonlinN1 a (v (s, y)) (Rbar (s, y)) (Sbar (s, y)) +
              linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))|
        ≤ japaneseBracket y ^ β *
            (|nonlinN1 a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| +
              |linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hjb_β_nn
      _ = japaneseBracket y ^ β * |nonlinN1 a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| +
            japaneseBracket y ^ β * |linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| := by
          ring
      _ ≤ a * A₃ ^ 2 / A₀ + CF * A₃ :=
          add_le_add (by simpa [nonlinN1_def] using hN_bound hquad1) hL_bound
  · rw [rhsN2L_def]
    calc japaneseBracket y ^ β *
            |nonlinN2 a (v (s, y)) (Rbar (s, y)) (Sbar (s, y)) +
              linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))|
        ≤ japaneseBracket y ^ β *
            (|nonlinN2 a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| +
              |linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hjb_β_nn
      _ = japaneseBracket y ^ β * |nonlinN2 a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| +
            japaneseBracket y ^ β * |linTermL F a (v (s, y)) (Rbar (s, y)) (Sbar (s, y))| := by
          ring
      _ ≤ a * A₃ ^ 2 / A₀ + CF * A₃ :=
          add_le_add (by simpa [nonlinN2_def] using hN_bound hquad2) hL_bound

/-- Weighted `⟨y⟩^(gammaExp a α)` pointwise bounds for `spaceDeriv (rhsN1L ...)` and
`spaceDeriv (rhsN2L ...)` (`main.tex` lines 532–555). -/
theorem spaceDeriv_rhsNL_weighted_bound {T a α β A₀ A₁ A₂ A₃ A₄ A₅ CF : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ} {v Rbar Sbar : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hCF : 0 < CF)
    (hv : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v)
    (hRbar : InSetY T a α β A₃ A₄ A₅ R₀ Rbar)
    (hSbar : InSetY T a α β A₃ A₄ A₅ S₀ Sbar)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) :
    let Kx : ℝ := a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + 2 * a * A₃ * A₄ / A₀ +
      (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) + CF * A₄
    japaneseBracket y ^ gammaExp a α * |spaceDeriv (rhsN1L a F v Rbar Sbar) (s, y)| ≤ Kx ∧
      japaneseBracket y ^ gammaExp a α * |spaceDeriv (rhsN2L a F v Rbar Sbar) (s, y)| ≤ Kx := by
  intro Kx
  have hvx_le := hv.abs_spaceDeriv_le ha hA₀ hs y
  rw [inSetX_iff] at hv
  rw [inSetY_iff] at hRbar hSbar
  set γ : ℝ := gammaExp a α
  have hγ_nn : 0 ≤ γ := gammaExp_nonneg hα
  have hp : (s, y) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨hs, mem_univ y⟩
  have hv_pos : 0 < v (s, y) :=
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) (hv.2.2.1 s hs y).1
  have hv_mem : v (s, y) ∈ Set.Ioc 0 A₁ := ⟨hv_pos, (hv.2.2.1 s hs y).2⟩
  have hv_sd : DifferentiableAt ℝ (fun z ↦ v (s, z)) y :=
    (ContDiffOn.hasDerivAt_spaceDeriv hv.1 hs (x := y)).differentiableAt
  have hR_sd : DifferentiableAt ℝ (fun z ↦ Rbar (s, z)) y :=
    (ContDiffOn.hasDerivAt_spaceDeriv hRbar.1 hs (x := y)).differentiableAt
  have hS_sd : DifferentiableAt ℝ (fun z ↦ Sbar (s, z)) y :=
    (ContDiffOn.hasDerivAt_spaceDeriv hSbar.1 hs (x := y)).differentiableAt
  have hF_at : DifferentiableAt ℝ F (v (s, y)) :=
    (hF_cd.contDiffAt (isOpen_Ioi.mem_nhds hv_pos)).differentiableAt one_ne_zero
  have hFv_sd : DifferentiableAt ℝ (fun z ↦ F (v (s, z))) y := hF_at.comp y hv_sd
  have hva_sd : DifferentiableAt ℝ (fun z ↦ v (s, z) ^ a) y :=
    hv_sd.rpow_const (Or.inl hv_pos.ne')
  have hjb_pos : 0 < japaneseBracket y ^ (-α) := japaneseBracket_rpow_pos y (-α)
  have hinv_v : 1 / v (s, y) ≤ japaneseBracket y ^ α / A₀ := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one (mul_pos hA₀ hjb_pos) (hv.2.2.1 s hs y).1
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg (japaneseBracket_pos y).le]; field_simp [hA₀.ne', (japaneseBracket_pos y).ne']
  have hR_le := hRbar.2.2.1 s hs y
  have hS_le := hSbar.2.2.1 s hs y
  have hRx_le := hRbar.2.2.2.1 s hs y
  have hSx_le := hSbar.2.2.2.1 s hs y
  have hjb_α_nn : 0 ≤ japaneseBracket y ^ α := japaneseBracket_rpow_nonneg y α
  have hjb_negβ_nn : 0 ≤ japaneseBracket y ^ (-β) := japaneseBracket_rpow_nonneg y (-β)
  have hjb_negγ_nn : 0 ≤ japaneseBracket y ^ (-γ) := japaneseBracket_rpow_nonneg y (-γ)
  have hjb_γ_nn : 0 ≤ japaneseBracket y ^ γ := japaneseBracket_rpow_nonneg y γ
  have hLx_eq : spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y) =
      ((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
        (2 * v (s, y) ^ (2 * a))) * spaceDeriv v (s, y) * (Rbar (s, y) - Sbar (s, y)) +
      (F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y)) := by
    have hnum_sd := hFv_sd.mul (hR_sd.sub hS_sd)
    have hden_sd := hva_sd.const_mul 2
    have hden_ne : 2 * v (s, y) ^ a ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hv_pos a).ne'
    have hdiv := spaceDeriv_div (f := fun q ↦ F (v q) * (Rbar q - Sbar q))
      (g := fun q ↦ 2 * v q ^ a) (p := (s, y)) hnum_sd hden_sd hden_ne
    have hcongr : EqOn (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q))
        (fun q ↦ F (v q) * (Rbar q - Sbar q) / (2 * v q ^ a)) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun q _ ↦ linTermL_def F a (v q) (Rbar q) (Sbar q)
    rw [spaceDeriv_congrOn hcongr hp, hdiv, spaceDeriv_mul hFv_sd (hR_sd.sub hS_sd),
      spaceDeriv_comp hF_at hv_sd, spaceDeriv_sub hR_sd hS_sd, spaceDeriv_const_mul,
      spaceDeriv_rpow_pos a hv_pos hv_sd]
    have h2a : v (s, y) ^ (2 * a) = v (s, y) ^ a * v (s, y) ^ a := by
      rw [← Real.rpow_add hv_pos, two_mul]
    have hpow_ne : v (s, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hv_pos a).ne'
    rw [h2a]; field_simp; ring
  have hLx_bound : japaneseBracket y ^ γ *
      |spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)| ≤
      (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) + CF * A₄ := by
    rw [hLx_eq]
    have hcoeff1 : |(deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
        (2 * v (s, y) ^ (2 * a))| ≤ (1 + a) * CF / (2 * v (s, y)) := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hv_pos (2 * a)))]
      have hnum_le : |deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)| ≤
          (1 + a) * CF * v (s, y) ^ (2 * a - 1) := by
        calc |deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)|
            ≤ |deriv F (v (s, y)) * v (s, y) ^ a| + |a * F (v (s, y)) * v (s, y) ^ (a - 1)| :=
              abs_sub _ _
          _ = |deriv F (v (s, y))| * v (s, y) ^ a + a * |F (v (s, y))| * v (s, y) ^ (a - 1) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha,
                abs_of_pos (Real.rpow_pos_of_pos hv_pos a),
                abs_of_pos (Real.rpow_pos_of_pos hv_pos (a - 1))]
          _ ≤ (CF * v (s, y) ^ (a - 1)) * v (s, y) ^ a +
                a * (CF * v (s, y) ^ a) * v (s, y) ^ (a - 1) := by
              gcongr
              · exact (hF_bnd _ hv_mem).2
              · exact (hF_bnd _ hv_mem).1
          _ = (1 + a) * CF * (v (s, y) ^ (a - 1) * v (s, y) ^ a) := by ring
          _ = (1 + a) * CF * v (s, y) ^ (2 * a - 1) := by
              rw [← Real.rpow_add hv_pos]; congr 2; ring
      calc |deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)| /
              (2 * v (s, y) ^ (2 * a))
          ≤ (1 + a) * CF * v (s, y) ^ (2 * a - 1) / (2 * v (s, y) ^ (2 * a)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (1 + a) * CF / (2 * v (s, y)) := by
            have hsub : v (s, y) ^ (2 * a - 1) = v (s, y) ^ (2 * a) / v (s, y) := by
              rw [Real.rpow_sub hv_pos, Real.rpow_one]
            rw [hsub]; field_simp [(Real.rpow_pos_of_pos hv_pos (2 * a)).ne', hv_pos.ne']
    have hjb_exp2 : japaneseBracket y ^ γ *
        (japaneseBracket y ^ α * japaneseBracket y ^ (a * α - β) *
          japaneseBracket y ^ (-β)) ≤ 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y),
        ← Real.rpow_add (japaneseBracket_pos y)]
      have hle : γ + (α + (a * α - β) + -β) ≤ 0 := by
        linarith [two_mul_sub_add_gammaExp ha hα hαβ haαβ]
      calc japaneseBracket y ^ (γ + (α + (a * α - β) + -β))
          ≤ japaneseBracket y ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket y) hle
        _ = 1 := Real.rpow_zero _
    have ht1 : japaneseBracket y ^ γ *
        |((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
          (2 * v (s, y) ^ (2 * a))) * spaceDeriv v (s, y) * (Rbar (s, y) - Sbar (s, y))| ≤
        (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) := by
      rw [abs_mul, abs_mul]
      have hdiff : |Rbar (s, y) - Sbar (s, y)| ≤ 2 * A₃ * japaneseBracket y ^ (-β) :=
        (abs_sub _ _).trans (by linarith)
      have h1 : (1 + a) * CF / (2 * v (s, y)) = ((1 + a) * CF / 2) * (1 / v (s, y)) := by ring
      have hc1 : |(deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
          (2 * v (s, y) ^ (2 * a))| ≤ ((1 + a) * CF / 2) * (japaneseBracket y ^ α / A₀) :=
        (hcoeff1.trans_eq h1).trans
          (mul_le_mul_of_nonneg_left hinv_v (by positivity))
      have hprod1 : |(deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
            (2 * v (s, y) ^ (2 * a))| * |spaceDeriv v (s, y)| * |Rbar (s, y) - Sbar (s, y)| ≤
          (((1 + a) * CF / 2) * (japaneseBracket y ^ α / A₀) *
            ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - β)) *
            (2 * A₃ * japaneseBracket y ^ (-β))) :=
        mul_le_mul (mul_le_mul hc1 hvx_le (abs_nonneg _)
            (mul_nonneg (by positivity) (div_nonneg hjb_α_nn hA₀.le)))
          hdiff (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hjb_α_nn hA₀.le))
            (mul_nonneg (by positivity) (japaneseBracket_rpow_nonneg y _)))
      calc japaneseBracket y ^ γ *
              (|(deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
                (2 * v (s, y) ^ (2 * a))| * |spaceDeriv v (s, y)| * |Rbar (s, y) - Sbar (s, y)|)
          ≤ japaneseBracket y ^ γ *
              (((1 + a) * CF / 2) * (japaneseBracket y ^ α / A₀) *
                ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - β)) *
                (2 * A₃ * japaneseBracket y ^ (-β))) :=
            mul_le_mul_of_nonneg_left hprod1 hjb_γ_nn
        _ = ((1 + a) * CF * A₂ * A₃ / (A₀ * A₀ ^ a)) *
              (japaneseBracket y ^ γ *
                (japaneseBracket y ^ α * japaneseBracket y ^ (a * α - β) *
                  japaneseBracket y ^ (-β))) := by ring
        _ ≤ ((1 + a) * CF * A₂ * A₃ / (A₀ * A₀ ^ a)) * 1 :=
            mul_le_mul_of_nonneg_left hjb_exp2 (by positivity)
        _ = (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) := by
            rw [Real.rpow_add hA₀, Real.rpow_one]; ring
    have ht2 : japaneseBracket y ^ γ *
        |(F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y))| ≤
        CF * A₄ := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hv_pos a))]
      have hdiff : |spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y)| ≤
          2 * A₄ * japaneseBracket y ^ (-γ) := (abs_sub _ _).trans (by linarith)
      have hjb_cancel : japaneseBracket y ^ γ * japaneseBracket y ^ (-γ) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos y), add_neg_cancel, Real.rpow_zero]
      have hprod2 : |F (v (s, y))| / (2 * v (s, y) ^ a) *
            |spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y)| ≤
          (CF * v (s, y) ^ a) / (2 * v (s, y) ^ a) * (2 * A₄ * japaneseBracket y ^ (-γ)) :=
        mul_le_mul (div_le_div_of_nonneg_right (hF_bnd _ hv_mem).1 (by positivity))
          hdiff (abs_nonneg _) (by positivity)
      calc japaneseBracket y ^ γ *
              (|F (v (s, y))| / (2 * v (s, y) ^ a) *
                |spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y)|)
          ≤ japaneseBracket y ^ γ *
              ((CF * v (s, y) ^ a) / (2 * v (s, y) ^ a) * (2 * A₄ * japaneseBracket y ^ (-γ))) :=
            mul_le_mul_of_nonneg_left hprod2 hjb_γ_nn
        _ = (CF * A₄) * (japaneseBracket y ^ γ * japaneseBracket y ^ (-γ)) *
              (v (s, y) ^ a / v (s, y) ^ a) := by ring
        _ = CF * A₄ := by
            rw [hjb_cancel, div_self (Real.rpow_pos_of_pos hv_pos a).ne', mul_one, mul_one]
    calc japaneseBracket y ^ γ *
            |((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
              (2 * v (s, y) ^ (2 * a))) * spaceDeriv v (s, y) * (Rbar (s, y) - Sbar (s, y)) +
            (F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y))|
        ≤ japaneseBracket y ^ γ *
            (|((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
              (2 * v (s, y) ^ (2 * a))) * spaceDeriv v (s, y) * (Rbar (s, y) - Sbar (s, y))| +
            |(F (v (s, y)) / (2 * v (s, y) ^ a)) *
              (spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y))|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hjb_γ_nn
      _ = japaneseBracket y ^ γ *
              |((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
                (2 * v (s, y) ^ (2 * a))) * spaceDeriv v (s, y) * (Rbar (s, y) - Sbar (s, y))| +
            japaneseBracket y ^ γ *
              |(F (v (s, y)) / (2 * v (s, y) ^ a)) *
                (spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y))| := by ring
      _ ≤ (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) + CF * A₄ := add_le_add ht1 ht2
  have hjb_exp3 : japaneseBracket y ^ γ *
      (japaneseBracket y ^ α * japaneseBracket y ^ α * japaneseBracket y ^ (a * α - β) *
        japaneseBracket y ^ (-2 * β)) ≤ 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y),
      ← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y)]
    have hle : γ + (α + α + (a * α - β) + -2 * β) ≤ 0 := by
      linarith [three_mul_sub_add_gammaExp ha hα hαβ haαβ]
    calc japaneseBracket y ^ (γ + (α + α + (a * α - β) + -2 * β))
        ≤ japaneseBracket y ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket y) hle
      _ = 1 := Real.rpow_zero _
  have hjb_exp4 : japaneseBracket y ^ γ *
      (japaneseBracket y ^ α * japaneseBracket y ^ (-β - γ)) ≤ 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y)]
    have heq : γ + (α + (-β - γ)) = -(β - α) := by ring
    rw [heq]; exact japaneseBracket_rpow_neg_le_one y (sub_nonneg.mpr hαβ)
  have hNx_bound {Q : ℝ × ℝ → ℝ} (hQ_sd : DifferentiableAt ℝ (fun z ↦ Q (s, z)) y)
      (hQ_le : |Q (s, y)| ≤ 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β))
      (hQx_le : |spaceDeriv Q (s, y)| ≤ 4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ)) :
      japaneseBracket y ^ γ *
        |spaceDeriv (fun q ↦ (a / (2 * v q)) * Q q) (s, y)| ≤
        a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + 2 * a * A₃ * A₄ / A₀ := by
    have hden_ne : 2 * v (s, y) ≠ 0 := mul_ne_zero two_ne_zero hv_pos.ne'
    rw [spaceDeriv_mul ((differentiableAt_const a).div (hv_sd.const_mul 2) hden_ne) hQ_sd,
      spaceDeriv_div (differentiableAt_const a) (hv_sd.const_mul 2) hden_ne,
      spaceDeriv_const, spaceDeriv_const_mul]
    have ht1 : japaneseBracket y ^ γ *
        |((0 * (2 * v (s, y)) - a * (2 * spaceDeriv v (s, y))) / (2 * v (s, y)) ^ 2) * Q (s, y)| ≤
        a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) := by
      have hsimp : (0 * (2 * v (s, y)) - a * (2 * spaceDeriv v (s, y))) / (2 * v (s, y)) ^ 2 =
          -(a / 2) * (1 / v (s, y)) * (1 / v (s, y)) * spaceDeriv v (s, y) := by
        field_simp [hv_pos.ne']; ring
      rw [hsimp, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg ha zero_le_two), abs_of_pos (one_div_pos.mpr hv_pos)]
      have hprod1 : a / 2 * (1 / v (s, y)) * (1 / v (s, y)) * |spaceDeriv v (s, y)| * |Q (s, y)| ≤
          a / 2 * (japaneseBracket y ^ α / A₀) * (japaneseBracket y ^ α / A₀) *
            ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - β)) *
            (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) := by
        have h1 : a / 2 * (1 / v (s, y)) ≤ a / 2 * (japaneseBracket y ^ α / A₀) :=
          mul_le_mul_of_nonneg_left hinv_v (div_nonneg ha zero_le_two)
        have h2 : a / 2 * (1 / v (s, y)) * (1 / v (s, y)) ≤
            a / 2 * (japaneseBracket y ^ α / A₀) * (japaneseBracket y ^ α / A₀) :=
          mul_le_mul h1 hinv_v (one_div_nonneg.mpr hv_pos.le)
            (mul_nonneg (div_nonneg ha zero_le_two) (div_nonneg hjb_α_nn hA₀.le))
        have h3 : a / 2 * (1 / v (s, y)) * (1 / v (s, y)) * |spaceDeriv v (s, y)| ≤
            a / 2 * (japaneseBracket y ^ α / A₀) * (japaneseBracket y ^ α / A₀) *
              ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - β)) :=
          mul_le_mul h2 hvx_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg (div_nonneg ha zero_le_two) (div_nonneg hjb_α_nn hA₀.le))
              (div_nonneg hjb_α_nn hA₀.le))
        exact mul_le_mul h3 hQ_le (abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg ha zero_le_two)
            (div_nonneg hjb_α_nn hA₀.le)) (div_nonneg hjb_α_nn hA₀.le))
            (mul_nonneg (div_nonneg hA₂ (Real.rpow_nonneg hA₀.le a))
              (japaneseBracket_rpow_nonneg y _)))
      calc japaneseBracket y ^ γ *
              (a / 2 * (1 / v (s, y)) * (1 / v (s, y)) * |spaceDeriv v (s, y)| * |Q (s, y)|)
          ≤ japaneseBracket y ^ γ *
              (a / 2 * (japaneseBracket y ^ α / A₀) * (japaneseBracket y ^ α / A₀) *
                ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - β)) *
                (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β))) :=
            mul_le_mul_of_nonneg_left hprod1 hjb_γ_nn
        _ = (a * A₂ * A₃ ^ 2 / (A₀ * A₀ * A₀ ^ a)) *
              (japaneseBracket y ^ γ *
                (japaneseBracket y ^ α * japaneseBracket y ^ α * japaneseBracket y ^ (a * α - β) *
                  japaneseBracket y ^ (-2 * β))) := by ring
        _ ≤ (a * A₂ * A₃ ^ 2 / (A₀ * A₀ * A₀ ^ a)) * 1 :=
            mul_le_mul_of_nonneg_left hjb_exp3 (by positivity)
        _ = a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) := by
            rw [Real.rpow_add hA₀, Real.rpow_two]; ring
    have ht2 : japaneseBracket y ^ γ * |(a / (2 * v (s, y))) * spaceDeriv Q (s, y)| ≤
        2 * a * A₃ * A₄ / A₀ := by
      have hsimp : a / (2 * v (s, y)) = (a / 2) * (1 / v (s, y)) := by ring
      rw [hsimp, abs_mul, abs_mul, abs_of_nonneg (div_nonneg ha zero_le_two),
        abs_of_pos (one_div_pos.mpr hv_pos)]
      have hprod2 : a / 2 * (1 / v (s, y)) * |spaceDeriv Q (s, y)| ≤
          a / 2 * (japaneseBracket y ^ α / A₀) * (4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_v (div_nonneg ha zero_le_two)) hQx_le
          (abs_nonneg _) (mul_nonneg (div_nonneg ha zero_le_two) (div_nonneg hjb_α_nn hA₀.le))
      calc japaneseBracket y ^ γ * (a / 2 * (1 / v (s, y)) * |spaceDeriv Q (s, y)|)
          ≤ japaneseBracket y ^ γ *
              (a / 2 * (japaneseBracket y ^ α / A₀) *
                (4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ))) :=
            mul_le_mul_of_nonneg_left hprod2 hjb_γ_nn
        _ = (2 * a * A₃ * A₄ / A₀) *
              (japaneseBracket y ^ γ * (japaneseBracket y ^ α * japaneseBracket y ^ (-β - γ))) := by
            ring
        _ ≤ (2 * a * A₃ * A₄ / A₀) * 1 :=
            mul_le_mul_of_nonneg_left hjb_exp4 (by positivity)
        _ = 2 * a * A₃ * A₄ / A₀ := by ring
    calc japaneseBracket y ^ γ *
            |((0 * (2 * v (s, y)) - a * (2 * spaceDeriv v (s, y))) / (2 * v (s, y)) ^ 2) *
                Q (s, y) +
              a / (2 * v (s, y)) * spaceDeriv Q (s, y)|
        ≤ japaneseBracket y ^ γ *
            (|((0 * (2 * v (s, y)) - a * (2 * spaceDeriv v (s, y))) / (2 * v (s, y)) ^ 2) *
                Q (s, y)| +
              |a / (2 * v (s, y)) * spaceDeriv Q (s, y)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hjb_γ_nn
      _ = japaneseBracket y ^ γ *
              |((0 * (2 * v (s, y)) - a * (2 * spaceDeriv v (s, y))) / (2 * v (s, y)) ^ 2) *
                Q (s, y)| +
            japaneseBracket y ^ γ * |a / (2 * v (s, y)) * spaceDeriv Q (s, y)| := by ring
      _ ≤ a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + 2 * a * A₃ * A₄ / A₀ := add_le_add ht1 ht2
  have hjb_prod_βγ : japaneseBracket y ^ (-β) * japaneseBracket y ^ (-γ) =
      japaneseBracket y ^ (-β - γ) := by
    rw [← Real.rpow_add (japaneseBracket_pos y), ← sub_eq_add_neg]
  have hR2_sd : DifferentiableAt ℝ (fun z ↦ Rbar (s, z) ^ 2) y := hR_sd.fun_pow 2
  have hS2_sd : DifferentiableAt ℝ (fun z ↦ Sbar (s, z) ^ 2) y := hS_sd.fun_pow 2
  have hQ1_le : |(fun q ↦ Rbar q ^ 2 - Rbar q * Sbar q) (s, y)| ≤
      2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
    dsimp only
    calc |Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)|
        ≤ |Rbar (s, y) ^ 2| + |Rbar (s, y) * Sbar (s, y)| := abs_sub _ _
      _ = |Rbar (s, y)| ^ 2 + |Rbar (s, y)| * |Sbar (s, y)| := by rw [abs_pow, abs_mul]
      _ ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 +
            (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) hR_le 2)
            (mul_le_mul hR_le hS_le (abs_nonneg _) (mul_nonneg hA₃.le hjb_negβ_nn))
      _ = 2 * A₃ ^ 2 * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-β)) := by ring
      _ = 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
          rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
  have hQ1x_le : |spaceDeriv (fun q ↦ Rbar q ^ 2 - Rbar q * Sbar q) (s, y)| ≤
      4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ) := by
    rw [spaceDeriv_sub hR2_sd (hR_sd.mul hS_sd), spaceDeriv_mul hR_sd hS_sd]
    have hR2x :
        spaceDeriv (fun q ↦ Rbar q ^ 2) (s, y) = 2 * Rbar (s, y) * spaceDeriv Rbar (s, y) := by
      rw [spaceDeriv_def, spaceDeriv_def]
      have hd := ((hasDerivAt_pow 2 (Rbar (s, y))).comp y hR_sd.hasDerivAt).deriv
      simpa [Function.comp_def, mul_assoc] using hd
    rw [hR2x]
    calc |2 * Rbar (s, y) * spaceDeriv Rbar (s, y) -
            (spaceDeriv Rbar (s, y) * Sbar (s, y) + Rbar (s, y) * spaceDeriv Sbar (s, y))|
        ≤ 2 * |Rbar (s, y)| * |spaceDeriv Rbar (s, y)| +
            (|spaceDeriv Rbar (s, y)| * |Sbar (s, y)| +
              |Rbar (s, y)| * |spaceDeriv Sbar (s, y)|) := by
          have h1 := abs_sub (2 * Rbar (s, y) * spaceDeriv Rbar (s, y))
            (spaceDeriv Rbar (s, y) * Sbar (s, y) + Rbar (s, y) * spaceDeriv Sbar (s, y))
          have h2 := abs_add_le (spaceDeriv Rbar (s, y) * Sbar (s, y))
            (Rbar (s, y) * spaceDeriv Sbar (s, y))
          simp only [abs_mul, Nat.abs_ofNat] at h1 h2; linarith
      _ ≤ 2 * (A₃ * japaneseBracket y ^ (-β)) * (A₄ * japaneseBracket y ^ (-γ)) +
            ((A₄ * japaneseBracket y ^ (-γ)) * (A₃ * japaneseBracket y ^ (-β)) +
              (A₃ * japaneseBracket y ^ (-β)) * (A₄ * japaneseBracket y ^ (-γ))) := by
          gcongr
      _ = 4 * A₃ * A₄ * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-γ)) := by ring
      _ = 4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ) := by rw [hjb_prod_βγ]
  have hQ2_le : |(fun q ↦ Sbar q ^ 2 - Rbar q * Sbar q) (s, y)| ≤
      2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
    dsimp only
    calc |Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)|
        ≤ |Sbar (s, y) ^ 2| + |Rbar (s, y) * Sbar (s, y)| := abs_sub _ _
      _ = |Sbar (s, y)| ^ 2 + |Rbar (s, y)| * |Sbar (s, y)| := by rw [abs_pow, abs_mul]
      _ ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 +
            (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) hS_le 2)
            (mul_le_mul hR_le hS_le (abs_nonneg _) (mul_nonneg hA₃.le hjb_negβ_nn))
      _ = 2 * A₃ ^ 2 * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-β)) := by ring
      _ = 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
          rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
  have hQ2x_le : |spaceDeriv (fun q ↦ Sbar q ^ 2 - Rbar q * Sbar q) (s, y)| ≤
      4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ) := by
    rw [spaceDeriv_sub hS2_sd (hR_sd.mul hS_sd), spaceDeriv_mul hR_sd hS_sd]
    have hS2x :
        spaceDeriv (fun q ↦ Sbar q ^ 2) (s, y) = 2 * Sbar (s, y) * spaceDeriv Sbar (s, y) := by
      rw [spaceDeriv_def, spaceDeriv_def]
      have hd := ((hasDerivAt_pow 2 (Sbar (s, y))).comp y hS_sd.hasDerivAt).deriv
      simpa [Function.comp_def, mul_assoc] using hd
    rw [hS2x]
    calc |2 * Sbar (s, y) * spaceDeriv Sbar (s, y) -
            (spaceDeriv Rbar (s, y) * Sbar (s, y) + Rbar (s, y) * spaceDeriv Sbar (s, y))|
        ≤ 2 * |Sbar (s, y)| * |spaceDeriv Sbar (s, y)| +
            (|spaceDeriv Rbar (s, y)| * |Sbar (s, y)| +
              |Rbar (s, y)| * |spaceDeriv Sbar (s, y)|) := by
          have h1 := abs_sub (2 * Sbar (s, y) * spaceDeriv Sbar (s, y))
            (spaceDeriv Rbar (s, y) * Sbar (s, y) + Rbar (s, y) * spaceDeriv Sbar (s, y))
          have h2 := abs_add_le (spaceDeriv Rbar (s, y) * Sbar (s, y))
            (Rbar (s, y) * spaceDeriv Sbar (s, y))
          simp only [abs_mul, Nat.abs_ofNat] at h1 h2; linarith
      _ ≤ 2 * (A₃ * japaneseBracket y ^ (-β)) * (A₄ * japaneseBracket y ^ (-γ)) +
            ((A₄ * japaneseBracket y ^ (-γ)) * (A₃ * japaneseBracket y ^ (-β)) +
              (A₃ * japaneseBracket y ^ (-β)) * (A₄ * japaneseBracket y ^ (-γ))) := by
          gcongr
      _ = 4 * A₃ * A₄ * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-γ)) := by ring
      _ = 4 * A₃ * A₄ * japaneseBracket y ^ (-β - γ) := by rw [hjb_prod_βγ]
  have hN1_cd : DifferentiableAt ℝ
      (fun z ↦ a / (2 * v (s, z)) * (Rbar (s, z) ^ 2 - Rbar (s, z) * Sbar (s, z))) y :=
    (((differentiableAt_const a).div (hv_sd.const_mul 2)
      (mul_ne_zero two_ne_zero hv_pos.ne')).mul (hR2_sd.sub (hR_sd.mul hS_sd)))
  have hN2_cd : DifferentiableAt ℝ
      (fun z ↦ a / (2 * v (s, z)) * (Sbar (s, z) ^ 2 - Rbar (s, z) * Sbar (s, z))) y :=
    (((differentiableAt_const a).div (hv_sd.const_mul 2)
      (mul_ne_zero two_ne_zero hv_pos.ne')).mul (hS2_sd.sub (hR_sd.mul hS_sd)))
  have hL_cd : DifferentiableAt ℝ (fun z ↦ linTermL F a (v (s, z)) (Rbar (s, z)) (Sbar (s, z))) y :=
    ((hFv_sd.mul (hR_sd.sub hS_sd)).div (hva_sd.const_mul 2)
      (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hv_pos a).ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
        exact linTermL_def F a (v (s, z)) (Rbar (s, z)) (Sbar (s, z)))
  refine ⟨?_, ?_⟩
  · have hcongr : EqOn (rhsN1L a F v Rbar Sbar)
        (fun q ↦ (a / (2 * v q)) * (Rbar q ^ 2 - Rbar q * Sbar q) +
          linTermL F a (v q) (Rbar q) (Sbar q)) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun q _ ↦ by rw [rhsN1L_def, nonlinN1_def]
    rw [spaceDeriv_congrOn hcongr hp, spaceDeriv_add hN1_cd hL_cd]
    have h1 := hNx_bound (hR2_sd.sub (hR_sd.mul hS_sd)) hQ1_le hQ1x_le
    calc japaneseBracket y ^ γ *
            |spaceDeriv (fun q ↦ a / (2 * v q) * (Rbar q ^ 2 - Rbar q * Sbar q)) (s, y) +
              spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)|
        ≤ japaneseBracket y ^ γ *
            (|spaceDeriv (fun q ↦ a / (2 * v q) * (Rbar q ^ 2 - Rbar q * Sbar q)) (s, y)| +
              |spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hjb_γ_nn
      _ = japaneseBracket y ^ γ *
              |spaceDeriv (fun q ↦ a / (2 * v q) * (Rbar q ^ 2 - Rbar q * Sbar q)) (s, y)| +
            japaneseBracket y ^ γ *
              |spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)| := by ring
      _ ≤ (a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + 2 * a * A₃ * A₄ / A₀) +
            ((1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) + CF * A₄) := add_le_add h1 hLx_bound
      _ = Kx := by dsimp [Kx]; ring
  · have hcongr : EqOn (rhsN2L a F v Rbar Sbar)
        (fun q ↦ (a / (2 * v q)) * (Sbar q ^ 2 - Rbar q * Sbar q) +
          linTermL F a (v q) (Rbar q) (Sbar q)) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun q _ ↦ by rw [rhsN2L_def, nonlinN2_def]
    rw [spaceDeriv_congrOn hcongr hp, spaceDeriv_add hN2_cd hL_cd]
    have h2 := hNx_bound (hS2_sd.sub (hR_sd.mul hS_sd)) hQ2_le hQ2x_le
    calc japaneseBracket y ^ γ *
            |spaceDeriv (fun q ↦ a / (2 * v q) * (Sbar q ^ 2 - Rbar q * Sbar q)) (s, y) +
              spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)|
        ≤ japaneseBracket y ^ γ *
            (|spaceDeriv (fun q ↦ a / (2 * v q) * (Sbar q ^ 2 - Rbar q * Sbar q)) (s, y)| +
              |spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hjb_γ_nn
      _ = japaneseBracket y ^ γ *
              |spaceDeriv (fun q ↦ a / (2 * v q) * (Sbar q ^ 2 - Rbar q * Sbar q)) (s, y)| +
            japaneseBracket y ^ γ *
              |spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y)| := by ring
      _ ≤ (a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + 2 * a * A₃ * A₄ / A₀) +
            ((1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) + CF * A₄) := add_le_add h2 hLx_bound
      _ = Kx := by dsimp [Kx]; ring

end PointwiseBounds

end Papers.arxiv_2203_08100
