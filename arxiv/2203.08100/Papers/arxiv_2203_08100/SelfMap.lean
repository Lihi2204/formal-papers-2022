module

public import Papers.arxiv_2203_08100.SelfMapEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Self-Mapping and Lipschitz Bounds of the Linearized Operator (`arXiv:2203.08100`, Section 3)

Invariance of the weighted `C¹` set `X_α × Y_{β, 1} × Y_{β, 2}` and uniform Lipschitz bounds
(`Proposition \ref{phi-def}`) for Yuusuke Sugiyama, *Local solvability for a quasilinear wave
equation with the far field degeneracy: 1D case* (`arXiv:2203.08100`,
`main.tex` lines 472–658).

## Main declarations

* `Papers.arxiv_2203_08100.phi_def`: `Proposition \ref{phi-def}` (`main.tex` lines 472–658),
  showing `(phiU, phiR, phiS) ∈ X_α × Y_{β, 1} × Y_{β, 2}` and uniform Lipschitz bounds
  (`\eqref{rs-lip}`, `\eqref{m1}`) for sufficiently small `T > 0`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 472–658 (`Proposition \ref{phi-def}`, `\eqref{R-es}`–`\eqref{m1}`): `phi_def`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

section SelfMapping

private lemma lipschitz_of_partials_slab {T L_t L_x : ℝ} (hT : 0 < T) (hLt : 0 ≤ L_t)
    (hLx : 0 ≤ L_x) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ))
    (hft : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |timeDeriv T f (t, x)| ≤ L_t)
    (hfx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |spaceDeriv f (t, x)| ≤ L_x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    |f (t₁, x₁) - f (t₂, x₂)| ≤ (L_t + L_x) * (|t₁ - t₂| + |x₁ - x₂|) := by
  have htime : |f (t₁, x₁) - f (t₂, x₁)| ≤ L_t * |t₁ - t₂| := by
    have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun τ ↦ f (τ, x₁)) (timeDeriv T f (s, x₁))
        (Set.Icc 0 T) s := fun s hs ↦ ContDiffOn.hasDerivWithinAt_timeDeriv hf hT hs
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hft s hs x₁) ht₂ ht₁
  have hspace : |f (t₂, x₁) - f (t₂, x₂)| ≤ L_x * |x₁ - x₂| := by
    have hd : ∀ y : ℝ, HasDerivAt (fun z ↦ f (t₂, z)) (spaceDeriv f (t₂, y)) y :=
      fun y ↦ ContDiffOn.hasDerivAt_spaceDeriv hf ht₂ (x := y)
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ (hd y).differentiableAt)
        (fun y _ ↦ by rw [(hd y).deriv, Real.norm_eq_abs]; exact hfx t₂ ht₂ y)
        (mem_univ x₂) (mem_univ x₁)
  have htri : |f (t₁, x₁) - f (t₂, x₂)| ≤
      |f (t₁, x₁) - f (t₂, x₁)| + |f (t₂, x₁) - f (t₂, x₂)| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (f (t₁, x₁) - f (t₂, x₁)) (f (t₂, x₁) - f (t₂, x₂))
  nlinarith [abs_nonneg (t₁ - t₂), abs_nonneg (x₁ - x₂)]

/-- **Proposition `\ref{phi-def}`** (`main.tex` lines 472–658):
under `\eqref{0con2}`–`\eqref{0con5}` and `\eqref{f-con}`–`\eqref{f-con2}`,
with `A₂ = chosenA2 a A₀ A₃ B₁` and `A₅ = chosenA5 a A₀ A₁ A₃ A₄ CF`, there exists `T₀ > 0`
such that for every `T ∈ (0, T₀]` and every `(v, Rbar, Sbar) ∈ X_α × Y_{β, 1} × Y_{β, 2}`,
the iterate `(u, R, S) = (phiU, phiR, phiS)` belongs to `X_α × Y_{β, 1} × Y_{β, 2}` and
satisfies the uniform Lipschitz estimates `\eqref{rs-lip}` and `\eqref{m1}`. -/
theorem phi_def {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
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
    ∃ T₀ > 0, ∀ T ∈ Set.Ioc 0 T₀, ∀ {v Rbar Sbar : ℝ × ℝ → ℝ},
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ v →
      InSetY T a α β A₃ A₄ A₅ R₀ Rbar →
      InSetY T a α β A₃ A₄ A₅ S₀ Sbar →
      let R := phiR T a F R₀ v Rbar Sbar
      let S := phiS T a F S₀ v Rbar Sbar
      let u := phiU u₀ R S
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ u ∧
      InSetY T a α β A₃ A₄ A₅ R₀ R ∧
      InSetY T a α β A₃ A₄ A₅ S₀ S ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |R (t₁, x₁) - R (t₂, x₂)| + |S (t₁, x₁) - S (t₂, x₂)| ≤
          2 * (A₄ + A₅) * (|t₁ - t₂| + |x₁ - x₂|)) ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |u (t₁, x₁) - u (t₂, x₂)| ≤ (A₃ + A₂ / A₀ ^ a) * (|t₁ - t₂| + |x₁ - x₂|)) := by
  intro A₂ A₅
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hA₅_pos : 0 < A₅ := chosenA5_pos ha hA₀ hA₁ hA₃ hA₄ hCF
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hγ_nn : 0 ≤ gammaExp a α := gammaExp_nonneg hα
  obtain ⟨T₁, hT₁, hRS_inv⟩ := phiRS_in_setY (A₂ := A₂) ha hα hαβ haαβ hA₀ hA₁ hA₂_pos hA₃ hA₄
    hCF hu₀_cd hR₀_cd hS₀_cd hRS₀_bnd hRS₀_deriv hF_cd hF_bnd
  let T₀ : ℝ := min 1 (min T₁ (min (A₀ / (A₃ + 1)) ((A₁ / 2) / (A₃ + 1))))
  refine ⟨T₀, by positivity, fun T hT {v Rbar Sbar} hv hRbar hSbar ↦ ?_⟩
  intro R S u
  have hT_pos : 0 < T := hT.1
  have hT_le_one : T ≤ 1 := hT.2.trans (min_le_left _ _)
  have hT_T₁ : T ≤ T₁ := hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_A₀ : A₃ * T ≤ A₀ := by
    have h1 : T ≤ A₀ / (A₃ + 1) := hT.2.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul := (le_div_iff₀ (by positivity : 0 < A₃ + 1)).mp h1
    nlinarith
  have hT_A₁ : A₃ * T ≤ A₁ / 2 := by
    have h1 : T ≤ (A₁ / 2) / (A₃ + 1) := hT.2.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hmul := (le_div_iff₀ (by positivity : 0 < A₃ + 1)).mp h1
    nlinarith
  obtain ⟨hR_inY, hS_inY⟩ := hRS_inv T ⟨hT_pos, hT_T₁⟩ hv hRbar hSbar
  have hR_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ R).mp hR_inY
  have hS_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ S).mp hS_inY
  have hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hv.grad_alpha hA₂_pos.le hαβ ht x
  have hv_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v).mp hv
  have hRbar_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar).mp hRbar
  have hSbar_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar).mp hSbar
  have hlin := phi_solves_linear_transport hT_pos ha hA₀ hA₂_pos.le hv_prop.1 hv_prop.2.2.1 hv_grad
    hRbar_prop.1 hSbar_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin
  rcases hlin with ⟨hR_cd, hS_cd, hu_cd, hinit, hpde, hsp_deriv⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hut_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |timeDeriv T u (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) := by
    intro t ht x
    rw [(hpde t ht x).2.2, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hsum := (abs_add_le (R (t, x)) (S (t, x))).trans
      (add_le_add (hR_prop.2.2.1 t ht x) (hS_prop.2.2.1 t ht x))
    linarith
  have hu_int_le : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2| ≤ A₃ * T * japaneseBracket x ^ (-β) := by
    intro t ht x
    have hpt : ∀ s ∈ Set.uIoc 0 t,
        ‖(R (s, x) + S (s, x)) / 2‖ ≤ A₃ * japaneseBracket x ^ (-β) := fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hsum := (abs_add_le (R (s, x)) (S (s, x))).trans
        (add_le_add (hR_prop.2.2.1 s hs_mem x) (hS_prop.2.2.1 s hs_mem x))
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
    calc |∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2|
        ≤ A₃ * japaneseBracket x ^ (-β) * t := hint
      _ ≤ A₃ * japaneseBracket x ^ (-β) * T :=
          mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg x (-β)))
      _ = A₃ * T * japaneseBracket x ^ (-β) := by ring
  have hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁ := by
    intro t ht x
    have hi := hu_int_le t ht x
    have hjb_α : japaneseBracket x ^ (-β) ≤ japaneseBracket x ^ (-α) :=
      japaneseBracket_rpow_le_of_le x hαβ
    have hjb_1 : japaneseBracket x ^ (-β) ≤ 1 := japaneseBracket_rpow_neg_le_one x hβ_nn
    have hi_α : |∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2| ≤
        A₀ * japaneseBracket x ^ (-α) := by
      calc |∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2|
          ≤ A₃ * T * japaneseBracket x ^ (-β) := hi
        _ ≤ A₀ * japaneseBracket x ^ (-α) :=
            mul_le_mul hT_A₀ hjb_α (japaneseBracket_rpow_nonneg x (-β)) hA₀.le
    have hi_1 : |∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2| ≤ A₁ / 2 := by
      calc |∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2|
          ≤ A₃ * T * japaneseBracket x ^ (-β) := hi
        _ ≤ (A₁ / 2) * 1 :=
            mul_le_mul hT_A₁ hjb_1 (japaneseBracket_rpow_nonneg x (-β)) (by linarith)
        _ = A₁ / 2 := by ring
    rw [abs_le] at hi_α hi_1
    dsimp [u]; rw [phiU_def]
    refine ⟨?_, ?_⟩
    · linarith [(hu₀_bnd x).1, hi_α.1]
    · linarith [(hu₀_bnd x).2, hi_1.2]
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-β) := by
    intro t ht x
    have hu₀_pos : 0 < u₀ x :=
      lt_of_lt_of_le (mul_pos (by positivity) (japaneseBracket_rpow_pos x (-α))) (hu₀_bnd x).1
    have hu_pos : 0 < u (t, x) :=
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hu_bnd t ht x).1
    have hv_pos_all : ∀ s ∈ Set.Icc 0 T, 0 < v (s, x) := fun s hs ↦
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hv_prop.2.2.1 s hs x).1
    have hjb_α : japaneseBracket x ^ (-β) ≤ japaneseBracket x ^ (-α) :=
      japaneseBracket_rpow_le_of_le x hαβ
    have hu_le_2u0 : u (t, x) ≤ 2 * u₀ x := by
      have hi := abs_le.mp (hu_int_le t ht x)
      have hAT : A₃ * T * japaneseBracket x ^ (-β) ≤ A₀ * japaneseBracket x ^ (-α) :=
        mul_le_mul hT_A₀ hjb_α (japaneseBracket_rpow_nonneg x (-β)) hA₀.le
      dsimp [u]; rw [phiU_def]
      linarith [(hu₀_bnd x).1, hi.2]
    have hua_le_2 : u (t, x) ^ a ≤ (2 : ℝ) ^ a * u₀ x ^ a := by
      calc u (t, x) ^ a ≤ (2 * u₀ x) ^ a := Real.rpow_le_rpow hu_pos.le hu_le_2u0 ha
        _ = (2 : ℝ) ^ a * u₀ x ^ a := Real.mul_rpow zero_le_two hu₀_pos.le
    have hu0_le_2v : ∀ s ∈ Set.Icc 0 T, u₀ x ≤ 2 * v (s, x) := by
      intro s hs
      have hvt_int : |v (s, x) - u₀ x| ≤ A₃ * T * japaneseBracket x ^ (-β) := by
        have hd : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun r ↦ v (r, x)) (timeDeriv T v (τ, x))
            (Set.Icc 0 T) τ := fun τ hτ ↦ ContDiffOn.hasDerivWithinAt_timeDeriv hv_prop.1 hT_pos hτ
        have hmv := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
          (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hv_prop.2.2.2.2 τ hτ x) h0_mem hs
        simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1, hv_prop.2.1 x] at hmv
        calc |v (s, x) - u₀ x| ≤ A₃ * japaneseBracket x ^ (-β) * s := hmv
          _ ≤ A₃ * japaneseBracket x ^ (-β) * T :=
              mul_le_mul_of_nonneg_left hs.2
                (mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg x (-β)))
          _ = A₃ * T * japaneseBracket x ^ (-β) := by ring
      have hAT : A₃ * T * japaneseBracket x ^ (-β) ≤ A₀ * japaneseBracket x ^ (-α) :=
        mul_le_mul hT_A₀ hjb_α (japaneseBracket_rpow_nonneg x (-β)) hA₀.le
      have hdiff := abs_le.mp hvt_int
      linarith [(hu₀_bnd x).1, hdiff.1]
    have hu0_div_va : ∀ s ∈ Set.Icc 0 T, u₀ x ^ a / v (s, x) ^ a ≤ (2 : ℝ) ^ a := fun s hs ↦ by
      have hvp := hv_pos_all s hs
      have hpow : u₀ x ^ a ≤ (2 : ℝ) ^ a * v (s, x) ^ a := by
        calc u₀ x ^ a ≤ (2 * v (s, x)) ^ a := Real.rpow_le_rpow hu₀_pos.le (hu0_le_2v s hs) ha
          _ = (2 : ℝ) ^ a * v (s, x) ^ a := Real.mul_rpow zero_le_two hvp.le
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hvp a)).mpr hpow
    have hsplit_int : (∫ s in (0 : ℝ)..t, (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2) =
        (∫ s in (0 : ℝ)..t, (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a)) +
        (∫ s in (0 : ℝ)..t,
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)) := by
      have hpt_eq : ∀ s ∈ Set.Icc 0 T,
          (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2 =
          (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a) +
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a) := by
        intro s hs
        obtain ⟨hR_eq, hS_eq, _⟩ := hpde s hs x
        rw [rhsN1L_def] at hR_eq
        rw [rhsN2L_def] at hS_eq
        have hvp : v (s, x) ^ a ≠ 0 := (Real.rpow_pos_of_pos (hv_pos_all s hs) a).ne'
        have halg : v (s, x) ^ a * (spaceDeriv R (s, x) + spaceDeriv S (s, x)) =
            (timeDeriv T R (s, x) - timeDeriv T S (s, x)) +
            (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
              nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) := by linarith
        field_simp; linarith
      have hi1 : IntervalIntegrable
          (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a))
          volume 0 t := by
        have hRt_c := (ContDiffOn.timeDeriv_contDiffOn hR_cd hT_pos (m := 0)).continuousOn
        have hSt_c := (ContDiffOn.timeDeriv_contDiffOn hS_cd hT_pos (m := 0)).continuousOn
        have hc : ContinuousOn
            (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a))
            (Set.Icc 0 T) :=
          (((hRt_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).sub
            (hSt_c.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩)).div
            (continuousOn_const.mul ((hv_prop.1.continuousOn.comp
              (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).rpow_const
              fun s hs ↦ Or.inl (hv_pos_all s hs).ne'))
            fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos_all s hs) a).ne')
        exact (hc.mono (Set.uIcc_subset_Icc h0_mem ht)).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun s ↦ (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
          volume 0 t := by
        have hv_c := hv_prop.1.continuousOn.comp
          (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hR_c := hRbar_prop.1.continuousOn.comp
          (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hS_c := hSbar_prop.1.continuousOn.comp
          (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hc : ContinuousOn
            (fun s ↦ (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
              nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
            (Set.Icc 0 T) := by
          have hN2_c : ContinuousOn (fun s ↦ nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)))
              (Set.Icc 0 T) :=
            ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv_c)
              fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos_all s hs).ne').mul
              ((hS_c.pow 2).sub (hR_c.mul hS_c))).congr fun s _ ↦ nonlinN2_def _ _ _ _)
          have hN1_c : ContinuousOn (fun s ↦ nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)))
              (Set.Icc 0 T) :=
            ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv_c)
              fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos_all s hs).ne').mul
              ((hR_c.pow 2).sub (hR_c.mul hS_c))).congr fun s _ ↦ nonlinN1_def _ _ _ _)
          exact ((hN2_c.sub hN1_c).div (continuousOn_const.mul (hv_c.rpow_const
            fun s hs ↦ Or.inl (hv_pos_all s hs).ne'))
            fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos_all s hs) a).ne')
        exact (hc.mono (Set.uIcc_subset_Icc h0_mem ht)).intervalIntegrable
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun s hs ↦
        hpt_eq s (Set.uIcc_subset_Icc h0_mem ht hs)
    have hibp := integral_riemann_diff_div_rpow (a := a) hT_pos hv_prop.1 hR_cd hS_cd
      (fun s hs y ↦ lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α)))
        (hv_prop.2.2.1 s hs y).1) ht x
    rw [hv_prop.2.1 x, (hinit x).1, (hinit x).2.1] at hibp
    have hjb_cancel : japaneseBracket x ^ (-β) * japaneseBracket x ^ β = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    rw [← mul_le_mul_iff_left₀ (japaneseBracket_rpow_pos x β)]
    have hrhs : A₂ * japaneseBracket x ^ (-β) * japaneseBracket x ^ β = A₂ := by
      rw [mul_assoc, hjb_cancel, mul_one]
    rw [hrhs, mul_comm, (hsp_deriv t ht x).2.2, hsplit_int, hibp]
    have h2a_nn : 0 ≤ (2 : ℝ) ^ a := Real.rpow_nonneg zero_le_two a
    have h4a_eq : (2 : ℝ) ^ a * (2 : ℝ) ^ a = (4 : ℝ) ^ a := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    -- Term 1: `u₀' x`
    have hterm1 : japaneseBracket x ^ β * (u (t, x) ^ a * |deriv u₀ x|) ≤ (2 : ℝ) ^ a * B₁ := by
      calc japaneseBracket x ^ β * (u (t, x) ^ a * |deriv u₀ x|)
          ≤ japaneseBracket x ^ β * (((2 : ℝ) ^ a * u₀ x ^ a) * |deriv u₀ x|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hua_le_2 (abs_nonneg _))
              (japaneseBracket_rpow_nonneg x β)
        _ = (2 : ℝ) ^ a * (japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|)) := by ring
        _ ≤ (2 : ℝ) ^ a * B₁ := mul_le_mul_of_nonneg_left (hu₀_grad x) h2a_nn
    -- Term 2: `(R(t, x) - S(t, x)) / (2 v(t, x)^a)`
    have hterm2 : japaneseBracket x ^ β *
        (u (t, x) ^ a * |(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)|) ≤ (4 : ℝ) ^ a * A₃ := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hv_pos_all t ht) a))]
      have hRS_diff : |R (t, x) - S (t, x)| ≤ 2 * A₃ * japaneseBracket x ^ (-β) :=
        (abs_sub _ _).trans (by linarith [hR_prop.2.2.1 t ht x, hS_prop.2.2.1 t ht x])
      calc japaneseBracket x ^ β *
              (u (t, x) ^ a * (|R (t, x) - S (t, x)| / (2 * v (t, x) ^ a)))
          ≤ japaneseBracket x ^ β *
              (((2 : ℝ) ^ a * u₀ x ^ a) * ((2 * A₃ * japaneseBracket x ^ (-β)) /
                (2 * v (t, x) ^ a))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hua_le_2
                (div_le_div_of_nonneg_right hRS_diff
                  (mul_nonneg zero_le_two (Real.rpow_pos_of_pos (hv_pos_all t ht) a).le))
                (div_nonneg (abs_nonneg _)
                  (mul_nonneg zero_le_two (Real.rpow_pos_of_pos (hv_pos_all t ht) a).le))
                (mul_nonneg h2a_nn (Real.rpow_pos_of_pos hu₀_pos a).le))
              (japaneseBracket_rpow_nonneg x β)
        _ = ((2 : ℝ) ^ a * A₃) * (u₀ x ^ a / v (t, x) ^ a) *
              (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) := by ring
        _ ≤ ((2 : ℝ) ^ a * A₃) * (2 : ℝ) ^ a * 1 := by
            rw [hjb_cancel]; gcongr; exact hu0_div_va t ht
        _ = (4 : ℝ) ^ a * A₃ := by rw [mul_one, ← h4a_eq]; ring
    -- Term 3: `(R₀ x - S₀ x) / (2 u₀ x ^ a)`
    have hterm3 : japaneseBracket x ^ β *
        (u (t, x) ^ a * |(R₀ x - S₀ x) / (2 * u₀ x ^ a)|) ≤ (2 : ℝ) ^ a * A₃ := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hu₀_pos a))]
      have hRS0_diff : |R₀ x - S₀ x| ≤ (A₃ / 4) * japaneseBracket x ^ (-β) := by
        rw [← mul_le_mul_iff_left₀ (japaneseBracket_rpow_pos x β)]
        have hrhs0 : A₃ / 4 * japaneseBracket x ^ (-β) * japaneseBracket x ^ β = A₃ / 4 := by
          rw [mul_assoc, hjb_cancel, mul_one]
        rw [hrhs0, mul_comm]
        calc japaneseBracket x ^ β * |R₀ x - S₀ x|
            ≤ japaneseBracket x ^ β * (|R₀ x| + |S₀ x|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (japaneseBracket_rpow_nonneg x β)
          _ = japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| := by ring
          _ ≤ A₃ / 4 := hRS₀_bnd x
      calc japaneseBracket x ^ β *
              (u (t, x) ^ a * (|R₀ x - S₀ x| / (2 * u₀ x ^ a)))
          ≤ japaneseBracket x ^ β *
              (((2 : ℝ) ^ a * u₀ x ^ a) * (((A₃ / 4) * japaneseBracket x ^ (-β)) /
                (2 * u₀ x ^ a))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hua_le_2
                (div_le_div_of_nonneg_right hRS0_diff
                  (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hu₀_pos a).le))
                (div_nonneg (abs_nonneg _)
                  (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hu₀_pos a).le))
                (mul_nonneg h2a_nn (Real.rpow_pos_of_pos hu₀_pos a).le))
              (japaneseBracket_rpow_nonneg x β)
        _ = ((2 : ℝ) ^ a * (A₃ / 8)) * (u₀ x ^ a / u₀ x ^ a) *
              (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) := by ring
        _ = (2 : ℝ) ^ a * (A₃ / 8) := by
            rw [hjb_cancel, div_self (Real.rpow_pos_of_pos hu₀_pos a).ne', mul_one, mul_one]
        _ ≤ (2 : ℝ) ^ a * A₃ := by nlinarith
    -- Term 4: IBP remainder integral
    have hjb_exp_ibp : japaneseBracket x ^ β *
        (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) ≤ 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), ← Real.rpow_add (japaneseBracket_pos x)]
      have heq : β + (α + -2 * β) = -(β - α) := by ring
      rw [heq]; exact japaneseBracket_rpow_neg_le_one x (sub_nonneg.mpr hαβ)
    have hterm4 : japaneseBracket x ^ β * (u (t, x) ^ a *
        |∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))|) ≤
        (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))‖ ≤
            (2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
              (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
        have hvp := hv_pos_all s hs_mem
        have hRS_diff : |R (s, x) - S (s, x)| ≤ 2 * A₃ * japaneseBracket x ^ (-β) :=
          (abs_sub _ _).trans (by linarith [hR_prop.2.2.1 s hs_mem x, hS_prop.2.2.1 s hs_mem x])
        have hinv_v : 1 / v (s, x) ≤ japaneseBracket x ^ α / A₀ := by
          have hdiv := div_le_div_of_nonneg_left zero_le_one
            (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hv_prop.2.2.1 s hs_mem x).1
          refine hdiv.trans_eq ?_
          rw [Real.rpow_neg (japaneseBracket_pos x).le]
          field_simp [hA₀.ne', (japaneseBracket_pos x).ne']
        have h1_div_va : 1 / v (s, x) ^ a ≤ (2 : ℝ) ^ a * (u₀ x ^ a)⁻¹ := by
          have h1 := hu0_div_va s hs_mem
          rw [div_eq_mul_inv] at h1
          have hpos_u0a : 0 < u₀ x ^ a := Real.rpow_pos_of_pos hu₀_pos a
          calc 1 / v (s, x) ^ a = (u₀ x ^ a)⁻¹ * (u₀ x ^ a * (v (s, x) ^ a)⁻¹) := by
                field_simp [hpos_u0a.ne', (Real.rpow_pos_of_pos hvp a).ne']
            _ ≤ (u₀ x ^ a)⁻¹ * (2 : ℝ) ^ a := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 : ℝ) ^ a * (u₀ x ^ a)⁻¹ := by ring
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hvp (a + 1)))]
        have hrew : a * |R (s, x) - S (s, x)| * |timeDeriv T v (s, x)| /
              (2 * v (s, x) ^ (a + 1)) =
            (a / 2) * (1 / v (s, x) ^ a) * (1 / v (s, x)) *
              |R (s, x) - S (s, x)| * |timeDeriv T v (s, x)| := by
          rw [Real.rpow_add hvp, Real.rpow_one]; ring
        rw [hrew]
        have hc1_nn : 0 ≤ (a / 2) * ((2 : ℝ) ^ a * (u₀ x ^ a)⁻¹) :=
          mul_nonneg (div_nonneg ha zero_le_two)
            (mul_nonneg h2a_nn (inv_nonneg.mpr (Real.rpow_pos_of_pos hu₀_pos a).le))
        have hc2_nn : 0 ≤ (a / 2) * ((2 : ℝ) ^ a * (u₀ x ^ a)⁻¹) *
            (japaneseBracket x ^ α / A₀) :=
          mul_nonneg hc1_nn (div_nonneg (japaneseBracket_rpow_nonneg x α) hA₀.le)
        have hc3_nn : 0 ≤ (a / 2) * ((2 : ℝ) ^ a * (u₀ x ^ a)⁻¹) *
            (japaneseBracket x ^ α / A₀) * (2 * A₃ * japaneseBracket x ^ (-β)) :=
          mul_nonneg hc2_nn
            (mul_nonneg (mul_nonneg zero_le_two hA₃.le) (japaneseBracket_rpow_nonneg x (-β)))
        calc (a / 2) * (1 / v (s, x) ^ a) * (1 / v (s, x)) *
                |R (s, x) - S (s, x)| * |timeDeriv T v (s, x)|
            ≤ (a / 2) * ((2 : ℝ) ^ a * (u₀ x ^ a)⁻¹) * (japaneseBracket x ^ α / A₀) *
                (2 * A₃ * japaneseBracket x ^ (-β)) * (A₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_left h1_div_va (div_nonneg ha zero_le_two))
                    hinv_v (one_div_nonneg.mpr hvp.le) hc1_nn)
                  hRS_diff (abs_nonneg _) hc2_nn)
                (hv_prop.2.2.2.2 s hs_mem x) (abs_nonneg _) hc3_nn
          _ = (2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
                (japaneseBracket x ^ α *
                  (japaneseBracket x ^ (-β) * japaneseBracket x ^ (-β))) := by ring
          _ = (2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
                (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) := by
              rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 3; ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ β * (u (t, x) ^ a *
              |∫ s in (0 : ℝ)..t,
                a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))|)
          ≤ japaneseBracket x ^ β * (((2 : ℝ) ^ a * u₀ x ^ a) *
              ((2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
                (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) * t)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hua_le_2 hint (abs_nonneg _)
                (mul_nonneg h2a_nn (Real.rpow_pos_of_pos hu₀_pos a).le))
              (japaneseBracket_rpow_nonneg x β)
        _ = ((2 : ℝ) ^ a * (2 : ℝ) ^ a) * (a * A₃ ^ 2 / A₀) *
              (u₀ x ^ a * (u₀ x ^ a)⁻¹) *
              (japaneseBracket x ^ β * (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β))) *
              t := by ring
        _ ≤ (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * 1 * 1 * 1 := by
            rw [h4a_eq, mul_inv_cancel₀ (Real.rpow_pos_of_pos hu₀_pos a).ne']
            gcongr
            · exact ht.1
            · exact ht.2.trans hT_le_one
        _ = (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) := by ring
    -- Term 5: `(N₂ - N₁) / (2 v^a)` integral
    have hterm5 : japaneseBracket x ^ β * (u (t, x) ^ a *
        |∫ s in (0 : ℝ)..t,
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)|) ≤
        (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖(nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)‖ ≤
            (2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
              (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
        have hvp := hv_pos_all s hs_mem
        have hinv_v : 1 / v (s, x) ≤ japaneseBracket x ^ α / A₀ := by
          have hdiv := div_le_div_of_nonneg_left zero_le_one
            (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hv_prop.2.2.1 s hs_mem x).1
          refine hdiv.trans_eq ?_
          rw [Real.rpow_neg (japaneseBracket_pos x).le]
          field_simp [hA₀.ne', (japaneseBracket_pos x).ne']
        have h1_div_va : 1 / v (s, x) ^ a ≤ (2 : ℝ) ^ a * (u₀ x ^ a)⁻¹ := by
          have h1 := hu0_div_va s hs_mem
          rw [div_eq_mul_inv] at h1
          have hpos_u0a : 0 < u₀ x ^ a := Real.rpow_pos_of_pos hu₀_pos a
          calc 1 / v (s, x) ^ a = (u₀ x ^ a)⁻¹ * (u₀ x ^ a * (v (s, x) ^ a)⁻¹) := by
                field_simp [hpos_u0a.ne', (Real.rpow_pos_of_pos hvp a).ne']
            _ ≤ (u₀ x ^ a)⁻¹ * (2 : ℝ) ^ a := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 : ℝ) ^ a * (u₀ x ^ a)⁻¹ := by ring
        have hNdiff : |nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))| ≤
            (a / 2) * (1 / v (s, x)) * (2 * A₃ ^ 2 * japaneseBracket x ^ (-2 * β)) := by
          rw [nonlinN2_def, nonlinN1_def]
          have hrew : a / (2 * v (s, x)) * (Sbar (s, x) ^ 2 - Rbar (s, x) * Sbar (s, x)) -
              a / (2 * v (s, x)) * (Rbar (s, x) ^ 2 - Rbar (s, x) * Sbar (s, x)) =
              (a / 2) * (1 / v (s, x)) * (Sbar (s, x) ^ 2 - Rbar (s, x) ^ 2) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg ha zero_le_two),
            abs_of_pos (one_div_pos.mpr hvp)]
          have hsq : |Sbar (s, x) ^ 2 - Rbar (s, x) ^ 2| ≤
              2 * A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
            calc |Sbar (s, x) ^ 2 - Rbar (s, x) ^ 2|
                ≤ |Sbar (s, x)| ^ 2 + |Rbar (s, x)| ^ 2 := by
                  rw [← abs_pow, ← abs_pow]; exact abs_sub _ _
              _ ≤ (A₃ * japaneseBracket x ^ (-β)) ^ 2 + (A₃ * japaneseBracket x ^ (-β)) ^ 2 :=
                  add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hSbar_prop.2.2.1 s hs_mem x) 2)
                    (pow_le_pow_left₀ (abs_nonneg _) (hRbar_prop.2.2.1 s hs_mem x) 2)
              _ = 2 * A₃ ^ 2 * (japaneseBracket x ^ (-β) * japaneseBracket x ^ (-β)) := by ring
              _ = 2 * A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
                  rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 2; ring
          gcongr
        rw [Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hvp a))]
        have hrew : |nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
              nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))| / (2 * v (s, x) ^ a) =
            (1 / 2) * (1 / v (s, x) ^ a) *
              |nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))| := by ring
        rw [hrew]
        have hle : (1 / 2 : ℝ) * (2 : ℝ) ^ a * (a / 2) * 2 ≤ (2 : ℝ) ^ a * a := by
          calc (1 / 2 : ℝ) * (2 : ℝ) ^ a * (a / 2) * 2
              = (1 / 2 : ℝ) * ((2 : ℝ) ^ a * a) := by ring
            _ ≤ 1 * ((2 : ℝ) ^ a * a) :=
                mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg h2a_nn ha)
            _ = (2 : ℝ) ^ a * a := one_mul _
        have hfac_nn : 0 ≤ (u₀ x ^ a)⁻¹ * (A₃ ^ 2 / A₀) *
            (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) :=
          mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hu₀_pos a).le)
              (div_nonneg (sq_nonneg A₃) hA₀.le))
            (mul_nonneg (japaneseBracket_rpow_nonneg x α) (japaneseBracket_rpow_nonneg x (-2 * β)))
        have hrhs_nn : 0 ≤ (a / 2) * (japaneseBracket x ^ α / A₀) *
            (2 * A₃ ^ 2 * japaneseBracket x ^ (-2 * β)) :=
          mul_nonneg
            (mul_nonneg (div_nonneg ha zero_le_two)
              (div_nonneg (japaneseBracket_rpow_nonneg x α) hA₀.le))
            (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg A₃))
              (japaneseBracket_rpow_nonneg x (-2 * β)))
        calc (1 / 2) * (1 / v (s, x) ^ a) *
                |nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                  nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))|
            ≤ (1 / 2) * ((2 : ℝ) ^ a * (u₀ x ^ a)⁻¹) *
                ((a / 2) * (japaneseBracket x ^ α / A₀) *
                  (2 * A₃ ^ 2 * japaneseBracket x ^ (-2 * β))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1_div_va (by norm_num))
                (hNdiff.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_v (div_nonneg ha zero_le_two))
                  (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg A₃))
                    (japaneseBracket_rpow_nonneg x (-2 * β)))))
                (abs_nonneg _) (mul_nonneg (by norm_num)
                  (mul_nonneg h2a_nn (inv_nonneg.mpr (Real.rpow_pos_of_pos hu₀_pos a).le)))
          _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ a * (a / 2) * 2) *
                ((u₀ x ^ a)⁻¹ * (A₃ ^ 2 / A₀) *
                  (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β))) := by ring
          _ ≤ ((2 : ℝ) ^ a * a) * ((u₀ x ^ a)⁻¹ * (A₃ ^ 2 / A₀) *
                (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β))) :=
              mul_le_mul_of_nonneg_right hle hfac_nn
          _ = (2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
                (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ β * (u (t, x) ^ a *
              |∫ s in (0 : ℝ)..t,
                (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                  nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)|)
          ≤ japaneseBracket x ^ β * (((2 : ℝ) ^ a * u₀ x ^ a) *
              ((2 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * (u₀ x ^ a)⁻¹ *
                (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) * t)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hua_le_2 hint (abs_nonneg _)
                (mul_nonneg h2a_nn (Real.rpow_pos_of_pos hu₀_pos a).le))
              (japaneseBracket_rpow_nonneg x β)
        _ = ((2 : ℝ) ^ a * (2 : ℝ) ^ a) * (a * A₃ ^ 2 / A₀) *
              (u₀ x ^ a * (u₀ x ^ a)⁻¹) *
              (japaneseBracket x ^ β * (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β))) *
              t := by ring
        _ ≤ (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) * 1 * 1 * 1 := by
            rw [h4a_eq, mul_inv_cancel₀ (Real.rpow_pos_of_pos hu₀_pos a).ne']
            gcongr
            · exact ht.1
            · exact ht.2.trans hT_le_one
        _ = (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) := by ring
    have habs_all : |deriv u₀ x + ((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) -
        (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
        (∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))) +
        ∫ s in (0 : ℝ)..t,
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))| ≤
        |deriv u₀ x| + |(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)| +
        |(R₀ x - S₀ x) / (2 * u₀ x ^ a)| +
        |∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))| +
        |∫ s in (0 : ℝ)..t,
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)| := by
      have h1 := abs_add_le (deriv u₀ x)
        ((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) - (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
          (∫ s in (0 : ℝ)..t,
            a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))) +
          ∫ s in (0 : ℝ)..t,
            (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
              nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
      have h2 := abs_add_le ((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) -
        (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
        ∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1)))
        (∫ s in (0 : ℝ)..t,
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
      have h3 := abs_add_le ((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) -
        (R₀ x - S₀ x) / (2 * u₀ x ^ a))
        (∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1)))
      have h4 := abs_sub ((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a))
        ((R₀ x - S₀ x) / (2 * u₀ x ^ a))
      calc |deriv u₀ x + ((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) -
              (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
              (∫ s in (0 : ℝ)..t,
                a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))) +
              ∫ s in (0 : ℝ)..t,
                (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                  nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))|
          ≤ |deriv u₀ x| +
              |((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) - (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
                (∫ s in (0 : ℝ)..t,
                  a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))) +
                ∫ s in (0 : ℝ)..t,
                  (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                    nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))| :=
            h1
        _ ≤ |deriv u₀ x| +
              (|((R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) - (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
                  ∫ s in (0 : ℝ)..t,
                    a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) /
                      (2 * v (s, x) ^ (a + 1)))| +
                |∫ s in (0 : ℝ)..t,
                  (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                    nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) /
                    (2 * v (s, x) ^ a)|) :=
            add_le_add_right h2 _
        _ ≤ |deriv u₀ x| +
              ((|(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a) - (R₀ x - S₀ x) / (2 * u₀ x ^ a)| +
                  |∫ s in (0 : ℝ)..t,
                    a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) /
                      (2 * v (s, x) ^ (a + 1))|) +
                |∫ s in (0 : ℝ)..t,
                  (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                    nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) /
                    (2 * v (s, x) ^ a)|) :=
            add_le_add_right (add_le_add_left h3 _) _
        _ ≤ |deriv u₀ x| +
              (((|(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)| +
                    |(R₀ x - S₀ x) / (2 * u₀ x ^ a)|) +
                  |∫ s in (0 : ℝ)..t,
                    a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) /
                      (2 * v (s, x) ^ (a + 1))|) +
                |∫ s in (0 : ℝ)..t,
                  (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                    nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) /
                    (2 * v (s, x) ^ a)|) :=
            add_le_add_right (add_le_add_left (add_le_add_left h4 _) _) _
        _ = |deriv u₀ x| + |(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)| +
              |(R₀ x - S₀ x) / (2 * u₀ x ^ a)| +
              |∫ s in (0 : ℝ)..t,
                a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))| +
              |∫ s in (0 : ℝ)..t,
                (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                  nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)| := by
            ring
    have hmul_sum : japaneseBracket x ^ β * (u (t, x) ^ a *
        (|deriv u₀ x| + |(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)| +
        |(R₀ x - S₀ x) / (2 * u₀ x ^ a)| +
        |∫ s in (0 : ℝ)..t,
          a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))| +
        |∫ s in (0 : ℝ)..t,
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)|)) ≤ A₂ := by
      have hdist : japaneseBracket x ^ β * (u (t, x) ^ a *
          (|deriv u₀ x| + |(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)| +
          |(R₀ x - S₀ x) / (2 * u₀ x ^ a)| +
          |∫ s in (0 : ℝ)..t,
            a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))| +
          |∫ s in (0 : ℝ)..t,
            (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
              nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)|)) =
          japaneseBracket x ^ β * (u (t, x) ^ a * |deriv u₀ x|) +
          japaneseBracket x ^ β * (u (t, x) ^ a * |(R (t, x) - S (t, x)) / (2 * v (t, x) ^ a)|) +
          japaneseBracket x ^ β * (u (t, x) ^ a * |(R₀ x - S₀ x) / (2 * u₀ x ^ a)|) +
          japaneseBracket x ^ β * (u (t, x) ^ a *
            |∫ s in (0 : ℝ)..t,
              a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))|) +
          japaneseBracket x ^ β * (u (t, x) ^ a *
            |∫ s in (0 : ℝ)..t,
              (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
                nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) /
                (2 * v (s, x) ^ a)|) := by ring
      have hA2_eq : (2 : ℝ) ^ a * B₁ + (4 : ℝ) ^ a * A₃ + (2 : ℝ) ^ a * A₃ +
          (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) + (4 : ℝ) ^ a * (a * A₃ ^ 2 / A₀) + 1 = A₂ := by
        dsimp [A₂]; rw [chosenA2_def]; ring
      rw [hdist, ← hA2_eq]
      exact le_add_of_le_of_nonneg
        (add_le_add (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hterm5)
        zero_le_one
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_all
      (Real.rpow_pos_of_pos hu_pos a).le) (japaneseBracket_rpow_nonneg x β)).trans hmul_sum
  have hu_inX : InSetX T a α β A₀ A₁ A₂ A₃ u₀ u :=
    (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mpr
      ⟨hu_cd, fun x ↦ (hinit x).2.2, hu_bnd, hu_grad, hut_bnd⟩
  refine ⟨hu_inX, hR_inY, hS_inY, fun ht₁ ht₂ x₁ x₂ ↦ ?_, fun ht₁ ht₂ x₁ x₂ ↦ ?_⟩
  · have hR_lip := lipschitz_of_partials_slab hT_pos hA₅_pos.le hA₄.le hR_cd
      (fun t ht x ↦ (hR_prop.2.2.2.2 t ht x).trans
        (mul_le_of_le_one_right hA₅_pos.le (japaneseBracket_rpow_neg_le_one x hγ_nn)))
      (fun t ht x ↦ (hR_prop.2.2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₄.le (japaneseBracket_rpow_neg_le_one x hγ_nn)))
      ht₁ ht₂ x₁ x₂
    have hS_lip := lipschitz_of_partials_slab hT_pos hA₅_pos.le hA₄.le hS_cd
      (fun t ht x ↦ (hS_prop.2.2.2.2 t ht x).trans
        (mul_le_of_le_one_right hA₅_pos.le (japaneseBracket_rpow_neg_le_one x hγ_nn)))
      (fun t ht x ↦ (hS_prop.2.2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₄.le (japaneseBracket_rpow_neg_le_one x hγ_nn)))
      ht₁ ht₂ x₁ x₂
    linarith
  · have hu_sp_le : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |spaceDeriv u (t, x)| ≤ A₂ / A₀ ^ a := by
      intro t ht x
      calc |spaceDeriv u (t, x)| ≤ (A₂ / A₀ ^ a) * japaneseBracket x ^ (a * α - β) :=
            hu_inX.abs_spaceDeriv_le ha hA₀ ht x
        _ ≤ (A₂ / A₀ ^ a) * 1 := by
            gcongr
            have heq : a * α - β = -(β - a * α) := by ring
            rw [heq]; exact japaneseBracket_rpow_neg_le_one x (sub_nonneg.mpr haαβ)
        _ = A₂ / A₀ ^ a := by ring
    exact lipschitz_of_partials_slab hT_pos hA₃.le (by positivity) hu_cd
      (fun t ht x ↦ (hut_bnd t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn)))
      hu_sp_le ht₁ ht₂ x₁ x₂

end SelfMapping

end Papers.arxiv_2203_08100
