module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A short note on the
   appearance of the simplest antilinear ODE in several physical contexts", arXiv:2203.07277
   (v1), https://arxiv.org/abs/2203.07277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07277.GeneralSystems
public import Papers.arxiv_2203_07277.HomogeneousTransform

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonhomogeneous Transformation from Antidiagonal Systems to Antilinear ODEs

Formalizes Section 2.2 (`subsec:transform_inhom`, `eq:f_U0_cond`--`eq:Z2_pbm`) of Dmitry Ponomarev,
"A short note on the appearance of the simplest antilinear ODE in several physical contexts"
(`arXiv:2203.07277v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_07277.Sfh`, `Papers.arxiv_2203_07277.Cfh`: alternating conjugate iterated
  series (`eq:Sfh_def`, `eq:Cfh_def`).
* `Papers.arxiv_2203_07277.inhomH1`, `Papers.arxiv_2203_07277.inhomH2`,
  `Papers.arxiv_2203_07277.inhomSolVec`, `Papers.arxiv_2203_07277.picardAntidiagInhom`:
  forcing primitives (`eq:h1h2_def`), Picard convergence, and integral/ODE solution
  (`eq:U_int_form_inhom`).
* `Papers.arxiv_2203_07277.hasDerivAt_Cfh`, `Papers.arxiv_2203_07277.hasDerivAt_Sfh`:
  intertwining relations (`eq:Cfh_Sfh_coupl`, `eq:Cfh_Sfh_coupl_simpl`).
* `Papers.arxiv_2203_07277.ZPlusInhom`, `Papers.arxiv_2203_07277.ZMinusInhom`,
  `Papers.arxiv_2203_07277.inhom_antidiag_from_ZPlus_ZMinus`: decoupling under `eq:f_U0_cond`
  (`eq:Z1_pbm`--`eq:Z2_pbm`) and converse reconstruction.

## Source correspondence

* Section 2.2 (`subsec:transform_inhom`, equations `eq:f_U0_cond`--`eq:Z2_pbm`) in
  `main.tex` (`arXiv:2203.07277v1`).

## Formalization Notes

None in Section 2.2.
-/

public section

namespace Papers.arxiv_2203_07277

open Complex Matrix MeasureTheory Set intervalIntegral
open scoped Topology

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private theorem conj_comp_conj (f : ℝ → ℂ) : starRingEnd ℂ ∘ (starRingEnd ℂ ∘ f) = f :=
  funext fun _ ↦ Complex.conj_conj _
private theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 x₀) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((by rwa [uIcc_of_le hx₀] : ContinuousOn g (uIcc 0 x₀)).intervalIntegrable (μ := volume))
    left_mem_uIcc
  rwa [uIcc_of_le hx₀] at hc
private theorem intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E]
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀))
    {x : ℝ} (hx : x ∈ Icc 0 x₀) : IntervalIntegrable g volume 0 x :=
  (hg.mono (uIcc_subset_Icc ⟨le_rfl, hx₀⟩ hx)).intervalIntegrable
private theorem tsum_mul_left_complex (c : ℂ) (a : ℕ → ℂ) :
    (∑' k : ℕ, c * a k) = c * ∑' k : ℕ, a k := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases ha : Summable a
    · exact ha.tsum_mul_left c
    · have hca : ¬ Summable (fun k ↦ c * a k) := fun h ↦
        ha ((h.mul_left c⁻¹).congr fun k ↦ by simp [hc])
      simp [tsum_eq_zero_of_not_summable ha, tsum_eq_zero_of_not_summable hca]
private theorem iterConjIntegral_congr_h {x₀ : ℝ} {f h₁ h₂ : ℝ → ℂ}
    (hh : ∀ t ∈ Icc 0 x₀, h₁ t = h₂ t) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    iterConjIntegral f h₁ n x = iterConjIntegral f h₂ n x := by
  induction n generalizing f x with
  | zero => simp [hh x hx]
  | succ n ih =>
    rw [iterConjIntegral_succ, iterConjIntegral_succ]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hx.1] at hτ; rw [ih ⟨hτ.1, hτ.2.trans hx.2⟩]

/-! ### Alternating series `S_{f,h}`, `C_{f,h}` and forcing primitives `h₁, h₂` -/

/-- Odd-order alternating conjugate series `S_{f,h}(x)` (`eq:Sfh_def`). -/
noncomputable def Sfh (f h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, iterConjIntegral f h (2 * k + 1) x
/-- Definitional equation for `Sfh`. -/
theorem Sfh_def (f h : ℝ → ℂ) (x : ℝ) :
    Sfh f h x = ∑' k : ℕ, iterConjIntegral f h (2 * k + 1) x := by rfl
/-- Even-order alternating conjugate series `C_{f,h}(x)` (`eq:Cfh_def`). -/
noncomputable def Cfh (f h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, iterConjIntegral f h (2 * k) x
/-- Definitional equation for `Cfh`. -/
theorem Cfh_def (f h : ℝ → ℂ) (x : ℝ) :
    Cfh f h x = ∑' k : ℕ, iterConjIntegral f h (2 * k) x := by rfl
/-- When `h = 1`, `Sfh f 1` reduces to the homogeneous series `Sf f`. -/
theorem Sfh_eq_Sf (f : ℝ → ℂ) (x : ℝ) : Sfh f (fun _ ↦ 1) x = Sf f x := by rw [Sfh_def, Sf_def]
/-- When `h = 1`, `Cfh f 1` reduces to the homogeneous series `Cf f`. -/
theorem Cfh_eq_Cf (f : ℝ → ℂ) (x : ℝ) : Cfh f (fun _ ↦ 1) x = Cf f x := by rw [Cfh_def, Cf_def]
/-- Initial value `S_{f,h}(0) = 0`. -/
@[simp] theorem Sfh_at_zero (f h : ℝ → ℂ) : Sfh f h 0 = 0 := by simp [Sfh_def]
/-- Initial value `C_{f,h}(0) = h(0)`. -/
@[simp] theorem Cfh_at_zero (f h : ℝ → ℂ) : Cfh f h 0 = h 0 := by
  rw [Cfh_def, tsum_eq_single 0 fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.mul_succ]; exact iterConjIntegral_at_zero_succ f h (2 * m + 1)]
  simp
/-- Conjugation identity `conj (S_{f,h}(x)) = S_{conj ∘ f, conj ∘ h}(x)`. -/
theorem Sfh_conj (f h : ℝ → ℂ) (x : ℝ) :
    starRingEnd ℂ (Sfh f h x) = Sfh (starRingEnd ℂ ∘ f) (starRingEnd ℂ ∘ h) x := by
  rw [Sfh_def, Sfh_def]; change star (∑' k : ℕ, _) = _; rw [tsum_star]
  exact tsum_congr fun k ↦ by
    simpa [Function.comp_def] using conj_iterConjIntegral f h (2 * k + 1) x
/-- Conjugation identity `conj (C_{f,h}(x)) = C_{conj ∘ f, conj ∘ h}(x)`. -/
theorem Cfh_conj (f h : ℝ → ℂ) (x : ℝ) :
    starRingEnd ℂ (Cfh f h x) = Cfh (starRingEnd ℂ ∘ f) (starRingEnd ℂ ∘ h) x := by
  rw [Cfh_def, Cfh_def]; change star (∑' k : ℕ, _) = _; rw [tsum_star]
  exact tsum_congr fun k ↦ by
    simpa [Function.comp_def] using conj_iterConjIntegral f h (2 * k) x
/-- Conjugation symmetry `S_{conj ∘ f, h}(x) = conj (S_{f, conj ∘ h}(x))` (`main.tex:353`). -/
theorem Sfh_conj_f (f h : ℝ → ℂ) (x : ℝ) :
    Sfh (starRingEnd ℂ ∘ f) h x = starRingEnd ℂ (Sfh f (starRingEnd ℂ ∘ h) x) := by
  rw [Sfh_conj, conj_comp_conj]
/-- Conjugation symmetry `C_{conj ∘ f, h}(x) = conj (C_{f, conj ∘ h}(x))` (`main.tex:354`). -/
theorem Cfh_conj_f (f h : ℝ → ℂ) (x : ℝ) :
    Cfh (starRingEnd ℂ ∘ f) h x = starRingEnd ℂ (Cfh f (starRingEnd ℂ ∘ h) x) := by
  rw [Cfh_conj, conj_comp_conj]
/-- Linearity of `Sfh` under constant scalar multiplication of `h`. -/
theorem Sfh_const_mul (f h : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    Sfh f (fun t ↦ c * h t) x = c * Sfh f h x := by
  rw [Sfh_def, Sfh_def]; simp_rw [iterConjIntegral_const_mul]; exact tsum_mul_left_complex c _
/-- Linearity of `Cfh` under constant scalar multiplication of `h`. -/
theorem Cfh_const_mul (f h : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    Cfh f (fun t ↦ c * h t) x = c * Cfh f h x := by
  rw [Cfh_def, Cfh_def]; simp_rw [iterConjIntegral_const_mul]; exact tsum_mul_left_complex c _
private theorem Sfh_congr_h {x₀ : ℝ} {f h₁ h₂ : ℝ → ℂ}
    (hh : ∀ t ∈ Icc 0 x₀, h₁ t = h₂ t) {x : ℝ} (hx : x ∈ Icc 0 x₀) : Sfh f h₁ x = Sfh f h₂ x := by
  rw [Sfh_def, Sfh_def]; exact tsum_congr fun k ↦ iterConjIntegral_congr_h hh (2 * k + 1) hx
private theorem Cfh_congr_h {x₀ : ℝ} {f h₁ h₂ : ℝ → ℂ}
    (hh : ∀ t ∈ Icc 0 x₀, h₁ t = h₂ t) {x : ℝ} (hx : x ∈ Icc 0 x₀) : Cfh f h₁ x = Cfh f h₂ x := by
  rw [Cfh_def, Cfh_def]; exact tsum_congr fun k ↦ iterConjIntegral_congr_h hh (2 * k) hx
/-- Continuity of `Sfh f h` on `[0, x₀]`. -/
theorem continuousOn_Sfh {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀)) :
    ContinuousOn (Sfh f h) (Icc 0 x₀) := continuousOn_tsum_iterConjIntegral_odd hf hh
/-- Continuity of `Cfh f h` on `[0, x₀]`. -/
theorem continuousOn_Cfh {x₀ : ℝ} {f h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh : ContinuousOn h (Icc 0 x₀)) :
    ContinuousOn (Cfh f h) (Icc 0 x₀) := continuousOn_tsum_iterConjIntegral_even hf hh

/-- First inhomogeneous forcing primitive `h₁(x) := u₁₀ + ∫₀ˣ g₁(τ) dτ` (`eq:h1h2_def`). -/
noncomputable def inhomH1 (g₁ : ℝ → ℂ) (u₁₀ : ℂ) (x : ℝ) : ℂ := u₁₀ + ∫ τ in (0 : ℝ)..x, g₁ τ
/-- Definitional equation for `inhomH1`. -/
theorem inhomH1_def (g₁ : ℝ → ℂ) (u₁₀ : ℂ) (x : ℝ) :
    inhomH1 g₁ u₁₀ x = u₁₀ + ∫ τ in (0 : ℝ)..x, g₁ τ := by rfl
/-- Second inhomogeneous forcing primitive `h₂(x) := u₂₀ + ∫₀ˣ g₂(τ) dτ` (`eq:h1h2_def`). -/
noncomputable def inhomH2 (g₂ : ℝ → ℂ) (u₂₀ : ℂ) (x : ℝ) : ℂ := u₂₀ + ∫ τ in (0 : ℝ)..x, g₂ τ
/-- Definitional equation for `inhomH2`. -/
theorem inhomH2_def (g₂ : ℝ → ℂ) (u₂₀ : ℂ) (x : ℝ) :
    inhomH2 g₂ u₂₀ x = u₂₀ + ∫ τ in (0 : ℝ)..x, g₂ τ := by rfl
/-- Initial value `inhomH1 g₁ u₁₀ 0 = u₁₀`. -/
@[simp] theorem inhomH1_zero (g₁ : ℝ → ℂ) (u₁₀ : ℂ) : inhomH1 g₁ u₁₀ 0 = u₁₀ := by
  simp [inhomH1_def]
/-- Initial value `inhomH2 g₂ u₂₀ 0 = u₂₀`. -/
@[simp] theorem inhomH2_zero (g₂ : ℝ → ℂ) (u₂₀ : ℂ) : inhomH2 g₂ u₂₀ 0 = u₂₀ := by
  simp [inhomH2_def]
/-- Continuity of `inhomH1 g₁ u₁₀` on `[0, x₀]`. -/
theorem continuousOn_inhomH1 {x₀ : ℝ} {g₁ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (u₁₀ : ℂ) : ContinuousOn (inhomH1 g₁ u₁₀) (Icc 0 x₀) := by
  by_cases hx₀ : 0 ≤ x₀
  · exact continuousOn_const.add (continuousOn_primitive_Icc hx₀ hg₁)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hx₀)]
/-- Continuity of `inhomH2 g₂ u₂₀` on `[0, x₀]`. -/
theorem continuousOn_inhomH2 {x₀ : ℝ} {g₂ : ℝ → ℂ} (hg₂ : ContinuousOn g₂ (Icc 0 x₀))
    (u₂₀ : ℂ) : ContinuousOn (inhomH2 g₂ u₂₀) (Icc 0 x₀) := by
  by_cases hx₀ : 0 ≤ x₀
  · exact continuousOn_const.add (continuousOn_primitive_Icc hx₀ hg₂)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hx₀)]
/-- Derivative `(inhomH1 g₁ u₁₀)'(x) = g₁(x)` on `(0, x₀)`. -/
theorem hasDerivAt_inhomH1 {x₀ : ℝ} {g₁ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (u₁₀ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) : HasDerivAt (inhomH1 g₁ u₁₀) (g₁ x) x :=
  (hasDerivAt_integral_Ioo hg₁ hx).const_add u₁₀
/-- Derivative `(inhomH2 g₂ u₂₀)'(x) = g₂(x)` on `(0, x₀)`. -/
theorem hasDerivAt_inhomH2 {x₀ : ℝ} {g₂ : ℝ → ℂ} (hg₂ : ContinuousOn g₂ (Icc 0 x₀))
    (u₂₀ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) : HasDerivAt (inhomH2 g₂ u₂₀) (g₂ x) x :=
  (hasDerivAt_integral_Ioo hg₂ hx).const_add u₂₀

/-- Series solution vector `[S_{f, h₂} + C_{f, h₁}, S_{conj ∘ f, h₁} + C_{conj ∘ f, h₂}]`
(`main.tex:334-337`). -/
noncomputable def inhomSolVec (f h₁ h₂ : ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![Sfh f h₂ x + Cfh f h₁ x, Sfh (starRingEnd ℂ ∘ f) h₁ x + Cfh (starRingEnd ℂ ∘ f) h₂ x]
/-- Definitional equation for `inhomSolVec`. -/
theorem inhomSolVec_def (f h₁ h₂ : ℝ → ℂ) (x : ℝ) : inhomSolVec f h₁ h₂ x =
    ![Sfh f h₂ x + Cfh f h₁ x, Sfh (starRingEnd ℂ ∘ f) h₁ x + Cfh (starRingEnd ℂ ∘ f) h₂ x] := by
  rfl
/-- First coordinate of `inhomSolVec`. -/
@[simp] theorem inhomSolVec_apply_0 (f h₁ h₂ : ℝ → ℂ) (x : ℝ) :
    inhomSolVec f h₁ h₂ x 0 = Sfh f h₂ x + Cfh f h₁ x := by rfl
/-- Second coordinate of `inhomSolVec`. -/
@[simp] theorem inhomSolVec_apply_1 (f h₁ h₂ : ℝ → ℂ) (x : ℝ) :
    inhomSolVec f h₁ h₂ x 1 =
      Sfh (starRingEnd ℂ ∘ f) h₁ x + Cfh (starRingEnd ℂ ∘ f) h₂ x := by rfl
/-- Initial value `inhomSolVec f h₁ h₂ 0 = ![h₁ 0, h₂ 0]`. -/
@[simp] theorem inhomSolVec_zero (f h₁ h₂ : ℝ → ℂ) :
    inhomSolVec f h₁ h₂ 0 = ![h₁ 0, h₂ 0] := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp
/-- Continuity of `inhomSolVec f h₁ h₂` on `[0, x₀]`. -/
theorem continuousOn_inhomSolVec {x₀ : ℝ} {f h₁ h₂ : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hh₁ : ContinuousOn h₁ (Icc 0 x₀))
    (hh₂ : ContinuousOn h₂ (Icc 0 x₀)) : ContinuousOn (inhomSolVec f h₁ h₂) (Icc 0 x₀) := by
  have hcf := continuous_conj.comp_continuousOn hf
  rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [inhomSolVec_apply_0]; exact (continuousOn_Sfh hf hh₂).add (continuousOn_Cfh hf hh₁)
  · simp only [inhomSolVec_apply_1]
    exact (continuousOn_Sfh hcf hh₁).add (continuousOn_Cfh hcf hh₂)

/-! ### Picard iterations for the nonhomogeneous integral equation (`eq:U_int_form_inhom`) -/

/-- Picard iterates `U^{(N)}` for `U(x) = U₀ + ∫₀ˣ G(τ) dτ + ∫₀ˣ A(τ) U(τ) dτ`
(`eq:U_int_form_inhom`). -/
noncomputable def picardAntidiagInhom (f : ℝ → ℂ) (G : ℝ → Fin 2 → ℂ) (U₀ : Fin 2 → ℂ) :
    ℕ → ℝ → Fin 2 → ℂ
  | 0, x => U₀ + ∫ τ in (0 : ℝ)..x, G τ
  | N + 1, x => (U₀ + ∫ τ in (0 : ℝ)..x, G τ) +
      ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagInhom f G U₀ N τ
/-- Base case `picardAntidiagInhom f G U₀ 0 x = U₀ + ∫₀ˣ G(τ) dτ`. -/
@[simp] theorem picardAntidiagInhom_zero (f : ℝ → ℂ) (G : ℝ → Fin 2 → ℂ) (U₀ : Fin 2 → ℂ)
    (x : ℝ) : picardAntidiagInhom f G U₀ 0 x = U₀ + ∫ τ in (0 : ℝ)..x, G τ := by rfl
/-- Inductive step for `picardAntidiagInhom`. -/
theorem picardAntidiagInhom_succ (f : ℝ → ℂ) (G : ℝ → Fin 2 → ℂ) (U₀ : Fin 2 → ℂ)
    (N : ℕ) (x : ℝ) : picardAntidiagInhom f G U₀ (N + 1) x =
      (U₀ + ∫ τ in (0 : ℝ)..x, G τ) +
        ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagInhom f G U₀ N τ := by rfl

/-- Explicit `N`-th partial sums approximating `inhomSolVec f h₁ h₂ x`. -/
noncomputable def inhomPartialVec (f h₁ h₂ : ℝ → ℂ) (N : ℕ) (x : ℝ) : Fin 2 → ℂ :=
  ![(∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral f h₂ (2 * k + 1) x) +
      (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral f h₁ (2 * k) x),
    (∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral (starRingEnd ℂ ∘ f) h₁ (2 * k + 1) x) +
      (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral (starRingEnd ℂ ∘ f) h₂ (2 * k) x)]
/-- Definitional equation for `inhomPartialVec`. -/
theorem inhomPartialVec_def (f h₁ h₂ : ℝ → ℂ) (N : ℕ) (x : ℝ) : inhomPartialVec f h₁ h₂ N x =
    ![(∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral f h₂ (2 * k + 1) x) +
        (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral f h₁ (2 * k) x),
      (∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral (starRingEnd ℂ ∘ f) h₁ (2 * k + 1) x) +
        (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral (starRingEnd ℂ ∘ f) h₂ (2 * k) x)] := by
  rfl
/-- First coordinate of `inhomPartialVec`. -/
@[simp] theorem inhomPartialVec_apply_0 (f h₁ h₂ : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    inhomPartialVec f h₁ h₂ N x 0 =
      (∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral f h₂ (2 * k + 1) x) +
        (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral f h₁ (2 * k) x) := by rfl
/-- Second coordinate of `inhomPartialVec`. -/
@[simp] theorem inhomPartialVec_apply_1 (f h₁ h₂ : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    inhomPartialVec f h₁ h₂ N x 1 =
      (∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral (starRingEnd ℂ ∘ f) h₁ (2 * k + 1) x) +
        (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral (starRingEnd ℂ ∘ f) h₂ (2 * k) x) := by
  rfl

private theorem continuousOn_antidiagMatrix_mulVec {x₀ : ℝ} {f : ℝ → ℂ} {U : ℝ → Fin 2 → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hU : ContinuousOn U (Icc 0 x₀)) :
    ContinuousOn (fun τ ↦ antidiagMatrix f τ *ᵥ U τ) (Icc 0 x₀) := by
  rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [antidiagMatrix_mulVec_0]; exact hf.mul ((continuousOn_pi.mp hU) 1)
  · simp only [antidiagMatrix_mulVec_1]
    exact (continuous_conj.comp_continuousOn hf).mul ((continuousOn_pi.mp hU) 0)

private theorem continuousOn_picardAntidiagInhom {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {f : ℝ → ℂ}
    {G : ℝ → Fin 2 → ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hG : ContinuousOn G (Icc 0 x₀))
    (U₀ : Fin 2 → ℂ) (N : ℕ) : ContinuousOn (picardAntidiagInhom f G U₀ N) (Icc 0 x₀) := by
  induction N with
  | zero => exact continuousOn_const.add (continuousOn_primitive_Icc hx₀ hG)
  | succ N ih =>
    rw [show picardAntidiagInhom f G U₀ (N + 1) = fun x ↦ (U₀ + ∫ τ in (0 : ℝ)..x, G τ) +
        ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagInhom f G U₀ N τ from
      funext fun x ↦ picardAntidiagInhom_succ f G U₀ N x]
    exact (continuousOn_const.add (continuousOn_primitive_Icc hx₀ hG)).add
      (continuousOn_primitive_Icc hx₀ (continuousOn_antidiagMatrix_mulVec hf ih))

private theorem picardAntidiagInhom_step_sum {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g a b : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 x₀)) (ha : ContinuousOn a (Icc 0 x₀))
    (hb : ContinuousOn b (Icc 0 x₀)) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    a x + ∫ τ in (0 : ℝ)..x, g τ *
      ((∑ k ∈ Finset.range ((N + 1) / 2), iterConjIntegral (starRingEnd ℂ ∘ g) a (2 * k + 1) τ) +
       (∑ k ∈ Finset.range (N / 2 + 1), iterConjIntegral (starRingEnd ℂ ∘ g) b (2 * k) τ)) =
      (∑ k ∈ Finset.range ((N + 1 + 1) / 2), iterConjIntegral g b (2 * k + 1) x) +
      (∑ k ∈ Finset.range ((N + 1) / 2 + 1), iterConjIntegral g a (2 * k) x) := by
  have hint (h : ℝ → ℂ) (hh : ContinuousOn h (Icc 0 x₀)) (m : ℕ) : IntervalIntegrable
      (fun τ ↦ g τ * iterConjIntegral (starRingEnd ℂ ∘ g) h m τ) volume 0 x :=
    intervalIntegrable_Icc hx₀ (hg.mul (continuousOn_iterConjIntegral
      (continuous_conj.comp_continuousOn hg) hh m)) hx
  have hs (h : ℝ → ℂ) (hh : ContinuousOn h (Icc 0 x₀)) (s : Finset ℕ) (m : ℕ → ℕ) :
      IntervalIntegrable
        (fun τ ↦ ∑ k ∈ s, g τ * iterConjIntegral (starRingEnd ℂ ∘ g) h (m k) τ) volume 0 x := by
    rw [show (fun τ ↦ ∑ k ∈ s, g τ * iterConjIntegral (starRingEnd ℂ ∘ g) h (m k) τ) =
        ∑ k ∈ s, fun τ ↦ g τ * iterConjIntegral (starRingEnd ℂ ∘ g) h (m k) τ from
      by ext τ; simp [Finset.sum_apply]]
    exact IntervalIntegrable.sum s fun k _ ↦ hint h hh (m k)
  simp_rw [mul_add, Finset.mul_sum]
  rw [intervalIntegral.integral_add (hs a ha _ _) (hs b hb _ _),
    intervalIntegral.integral_finsetSum (fun k _ ↦ hint a ha (2 * k + 1)),
    intervalIntegral.integral_finsetSum (fun k _ ↦ hint b hb (2 * k))]
  simp only [← iterConjIntegral_succ]
  rw [show (N + 1 + 1) / 2 = N / 2 + 1 by omega, ← add_assoc, add_comm (a x + _)]
  congr 1; rw [Finset.sum_range_succ', mul_zero, iterConjIntegral_zero, add_comm]
  simp only [show ∀ k : ℕ, 2 * k + 1 + 1 = 2 * (k + 1) from fun k ↦ by omega]

/-- The `N`-th Picard iterate equals `inhomPartialVec` (`main.tex:333-343`). -/
theorem picardAntidiagInhom_eq_inhomPartialVec {x₀ : ℝ} {f : ℝ → ℂ} {G : ℝ → Fin 2 → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hG : ContinuousOn G (Icc 0 x₀))
    (U₀ : Fin 2 → ℂ) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    picardAntidiagInhom f G U₀ N x =
      inhomPartialVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0)) (inhomH2 (fun t ↦ G t 1) (U₀ 1)) N x := by
  have hx₀ : 0 ≤ x₀ := hx.1.trans hx.2
  have hcf := continuous_conj.comp_continuousOn hf
  have hh₁ := continuousOn_inhomH1 ((continuousOn_pi.mp hG) 0) (U₀ 0)
  have hh₂ := continuousOn_inhomH2 ((continuousOn_pi.mp hG) 1) (U₀ 1)
  have hGproj {t : ℝ} (ht : t ∈ Icc 0 x₀) (i : Fin 2) :
      (∫ τ in (0 : ℝ)..t, G τ) i = ∫ τ in (0 : ℝ)..t, G τ i :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℂ)
      i).intervalIntegral_comp_comm (intervalIntegrable_Icc hx₀ hG ht)).symm
  induction N generalizing x with
  | zero => ext i; rcases fin2_eq i with rfl | rfl <;> simp [hGproj hx, inhomH1_def, inhomH2_def]
  | succ N ih =>
    have hint : IntervalIntegrable
        (fun τ ↦ antidiagMatrix f τ *ᵥ picardAntidiagInhom f G U₀ N τ) volume 0 x :=
      intervalIntegrable_Icc hx₀
        (continuousOn_antidiagMatrix_mulVec hf (continuousOn_picardAntidiagInhom hx₀ hf hG U₀ N))
        hx
    have hproj (i : Fin 2) :
        (∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ picardAntidiagInhom f G U₀ N τ) i =
          ∫ τ in (0 : ℝ)..x, (antidiagMatrix f τ *ᵥ picardAntidiagInhom f G U₀ N τ) i :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℂ)
        i).intervalIntegral_comp_comm hint).symm
    ext i; rw [picardAntidiagInhom_succ, Pi.add_apply, Pi.add_apply, hGproj hx i, hproj i]
    rcases fin2_eq i with rfl | rfl
    · rw [inhomPartialVec_apply_0, ← picardAntidiagInhom_step_sum hx₀ hf hh₁ hh₂ N hx, inhomH1_def]
      congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [antidiagMatrix_mulVec_0, ih ((uIcc_subset_Icc ⟨le_rfl, hx₀⟩ hx) hτ),
          inhomPartialVec_apply_1]
    · rw [inhomPartialVec_apply_1, ← picardAntidiagInhom_step_sum hx₀ hcf hh₂ hh₁ N hx, inhomH2_def]
      congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [antidiagMatrix_mulVec_1, ih ((uIcc_subset_Icc ⟨le_rfl, hx₀⟩ hx) hτ),
          inhomPartialVec_apply_0, conj_comp_conj, Function.comp_apply]

/-- Convergence of `picardAntidiagInhom f G U₀ N x` to `inhomSolVec f h₁ h₂ x` (`main.tex:333`). -/
theorem tendsto_picardAntidiagInhom {x₀ : ℝ} {f : ℝ → ℂ} {G : ℝ → Fin 2 → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hG : ContinuousOn G (Icc 0 x₀))
    (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    Filter.Tendsto (fun N ↦ picardAntidiagInhom f G U₀ N x) Filter.atTop
      (𝓝 (inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0))
        (inhomH2 (fun t ↦ G t 1) (U₀ 1)) x)) := by
  have hcf := continuous_conj.comp_continuousOn hf
  have hh₁ := continuousOn_inhomH1 ((continuousOn_pi.mp hG) 0) (U₀ 0)
  have hh₂ := continuousOn_inhomH2 ((continuousOn_pi.mp hG) 1) (U₀ 1)
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ N / 2 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ (N + 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  rw [show (fun N ↦ picardAntidiagInhom f G U₀ N x) =
      fun N ↦ inhomPartialVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0))
        (inhomH2 (fun t ↦ G t 1) (U₀ 1)) N x from
      funext fun N ↦ picardAntidiagInhom_eq_inhomPartialVec hf hG U₀ N hx, tendsto_pi_nhds]
  intro i; rcases fin2_eq i with rfl | rfl
  · simp only [inhomPartialVec_apply_0, inhomSolVec_apply_0, Sfh_def, Cfh_def]
    exact ((summable_iterConjIntegral_odd hf hh₂ hx).hasSum.tendsto_sum_nat.comp ht2).add
      ((summable_iterConjIntegral_even hf hh₁ hx).hasSum.tendsto_sum_nat.comp ht1)
  · simp only [inhomPartialVec_apply_1, inhomSolVec_apply_1, Sfh_def, Cfh_def]
    exact ((summable_iterConjIntegral_odd hcf hh₁ hx).hasSum.tendsto_sum_nat.comp ht2).add
      ((summable_iterConjIntegral_even hcf hh₂ hx).hasSum.tendsto_sum_nat.comp ht1)

/-! ### General intertwining, ODE verification, and uniqueness (`eq:Cfh_Sfh_coupl`) -/

/-- Intertwining derivative `C_{f,h}'(x) = h'(x) + f(x) S_{conj ∘ f, h}(x)` (`eq:Cfh_Sfh_coupl`). -/
theorem hasDerivAt_Cfh {x₀ : ℝ} {f h : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hh : ContinuousOn h (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Ioo 0 x₀)
    {h' : ℂ} (hhd : HasDerivAt h h' x) :
    HasDerivAt (Cfh f h) (h' + f x * Sfh (starRingEnd ℂ ∘ f) h x) x := by
  have hd := hasDerivAt_tsum_iterConjIntegral_even hf hh hx hhd
  rw [show Cfh f h = _ from funext (Cfh_def f h), Sfh_def]; exact hd

/-- Intertwining derivative `S_{f,h}'(x) = f(x) C_{conj ∘ f, h}(x)` (`eq:Cfh_Sfh_coupl`). -/
theorem hasDerivAt_Sfh {x₀ : ℝ} {f h : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hh : ContinuousOn h (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (Sfh f h) (f x * Cfh (starRingEnd ℂ ∘ f) h x) x := by
  have hd := hasDerivAt_tsum_iterConjIntegral_odd hf hh hx
  rw [show Sfh f h = _ from funext (Sfh_def f h), Cfh_def]; exact hd

/-- `inhomSolVec` solves `U'(x) = antidiagMatrix f x *ᵥ U x + G x` on `(0, x₀)`
(`eq:U_gen_antidiag_inhom`). -/
theorem hasDerivAt_inhomSolVec {x₀ : ℝ} {f : ℝ → ℂ} {G : ℝ → Fin 2 → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hG : ContinuousOn G (Icc 0 x₀))
    (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt
      (inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0)) (inhomH2 (fun t ↦ G t 1) (U₀ 1)))
      (antidiagMatrix f x *ᵥ
        inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0)) (inhomH2 (fun t ↦ G t 1) (U₀ 1)) x +
        G x) x := by
  have hcf := continuous_conj.comp_continuousOn hf
  have hg₀ : ContinuousOn (fun t ↦ G t 0) (Icc 0 x₀) := (continuousOn_pi.mp hG) 0
  have hg₁ : ContinuousOn (fun t ↦ G t 1) (Icc 0 x₀) := (continuousOn_pi.mp hG) 1
  rw [hasDerivAt_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · refine (((hasDerivAt_Sfh hf (continuousOn_inhomH2 hg₁ (U₀ 1)) hx).add
      (hasDerivAt_Cfh hf (continuousOn_inhomH1 hg₀ (U₀ 0)) hx
        (hasDerivAt_inhomH1 hg₀ (U₀ 0) hx))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.add_apply, antidiagMatrix_mulVec_0, inhomSolVec_apply_1]; ring
  · refine (((hasDerivAt_Sfh hcf (continuousOn_inhomH1 hg₀ (U₀ 0)) hx).add
      (hasDerivAt_Cfh hcf (continuousOn_inhomH2 hg₁ (U₀ 1)) hx
        (hasDerivAt_inhomH2 hg₁ (U₀ 1) hx))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.add_apply, antidiagMatrix_mulVec_1, inhomSolVec_apply_0,
      conj_comp_conj, Function.comp_apply]; ring

/-- Integral form `U(x) = U₀ + ∫₀ˣ G(τ) dτ + ∫₀ˣ A(τ) U(τ) dτ` (`eq:U_int_form_inhom`). -/
theorem inhomSolVec_eq_add_integral {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℂ} {G : ℝ → Fin 2 → ℂ}
    (hf : ContinuousOn f (Icc 0 x₀)) (hG : ContinuousOn G (Icc 0 x₀))
    (U₀ : Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0)) (inhomH2 (fun t ↦ G t 1) (U₀ 1)) x =
      (U₀ + ∫ τ in (0 : ℝ)..x, G τ) + ∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ
        inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0)) (inhomH2 (fun t ↦ G t 1) (U₀ 1)) τ := by
  have hU := continuousOn_inhomSolVec hf
    (continuousOn_inhomH1 ((continuousOn_pi.mp hG) 0) (U₀ 0))
    (continuousOn_inhomH2 ((continuousOn_pi.mp hG) 1) (U₀ 1))
  have hAU := continuousOn_antidiagMatrix_mulVec hf hU
  have hftc := integral_eq_sub_of_continuousOn_hasDerivAt_Ioo hx₀ hU (hAU.add hG)
    (fun t ht ↦ hasDerivAt_inhomSolVec hf hG U₀ ht) hx
  simp only [Pi.add_apply] at hftc
  rw [hftc, intervalIntegral.integral_add (intervalIntegrable_Icc hx₀.le hAU hx)
    (intervalIntegrable_Icc hx₀.le hG hx),
    show inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0))
      (inhomH2 (fun t ↦ G t 1) (U₀ 1)) 0 = U₀ from by
        ext i; rcases fin2_eq i with rfl | rfl <;> simp,
    add_comm (∫ τ in (0 : ℝ)..x, antidiagMatrix f τ *ᵥ _), add_assoc]

/-- Any continuous solution of `U'(x) = antidiagMatrix f x *ᵥ U x + G x` on `(0, x₀)` equals
`inhomSolVec` on `[0, x₀]` (`main.tex:333-343`). -/
theorem eqOn_inhomSolVec_of_antidiag_inhom {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℂ}
    {G : ℝ → Fin 2 → ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hG : ContinuousOn G (Icc 0 x₀))
    {U : ℝ → Fin 2 → ℂ} (hUc : ContinuousOn U (Icc 0 x₀))
    (hUd : ∀ x ∈ Ioo 0 x₀, HasDerivAt U (antidiagMatrix f x *ᵥ U x + G x) x) :
    EqOn U (inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U 0 0))
      (inhomH2 (fun t ↦ G t 1) (U 0 1))) (Icc 0 x₀) :=
  antidiag_inhom_solution_unique hx₀ hf hG hUc
    (continuousOn_inhomSolVec hf
      (continuousOn_inhomH1 ((continuousOn_pi.mp hG) 0) (U 0 0))
      (continuousOn_inhomH2 ((continuousOn_pi.mp hG) 1) (U 0 1)))
    hUd (fun x hx ↦ hasDerivAt_inhomSolVec hf hG (U 0) hx)
    (by ext i; rcases fin2_eq i with rfl | rfl <;> simp)

/-! ### Symmetry `eq:f_U0_cond`, simplified intertwining, and decoupling `eq:Z1_pbm`--`eq:Z2_pbm` -/

/-- Under `g₂ = i * conj g₁` on `[0, x₀]` and `u₂₀ = i * conj u₁₀`, `h₂(x) = i * conj (h₁(x))`
(`main.tex:355`). -/
theorem inhomH2_eq_I_mul_conj {x₀ : ℝ} {g₁ g₂ : ℝ → ℂ} {u₁₀ u₂₀ : ℂ}
    (hg : ∀ τ ∈ Icc 0 x₀, g₂ τ = Complex.I * starRingEnd ℂ (g₁ τ))
    (hu : u₂₀ = Complex.I * starRingEnd ℂ u₁₀) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    inhomH2 g₂ u₂₀ x = Complex.I * starRingEnd ℂ (inhomH1 g₁ u₁₀ x) := by
  rw [inhomH2_def, inhomH1_def, hu, map_add, mul_add]; congr 1
  have hcongr : ∫ τ in (0 : ℝ)..x, g₂ τ = ∫ τ in (0 : ℝ)..x, Complex.I * starRingEnd ℂ (g₁ τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hx.1] at hτ; exact hg τ ⟨hτ.1, hτ.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.intervalIntegral_conj]

/-- Under `eq:f_U0_cond`, `S_{f, h₂}(x) = i * S_{f, conj ∘ h₁}(x)` (`main.tex:357`). -/
theorem Sfh_h2_eq_I_mul {x₀ : ℝ} {f g₁ g₂ : ℝ → ℂ} {u₁₀ u₂₀ : ℂ}
    (hg : ∀ τ ∈ Icc 0 x₀, g₂ τ = Complex.I * starRingEnd ℂ (g₁ τ))
    (hu : u₂₀ = Complex.I * starRingEnd ℂ u₁₀) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    Sfh f (inhomH2 g₂ u₂₀) x = Complex.I * Sfh f (starRingEnd ℂ ∘ inhomH1 g₁ u₁₀) x := by
  rw [Sfh_congr_h (fun t ht ↦ inhomH2_eq_I_mul_conj hg hu ht) hx, Sfh_const_mul]; rfl

/-- Under `eq:f_U0_cond`, `conj (C_{f, conj ∘ h₂}(x)) = i * conj (C_{f, h₁}(x))`
(`main.tex:358`). -/
theorem conj_Cfh_conj_h2_eq {x₀ : ℝ} {f g₁ g₂ : ℝ → ℂ} {u₁₀ u₂₀ : ℂ}
    (hg : ∀ τ ∈ Icc 0 x₀, g₂ τ = Complex.I * starRingEnd ℂ (g₁ τ))
    (hu : u₂₀ = Complex.I * starRingEnd ℂ u₁₀) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    starRingEnd ℂ (Cfh f (starRingEnd ℂ ∘ inhomH2 g₂ u₂₀) x) =
      Complex.I * starRingEnd ℂ (Cfh f (inhomH1 g₁ u₁₀) x) := by
  have hcongr : ∀ t ∈ Icc 0 x₀,
      (starRingEnd ℂ ∘ inhomH2 g₂ u₂₀) t = -Complex.I * inhomH1 g₁ u₁₀ t := fun t ht ↦ by
    simp [inhomH2_eq_I_mul_conj hg hu ht, map_mul]
  rw [Cfh_congr_h hcongr hx, Cfh_const_mul, map_mul, map_neg, Complex.conj_I, neg_neg]

/-- Simplified intertwining for `C_{f, h₁}` (`eq:Cfh_Sfh_coupl_simpl`). -/
theorem hasDerivAt_Cfh_inhomH1 {x₀ : ℝ} {f g₁ : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hg₁ : ContinuousOn g₁ (Icc 0 x₀)) (u₁₀ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (Cfh f (inhomH1 g₁ u₁₀))
      (g₁ x + f x * starRingEnd ℂ (Sfh f (starRingEnd ℂ ∘ inhomH1 g₁ u₁₀) x)) x := by
  simpa only [Sfh_conj_f] using hasDerivAt_Cfh hf (continuousOn_inhomH1 hg₁ u₁₀) hx
    (hasDerivAt_inhomH1 hg₁ u₁₀ hx)

/-- Simplified intertwining for `S_{f, conj ∘ h₁}` (`eq:Cfh_Sfh_coupl_simpl`). -/
theorem hasDerivAt_Sfh_conj_inhomH1 {x₀ : ℝ} {f g₁ : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hg₁ : ContinuousOn g₁ (Icc 0 x₀)) (u₁₀ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (Sfh f (starRingEnd ℂ ∘ inhomH1 g₁ u₁₀))
      (f x * starRingEnd ℂ (Cfh f (inhomH1 g₁ u₁₀) x)) x := by
  simpa only [Cfh_conj, conj_comp_conj] using hasDerivAt_Sfh hf
    (continuous_conj.comp_continuousOn (continuousOn_inhomH1 hg₁ u₁₀)) hx

/-- Initial value `C_{f, h₁}(0) = u₁₀` (`main.tex:350`). -/
theorem Cfh_inhomH1_zero (f g₁ : ℝ → ℂ) (u₁₀ : ℂ) : Cfh f (inhomH1 g₁ u₁₀) 0 = u₁₀ := by simp
/-- Initial value `S_{f, conj ∘ h₁}(0) = 0` (`main.tex:351`). -/
theorem Sfh_conj_inhomH1_zero (f g₁ : ℝ → ℂ) (u₁₀ : ℂ) :
    Sfh f (starRingEnd ℂ ∘ inhomH1 g₁ u₁₀) 0 = 0 := by simp

/-- Decoupled variable `Z_+(x) := C_{f, h₁}(x) + S_{f, conj ∘ h₁}(x)` (`eq:Z1Z2_def`). -/
noncomputable def ZPlusInhom (f h₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Cfh f h₁ x + Sfh f (starRingEnd ℂ ∘ h₁) x
/-- Definitional equation for `ZPlusInhom`. -/
theorem ZPlusInhom_def (f h₁ : ℝ → ℂ) (x : ℝ) :
    ZPlusInhom f h₁ x = Cfh f h₁ x + Sfh f (starRingEnd ℂ ∘ h₁) x := by rfl
/-- Decoupled variable `Z_-(x) := C_{f, h₁}(x) - S_{f, conj ∘ h₁}(x)` (`eq:Z1Z2_def`). -/
noncomputable def ZMinusInhom (f h₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Cfh f h₁ x - Sfh f (starRingEnd ℂ ∘ h₁) x
/-- Definitional equation for `ZMinusInhom`. -/
theorem ZMinusInhom_def (f h₁ : ℝ → ℂ) (x : ℝ) :
    ZMinusInhom f h₁ x = Cfh f h₁ x - Sfh f (starRingEnd ℂ ∘ h₁) x := by rfl
/-- Initial value `ZPlusInhom f h₁ 0 = h₁ 0` (`eq:Z1_pbm`). -/
@[simp] theorem ZPlusInhom_at_zero (f h₁ : ℝ → ℂ) :
    ZPlusInhom f h₁ 0 = h₁ 0 := by simp [ZPlusInhom_def]
/-- Initial value `ZMinusInhom f h₁ 0 = h₁ 0` (`eq:Z2_pbm`). -/
@[simp] theorem ZMinusInhom_at_zero (f h₁ : ℝ → ℂ) :
    ZMinusInhom f h₁ 0 = h₁ 0 := by simp [ZMinusInhom_def]
/-- Continuity of `ZPlusInhom f h₁` on `[0, x₀]`. -/
theorem continuousOn_ZPlusInhom {x₀ : ℝ} {f h₁ : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hh₁ : ContinuousOn h₁ (Icc 0 x₀)) : ContinuousOn (ZPlusInhom f h₁) (Icc 0 x₀) :=
  (continuousOn_Cfh hf hh₁).add (continuousOn_Sfh hf (continuous_conj.comp_continuousOn hh₁))
/-- Continuity of `ZMinusInhom f h₁` on `[0, x₀]`. -/
theorem continuousOn_ZMinusInhom {x₀ : ℝ} {f h₁ : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hh₁ : ContinuousOn h₁ (Icc 0 x₀)) : ContinuousOn (ZMinusInhom f h₁) (Icc 0 x₀) :=
  (continuousOn_Cfh hf hh₁).sub (continuousOn_Sfh hf (continuous_conj.comp_continuousOn hh₁))

/-- `ZPlusInhom f (inhomH1 g₁ u₁₀)` solves `Z_+' = f * conj Z_+ + g₁` (`eq:Z1_pbm`). -/
theorem hasDerivAt_ZPlusInhom {x₀ : ℝ} {f g₁ : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hg₁ : ContinuousOn g₁ (Icc 0 x₀)) (u₁₀ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (ZPlusInhom f (inhomH1 g₁ u₁₀))
      (f x * starRingEnd ℂ (ZPlusInhom f (inhomH1 g₁ u₁₀) x) + g₁ x) x := by
  refine (((hasDerivAt_Cfh_inhomH1 hf hg₁ u₁₀ hx).add
    (hasDerivAt_Sfh_conj_inhomH1 hf hg₁ u₁₀ hx)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [ZPlusInhom_def, map_add, mul_add]; ring

/-- `ZMinusInhom f (inhomH1 g₁ u₁₀)` solves `Z_-' = -f * conj Z_- + g₁` (`eq:Z2_pbm`). -/
theorem hasDerivAt_ZMinusInhom {x₀ : ℝ} {f g₁ : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 x₀))
    (hg₁ : ContinuousOn g₁ (Icc 0 x₀)) (u₁₀ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (ZMinusInhom f (inhomH1 g₁ u₁₀))
      (-f x * starRingEnd ℂ (ZMinusInhom f (inhomH1 g₁ u₁₀) x) + g₁ x) x := by
  refine (((hasDerivAt_Cfh_inhomH1 hf hg₁ u₁₀ hx).sub
    (hasDerivAt_Sfh_conj_inhomH1 hf hg₁ u₁₀ hx)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [ZMinusInhom_def, map_sub, mul_sub]; ring

private theorem eqOn_ZPlusInhom_ZMinusInhom {x₀ : ℝ} (hx₀ : 0 < x₀) {f g₁ zp zm : ℝ → ℂ}
    {u₁₀ : ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (hzpc : ContinuousOn zp (Icc 0 x₀)) (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x) + g₁ x) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x) + g₁ x) x)
    (hzp0 : zp 0 = u₁₀) (hzm0 : zm 0 = u₁₀) :
    EqOn zp (ZPlusInhom f (inhomH1 g₁ u₁₀)) (Icc 0 x₀) ∧
      EqOn zm (ZMinusInhom f (inhomH1 g₁ u₁₀)) (Icc 0 x₀) :=
  have hh₁ := continuousOn_inhomH1 hg₁ u₁₀
  ⟨antilinear_inhom_solution_unique hx₀ 1 hf hg₁ hzpc (continuousOn_ZPlusInhom hf hh₁)
    (fun x hx ↦ by simpa using hzpd x hx)
    (fun x hx ↦ by simpa using hasDerivAt_ZPlusInhom hf hg₁ u₁₀ hx) (by simp [hzp0]),
   antilinear_inhom_solution_unique hx₀ (-1) hf hg₁ hzmc (continuousOn_ZMinusInhom hf hh₁)
    (fun x hx ↦ by simpa using hzmd x hx)
    (fun x hx ↦ by simpa using hasDerivAt_ZMinusInhom hf hg₁ u₁₀ hx) (by simp [hzm0])⟩

/-- Recover `C_{f, h₁}` from solutions `z₊, z₋` of `eq:Z1_pbm`--`eq:Z2_pbm`. -/
theorem Cfh_inhomH1_eq_of_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f g₁ zp zm : ℝ → ℂ}
    {u₁₀ : ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (hzpc : ContinuousOn zp (Icc 0 x₀)) (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x) + g₁ x) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x) + g₁ x) x)
    (hzp0 : zp 0 = u₁₀) (hzm0 : zm 0 = u₁₀) :
    EqOn (Cfh f (inhomH1 g₁ u₁₀)) (fun x ↦ (zp x + zm x) / 2) (Icc 0 x₀) := by
  obtain ⟨hp, hm⟩ := eqOn_ZPlusInhom_ZMinusInhom hx₀ hf hg₁ hzpc hzmc hzpd hzmd hzp0 hzm0
  intro x hx; dsimp only; rw [hp hx, hm hx, ZPlusInhom_def, ZMinusInhom_def]; ring

/-- Recover `S_{f, conj ∘ h₁}` from solutions `z₊, z₋` of `eq:Z1_pbm`--`eq:Z2_pbm`. -/
theorem Sfh_conj_inhomH1_eq_of_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f g₁ zp zm : ℝ → ℂ}
    {u₁₀ : ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (hzpc : ContinuousOn zp (Icc 0 x₀)) (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x) + g₁ x) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x) + g₁ x) x)
    (hzp0 : zp 0 = u₁₀) (hzm0 : zm 0 = u₁₀) :
    EqOn (Sfh f (starRingEnd ℂ ∘ inhomH1 g₁ u₁₀)) (fun x ↦ (zp x - zm x) / 2) (Icc 0 x₀) := by
  obtain ⟨hp, hm⟩ := eqOn_ZPlusInhom_ZMinusInhom hx₀ hf hg₁ hzpc hzmc hzpd hzmd hzp0 hzm0
  intro x hx; dsimp only; rw [hp hx, hm hx, ZPlusInhom_def, ZMinusInhom_def]; ring

/-- Recover `S_{f, h₂}` from solutions `z₊, z₋` under `eq:f_U0_cond`. -/
theorem Sfh_inhomH2_eq_of_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f g₁ g₂ zp zm : ℝ → ℂ}
    {u₁₀ u₂₀ : ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (hg : ∀ τ ∈ Icc 0 x₀, g₂ τ = Complex.I * starRingEnd ℂ (g₁ τ))
    (hu : u₂₀ = Complex.I * starRingEnd ℂ u₁₀)
    (hzpc : ContinuousOn zp (Icc 0 x₀)) (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x) + g₁ x) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x) + g₁ x) x)
    (hzp0 : zp 0 = u₁₀) (hzm0 : zm 0 = u₁₀) :
    EqOn (Sfh f (inhomH2 g₂ u₂₀)) (fun x ↦ Complex.I * (zp x - zm x) / 2) (Icc 0 x₀) := by
  have hS := Sfh_conj_inhomH1_eq_of_ZPlus_ZMinus hx₀ hf hg₁ hzpc hzmc hzpd hzmd hzp0 hzm0
  intro x hx; dsimp only; rw [Sfh_h2_eq_I_mul hg hu hx, hS hx, mul_div_assoc]

/-- Converse reconstruction (`main.tex:306-311, 353-374`): under `eq:f_U0_cond`, from any
solutions `z₊, z₋` of `eq:Z1_pbm`--`eq:Z2_pbm`, recover `C_{f, h₁}`, `S_{f, conj ∘ h₁}`,
`S_{f, h₂}`, and the unique solution of `eq:U_gen_antidiag_inhom` with `U(0) = U₀`. -/
theorem inhom_antidiag_from_ZPlus_ZMinus {x₀ : ℝ} (hx₀ : 0 < x₀) {f g₁ g₂ zp zm : ℝ → ℂ}
    {u₁₀ u₂₀ : ℂ} (hf : ContinuousOn f (Icc 0 x₀)) (hg₁ : ContinuousOn g₁ (Icc 0 x₀))
    (hg : ∀ τ ∈ Icc 0 x₀, g₂ τ = Complex.I * starRingEnd ℂ (g₁ τ))
    (hu : u₂₀ = Complex.I * starRingEnd ℂ u₁₀)
    (hzpc : ContinuousOn zp (Icc 0 x₀)) (hzmc : ContinuousOn zm (Icc 0 x₀))
    (hzpd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zp (f x * starRingEnd ℂ (zp x) + g₁ x) x)
    (hzmd : ∀ x ∈ Ioo 0 x₀, HasDerivAt zm (-f x * starRingEnd ℂ (zm x) + g₁ x) x)
    (hzp0 : zp 0 = u₁₀) (hzm0 : zm 0 = u₁₀) :
    (∀ x ∈ Icc 0 x₀, Cfh f (inhomH1 g₁ u₁₀) x = (zp x + zm x) / 2) ∧
    (∀ x ∈ Icc 0 x₀, Sfh f (starRingEnd ℂ ∘ inhomH1 g₁ u₁₀) x = (zp x - zm x) / 2) ∧
    (∀ x ∈ Icc 0 x₀, Sfh f (inhomH2 g₂ u₂₀) x = Complex.I * (zp x - zm x) / 2) ∧
    let G : ℝ → Fin 2 → ℂ := fun x ↦ ![g₁ x, g₂ x]
    let U₀ : Fin 2 → ℂ := ![u₁₀, u₂₀]
    let W : ℝ → Fin 2 → ℂ := fun x ↦
      ![Complex.I * (zp x - zm x) / 2 + (zp x + zm x) / 2,
        starRingEnd ℂ ((zp x - zm x) / 2) + Complex.I * starRingEnd ℂ ((zp x + zm x) / 2)]
    ContinuousOn W (Icc 0 x₀) ∧ W 0 = U₀ ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt W (antidiagMatrix f x *ᵥ W x + G x) x) ∧
    (∀ U : ℝ → Fin 2 → ℂ, ContinuousOn U (Icc 0 x₀) →
      (∀ x ∈ Ioo 0 x₀, HasDerivAt U (antidiagMatrix f x *ᵥ U x + G x) x) →
      U 0 = U₀ → EqOn U W (Icc 0 x₀)) := by
  have hC := Cfh_inhomH1_eq_of_ZPlus_ZMinus hx₀ hf hg₁ hzpc hzmc hzpd hzmd hzp0 hzm0
  have hSc := Sfh_conj_inhomH1_eq_of_ZPlus_ZMinus hx₀ hf hg₁ hzpc hzmc hzpd hzmd hzp0 hzm0
  have hSh2 := Sfh_inhomH2_eq_of_ZPlus_ZMinus hx₀ hf hg₁ hg hu hzpc hzmc hzpd hzmd hzp0 hzm0
  refine ⟨hC, hSc, hSh2, ?_⟩; intro G U₀ W
  have hg₂ : ContinuousOn g₂ (Icc 0 x₀) :=
    (continuousOn_const.mul (continuous_conj.comp_continuousOn hg₁)).congr hg
  have hG : ContinuousOn G (Icc 0 x₀) := by
    rw [continuousOn_pi, Fin.forall_fin_two]; exact ⟨hg₁, hg₂⟩
  have hSol_eq : ∀ x ∈ Icc 0 x₀,
      W x = inhomSolVec f (inhomH1 (fun t ↦ G t 0) (U₀ 0))
        (inhomH2 (fun t ↦ G t 1) (U₀ 1)) x := fun x hx ↦ by
    ext i; rcases fin2_eq i with rfl | rfl
    · rw [show (fun t ↦ G t 0) = g₁ from rfl, show (fun t ↦ G t 1) = g₂ from rfl,
        show U₀ 0 = u₁₀ from rfl, show U₀ 1 = u₂₀ from rfl, inhomSolVec_apply_0, hSh2 hx, hC hx]
      simp [W]
    · rw [show (fun t ↦ G t 0) = g₁ from rfl, show (fun t ↦ G t 1) = g₂ from rfl,
        show U₀ 0 = u₁₀ from rfl, show U₀ 1 = u₂₀ from rfl, inhomSolVec_apply_1,
        Sfh_conj_f, Cfh_conj_f, conj_Cfh_conj_h2_eq hg hu hx, hSc hx, hC hx]
      simp [W]
  refine ⟨(continuousOn_inhomSolVec hf (continuousOn_inhomH1 hg₁ u₁₀)
    (continuousOn_inhomH2 hg₂ u₂₀)).congr hSol_eq, ?_, ?_, ?_⟩
  · ext i; rcases fin2_eq i with rfl | rfl <;> simp [W, U₀, hzp0, hzm0, hu, map_ofNat]
  · intro x hx
    refine ((hasDerivAt_inhomSolVec hf hG U₀ hx).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
        hSol_eq _ (Ioo_subset_Icc_self ht))).congr_deriv ?_
    rw [hSol_eq x (Ioo_subset_Icc_self hx)]
  · intro U hUc hUd hU0 x hx
    have hUeq := eqOn_inhomSolVec_of_antidiag_inhom hx₀ hf hG hUc hUd hx
    rw [hU0] at hUeq; exact hUeq.trans (hSol_eq x hx).symm

end Papers.arxiv_2203_07277
