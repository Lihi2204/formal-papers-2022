module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.WellPosedness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lyapunov Multipliers, Repaired Boundary Term in Lemma 2, and Conditional Energy Equivalence

Section 3 (`main.tex:373-523`) of `arXiv:2205.04337v1` under standard Lean axioms:
1. Multipliers `lyapunovF`, `lyapunovC1`, `lyapunovG`, and `lyapunovL` on `PhaseSpaceH P.l`.
2. **Lemma 1** (`hasDerivWithinAt_lyapunovF_le`, `lyapunovF_sub_le`, `main.tex:374-413`).
3. **Repaired Lemma 2** (`hasDerivWithinAt_lyapunovG_le`, `lyapunovBoundaryTerm`,
   `lyapunovG_boundary_nonpos_cor`, `main.tex:414-473`) and smooth compatible counterexample
   `counterexample_lemma2_boundary_gap` disproving the un-repaired bound at `t = 0`.
4. **Theorem 3 and conditional multiplier decay** (`lyapunovN0`, `lyapunovL_equiv`,
   `exists_lyapunovL_equiv`, `energy_strongVariational_le_exp_of_boundary_nonpos`,
   `main.tex:475-523`).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Lyapunov Multipliers `F`, `G`, and `L` (`main.tex:373, 414, 475`) -/

/-- First Lyapunov multiplier `F(u, v) = ρ ⟪v, u⟫_{L²} + (J μ / b) ⟪v_x, u_x⟫_{L²}`. -/
@[expose] def lyapunovF (P : PorousCoefficients) (u v : BeamH10 P.l) : ℝ :=
  P.ρ * ⟪h10ValL P.l v, h10ValL P.l u⟫_ℝ +
    (P.J * P.μ / P.b) * ⟪h10GradL P.l v, h10GradL P.l u⟫_ℝ
theorem lyapunovF_def (P : PorousCoefficients) (u v : BeamH10 P.l) :
    lyapunovF P u v = P.ρ * ⟪h10ValL P.l v, h10ValL P.l u⟫_ℝ +
      (P.J * P.μ / P.b) * ⟪h10GradL P.l v, h10GradL P.l u⟫_ℝ := rfl

/-- Coupling constant `C₁ = J √ξ + δ ρ b / (μ √ξ)` in `lyapunovG` (`main.tex:455`). -/
@[expose] def lyapunovC1 (P : PorousCoefficients) : ℝ :=
  P.J * Real.sqrt P.ξ + P.δ * (P.ρ * P.b) / (P.μ * Real.sqrt P.ξ)
theorem lyapunovC1_def (P : PorousCoefficients) :
    lyapunovC1 P = P.J * Real.sqrt P.ξ + P.δ * (P.ρ * P.b) / (P.μ * Real.sqrt P.ξ) := rfl
theorem lyapunovC1_pos (P : PorousCoefficients) : 0 < lyapunovC1 P := by
  have := P.J_pos; have := P.sqrt_ξ_pos; have := P.δ_pos; have := P.ρ_pos
  have := P.b_pos; have := P.μ_pos; unfold lyapunovC1; positivity

/-- Second Lyapunov multiplier `G(u, v, φ, w)` (`main.tex:414`). -/
@[expose] def lyapunovG (P : PorousCoefficients) (u v φ : BeamH10 P.l) (w : BeamL2 P.l) : ℝ :=
  -P.J * ⟪h10GradL P.l v,
      (P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ⟫_ℝ -
    P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) * ⟪h10GradL P.l v, h10ValL P.l φ⟫_ℝ +
    (P.α * lyapunovC1 P / P.d) * ⟪w, h10ValL P.l v⟫_ℝ
theorem lyapunovG_def (P : PorousCoefficients) (u v φ : BeamH10 P.l) (w : BeamL2 P.l) :
    lyapunovG P u v φ w = -P.J * ⟪h10GradL P.l v,
        (P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ⟫_ℝ -
      P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) * ⟪h10GradL P.l v, h10ValL P.l φ⟫_ℝ +
      (P.α * lyapunovC1 P / P.d) * ⟪w, h10ValL P.l v⟫_ℝ := rfl

/-- Combined Lyapunov functional `L(V) = N₁ E(V) + F(u, v) + N₂ G(u, v, φ, w)` (`main.tex:475`). -/
@[expose] def lyapunovL (P : PorousCoefficients) (N₁ N₂ : ℝ) (V : PhaseSpaceH P.l) : ℝ :=
  N₁ * energy P V + lyapunovF P V.1 V.2.1 + N₂ * lyapunovG P V.1 V.2.1 V.2.2.2.1 V.2.2.2.2
theorem lyapunovL_def (P : PorousCoefficients) (N₁ N₂ : ℝ) (V : PhaseSpaceH P.l) :
    lyapunovL P N₁ N₂ V = N₁ * energy P V + lyapunovF P V.1 V.2.1 +
      N₂ * lyapunovG P V.1 V.2.1 V.2.2.2.1 V.2.2.2.2 := rfl

/-! ### Section 2: Lemma 1 (`main.tex:374-413`) -/

private lemma young_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a η : ℝ} (hη : 0 < η) :
    |a * ⟪x, y⟫_ℝ| ≤ (a ^ 2 / (2 * η)) * ‖x‖ ^ 2 + (η / 2) * ‖y‖ ^ 2 := by
  have hcs := (abs_mul a ⟪x, y⟫_ℝ).le.trans
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg a))
  have hsq : 0 ≤ (|a| * ‖x‖ / Real.sqrt η - Real.sqrt η * ‖y‖) ^ 2 / 2 := by positivity
  rw [sub_sq, div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hη.le, (by
    field_simp [(Real.sqrt_pos.mpr hη).ne']; ring :
    (a ^ 2 * ‖x‖ ^ 2 / η - 2 * (|a| * ‖x‖ / Real.sqrt η) * (Real.sqrt η * ‖y‖) +
      η * ‖y‖ ^ 2) / 2 =
    (a ^ 2 / (2 * η)) * ‖x‖ ^ 2 + (η / 2) * ‖y‖ ^ 2 - |a| * ‖x‖ * ‖y‖), sub_nonneg] at hsq
  linarith only [hcs, hsq]

private lemma young_inner_self_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a : ℝ} (ha : 0 < a) :
    |a * ⟪x, y⟫_ℝ| ≤ (a / 2) * ‖x‖ ^ 2 + (a / 2) * ‖y‖ ^ 2 := by
  simpa [(by field_simp [ha.ne'] : a ^ 2 / (2 * a) = a / 2)] using young_inner_le x y (a := a) ha

private abbrev lyapunovFD (P : PorousCoefficients) (u v : BeamH20 P.l) (z : BeamH10 P.l) : ℝ :=
  P.ρ * (⟪h10ValL P.l z, h20ValL P.l u⟫_ℝ + ‖h20ValL P.l v‖ ^ 2) +
    (P.J * P.μ / P.b) * (⟪h10GradL P.l z, h20GradL P.l u⟫_ℝ + ‖h20GradL P.l v‖ ^ 2)

private abbrev lyapunovFBound (P : PorousCoefficients) (u v : BeamH20 P.l) (z φ w : BeamH10 P.l) :
    ℝ :=
  (P.J * P.μ / P.b + 2 * P.ρ * poincareConst P.l) * ‖h20GradL P.l v‖ ^ 2 -
    P.ρ * ‖h20ValL P.l v‖ ^ 2 - (P.μ - P.b ^ 2 / P.ξ) * ‖h20GradL P.l u‖ ^ 2 -
    (P.δ / 2) * ‖h10GradL P.l φ‖ ^ 2 - (P.J * P.ρ / P.b) * ‖h10ValL P.l z‖ ^ 2 -
    ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 +
    (P.d ^ 2 * poincareConst P.l / (2 * P.δ)) * ‖h10GradL P.l w‖ ^ 2

private lemma hasDerivWithinAt_lyapunovF (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ lyapunovF P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s)))
      (lyapunovFD P (u t) (v t) (z t)) (Ici 0) t := by
  have d1 := (((h10ValL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_v t ht)).inner
    (𝕜 := ℝ) ((h10ValL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_u t ht))).const_mul
    P.ρ
  have d2 := (((h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_v t ht)).inner
    (𝕜 := ℝ) ((h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_u t ht))).const_mul
    (P.J * P.μ / P.b)
  refine ((d1.fun_add d2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv
    ?_
  dsimp only [Function.comp_apply, lyapunovFD]
  rw [h20ValL_apply, h20ValL_apply, h20GradL_apply, h20GradL_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]; ring

private lemma h20Laplacian_eq_of_weakEq1 (P : PorousCoefficients) (U : BeamH20 P.l)
    (z : BeamL2 P.l) (φ : BeamH10 P.l) (h1 : WeakEq1 P (h20ToH10L P.l U) z φ) :
    h20LaplacianL P.l U = (P.ρ / P.μ) • z - (P.b / P.μ) • h10GradL P.l φ := by
  have hin := congrArg ((P.ρ / P.μ) • ·) ((weakEq1_h20_iff P U z φ).mp h1)
  rw [smul_add, smul_smul, smul_smul, (by field_simp [P.ρ_pos.ne', P.μ_pos.ne'] :
      (P.ρ / P.μ) * (P.μ / P.ρ) = 1), (by field_simp [P.ρ_pos.ne', P.μ_pos.ne'] :
      (P.ρ / P.μ) * (P.b / P.ρ) = P.b / P.μ), one_smul] at hin
  exact eq_sub_of_add_eq hin.symm

private lemma lyapunovF_deriv_bound (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t) :
    lyapunovFD P (u t) (v t) (z t) ≤ lyapunovFBound P (u t) (v t) (z t) (φ t) (w t) := by
  have h1 := hsol.eq1 t ht (h20ToH10L P.l (u t)); have h2 := hsol.eq2 t ht (φ t)
  have hlap := inner_h20Laplacian_h10Val_eq_neg P.l_pos (u t) (z t)
  rw [real_inner_comm (h10GradL P.l (z t)) (h20GradL P.l (u t))] at hlap
  have hJz : P.J * ⟪h10ValL P.l (z t), h10GradL P.l (φ t)⟫_ℝ =
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (z t)‖ ^ 2 +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (z t), h20GradL P.l (u t)⟫_ℝ := by
    have hin := congrArg ((P.J * P.μ / P.b) * ⟪h10ValL P.l (z t), ·⟫_ℝ)
      (h20Laplacian_eq_of_weakEq1 P (u t) (h10ValL P.l (z t)) (φ t) (hsol.eq1 t ht))
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (h20LaplacianL P.l (u t)) (h10ValL P.l (z t)), hlap, mul_sub, mul_neg,
      ← mul_assoc, ← mul_assoc, (by field_simp [P.μ_pos.ne', P.b_pos.ne'] :
      P.J * P.μ / P.b * (P.ρ / P.μ) = P.J * P.ρ / P.b), (by field_simp [P.μ_pos.ne', P.b_pos.ne'] :
      P.J * P.μ / P.b * (P.b / P.μ) = P.J)] at hin; linarith only [hin]
  have hψ_sq : ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u t) + Real.sqrt P.ξ • h10ValL P.l (φ t)‖ ^ 2
      = (P.b ^ 2 / P.ξ) * ‖h20GradL P.l (u t)‖ ^ 2 + 2 * P.b *
        ⟪h20GradL P.l (u t), h10ValL P.l (φ t)⟫_ℝ + P.ξ * ‖h10ValL P.l (φ t)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, div_pow,
      Real.sq_sqrt P.ξ_pos.le, (by field_simp [P.sqrt_ξ_pos.ne'] : 2 * (P.b / Real.sqrt P.ξ *
        (Real.sqrt P.ξ * ⟪h20GradL P.l (u t), h10ValL P.l (φ t)⟫_ℝ)) =
        2 * P.b * ⟪h20GradL P.l (u t), h10ValL P.l (φ t)⟫_ℝ)]
  have hpc := poincareConst_pos P.l_pos
  have hy := (le_abs_self _).trans (young_inner_le (h10GradL P.l (w t)) (h10ValL P.l (φ t))
    (a := -P.d) (η := P.δ / poincareConst P.l) (div_pos P.δ_pos hpc))
  rw [neg_mul, (by field_simp [P.δ_pos.ne', hpc.ne'] :
    (-P.d) ^ 2 / (2 * (P.δ / poincareConst P.l)) = P.d ^ 2 * poincareConst P.l / (2 * P.δ))] at hy
  have hpoin : (P.δ / poincareConst P.l / 2) * ‖h10ValL P.l (φ t)‖ ^ 2 ≤
      (P.δ / 2) * ‖h10GradL P.l (φ t)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (norm_h10Val_sq_le_poincareConst P.l_pos (φ t))
      (div_pos (div_pos P.δ_pos hpc) two_pos).le).trans_eq (by field_simp [hpc.ne'])
  have hv_poin : 2 * P.ρ * ‖h20ValL P.l (v t)‖ ^ 2 ≤
      2 * P.ρ * poincareConst P.l * ‖h20GradL P.l (v t)‖ ^ 2 := by
    rw [h20ValL_apply, h20GradL_apply]
    calc 2 * P.ρ * ‖h10ValL P.l (h20ToH10L P.l (v t))‖ ^ 2
        ≤ 2 * P.ρ * (poincareConst P.l * ‖h10GradL P.l (h20ToH10L P.l (v t))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_h10Val_sq_le_poincareConst P.l_pos _)
            (mul_pos two_pos P.ρ_pos).le
      _ = 2 * P.ρ * poincareConst P.l * ‖h10GradL P.l (h20ToH10L P.l (v t))‖ ^ 2 := by ring
  rw [← h20ValL_apply, ← h20GradL_apply, real_inner_self_eq_norm_sq,
    real_inner_comm (h20GradL P.l (u t)) (h10ValL P.l (φ t))] at h1
  rw [← h20GradL_apply, hJz, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  dsimp only [lyapunovFD, lyapunovFBound]; linarith only [h1, h2, hψ_sq, hy, hpoin, hv_poin]

/-- **Lemma 1 (`main.tex:374-413`)**: differential upper bound for `lyapunovF` along any strong
variational solution. -/
theorem hasDerivWithinAt_lyapunovF_le (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ lyapunovF P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s)))
        d (Ici 0) t ∧
      d ≤ (P.J * P.μ / P.b + 2 * P.ρ * poincareConst P.l) * ‖h20GradL P.l (v t)‖ ^ 2 -
        P.ρ * ‖h20ValL P.l (v t)‖ ^ 2 - (P.μ - P.b ^ 2 / P.ξ) * ‖h20GradL P.l (u t)‖ ^ 2 -
        (P.δ / 2) * ‖h10GradL P.l (φ t)‖ ^ 2 - (P.J * P.ρ / P.b) * ‖h10ValL P.l (z t)‖ ^ 2 -
        ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u t) + Real.sqrt P.ξ • h10ValL P.l (φ t)‖ ^ 2 +
        (P.d ^ 2 * poincareConst P.l / (2 * P.δ)) * ‖h10GradL P.l (w t)‖ ^ 2 :=
  ⟨_, hasDerivWithinAt_lyapunovF P hsol ht, lyapunovF_deriv_bound P hsol ht⟩

/-- Integrated form of Lemma 1 on `[a, b]` (`0 ≤ a ≤ b`) when `w` is continuous on `[a, b]`. -/
theorem lyapunovF_sub_le (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hwc : ContinuousOn w (Icc a b)) :
    lyapunovF P (h20ToH10L P.l (u b)) (h20ToH10L P.l (v b)) -
        lyapunovF P (h20ToH10L P.l (u a)) (h20ToH10L P.l (v a)) ≤
      ∫ s in a..b,
        ((P.J * P.μ / P.b + 2 * P.ρ * poincareConst P.l) * ‖h20GradL P.l (v s)‖ ^ 2 -
          P.ρ * ‖h20ValL P.l (v s)‖ ^ 2 - (P.μ - P.b ^ 2 / P.ξ) * ‖h20GradL P.l (u s)‖ ^ 2 -
          (P.δ / 2) * ‖h10GradL P.l (φ s)‖ ^ 2 - (P.J * P.ρ / P.b) * ‖h10ValL P.l (z s)‖ ^ 2 -
          ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u s) + Real.sqrt P.ξ • h10ValL P.l (φ s)‖ ^ 2 +
          (P.d ^ 2 * poincareConst P.l / (2 * P.δ)) * ‖h10GradL P.l (w s)‖ ^ 2) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
  have contOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
      (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) : ContinuousOn f (Icc a b) :=
    fun s hs ↦ ((hf s (hsub hs)).continuousWithinAt).mono hsub
  have cv := (h10ValL P.l).continuous; have cg := (h10GradL P.l).continuous
  have huv := (cv.comp_continuousOn (contOf hsol.hasDeriv_u)).congr fun _ _ ↦ h20ValL_apply _
  have hug := (cg.comp_continuousOn (contOf hsol.hasDeriv_u)).congr fun _ _ ↦ h20GradL_apply _
  have hvv := (cv.comp_continuousOn (contOf hsol.hasDeriv_v)).congr fun _ _ ↦ h20ValL_apply _
  have hvg := (cg.comp_continuousOn (contOf hsol.hasDeriv_v)).congr fun _ _ ↦ h20GradL_apply _
  have hzv := contOf hsol.hasDeriv_z; have hφc := contOf hsol.hasDeriv_φ
  have hφv := cv.comp_continuousOn hφc; have hφg := cg.comp_continuousOn hφc
  have hwg := cg.comp_continuousOn hwc
  have hzg : ContinuousOn (fun t ↦ ⟪h10GradL P.l (z t), h20GradL P.l (u t)⟫_ℝ) (Icc a b) :=
    (ContinuousOn.inner (𝕜 := ℝ) hzv (((hzv.const_smul (P.ρ / P.μ)).sub
      (hφg.const_smul (P.b / P.μ))).congr fun t ht ↦ h20Laplacian_eq_of_weakEq1 P (u t)
        (h10ValL P.l (z t)) (φ t) (hsol.eq1 t (hsub ht)))).neg.congr fun t _ ↦ by
      have h := inner_h20Laplacian_h10Val_eq_neg P.l_pos (u t) (z t)
      rw [real_inner_comm] at h; rw [Pi.neg_apply, h, neg_neg, real_inner_comm]
  have hFi : IntervalIntegrable (fun s ↦ lyapunovFD P (u s) (v s) (z s)) volume a b := by
    refine (((ContinuousOn.inner (𝕜 := ℝ) hzv huv).add (hvv.norm.pow 2)).const_mul P.ρ |>.add
      ((hzg.add (hvg.norm.pow 2)).const_mul (P.J * P.μ / P.b))).intervalIntegrable_of_Icc hab
  have hGi : IntervalIntegrable (fun s ↦ lyapunovFBound P (u s) (v s) (z s) (φ s) (w s))
      volume a b := by
    have sqC {g : ℝ → BeamL2 P.l} (hg : ContinuousOn g (Icc a b)) :
        ContinuousOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b) := hg.norm.pow 2
    refine ((((((((sqC hvg).const_mul (P.J * P.μ / P.b + 2 * P.ρ * poincareConst P.l)).sub
      ((sqC hvv).const_mul P.ρ)).sub ((sqC hug).const_mul (P.μ - P.b ^ 2 / P.ξ))).sub
      ((sqC hφg).const_mul (P.δ / 2))).sub ((sqC hzv).const_mul (P.J * P.ρ / P.b))).sub
      (sqC ((hug.const_smul (P.b / Real.sqrt P.ξ)).add
        (hφv.const_smul (Real.sqrt P.ξ))))).add
      ((sqC hwg).const_mul (P.d ^ 2 * poincareConst P.l / (2 * P.δ)))).intervalIntegrable_of_Icc
      hab
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (fun s hs ↦
    ((hasDerivWithinAt_lyapunovF P hsol (hsub hs)).continuousWithinAt).mono hsub) (fun s hs ↦
    (hasDerivWithinAt_lyapunovF P hsol (ha.trans hs.1.le)).mono (Ioi_subset_Ici (ha.trans hs.1.le)))
    hFi
  rw [← hint]
  exact intervalIntegral.integral_mono_on hab hFi hGi fun s hs ↦
    lyapunovF_deriv_bound P hsol (hsub hs)

/-! ### Section 3: Repaired Lemma 2 (`main.tex:414-473`) -/

/-- Missing spatial boundary trace term `(δ b / √ξ) (φ_x(l) u_x(l) - φ_x(0) u_x(0))` from
integrating `-δ φ_{xx}` against `(b / √ξ) u_x + √ξ φ` in Lemma 2 (`main.tex:427-432`). -/
@[expose] def lyapunovBoundaryTerm (P : PorousCoefficients) (u φ : BeamH20 P.l) : ℝ :=
  (P.δ * P.b / Real.sqrt P.ξ) *
    ((TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l φ)).2 *
        (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l u)).2 -
      (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l φ)).1 *
        (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l u)).1)
theorem lyapunovBoundaryTerm_def (P : PorousCoefficients) (u φ : BeamH20 P.l) :
    lyapunovBoundaryTerm P u φ = (P.δ * P.b / Real.sqrt P.ξ) *
      ((TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l φ)).2 *
          (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l u)).2 -
        (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l φ)).1 *
          (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l u)).1) := rfl

/-- Constant `C₂(ε₁, ε₃)` in Lemma 2 (`main.tex:470`). -/
@[expose] def lyapunovC2 (P : PorousCoefficients) (ε₁ ε₃ : ℝ) : ℝ :=
  P.α ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₁) +
    P.k ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₃)
theorem lyapunovC2_def (P : PorousCoefficients) (ε₁ ε₃ : ℝ) :
    lyapunovC2 P ε₁ ε₃ = P.α ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₁) +
      P.k ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₃) := rfl
theorem lyapunovC2_pos (P : PorousCoefficients) {ε₁ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) :
    0 < lyapunovC2 P ε₁ ε₃ := by
  have := lyapunovC1_pos P; have := P.d_pos; have := P.α_pos; have := P.k_pos
  unfold lyapunovC2; positivity

/-- Constant `C₃` in Lemma 2 (`main.tex:470-473`) with `ε₂ = J b / (2 √ξ)`. -/
@[expose] def lyapunovC3 (P : PorousCoefficients) : ℝ :=
  P.κ ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * (P.J * P.b / (2 * Real.sqrt P.ξ))) +
    P.d ^ 2 / (2 * Real.sqrt P.ξ)
theorem lyapunovC3_def (P : PorousCoefficients) :
    lyapunovC3 P = P.κ ^ 2 * lyapunovC1 P ^ 2 /
      (2 * P.d ^ 2 * (P.J * P.b / (2 * Real.sqrt P.ξ))) + P.d ^ 2 / (2 * Real.sqrt P.ξ) := rfl
theorem lyapunovC3_pos (P : PorousCoefficients) : 0 < lyapunovC3 P := by
  have := lyapunovC1_pos P; have := P.d_pos; have := P.κ_pos; have := P.J_pos
  have := P.b_pos; have := P.sqrt_ξ_pos; unfold lyapunovC3; positivity

private abbrev lyapunovGExact (P : PorousCoefficients) (u v Φ : BeamH20 P.l)
    (z φ w : BeamH10 P.l) : ℝ :=
  -(P.J * P.b / Real.sqrt P.ξ) * ‖h20GradL P.l v‖ ^ 2 -
    P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖h10GradL P.l φ‖ ^ 2 -
    Real.sqrt P.ξ * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 -
    P.d * ⟪h10GradL P.l w, (P.b / Real.sqrt P.ξ) • h20GradL P.l u +
      Real.sqrt P.ξ • h10ValL P.l φ⟫_ℝ + (P.α * lyapunovC1 P / P.d) * ⟪h10ValL P.l w,
      h10ValL P.l z⟫_ℝ - (P.κ * lyapunovC1 P / P.d) * ⟪h10GradL P.l w, h20GradL P.l v⟫_ℝ -
    (P.k * lyapunovC1 P / P.d) * ⟪h10ValL P.l w, h20ValL P.l v⟫_ℝ + lyapunovBoundaryTerm P u Φ

private lemma lyapunovG_ibp_phi (P : PorousCoefficients) (U Φ : BeamH20 P.l) (z : BeamH10 P.l)
    (h1 : WeakEq1 P (h20ToH10L P.l U) (h10ValL P.l z) (h20ToH10L P.l Φ)) (ψ₁ : BeamH1 P.l)
    (hψ₁_val : TauCeti.W1p.value ψ₁ =
      (P.b / Real.sqrt P.ξ) • h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ))
    (hψ₁_grad : TauCeti.W1p.gradient ψ₁ = (P.b / Real.sqrt P.ξ) • h20LaplacianL P.l U +
      Real.sqrt P.ξ • h10GradL P.l (h20ToH10L P.l Φ))
    (hψ₁_trace : TauCeti.W1p.intervalTraceL P.l_pos ψ₁ =
      (P.b / Real.sqrt P.ξ) • TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)) :
    P.δ * ⟪h20LaplacianL P.l Φ,
        (P.b / Real.sqrt P.ξ) • h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ =
      lyapunovBoundaryTerm P U Φ + P.δ * (P.b * P.ρ / (P.μ * Real.sqrt P.ξ)) *
        ⟪h10GradL P.l z, h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ -
        P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) *
          ‖h10GradL P.l (h20ToH10L P.l Φ)‖ ^ 2 := by
  have hibp := inner_h1Val_h1Grad_eq_trace_sub P.l_pos ψ₁ (h20DerivH1L P.l Φ)
  rw [hψ₁_val, hψ₁_trace, ← h20LaplacianL_apply, value_h20DerivH1L, h20GradL_apply Φ] at hibp
  have hc2 : Real.sqrt P.ξ - P.b / Real.sqrt P.ξ * (P.b / P.μ) =
      (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) := by
    field_simp [P.μ_pos.ne', P.ξ_pos.ne', P.sqrt_ξ_pos.ne']; rw [Real.sq_sqrt P.ξ_pos.le]; ring
  have hgi := congrArg (⟪·, h10GradL P.l (h20ToH10L P.l Φ)⟫_ℝ) (by
    rw [hψ₁_grad, h20Laplacian_eq_of_weakEq1 P U (h10ValL P.l z) (h20ToH10L P.l Φ) h1,
      smul_sub, smul_smul, smul_smul,
      (by ring : P.b / Real.sqrt P.ξ * (P.ρ / P.μ) = P.b * P.ρ / (P.μ * Real.sqrt P.ξ)), ← hc2]
    module : TauCeti.W1p.gradient ψ₁ = (P.b * P.ρ / (P.μ * Real.sqrt P.ξ)) • h10ValL P.l z +
      ((P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ)) • h10GradL P.l (h20ToH10L P.l Φ))
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_h10Val_h10Grad_eq_neg P.l_pos z (h20ToH10L P.l Φ), real_inner_self_eq_norm_sq] at hgi
  rw [real_inner_comm _ (h20LaplacianL P.l Φ), hibp, lyapunovBoundaryTerm_def]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination -P.δ * hgi

private lemma lyapunovG_strong_eq2_inner (P : PorousCoefficients) (U Φ : BeamH20 P.l)
    (z w : BeamH10 P.l) (h1 : WeakEq1 P (h20ToH10L P.l U) (h10ValL P.l z) (h20ToH10L P.l Φ))
    (h2 : WeakEq2 P (h20ToH10L P.l U) (h10ValL P.l z) (h20ToH10L P.l Φ) w) :
    -P.J * ⟪h10GradL P.l z, (P.b / Real.sqrt P.ξ) • h20GradL P.l U +
        Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ -
      P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) *
        ⟪h10GradL P.l z, h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ =
      -P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) *
        ‖h10GradL P.l (h20ToH10L P.l Φ)‖ ^ 2 - Real.sqrt P.ξ * ‖(P.b / Real.sqrt P.ξ) •
        h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)‖ ^ 2 -
        P.d * ⟪h10GradL P.l w, (P.b / Real.sqrt P.ξ) • h20GradL P.l U +
          Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ + lyapunovBoundaryTerm P U Φ := by
  let ψ := (P.b / Real.sqrt P.ξ) • h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)
  have hpde := congrArg (⟪·, ψ⟫_ℝ) (eq_zero_of_forall_inner_h10ValL_eq_zero _ fun φ_bar ↦ by
    have hΦl := inner_h20Laplacian_h10Val_eq_neg P.l_pos Φ φ_bar; rw [h20GradL_apply] at hΦl
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; rw [h20GradL_apply]
    linear_combination h2 φ_bar - P.J * inner_h10Val_h10Grad_eq_neg P.l_pos z φ_bar - P.δ * hΦl :
    -P.J • h10GradL P.l z - P.δ • h20LaplacianL P.l Φ + P.b • h20GradL P.l U +
      P.ξ • h10ValL P.l (h20ToH10L P.l Φ) + P.d • h10GradL P.l w = 0)
  rw [inner_zero_left] at hpde
  have hΦ_inner := lyapunovG_ibp_phi P U Φ z h1 ((P.b / Real.sqrt P.ξ) • h20DerivH1L P.l U +
      Real.sqrt P.ξ • ((h20ToH10L P.l Φ : BeamH10 P.l) : BeamH1 P.l))
    (by rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, value_h20DerivH1L, ← h10ValL_apply])
    (by rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, ← h20LaplacianL_apply, ← h10GradL_apply])
    (by rw [map_add, map_smul, map_smul, TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule
      P.l_pos (h20ToH10L P.l Φ).2, smul_zero, add_zero])
  have hψ_rhs : P.b * ⟪h20GradL P.l U, ψ⟫_ℝ + P.ξ * ⟪h10ValL P.l (h20ToH10L P.l Φ), ψ⟫_ℝ =
      Real.sqrt P.ξ * ‖ψ‖ ^ 2 := by
    have hψ_in : ⟪ψ, ψ⟫_ℝ = (P.b / Real.sqrt P.ξ) * ⟪h20GradL P.l U, ψ⟫_ℝ +
        Real.sqrt P.ξ * ⟪h10ValL P.l (h20ToH10L P.l Φ), ψ⟫_ℝ := by
      rw [show ψ = _ from rfl, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq ψ, hψ_in, mul_add, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ _ P.sqrt_ξ_pos.ne', Real.mul_self_sqrt P.ξ_pos.le]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hpde
  linear_combination hpde - hψ_rhs + hΦ_inner

private lemma hasDerivWithinAt_lyapunovG_exact (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t)
    {Φ : BeamH20 P.l} (hΦ : h20ToH10L P.l Φ = φ t) :
    HasDerivWithinAt (fun s ↦ lyapunovG P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s)) (φ s)
        (h10ValL P.l (w s))) (lyapunovGExact P (u t) (v t) Φ (z t) (φ t) (w t)) (Ici 0) t := by
  have hdv := (h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_v t ht)
  have hdφ := (h10ValL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_φ t ht)
  have t1 := (hdv.inner (𝕜 := ℝ) ((((h10GradL P.l).hasFDerivAt.comp_hasDerivWithinAt t
    (hsol.hasDeriv_u t ht)).const_smul (P.b / Real.sqrt P.ξ)).fun_add
    (hdφ.const_smul (Real.sqrt P.ξ)))).const_mul (-P.J)
  have t2 := (hdv.inner (𝕜 := ℝ) hdφ).const_mul (P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ)))
  have t3 := ((hsol.hasDeriv_w t ht).inner (𝕜 := ℝ)
    ((h10ValL P.l).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDeriv_v t ht))).const_mul
    (P.α * lyapunovC1 P / P.d)
  refine ((t1.fun_sub t2).fun_add t3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl
    |>.congr_deriv ?_
  dsimp only [Pi.smul_apply, Function.comp_apply]
  rw [← h20GradL_apply (u t), ← h20GradL_apply (v t), ← h20ValL_apply (v t)]
  have hpde := lyapunovG_strong_eq2_inner P (u t) Φ (z t) (w t)
    (hΦ ▸ hsol.eq1 t ht) (hΦ ▸ hsol.eq2 t ht); rw [hΦ] at hpde
  have hψ_v : ⟪h20GradL P.l (v t), (P.b / Real.sqrt P.ξ) • h20GradL P.l (v t) +
      Real.sqrt P.ξ • h10ValL P.l (φ_t t)⟫_ℝ = (P.b / Real.sqrt P.ξ) * ‖h20GradL P.l (v t)‖ ^ 2 +
      Real.sqrt P.ξ * ⟪h20GradL P.l (v t), h10ValL P.l (φ_t t)⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have he3 := hsol.eq3 t ht (h20ToH10L P.l (v t))
  have hibp := inner_h10Val_h10Grad_eq_neg P.l_pos (h20ToH10L P.l (v t)) (φ_t t)
  rw [← h20ValL_apply, ← h20GradL_apply, (show ⟪h10GradL P.l (φ_t t), h20ValL P.l (v t)⟫_ℝ =
    -⟪h20GradL P.l (v t), h10ValL P.l (φ_t t)⟫_ℝ by
      rw [real_inner_comm, h20ValL_apply, hibp, ← h20GradL_apply])] at he3
  have hw_eq3 := congrArg ((lyapunovC1 P / P.d) * ·) he3
  rw [mul_add, mul_add, mul_add, mul_zero, (by field_simp [P.d_pos.ne'] :
    (lyapunovC1 P / P.d) * (P.d * -⟪h20GradL P.l (v t), h10ValL P.l (φ_t t)⟫_ℝ) =
    -(lyapunovC1 P * ⟪h20GradL P.l (v t), h10ValL P.l (φ_t t)⟫_ℝ))] at hw_eq3
  have hC1 : (-P.J * Real.sqrt P.ξ - P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) + lyapunovC1 P) *
      ⟪h20GradL P.l (v t), h10ValL P.l (φ_t t)⟫_ℝ = 0 := by rw [lyapunovC1_def]; ring
  rw [hψ_v]; linear_combination hpde + hw_eq3 + hC1

private lemma lyapunovG_deriv_bound (P : PorousCoefficients) (u v Φ : BeamH20 P.l)
    (z φ w : BeamH10 P.l) {ε₁ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) :
    lyapunovGExact P u v Φ z φ w ≤
      -(P.J * P.b / (2 * Real.sqrt P.ξ)) * ‖h20GradL P.l v‖ ^ 2 +
        (ε₃ / 2) * ‖h20ValL P.l v‖ ^ 2 + (ε₁ / 2) * ‖h10ValL P.l z‖ ^ 2 -
        P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖h10GradL P.l φ‖ ^ 2 -
        (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l u +
          Real.sqrt P.ξ • h10ValL P.l φ‖ ^ 2 +
        lyapunovC2 P ε₁ ε₃ * ‖h10ValL P.l w‖ ^ 2 +
        lyapunovC3 P * ‖h10GradL P.l w‖ ^ 2 + lyapunovBoundaryTerm P u Φ := by
  have := P.J_pos; have := P.b_pos; have := P.sqrt_ξ_pos
  let ψ := (P.b / Real.sqrt P.ξ) • h20GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ
  let ε₂ := P.J * P.b / (2 * Real.sqrt P.ξ)
  have hy_ψ := (le_abs_self _).trans (young_inner_le (h10GradL P.l w) ψ (a := -P.d) P.sqrt_ξ_pos)
  have hy1 := (le_abs_self _).trans (young_inner_le (h10ValL P.l w) (h10ValL P.l z)
    (a := P.α * lyapunovC1 P / P.d) hε₁)
  have hy3 := (le_abs_self _).trans (young_inner_le (h10ValL P.l w) (h20ValL P.l v)
    (a := -(P.k * lyapunovC1 P / P.d)) hε₃)
  have hy2 := (le_abs_self _).trans (young_inner_le (h10GradL P.l w) (h20GradL P.l v)
    (a := -(P.κ * lyapunovC1 P / P.d)) (by positivity : 0 < ε₂))
  rw [neg_mul, neg_sq] at hy_ψ
  rw [(by ring : (P.α * lyapunovC1 P / P.d) ^ 2 / (2 * ε₁) =
    P.α ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₁))] at hy1
  rw [neg_mul, (by ring : (-(P.k * lyapunovC1 P / P.d)) ^ 2 / (2 * ε₃) =
    P.k ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₃))] at hy3
  rw [neg_mul, (by ring : (-(P.κ * lyapunovC1 P / P.d)) ^ 2 / (2 * ε₂) =
    P.κ ^ 2 * lyapunovC1 P ^ 2 / (2 * P.d ^ 2 * ε₂))] at hy2
  have hε₂_le : -(P.J * P.b / Real.sqrt P.ξ) + ε₂ / 2 ≤ -ε₂ := by
    have : -(P.J * P.b / Real.sqrt P.ξ) + ε₂ / 2 = -ε₂ - P.J * P.b / (4 * Real.sqrt P.ξ) := by
      dsimp [ε₂]; field_simp [P.sqrt_ξ_pos.ne']; ring
    linarith [show 0 ≤ P.J * P.b / (4 * Real.sqrt P.ξ) by positivity]
  rw [lyapunovC2_def, lyapunovC3_def]; dsimp only [ψ, ε₂, lyapunovGExact] at hy_ψ hy2 hε₂_le ⊢
  linarith only [hy_ψ, hy1, hy3, hy2,
    mul_le_mul_of_nonneg_right hε₂_le (sq_nonneg ‖h20GradL P.l v‖)]

/-- **Repaired Lemma 2 (`main.tex:414-473`)**: differential upper bound for `lyapunovG` along any
strong variational solution where `φ t` lifts to `Φ : BeamH20 P.l`, including the exact boundary
trace term `lyapunovBoundaryTerm P (u t) Φ`. -/
theorem hasDerivWithinAt_lyapunovG_le (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t)
    {Φ : BeamH20 P.l} (hΦ : h20ToH10L P.l Φ = φ t) {ε₁ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ lyapunovG P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s)) (φ s)
          (h10ValL P.l (w s))) d (Ici 0) t ∧
      d ≤ -(P.J * P.b / (2 * Real.sqrt P.ξ)) * ‖h20GradL P.l (v t)‖ ^ 2 +
        (ε₃ / 2) * ‖h20ValL P.l (v t)‖ ^ 2 + (ε₁ / 2) * ‖h10ValL P.l (z t)‖ ^ 2 -
        P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖h10GradL P.l (φ t)‖ ^ 2 -
        (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u t) +
          Real.sqrt P.ξ • h10ValL P.l (φ t)‖ ^ 2 +
        lyapunovC2 P ε₁ ε₃ * ‖h10ValL P.l (w t)‖ ^ 2 +
        lyapunovC3 P * ‖h10GradL P.l (w t)‖ ^ 2 + lyapunovBoundaryTerm P (u t) Φ :=
  ⟨_, hasDerivWithinAt_lyapunovG_exact P hsol ht hΦ,
    lyapunovG_deriv_bound P (u t) (v t) Φ (z t) (φ t) (w t) hε₁ hε₃⟩

/-- Corollary of Repaired Lemma 2 when `lyapunovBoundaryTerm P (u t) Φ ≤ 0`. -/
theorem lyapunovG_boundary_nonpos_cor (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t) {t : ℝ} (ht : 0 ≤ t)
    {Φ : BeamH20 P.l} (hΦ : h20ToH10L P.l Φ = φ t) (hbdy : lyapunovBoundaryTerm P (u t) Φ ≤ 0)
    {ε₁ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ lyapunovG P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s)) (φ s)
          (h10ValL P.l (w s))) d (Ici 0) t ∧
      d ≤ -(P.J * P.b / (2 * Real.sqrt P.ξ)) * ‖h20GradL P.l (v t)‖ ^ 2 +
        (ε₃ / 2) * ‖h20ValL P.l (v t)‖ ^ 2 + (ε₁ / 2) * ‖h10ValL P.l (z t)‖ ^ 2 -
        P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖h10GradL P.l (φ t)‖ ^ 2 -
        (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u t) +
          Real.sqrt P.ξ • h10ValL P.l (φ t)‖ ^ 2 +
        lyapunovC2 P ε₁ ε₃ * ‖h10ValL P.l (w t)‖ ^ 2 +
        lyapunovC3 P * ‖h10GradL P.l (w t)‖ ^ 2 :=
  let ⟨d, hd, hle⟩ := hasDerivWithinAt_lyapunovG_le P hsol ht hΦ hε₁ hε₃
  ⟨d, hd, by linarith only [hle, hbdy]⟩

/-! ### Section 4: Smooth Compatible Counterexample to Un-Repaired Lemma 2 -/

/-- Parameter set `(ρ, μ, J, b, δ, ξ, d, α, κ, k, l) = (8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1)` with
`μ ξ - b² = 3 > 0`, used to disprove the un-repaired Lemma 2 (`main.tex:415-422`). -/
@[expose] def lemma2CounterexampleCoeffs : PorousCoefficients :=
  { ρ := 8, J := 1, b := 1, μ := 4, δ := 1, ξ := 1, d := 1, α := 1, κ := 1, k := 1, l := 1
    ρ_pos := by norm_num, J_pos := by norm_num, b_pos := by norm_num, μ_pos := by norm_num
    δ_pos := by norm_num, ξ_pos := by norm_num, d_pos := by norm_num, α_pos := by norm_num
    κ_pos := by norm_num, k_pos := by norm_num, l_pos := by norm_num, μξ_sub_sq_pos := by norm_num }

private def poly6 (c6 c5 c4 c3 c2 c1 x : ℝ) : ℝ :=
  c6 * x ^ 6 + c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x
private def poly6' (c6 c5 c4 c3 c2 c1 x : ℝ) : ℝ :=
  6 * c6 * x ^ 5 + 5 * c5 * x ^ 4 + 4 * c4 * x ^ 3 + 3 * c3 * x ^ 2 + 2 * c2 * x + c1
private def poly6'' (c6 c5 c4 c3 c2 x : ℝ) : ℝ :=
  30 * c6 * x ^ 4 + 20 * c5 * x ^ 3 + 12 * c4 * x ^ 2 + 6 * c3 * x + 2 * c2

private lemma exists_h20_poly6 {l : ℝ} (hl : l = 1) (c6 c5 c4 c3 c2 c1 : ℝ)
    (hsum : c6 + c5 + c4 + c3 + c2 + c1 = 0) :
    ∃ U : BeamH20 l,
      (h20ValL l U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] poly6 c6 c5 c4 c3 c2 c1 ∧
      (h20GradL l U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] poly6' c6 c5 c4 c3 c2 c1 ∧
      (h20LaplacianL l U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] poly6'' c6 c5 c4 c3 c2 ∧
      TauCeti.W1p.intervalTraceL (by rw [hl]; exact zero_lt_one) (h20DerivH1L l U) =
        (c1, 6 * c6 + 5 * c5 + 4 * c4 + 3 * c3 + 2 * c2 + c1) := by
  subst hl; let f := poly6 c6 c5 c4 c3 c2 c1; let f' := poly6' c6 c5 c4 c3 c2 c1
  let f'' := poly6'' c6 c5 c4 c3 c2
  have hf1 : Continuous f' := by unfold f' poly6'; fun_prop
  have hcd : ContDiff ℝ 2 f := by unfold f poly6; fun_prop
  have hderiv : deriv f = f' := funext fun x ↦
    (((((hasDerivAt_pow 6 x).const_mul c6).add ((hasDerivAt_pow 5 x).const_mul c5)).add
      ((hasDerivAt_pow 4 x).const_mul c4)).add ((hasDerivAt_pow 3 x).const_mul c3)).add
      ((hasDerivAt_pow 2 x).const_mul c2) |>.add ((hasDerivAt_id' x).const_mul c1)
      |>.congr_deriv (by unfold f' poly6'; simp only [Nat.cast_ofNat]; norm_num; ring) |>.deriv
  have hderiv2 : iteratedDeriv 2 f = f'' := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    exact (((((hasDerivAt_pow 5 x).const_mul (6 * c6)).add ((hasDerivAt_pow 4 x).const_mul
      (5 * c5))).add ((hasDerivAt_pow 3 x).const_mul (4 * c4))).add ((hasDerivAt_pow 2 x).const_mul
      (3 * c3))).add ((hasDerivAt_id' x).const_mul (2 * c2)) |>.add_const c1 |>.congr_deriv
      (by unfold f'' poly6''; simp only [Nat.cast_ofNat]; norm_num; ring) |>.deriv
  have hmemLp (g : ℝ → ℝ) (hg : Continuous g) : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd.contDiffOn
    (hmemLp f hcd.continuous) (hderiv ▸ hmemLp f' hf1)
    (hderiv2 ▸ hmemLp f'' (by unfold f'' poly6''; fun_prop))
  rw [hderiv] at hw1; rw [hderiv2] at hw2
  have hrep_of (u : BeamH1 1) (g : ℝ → ℝ) (hg : Continuous g)
      (hu : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one' ℝ) u =
        ⟨fun t ↦ g t.val, hg.comp continuous_subtype_val⟩ :=
    (TauCeti.W1p.intervalRepresentativeL_eq_iff (zero_lt_one' ℝ) u _).mpr <| by
      filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with t ht hm
      exact ht.trans (congrArg (fun y : Icc (0 : ℝ) 1 ↦ g y.val)
        (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm))).symm
  let w₁ : BeamH1 1 := TauCeti.Wkp.lowerOrder 1 w
  let U : BeamH20 1 := ⟨w, by
    rw [mem_beamH20Submodule_iff]
    change w₁ ∈ TauCeti.w1p0Submodule volume (beamInterval 1) 2
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) (by norm_num) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply, hrep_of w₁ f hcd.continuous
      (TauCeti.Wkp.value_lowerOrder_one w ▸ hw0)]
    exact Prod.ext (by simp [f, poly6]) (by simpa [f, poly6] using hsum)⟩
  have hderiv_eq : h20DerivH1L 1 U = TauCeti.Wkp.derivW1pL 0 1 2 w := TauCeti.W1p.ext_value (by
    rw [value_h20DerivH1L, TauCeti.Wkp.value_derivW1pL, h20GradL_apply, h10GradL_apply,
      coe_h20ToH10L_apply])
  refine ⟨U, by rwa [h20ValL_apply, h10ValL_apply, coe_h20ToH10L_apply,
      TauCeti.Wkp.value_lowerOrder_one],
    by rwa [h20GradL_apply, h10GradL_apply, coe_h20ToH10L_apply], ?_, ?_⟩
  · filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w, hw2] with x hx1 hx2
    rw [h20LaplacianL_apply, hderiv_eq]; exact hx1.trans hx2
  · rw [TauCeti.W1p.intervalTraceL_apply, hrep_of (h20DerivH1L 1 U) f' hf1 (by
      rwa [value_h20DerivH1L, h20GradL_apply, h10GradL_apply, coe_h20ToH10L_apply])]
    exact Prod.ext (by simp [f', poly6']) (by simp [f', poly6'])

private lemma norm_sq_beamL2_le_of_ae_abs_le {l C : ℝ} (hl : l = 1) (f : BeamL2 l) (hg : ℝ → ℝ)
    (hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] hg) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |hg x| ≤ C) :
    ‖f‖ ^ 2 ≤ C ^ 2 := by
  subst hl; rw [← Lp.integral_norm_sq_eq_norm_sq f]
  refine (setIntegral_mono_ae_restrict ((memLp_two_iff_integrable_sq_norm
    (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f))
    ((continuousOn_const (c := C ^ 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_).trans_eq
    (by simp [Real.volume_real_Ioo])
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hbx := abs_le.mp (hb x hxI); rw [hx, Real.norm_eq_abs, sq_abs]; exact sq_le_sq' hbx.1 hbx.2

private lemma counterexample_poly_data (P : PorousCoefficients) (hl : P.l = 1) (hρ : P.ρ = 8)
    (hJ : P.J = 1) (hb : P.b = 1) (hμ : P.μ = 4) (hξ : P.ξ = 1) (hδ : P.δ = 1) :
    ∃ U₀ Φ₀ Z₀ : BeamH20 P.l,
      WeakEq1 P (h20ToH10L P.l U₀) (h20ValL P.l Z₀) (h20ToH10L P.l Φ₀) ∧
      WeakEq2Dist P (h20ToH10L P.l U₀) (h20ValL P.l Z₀) (h20ToH10L P.l Φ₀) 0 ∧
      ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l U₀ + Real.sqrt P.ξ • h20ValL P.l Φ₀‖ ^ 2 ≤ 1 ∧
      ‖h20ValL P.l Z₀‖ ^ 2 ≤ (361 / 240 : ℝ) ^ 2 ∧ lyapunovBoundaryTerm P U₀ Φ₀ = 64 / 27 := by
  obtain ⟨U₀, _, hU1, hU2, hUtr⟩ :=
    exists_h20_poly6 hl (-4 / 135) (4 / 45) (143 / 135) (-34 / 15) (4 / 27) 1 (by norm_num)
  obtain ⟨Φ₀, hΦ0, hΦ1, hΦ2, hΦtr⟩ :=
    exists_h20_poly6 hl 0 (8 / 45) (-4 / 9) (-272 / 135) (52 / 15) (-32 / 27) (by norm_num)
  obtain ⟨Z₀, hZ0, hZ1, -, -⟩ :=
    exists_h20_poly6 hl 0 0 (-1 / 3) (2 / 3) (28 / 5) (-89 / 15) (by norm_num)
  refine ⟨U₀, Φ₀, Z₀, ?_, fun φ_bar ↦ ?_, ?_, ?_, ?_⟩
  · rw [weakEq1_h20_iff]; apply Lp.ext
    filter_upwards [hZ0, hU2, hΦ1, Lp.coeFn_smul (P.μ / P.ρ) (h20LaplacianL P.l U₀),
      Lp.coeFn_smul (P.b / P.ρ) (h10GradL P.l (h20ToH10L P.l Φ₀)),
      Lp.coeFn_add ((P.μ / P.ρ) • h20LaplacianL P.l U₀)
        ((P.b / P.ρ) • h10GradL P.l (h20ToH10L P.l Φ₀))]
      with x hxZ hxU hxΦ h1 h2 ha
    rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← h20GradL_apply, hxZ, hxU, hxΦ, hμ, hρ, hb]; unfold poly6 poly6' poly6''; ring
  · have hJz := inner_h10Val_h10Grad_eq_neg P.l_pos (h20ToH10L P.l Z₀) φ_bar
    have hΦl := inner_h20Laplacian_h10Val_eq_neg P.l_pos Φ₀ φ_bar
    rw [← h20GradL_apply, ← h20ValL_apply] at hJz
    have hres : h20GradL P.l U₀ + h20ValL P.l Φ₀ = h20GradL P.l Z₀ + h20LaplacianL P.l Φ₀ := by
      apply Lp.ext
      filter_upwards [hU1, hΦ0, hZ1, hΦ2, Lp.coeFn_add (h20GradL P.l U₀) (h20ValL P.l Φ₀),
        Lp.coeFn_add (h20GradL P.l Z₀) (h20LaplacianL P.l Φ₀)] with x hxU hxΦ hxZ hxΦ2 ha1 ha2
      rw [ha1, ha2, Pi.add_apply, Pi.add_apply, hxU, hxΦ, hxZ, hxΦ2]
      unfold poly6 poly6' poly6''; ring
    have hin := congrArg (⟪·, h10ValL P.l φ_bar⟫_ℝ) hres
    simp only [inner_add_left] at hin
    rw [inner_zero_left, mul_zero, sub_zero, hJ, hδ, hb, hξ, one_mul, one_mul, one_mul, one_mul,
      ← h20GradL_apply, ← h20ValL_apply, ← h20GradL_apply]; linear_combination hin + hJz + hΦl
  · let ψ₀ := (P.b / Real.sqrt P.ξ) • h20GradL P.l U₀ + Real.sqrt P.ξ • h20ValL P.l Φ₀
    let pψ := fun x ↦ poly6' (-4 / 135) (4 / 45) (143 / 135) (-34 / 15) (4 / 27) 1 x +
      poly6 0 (8 / 45) (-4 / 9) (-272 / 135) (52 / 15) (-32 / 27) x
    have hψ_ae : (ψ₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] pψ := by
      filter_upwards [hU1, hΦ0, Lp.coeFn_smul (P.b / Real.sqrt P.ξ) (h20GradL P.l U₀),
        Lp.coeFn_smul (Real.sqrt P.ξ) (h20ValL P.l Φ₀),
        Lp.coeFn_add ((P.b / Real.sqrt P.ξ) • h20GradL P.l U₀)
          (Real.sqrt P.ξ • h20ValL P.l Φ₀)] with x hxU hxΦ h1 h2 ha
      rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hb, hξ, Real.sqrt_one, div_one, one_mul, one_mul, hxU, hxΦ]
    refine (norm_sq_beamL2_le_of_ae_abs_le hl ψ₀ pψ hψ_ae fun x hx ↦ ?_).trans_eq (one_pow 2)
    have hx0 : 0 ≤ x := hx.1.le; have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have h1m : 0 ≤ 1 - pψ x := (by dsimp [pψ]; unfold poly6 poly6'; ring :
      1 - pψ x = x * (20 * x * (1 - x) + 10 * x + 8) / 9) ▸ by positivity
    have h1p : 0 ≤ 1 + pψ x := (by dsimp [pψ]; unfold poly6 poly6'; ring :
      1 + pψ x = (10 * (1 - x) ^ 2 * (2 * x + 1) + 8 * (1 - x)) / 9) ▸ by positivity
    exact abs_le.mpr ⟨by linarith only [h1p], by linarith only [h1m]⟩
  · refine norm_sq_beamL2_le_of_ae_abs_le hl (h20ValL P.l Z₀) _ hZ0 fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx.1.le; have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hz_eq : poly6 0 0 (-1 / 3) (2 / 3) (28 / 5) (-89 / 15) x =
        -(x * (1 - x) * (89 + 5 * (x * (1 - x))) / 15) := by unfold poly6; ring
    have hz_np := hz_eq ▸ neg_nonpos.mpr
      (by positivity : 0 ≤ x * (1 - x) * (89 + 5 * (x * (1 - x))) / 15)
    exact abs_le.mpr ⟨by rw [hz_eq]; nlinarith only [mul_nonneg hx0 hx1,
      (by nlinarith only [sq_nonneg (x - 1 / 2)] : x * (1 - x) ≤ 1 / 4)], hz_np.trans (by norm_num)⟩
  · rw [lyapunovBoundaryTerm_def, hUtr, hΦtr, hδ, hb, hξ, Real.sqrt_one]; norm_num

private lemma counterexample_lemma2_aux (P : PorousCoefficients) (hl : P.l = 1) (hρ : P.ρ = 8)
    (hJ : P.J = 1) (hb : P.b = 1) (hμ : P.μ = 4) (hξ : P.ξ = 1) (hδ : P.δ = 1) :
    ∃ (X₀ : EnergySpace P) (_ : X₀ ∈ porousGeneratorDomain P) (Φ₀ : BeamH20 P.l)
      (u v : ℝ → BeamH20 P.l) (z φ w : ℝ → BeamH10 P.l)
      (z_t : ℝ → BeamL2 P.l) (φ_t : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l),
      IsStrongVariationalSolution P u v z φ w z_t φ_t w_t ∧
      (∀ t ≥ 0, strongPhaseTrajectory P u v z φ w t = energySpaceToPhase P (porousOrbit P X₀ t)) ∧
      h20ToH10L P.l Φ₀ = φ 0 ∧ lyapunovBoundaryTerm P (u 0) Φ₀ = 64 / 27 ∧
      ∀ (ε₁ ε₃ C₂ C₃ : ℝ), 0 < ε₁ → ε₁ ≤ 3 / 2 → 0 < ε₃ → 0 ≤ C₂ → 0 ≤ C₃ →
        ∃ d : ℝ,
          HasDerivWithinAt (fun s ↦ lyapunovG P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s))
              (φ s) (h10ValL P.l (w s))) d (Ici 0) 0 ∧
          -(P.J * P.b / (2 * Real.sqrt P.ξ)) * ‖h20GradL P.l (v 0)‖ ^ 2 +
              (ε₃ / 2) * ‖h20ValL P.l (v 0)‖ ^ 2 + (ε₁ / 2) * ‖h10ValL P.l (z 0)‖ ^ 2 -
              P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖h10GradL P.l (φ 0)‖ ^ 2 -
              (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u 0) +
                Real.sqrt P.ξ • h10ValL P.l (φ 0)‖ ^ 2 +
              C₂ * ‖h10ValL P.l (w 0)‖ ^ 2 + C₃ * ‖h10GradL P.l (w 0)‖ ^ 2 < d := by
  obtain ⟨U₀, Φ₀, Z₀, hw1, hw2, hψ_norm, hZ_norm, hbdy⟩ :=
    counterexample_poly_data P hl hρ hJ hb hμ hξ hδ
  obtain ⟨hdae_z, hdae_φ⟩ :=
    (weakEq1_and_weakEq2Dist_iff_dae P U₀ (h20ValL P.l Z₀) (h20ToH10L P.l Φ₀) 0).mp ⟨hw1, hw2⟩
  let X₀ : EnergySpace P := ⟨U₀, 0, 0⟩
  have hX₀ : X₀ ∈ porousGeneratorDomain P := ⟨⟨0, (h20ToH10L P.l).map_zero⟩,
    ⟨h20ToH10L P.l Z₀, by rw [← h20ValL_apply]; exact hdae_z⟩, ⟨0, (h20ValL P.l).map_zero⟩⟩
  obtain ⟨u, v, z, φ, w, z_t, φ_t, w_t, hsol, -, htraj⟩ :=
    exists_strongVariationalSolution_of_mem_domain P hX₀
  have htr0 := htraj 0 le_rfl
  rw [porousOrbit_zero, strongPhaseTrajectory_apply, energySpaceToPhase_apply] at htr0
  have hu0 : u 0 = U₀ := h20ToH10L_injective P.l (congrArg Prod.fst htr0)
  have hv0 : v 0 = 0 := h20ToH10L_injective P.l
    ((congrArg (fun q : PhaseSpaceH P.l ↦ q.2.1) htr0).trans (h20ToH10L P.l).map_zero.symm)
  have hz0 : z 0 = h20ToH10L P.l Z₀ := h10ValL_injective P.l
    ((congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.1) htr0).trans (by rw [← hdae_z, h20ValL_apply]))
  have hφ0 : φ 0 = h20ToH10L P.l Φ₀ :=
    (congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.1) htr0).trans hdae_φ.symm
  have hw0 : w 0 = 0 := h10ValL_injective P.l
    ((congrArg (fun q : PhaseSpaceH P.l ↦ q.2.2.2.2) htr0).trans (h10ValL P.l).map_zero.symm)
  have hbdy0 : lyapunovBoundaryTerm P (u 0) Φ₀ = 64 / 27 := hu0 ▸ hbdy
  rw [h20ValL_apply, ← hu0, ← hφ0] at hψ_norm; rw [h20ValL_apply, ← hz0] at hZ_norm
  refine ⟨X₀, hX₀, Φ₀, u, v, z, φ, w, z_t, φ_t, w_t, hsol, htraj, hφ0.symm, hbdy0, ?_⟩
  intro ε₁ ε₃ C₂ C₃ _ hε₁_le _ _ _
  have hgap : (ε₁ / 2) * ‖h10ValL P.l (z 0)‖ ^ 2 < lyapunovBoundaryTerm P (u 0) Φ₀ -
      (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u 0) +
        Real.sqrt P.ξ • h10ValL P.l (φ 0)‖ ^ 2 := by
    have hz_bd : (ε₁ / 2) * ‖h10ValL P.l (z 0)‖ ^ 2 ≤ (3 / 4 : ℝ) * (361 / 240 : ℝ) ^ 2 :=
      mul_le_mul (by linarith only [hε₁_le]) hZ_norm (sq_nonneg _) (by norm_num)
    rw [hξ, Real.sqrt_one] at hψ_norm ⊢; rw [hbdy0]
    linarith only [hz_bd, hψ_norm,
      (by norm_num : (3 / 4 : ℝ) * (361 / 240 : ℝ) ^ 2 < 64 / 27 - 1 / 2)]
  refine ⟨_, hasDerivWithinAt_lyapunovG_exact P hsol le_rfl hφ0.symm, ?_⟩
  have hvg : h20GradL P.l (v 0) = 0 := by rw [hv0, map_zero]
  have hvv : h20ValL P.l (v 0) = 0 := by rw [hv0, map_zero]
  have hwg : h10GradL P.l (w 0) = 0 := by rw [hw0, map_zero]
  have hwv : h10ValL P.l (w 0) = 0 := by rw [hw0, map_zero]
  dsimp only [lyapunovGExact]
  rw [hvg, hvv, hwg, hwv, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  simp only [inner_zero_left, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
  have hhalf : Real.sqrt P.ξ / 2 *
        ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u 0) + Real.sqrt P.ξ • h10ValL P.l (φ 0)‖ ^ 2 +
      Real.sqrt P.ξ / 2 *
        ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u 0) + Real.sqrt P.ξ • h10ValL P.l (φ 0)‖ ^ 2 =
      Real.sqrt P.ξ *
        ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u 0) + Real.sqrt P.ξ • h10ValL P.l (φ 0)‖ ^ 2 := by
    ring
  linarith only [hgap, hhalf]

/-- **Counterexample to un-repaired Lemma 2 (`arXiv:2205.04337v1`, `main.tex:415-422`)**:
for `lemma2CounterexampleCoeffs`, there exists a smooth compatible generator-domain initial
state `X₀ = (U₀, 0, 0)` with `φ(0) = h20ToH10L 1 Φ₀ ∈ H² ∩ H₀¹` and boundary trace term
`64 / 27` such that `d/dt G(0)` strictly exceeds the un-repaired bound for every `ε₁ ∈ (0, 3 / 2]`,
`ε₃ > 0`, and `C₂, C₃ ≥ 0`. -/
theorem counterexample_lemma2_boundary_gap :
    let P := lemma2CounterexampleCoeffs
    ∃ (X₀ : EnergySpace P) (_ : X₀ ∈ porousGeneratorDomain P) (Φ₀ : BeamH20 P.l)
      (u v : ℝ → BeamH20 P.l) (z φ w : ℝ → BeamH10 P.l)
      (z_t : ℝ → BeamL2 P.l) (φ_t : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l),
      IsStrongVariationalSolution P u v z φ w z_t φ_t w_t ∧
      (∀ t ≥ 0, strongPhaseTrajectory P u v z φ w t = energySpaceToPhase P (porousOrbit P X₀ t)) ∧
      h20ToH10L P.l Φ₀ = φ 0 ∧ lyapunovBoundaryTerm P (u 0) Φ₀ = 64 / 27 ∧
      ∀ (ε₁ ε₃ C₂ C₃ : ℝ), 0 < ε₁ → ε₁ ≤ 3 / 2 → 0 < ε₃ → 0 ≤ C₂ → 0 ≤ C₃ →
        ∃ d : ℝ,
          HasDerivWithinAt (fun s ↦ lyapunovG P (h20ToH10L P.l (u s)) (h20ToH10L P.l (v s))
              (φ s) (h10ValL P.l (w s))) d (Ici 0) 0 ∧
          -(P.J * P.b / (2 * Real.sqrt P.ξ)) * ‖h20GradL P.l (v 0)‖ ^ 2 +
              (ε₃ / 2) * ‖h20ValL P.l (v 0)‖ ^ 2 + (ε₁ / 2) * ‖h10ValL P.l (z 0)‖ ^ 2 -
              P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖h10GradL P.l (φ 0)‖ ^ 2 -
              (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u 0) +
                Real.sqrt P.ξ • h10ValL P.l (φ 0)‖ ^ 2 +
              C₂ * ‖h10ValL P.l (w 0)‖ ^ 2 + C₃ * ‖h10GradL P.l (w 0)‖ ^ 2 < d :=
  counterexample_lemma2_aux lemma2CounterexampleCoeffs rfl rfl rfl rfl rfl rfl rfl

/-! ### Section 5: Theorem 3 (`main.tex:475-504`) and Conditional Decay (`main.tex:505-523`) -/

/-- Explicit equivalence threshold `N₀(N₂)` in Theorem 3 (`main.tex:498-499`), correcting the
indexing typo `N_3 → N_2` in the first branch of `main.tex:498`. -/
@[expose] def lyapunovN0 (P : PorousCoefficients) (N₂ : ℝ) : ℝ :=
  max ((1 / P.ρ) * (P.ρ + N₂ * P.α * lyapunovC1 P / P.d)) <|
  max ((1 / (P.μ - P.b ^ 2 / P.ξ)) * (P.ρ * poincareConst P.l + P.J * P.μ / P.b)) <|
  max ((P.b / (P.J * P.μ)) *
      (P.J * P.μ / P.b + N₂ * P.J + N₂ * P.δ * P.ρ * P.b / (P.μ * Real.sqrt P.ξ))) <|
  max (N₂ * P.J) <|
  max (N₂ * poincareConst P.l * P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) (N₂ * lyapunovC1 P / P.d)

theorem lyapunovN0_def (P : PorousCoefficients) (N₂ : ℝ) :
    lyapunovN0 P N₂ = max ((1 / P.ρ) * (P.ρ + N₂ * P.α * lyapunovC1 P / P.d)) (
      max ((1 / (P.μ - P.b ^ 2 / P.ξ)) * (P.ρ * poincareConst P.l + P.J * P.μ / P.b)) (
      max ((P.b / (P.J * P.μ)) * (P.J * P.μ / P.b + N₂ * P.J + N₂ * P.δ * P.ρ * P.b /
        (P.μ * Real.sqrt P.ξ))) (max (N₂ * P.J) (max (N₂ * poincareConst P.l * P.ρ * P.b /
        (P.μ * Real.sqrt P.ξ)) (N₂ * lyapunovC1 P / P.d))))) := rfl

theorem lyapunovN0_nonneg (P : PorousCoefficients) {N₂ : ℝ} (hN₂ : 0 ≤ N₂) :
    0 ≤ lyapunovN0 P N₂ := by
  have := (lyapunovC1_pos P).le; have := P.ρ_pos; have := P.α_pos; have := P.d_pos
  exact (show 0 ≤ (1 / P.ρ) * (P.ρ + N₂ * P.α * lyapunovC1 P / P.d) by positivity).trans
    (le_max_left _ _)

/-- Perturbation bound `|L(V) - N₁ E(V)| ≤ N₀(N₂) E(V)` on `PhaseSpaceH P.l` (`main.tex:501`). -/
theorem abs_lyapunovL_sub_le (P : PorousCoefficients) (N₁ N₂ : ℝ) (hN₂ : 0 ≤ N₂)
    (V : PhaseSpaceH P.l) :
    |lyapunovL P N₁ N₂ V - N₁ * energy P V| ≤ lyapunovN0 P N₂ * energy P V := by
  rcases V with ⟨u, v, z, φ, w⟩; rw [lyapunovL_def]; dsimp only
  have := P.ρ_pos; have := P.μ_sub_b_sq_div_ξ_pos; have := P.Jμ_div_b_pos; have := P.δ_pos
  have := P.α_pos; have := P.Jρ_div_b_pos; have := P.μ_pos; have := P.b_pos
  have := P.sqrt_ξ_pos; have := P.J_pos
  let ψ := (P.b / Real.sqrt P.ξ) • h10GradL P.l u + Real.sqrt P.ξ • h10ValL P.l φ
  let cφ := P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ))
  have hcφ : 0 < cφ := by dsimp [cφ]; positivity
  have hF_abs : |lyapunovF P u v| ≤ (P.ρ / 2) * ‖h10ValL P.l v‖ ^ 2 +
      (P.ρ * poincareConst P.l / 2 + P.J * P.μ / (2 * P.b)) * ‖h10GradL P.l u‖ ^ 2 +
      (P.J * P.μ / (2 * P.b)) * ‖h10GradL P.l v‖ ^ 2 := by
    have h1 := young_inner_self_le (h10ValL P.l v) (h10ValL P.l u) P.ρ_pos
    have h2 := young_inner_self_le (h10GradL P.l v) (h10GradL P.l u) P.Jμ_div_b_pos
    have hp := mul_le_mul_of_nonneg_left (norm_h10Val_sq_le_poincareConst P.l_pos u)
      (by positivity : 0 ≤ P.ρ / 2)
    rw [show P.J * P.μ / P.b / 2 = P.J * P.μ / (2 * P.b) by ring] at h2
    rw [lyapunovF_def]
    linarith only [(abs_add_le _ _).trans (add_le_add h1 h2), hp]
  have hG_abs : |N₂ * lyapunovG P u v φ w| ≤
      (N₂ * P.α * lyapunovC1 P / (2 * P.d)) * ‖h10ValL P.l v‖ ^ 2 +
      (N₂ * P.J / 2 + N₂ * P.δ * P.ρ * P.b / (2 * P.μ * Real.sqrt P.ξ)) * ‖h10GradL P.l v‖ ^ 2 +
      (N₂ * P.J / 2) * ‖ψ‖ ^ 2 + (N₂ * P.δ * poincareConst P.l * P.ρ * P.b /
        (2 * P.μ * Real.sqrt P.ξ)) * ‖h10GradL P.l φ‖ ^ 2 +
      (N₂ * P.α * lyapunovC1 P / (2 * P.d)) * ‖w‖ ^ 2 := by
    have h1 : |-P.J * ⟪h10GradL P.l v, ψ⟫_ℝ| ≤
        (P.J / 2) * ‖h10GradL P.l v‖ ^ 2 + (P.J / 2) * ‖ψ‖ ^ 2 := by
      simpa only [neg_mul, abs_neg] using young_inner_self_le (h10GradL P.l v) ψ P.J_pos
    have h2 := young_inner_self_le (h10GradL P.l v) (h10ValL P.l φ) hcφ
    have hp := mul_le_mul_of_nonneg_left (norm_h10Val_sq_le_poincareConst P.l_pos φ)
      (by positivity : 0 ≤ cφ / 2)
    have h2' : |cφ * ⟪h10GradL P.l v, h10ValL P.l φ⟫_ℝ| ≤
        (cφ / 2) * ‖h10GradL P.l v‖ ^ 2 +
          (cφ * poincareConst P.l / 2) * ‖h10GradL P.l φ‖ ^ 2 := by
      linarith only [h2, hp]
    have h3 := young_inner_self_le w (h10ValL P.l v)
      (div_pos (mul_pos P.α_pos (lyapunovC1_pos P)) P.d_pos)
    rw [lyapunovG_def, abs_mul, abs_of_nonneg hN₂]
    have hsub : |-P.J * ⟪h10GradL P.l v, ψ⟫_ℝ - cφ * ⟪h10GradL P.l v, h10ValL P.l φ⟫_ℝ| ≤
        (P.J / 2) * ‖h10GradL P.l v‖ ^ 2 + (P.J / 2) * ‖ψ‖ ^ 2 +
          ((cφ / 2) * ‖h10GradL P.l v‖ ^ 2 +
            (cφ * poincareConst P.l / 2) * ‖h10GradL P.l φ‖ ^ 2) := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rw [abs_neg]; exact h2'
    refine (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add hsub h3)) hN₂).trans_eq ?_
    dsimp only [cφ, ψ]; ring
  let N₀ := lyapunovN0 P N₂
  have hm {x a c : ℝ} (hc : 0 ≤ c) (ha : a ≤ N₀) (heq : x = a * c) (y : BeamL2 P.l) :
      x * ‖y‖ ^ 2 ≤ N₀ * c * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (heq.trans_le (mul_le_mul_of_nonneg_right ha hc)) (sq_nonneg _)
  have b1 := hm (by positivity) (le_max_left _ _) (by field_simp [P.ρ_pos.ne'] :
    P.ρ / 2 + N₂ * P.α * lyapunovC1 P / (2 * P.d) =
      ((1 / P.ρ) * (P.ρ + N₂ * P.α * lyapunovC1 P / P.d)) * (P.ρ / 2)) (h10ValL P.l v)
  have b2 := hm (by positivity) (le_max_of_le_right (le_max_left _ _))
    (by field_simp [P.μ_sub_b_sq_div_ξ_pos.ne'] :
      P.ρ * poincareConst P.l / 2 + P.J * P.μ / (2 * P.b) =
        ((1 / (P.μ - P.b ^ 2 / P.ξ)) * (P.ρ * poincareConst P.l + P.J * P.μ / P.b)) *
          ((P.μ - P.b ^ 2 / P.ξ) / 2)) (h10GradL P.l u)
  have b3 := hm (by positivity) (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (by field_simp [P.J_pos.ne', P.μ_pos.ne', P.b_pos.ne', P.sqrt_ξ_pos.ne']; ring :
      P.J * P.μ / (2 * P.b) + (N₂ * P.J / 2 + N₂ * P.δ * P.ρ * P.b / (2 * P.μ * Real.sqrt P.ξ)) =
        ((P.b / (P.J * P.μ)) * (P.J * P.μ / P.b + N₂ * P.J +
          N₂ * P.δ * P.ρ * P.b / (P.μ * Real.sqrt P.ξ))) * (P.J * P.μ / P.b / 2)) (h10GradL P.l v)
  have b4 := hm (by norm_num) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_left _ _)))) (by ring : N₂ * P.J / 2 = (N₂ * P.J) * (1 / 2)) ψ
  have b5 := hm (by positivity) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _))))) (by ring :
      N₂ * P.δ * poincareConst P.l * P.ρ * P.b / (2 * P.μ * Real.sqrt P.ξ) =
        (N₂ * poincareConst P.l * P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) * (P.δ / 2)) (h10GradL P.l φ)
  have b6 := hm (by positivity) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_right _ _))))) (by ring :
      N₂ * P.α * lyapunovC1 P / (2 * P.d) = (N₂ * lyapunovC1 P / P.d) * (P.α / 2)) w
  have hz_nn : 0 ≤ N₀ * ((1 / 2 : ℝ) * (P.J * P.ρ / P.b)) * ‖z‖ ^ 2 :=
    mul_nonneg (mul_nonneg (lyapunovN0_nonneg P hN₂) (by positivity)) (sq_nonneg _)
  have hE : N₀ * energy P (u, v, z, φ, w) = N₀ * (P.ρ / 2) * ‖h10ValL P.l v‖ ^ 2 +
      N₀ * ((P.μ - P.b ^ 2 / P.ξ) / 2) * ‖h10GradL P.l u‖ ^ 2 + N₀ * (P.J * P.μ / P.b / 2) *
      ‖h10GradL P.l v‖ ^ 2 + N₀ * (1 / 2) * ‖ψ‖ ^ 2 + N₀ * (P.δ / 2) * ‖h10GradL P.l φ‖ ^ 2 +
      N₀ * (P.α / 2) * ‖w‖ ^ 2 + N₀ * ((1 / 2 : ℝ) * (P.J * P.ρ / P.b)) * ‖z‖ ^ 2 := by
    rw [energy_def]; dsimp only [ψ]; ring
  rw [add_assoc, add_sub_cancel_left]; refine (abs_add_le _ _).trans ?_
  linarith only [hF_abs, hG_abs, b1, b2, b3, b4, b5, b6, hz_nn, hE]

/-- Explicit energy equivalence `(N₁ - N₀) E(V) ≤ L(V) ≤ (N₁ + N₀) E(V)` for `N₁ > N₀(N₂)`. -/
theorem lyapunovL_equiv (P : PorousCoefficients) {N₁ N₂ : ℝ} (hN₂ : 0 ≤ N₂)
    (hN₁ : lyapunovN0 P N₂ < N₁) (V : PhaseSpaceH P.l) :
    0 < N₁ - lyapunovN0 P N₂ ∧ 0 < N₁ + lyapunovN0 P N₂ ∧
      (N₁ - lyapunovN0 P N₂) * energy P V ≤ lyapunovL P N₁ N₂ V ∧
      lyapunovL P N₁ N₂ V ≤ (N₁ + lyapunovN0 P N₂) * energy P V :=
  let hN₀ := lyapunovN0_nonneg P hN₂; let habs := abs_le.mp (abs_lyapunovL_sub_le P N₁ N₂ hN₂ V)
  ⟨sub_pos.mpr hN₁, by linarith only [hN₀, hN₁], by linarith only [habs.1],
    by linarith only [habs.2]⟩

/-- **Theorem 3 (`main.tex:477-480`)**: for any `N₂ ≥ 0` and `N₁ > N₀(N₂)`, there exist positive
constants `ν₁, ν₂ > 0` such that `ν₁ E(V) ≤ L(V) ≤ ν₂ E(V)` for all `V ∈ PhaseSpaceH P.l`. -/
theorem exists_lyapunovL_equiv (P : PorousCoefficients) {N₁ N₂ : ℝ} (hN₂ : 0 ≤ N₂)
    (hN₁ : lyapunovN0 P N₂ < N₁) :
    ∃ ν₁ > 0, ∃ ν₂ > 0, ∀ V : PhaseSpaceH P.l,
      ν₁ * energy P V ≤ lyapunovL P N₁ N₂ V ∧ lyapunovL P N₁ N₂ V ≤ ν₂ * energy P V :=
  ⟨N₁ - lyapunovN0 P N₂, sub_pos.mpr hN₁, N₁ + lyapunovN0 P N₂,
    by linarith only [lyapunovN0_nonneg P hN₂, hN₁],
    fun V ↦ ⟨(lyapunovL_equiv P hN₂ hN₁ V).2.2.1, (lyapunovL_equiv P hN₂ hN₁ V).2.2.2⟩⟩

private lemma exp_decay_of_lyapunov_deriv {Lfun : ℝ → ℝ} {ω₀ : ℝ}
    (hL : ∀ t ≥ 0, ∃ d : ℝ, HasDerivWithinAt Lfun d (Ici 0) t ∧ d ≤ -ω₀ * Lfun t)
    {t : ℝ} (ht : 0 ≤ t) : Lfun t ≤ Lfun 0 * Real.exp (-ω₀ * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  let Φ := fun s ↦ Real.exp (ω₀ * s) * Lfun s
  have hΦd : ∀ s ∈ Ioo 0 t, ∃ dΦ : ℝ, HasDerivAt Φ dΦ s ∧ dΦ ≤ 0 := fun s hs ↦ by
    obtain ⟨d, hd, hd_le⟩ := hL s hs.1.le
    exact ⟨_, (((hasDerivAt_id' s).const_mul ω₀).exp).mul (hd.hasDerivAt (Ici_mem_nhds hs.1)),
      by simp only [mul_one]; nlinarith only [hd_le, Real.exp_pos (ω₀ * s)]⟩
  have hΦ_le := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun s hs ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt).mul
      ((hL s hs.1).choose_spec.1.continuousWithinAt)).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hΦd s (interior_Icc.subset hs)).choose_spec.1
      |>.differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      obtain ⟨dΦ, hdΦ, _⟩ := hΦd s (interior_Icc.subset hs); change deriv Φ s ≤ 0; rwa [hdΦ.deriv])
    ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  have hmul := mul_le_mul_of_nonneg_right (by simpa [Φ] using hΦ_le) (Real.exp_pos (-(ω₀ * t))).le
  rwa [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← neg_mul] at hmul

/-- **Conditional Section 3 multiplier decay (`main.tex:505-523`)**: along any strong variational
solution whose porosity component `φ t` lifts to `Φ t ∈ H² ∩ H₀¹` with nonpositive boundary
trace term `lyapunovBoundaryTerm P (u t) (Φ t) ≤ 0` for all `t ≥ 0`, the energy decays
exponentially. -/
theorem energy_strongVariational_le_exp_of_boundary_nonpos (P : PorousCoefficients)
    {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
    {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l}
    (hsol : IsStrongVariationalSolution P u v z φ w z_t φ_t w_t)
    (hΦ : ∀ t ≥ 0, ∃ Φ : BeamH20 P.l, h20ToH10L P.l Φ = φ t ∧ lyapunovBoundaryTerm P (u t) Φ ≤ 0) :
    ∃ (M : ℝ), 0 < M ∧ ∃ (ω₀ : ℝ), 0 < ω₀ ∧ ∀ t ≥ 0,
      energy P (strongPhaseTrajectory P u v z φ w t) ≤
        M * energy P (strongPhaseTrajectory P u v z φ w 0) * Real.exp (-ω₀ * t) := by
  have := P.sqrt_ξ_pos; have := P.J_pos; have := P.b_pos; have := P.μ_pos; have := P.ρ_pos
  have := P.δ_pos; have := P.μ_sub_b_sq_div_ξ_pos; have := poincareConst_pos P.l_pos
  let N₂ := (2 * Real.sqrt P.ξ / (P.J * P.b)) * (P.J * P.μ / P.b + 2 * P.ρ * poincareConst P.l) + 1
  have hN₂ : 0 < N₂ := by positivity
  let ε₃ := P.ρ / N₂; let ε₁ := P.J * P.ρ / (P.b * N₂); let C₂ := lyapunovC2 P ε₁ ε₃
  let C_wx := N₂ * lyapunovC3 P + P.d ^ 2 * poincareConst P.l / (2 * P.δ)
  let N₁ := max (lyapunovN0 P N₂) (max (N₂ * C₂ / P.k) (C_wx / P.κ)) + 1
  have hN₁ : lyapunovN0 P N₂ < N₁ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  let ν₁ := N₁ - lyapunovN0 P N₂; let ν₂ := N₁ + lyapunovN0 P N₂
  have hν₁ : 0 < ν₁ := sub_pos.mpr hN₁
  have hν₂ : 0 < ν₂ := by linarith only [lyapunovN0_nonneg P hN₂.le, hN₁]
  let ζvx := N₂ * (P.J * P.b / (2 * Real.sqrt P.ξ)) -
    (P.J * P.μ / P.b + 2 * P.ρ * poincareConst P.l)
  have hζvx : 0 < ζvx := (show ζvx = P.J * P.b / (2 * Real.sqrt P.ξ) by
    dsimp [ζvx, N₂]; field_simp [P.J_pos.ne', P.b_pos.ne', P.sqrt_ξ_pos.ne']; ring) ▸ by positivity
  let ζw := N₁ * P.k - N₂ * C₂
  have hζw : 0 < ζw := sub_pos.mpr <| (div_lt_iff₀ P.k_pos).mp
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _))
  have hζwx : 0 < N₁ * P.κ - C_wx := sub_pos.mpr <| (div_lt_iff₀ P.κ_pos).mp
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _))
  let β := min 1 (min (2 * ζvx / (P.J * P.μ / P.b)) (2 * ζw / P.α))
  have hβ : 0 < β := lt_min zero_lt_one (lt_min (div_pos (mul_pos two_pos hζvx) P.Jμ_div_b_pos)
    (div_pos (mul_pos two_pos hζw) P.α_pos))
  let ω₀ := β / ν₂; have hω₀ : 0 < ω₀ := div_pos hβ hν₂
  let Lfun := fun s ↦ lyapunovL P N₁ N₂ (strongPhaseTrajectory P u v z φ w s)
  have hLderiv : ∀ t ≥ 0, ∃ d : ℝ, HasDerivWithinAt Lfun d (Ici 0) t ∧ d ≤ -ω₀ * Lfun t := by
    intro t ht; obtain ⟨Φ, hΦeq, hbdy⟩ := hΦ t ht
    obtain ⟨dG, hdG, hdG_le⟩ := lyapunovG_boundary_nonpos_cor P hsol ht hΦeq hbdy
      (div_pos (mul_pos P.J_pos P.ρ_pos) (mul_pos P.b_pos hN₂)) (div_pos P.ρ_pos hN₂)
    let u' := h20GradL P.l (u t); let v0 := h20ValL P.l (v t); let v' := h20GradL P.l (v t)
    let z0 := h10ValL P.l (z t); let φ' := h10GradL P.l (φ t); let w0 := h10ValL P.l (w t)
    let w' := h10GradL P.l (w t)
    let ψ := (P.b / Real.sqrt P.ξ) • u' + Real.sqrt P.ξ • h10ValL P.l (φ t)
    have hdE := ((hasDerivWithinAt_energy_of_strongVariational P hsol ht).const_mul N₁).congr_deriv
      (by ring : N₁ * (-P.κ * ‖w'‖ ^ 2 - P.k * ‖w0‖ ^ 2) =
        -(N₁ * P.κ) * ‖w'‖ ^ 2 - (N₁ * P.k) * ‖w0‖ ^ 2)
    refine ⟨_, (hdE.fun_add (hasDerivWithinAt_lyapunovF P hsol ht)).fun_add (hdG.const_mul N₂), ?_⟩
    have hN₂_exp := (mul_le_mul_of_nonneg_left hdG_le hN₂.le).trans_eq
      (by dsimp only [C₂, ε₃, ε₁]; field_simp [hN₂.ne', P.b_pos.ne'] :
        N₂ * (-(P.J * P.b / (2 * Real.sqrt P.ξ)) * ‖v'‖ ^ 2 + (ε₃ / 2) * ‖v0‖ ^ 2 +
          (ε₁ / 2) * ‖z0‖ ^ 2 - P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) * ‖φ'‖ ^ 2 -
          (Real.sqrt P.ξ / 2) * ‖ψ‖ ^ 2 + C₂ * ‖w0‖ ^ 2 + lyapunovC3 P * ‖w'‖ ^ 2) =
        -(N₂ * (P.J * P.b / (2 * Real.sqrt P.ξ))) * ‖v'‖ ^ 2 + (P.ρ / 2) * ‖v0‖ ^ 2 +
          (P.J * P.ρ / P.b / 2) * ‖z0‖ ^ 2 - N₂ * P.δ * (P.μ - P.b ^ 2 / P.ξ) *
          (Real.sqrt P.ξ / P.μ) * ‖φ'‖ ^ 2 - N₂ * (Real.sqrt P.ξ / 2) * ‖ψ‖ ^ 2 +
          (N₂ * C₂) * ‖w0‖ ^ 2 + (N₂ * lyapunovC3 P) * ‖w'‖ ^ 2)
    have hβ1 : β ≤ 1 := min_le_left _ _
    have hβ2 : β * (P.J * P.μ / P.b) ≤ 2 * ζvx :=
      (le_div_iff₀ P.Jμ_div_b_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
    have hβ3 : β * P.α ≤ 2 * ζw :=
      (le_div_iff₀ P.α_pos).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hω_le : ω₀ * Lfun t ≤ (β * P.ρ / 2) * ‖v0‖ ^ 2 + (β * (P.J * P.ρ / P.b) / 2) * ‖z0‖ ^ 2 +
        (β * (P.μ - P.b ^ 2 / P.ξ) / 2) * ‖u'‖ ^ 2 + (β * (P.J * P.μ / P.b) / 2) * ‖v'‖ ^ 2 +
        (β * P.δ / 2) * ‖φ'‖ ^ 2 + (β / 2) * ‖ψ‖ ^ 2 + (β * P.α / 2) * ‖w0‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left ((lyapunovL_equiv P hN₂.le hN₁ _).2.2.2) hω₀.le).trans_eq <| by
        rw [energy_def, strongPhaseTrajectory_apply]; dsimp only [ω₀, u', v0, v', z0, φ', w0, ψ]
        rw [← h20ValL_apply, ← h20GradL_apply, ← h20GradL_apply,
          show N₁ + lyapunovN0 P N₂ = ν₂ from rfl]; field_simp [hν₂.ne']
    have hs (x : BeamL2 P.l) {a b : ℝ} (h : a ≤ b) : a * ‖x‖ ^ 2 ≤ b * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have hF_bd := lyapunovF_deriv_bound P hsol ht
    dsimp only [ζvx, ζw, C_wx, lyapunovFD, lyapunovFBound] at hβ2 hβ3 hF_bd ⊢
    dsimp only [u', v0, v', z0, φ', w0, w', ψ] at hN₂_exp hω_le ⊢
    linarith only [hF_bd, hN₂_exp, hω_le,
      show 0 ≤ N₂ * P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) *
        ‖h10GradL P.l (φ t)‖ ^ 2 by positivity,
      show 0 ≤ N₂ * (Real.sqrt P.ξ / 2) * ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l (u t) +
        Real.sqrt P.ξ • h10ValL P.l (φ t)‖ ^ 2 by positivity,
      mul_nonneg hζwx.le (sq_nonneg ‖h10GradL P.l (w t)‖),
      hs (h20ValL P.l (v t)) (by nlinarith only [hβ1, P.ρ_pos] : β * P.ρ / 2 ≤ P.ρ / 2),
      hs (h10ValL P.l (z t)) (by nlinarith only [hβ1, P.Jρ_div_b_pos] :
        β * (P.J * P.ρ / P.b) / 2 ≤ (P.J * P.ρ / P.b) / 2),
      hs (h20GradL P.l (u t)) (by nlinarith only [hβ1, P.μ_sub_b_sq_div_ξ_pos] :
        β * (P.μ - P.b ^ 2 / P.ξ) / 2 ≤ P.μ - P.b ^ 2 / P.ξ),
      hs (h20GradL P.l (v t)) (by linarith only [hβ2] : β * (P.J * P.μ / P.b) / 2 ≤ ζvx),
      hs (h10GradL P.l (φ t)) (by nlinarith only [hβ1, P.δ_pos] : β * P.δ / 2 ≤ P.δ / 2),
      hs ((P.b / Real.sqrt P.ξ) • h20GradL P.l (u t) + Real.sqrt P.ξ • h10ValL P.l (φ t))
        (by linarith only [hβ1] : β / 2 ≤ 1),
      hs (h10ValL P.l (w t)) (by linarith only [hβ3] : β * P.α / 2 ≤ ζw)]
  refine ⟨ν₂ / ν₁, div_pos hν₂ hν₁, ω₀, hω₀, fun t ht ↦ ?_⟩
  have h1 := (lyapunovL_equiv P hN₂.le hN₁ (strongPhaseTrajectory P u v z φ w t)).2.2.1
  have h2 := (lyapunovL_equiv P hN₂.le hN₁ (strongPhaseTrajectory P u v z φ w 0)).2.2.2
  have hcalc : energy P (strongPhaseTrajectory P u v z φ w t) * ν₁ ≤
      ν₂ * energy P (strongPhaseTrajectory P u v z φ w 0) * Real.exp (-ω₀ * t) :=
    calc energy P (strongPhaseTrajectory P u v z φ w t) * ν₁ ≤ Lfun t := by linarith only [h1]
      _ ≤ Lfun 0 * Real.exp (-ω₀ * t) := exp_decay_of_lyapunov_deriv hLderiv ht
      _ ≤ ν₂ * energy P (strongPhaseTrajectory P u v z φ w 0) * Real.exp (-ω₀ * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  exact ((le_div_iff₀ hν₁).mpr hcalc).trans_eq (by ring)

end Papers.arxiv_2205_04337
